-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact BertrandSupportReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace BertrandSupportKernel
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

end BertrandSupportKernel



namespace BertrandSupportKernel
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

end BertrandSupportKernel



namespace BertrandSupportKernel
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

end BertrandSupportKernel



namespace BertrandSupportKernel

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

end BertrandSupportKernel



namespace BertrandSupportKernel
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

end BertrandSupportKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace BertrandSupportKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``BertrandSupportKernel.Term.var
  | "z" => some ``BertrandSupportKernel.Term.zero
  | "s" => some ``BertrandSupportKernel.Term.succ
  | "+" => some ``BertrandSupportKernel.Term.add
  | "*" => some ``BertrandSupportKernel.Term.mul
  | "bot" => some ``BertrandSupportKernel.Form.bot
  | "=" => some ``BertrandSupportKernel.Form.eq
  | "in" => some ``BertrandSupportKernel.Form.mem
  | "imp" => some ``BertrandSupportKernel.Form.imp
  | "all" => some ``BertrandSupportKernel.Form.allN
  | "allS" => some ``BertrandSupportKernel.Form.allS
  | "refl" => some ``BertrandSupportKernel.Law.refl
  | "inj" => some ``BertrandSupportKernel.Law.injective
  | "nz" => some ``BertrandSupportKernel.Law.nonzero
  | "add0" => some ``BertrandSupportKernel.Law.addZero
  | "addS" => some ``BertrandSupportKernel.Law.addSucc
  | "mul0" => some ``BertrandSupportKernel.Law.mulZero
  | "mulS" => some ``BertrandSupportKernel.Law.mulSucc
  | "?" => some ``BertrandSupportKernel.Proof.hole
  | "hyp" => some ``BertrandSupportKernel.Proof.hyp
  | "law" => some ``BertrandSupportKernel.Proof.law
  | "intro" => some ``BertrandSupportKernel.Proof.intro
  | "mp" => some ``BertrandSupportKernel.Proof.app
  | "dne" => some ``BertrandSupportKernel.Proof.dne
  | "gen" => some ``BertrandSupportKernel.Proof.genN
  | "genS" => some ``BertrandSupportKernel.Proof.genS
  | "spec" => some ``BertrandSupportKernel.Proof.specN
  | "specS" => some ``BertrandSupportKernel.Proof.specS
  | "subst" => some ``BertrandSupportKernel.Proof.subst
  | "ind" => some ``BertrandSupportKernel.Proof.ind
  | "comp" => some ``BertrandSupportKernel.Proof.comp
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

end BertrandSupportKernel.Export



namespace BertrandSupportMeta.Direct
open BertrandSupportKernel Lean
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
  | term (t : BertrandSupportKernel.Term)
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

def termM : BertrandSupportKernel.Term → M Expr
  | .var n => do aM ``BertrandSupportKernel.Term.var #[← natM n]
  | .zero => cM ``BertrandSupportKernel.Term.zero
  | .succ x => do aM ``BertrandSupportKernel.Term.succ #[← termM x]
  | .add x y => do aM ``BertrandSupportKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``BertrandSupportKernel.Term.mul #[← termM x,← termM y]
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

end BertrandSupportMeta.Direct

open BertrandSupportKernel Lean
namespace BertrandSupportMeta.Checked
open BertrandSupportMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (BertrandSupportKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : BertrandSupportKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : BertrandSupportKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end BertrandSupportMeta.Checked

namespace BertrandSupportMeta.Checked
open BertrandSupportKernel Lean Direct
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
end BertrandSupportMeta.Checked



namespace BertrandSupportReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : BertrandSupportKernel.Form :=
  peanis_table% "z
s 0
s 1
s 2
v n0
+ 3 4
v n4
= 5 6
bot
imp 7 8
all 9
imp 10 8
+ 2 4
v n1
= 12 13
imp 14 8
all 15
imp 16 8
* 13 4
v n2
= 18 19
imp 20 8
all 21
imp 22 8
= 4 1
imp 24 8
= 4 13
imp 25 26
imp 23 27
all 28
imp 29 8
imp 17 30
imp 31 8
v n5
s 33
+ 34 4
= 35 13
imp 36 8
all 37
imp 38 8
* 2 33
s 40
+ 41 4
= 42 13
imp 43 8
all 44
imp 45 8
imp 39 46
imp 32 47
all 48
= 3 0
= 19 0
imp 50 51
+ 1 4
= 53 3
imp 54 8
all 55
imp 56 8
s 13
+ 58 4
= 59 3
imp 60 8
all 61
imp 62 8
v n3
* 3 64
+ 65 4
* 2 6
= 66 67
imp 68 8
imp 63 69
imp 70 8
imp 71 8
all 72
imp 73 8
imp 57 74
imp 75 8
imp 52 76
imp 77 8
s 67
+ 79 4
= 80 6
imp 81 8
all 82
imp 83 8
= 13 0
imp 84 85
+ 6 4
= 87 67
imp 88 8
all 89
imp 90 8
v n7
+ 92 64
* 2 92
= 93 94
* 1 13
s 96
= 12 97
imp 98 8
all 99
imp 100 8
* 4 97
+ 102 1
= 19 103
imp 104 8
all 105
imp 106 8
imp 107 8
imp 101 108
imp 109 8
s 19
+ 111 4
v n12
* 2 113
= 112 114
imp 115 8
all 116
imp 117 8
* 111 64
s 119
= 59 120
imp 121 8
all 122
imp 123 8
* 4 120
+ 125 13
= 6 126
imp 127 8
all 128
imp 129 8
imp 130 8
imp 124 131
imp 132 8
* 111 13
s 134
+ 135 4
s 111
* 137 64
s 138
= 136 139
imp 140 8
all 141
imp 142 8
* 4 139
+ 144 134
= 6 145
imp 146 8
all 147
imp 148 8
imp 149 8
imp 143 150
imp 151 8
imp 133 152
imp 118 153
all 154
all 155
v n10
* 2 157
s 158
* 159 13
s 160
= 35 161
imp 162 8
all 163
imp 164 8
* 4 161
+ 166 33
= 19 167
imp 168 8
all 169
imp 170 8
imp 171 8
imp 165 172
imp 173 8
imp 174 8
imp 156 175
imp 176 8
imp 177 8
imp 110 178
imp 179 8
imp 180 8
all 181
imp 182 8
imp 183 8
all 184
imp 185 8
= 112 113
imp 187 8
all 188
imp 189 8
imp 190 153
all 191
all 192
s 6
+ 194 4
s 157
* 196 13
s 197
= 195 198
imp 199 8
all 200
imp 201 8
* 4 198
+ 203 6
= 19 204
imp 205 8
all 206
imp 207 8
imp 208 8
imp 202 209
imp 210 8
imp 211 8
imp 193 212
imp 213 8
imp 214 8
imp 110 215
imp 216 8
imp 217 8
all 218
imp 219 8
imp 220 8
all 221
imp 222 8
v n8
= 112 224
imp 225 8
all 226
imp 227 8
imp 228 153
all 229
all 230
s 64
+ 232 4
v n6
s 234
* 235 13
s 236
= 233 237
imp 238 8
all 239
imp 240 8
* 4 237
+ 242 64
= 19 243
imp 244 8
all 245
imp 246 8
imp 247 8
imp 241 248
imp 249 8
imp 250 8
imp 231 251
imp 252 8
imp 253 8
imp 110 254
imp 255 8
imp 256 8
all 257
imp 258 8
imp 259 8
all 260
imp 261 8
* 18 33
= 263 19
imp 264 8
imp 262 265
imp 266 8
imp 267 8
imp 223 268
imp 269 8
imp 270 8
imp 186 271
imp 272 8
imp 273 8
imp 95 274
imp 275 8
imp 276 8
all 277
imp 278 8
imp 279 8
all 280
imp 281 8
imp 282 8
all 283
imp 284 8
imp 285 8
all 286
imp 287 8
imp 91 288
imp 289 8
imp 86 290
imp 291 8
s 34
* 293 13
s 294
= 233 295
imp 296 8
all 297
imp 298 8
* 4 295
+ 300 64
= 19 301
imp 302 8
all 303
imp 304 8
imp 305 8
imp 299 306
imp 307 8
s 92
= 112 309
imp 310 8
all 311
imp 312 8
= 12 6
imp 314 8
all 315
imp 316 8
= 18 33
imp 318 8
all 319
imp 320 8
= 4 6
imp 25 322
imp 321 323
all 324
imp 325 8
imp 317 326
imp 327 8
+ 33 4
= 329 1
imp 330 8
all 331
imp 332 8
imp 333 51
= 224 0
imp 335 51
* 13 157
s 337
+ 338 4
= 339 139
imp 340 8
all 341
imp 342 8
+ 144 337
= 6 344
imp 345 8
all 346
imp 347 8
imp 348 8
imp 343 349
imp 350 8
imp 133 351
imp 228 352
all 353
all 354
imp 355 251
imp 356 8
imp 357 8
imp 110 358
imp 359 8
imp 360 8
all 361
imp 362 8
imp 363 8
all 364
imp 365 8
* 4 13
v n9
= 367 368
imp 369 8
imp 366 370
imp 371 8
imp 372 8
all 373
imp 374 8
= 12 33
imp 376 8
all 377
imp 378 8
imp 335 8
* 33 4
= 381 13
imp 382 8
all 383
imp 384 8
imp 385 8
imp 380 386
imp 379 387
imp 388 8
imp 375 389
imp 390 8
imp 391 8
imp 336 392
imp 393 8
imp 394 8
imp 334 395
imp 396 8
imp 397 8
all 398
imp 399 8
imp 328 400
imp 328 8
imp 402 85
imp 403 8
imp 401 404
imp 405 8
= 112 234
imp 407 8
all 408
imp 409 8
* 13 224
s 411
+ 412 4
= 413 139
imp 414 8
all 415
imp 416 8
+ 144 411
= 6 418
imp 419 8
all 420
imp 421 8
imp 422 8
imp 417 423
imp 424 8
imp 133 425
imp 410 426
all 427
all 428
* 194 13
s 430
= 233 431
imp 432 8
all 433
imp 434 8
* 4 431
+ 436 64
= 19 437
imp 438 8
all 439
imp 440 8
imp 441 8
imp 435 442
imp 443 8
imp 444 8
imp 429 445
imp 446 8
imp 447 8
imp 110 448
imp 449 8
imp 450 8
all 451
imp 452 8
imp 453 8
all 454
imp 455 8
* 64 13
s 457
+ 458 4
s 194
* 460 33
s 461
= 459 462
imp 463 8
all 464
imp 465 8
* 4 462
+ 467 457
= 234 468
imp 469 8
all 470
imp 471 8
imp 472 8
imp 466 473
imp 474 8
imp 475 8
imp 456 476
imp 477 8
imp 478 8
imp 406 479
imp 480 8
imp 481 8
all 482
imp 483 8
imp 484 8
all 485
imp 486 8
imp 133 487
imp 313 488
all 489
all 490
imp 491 8
imp 308 492
imp 493 8
imp 494 8
imp 110 495
imp 496 8
imp 497 8
all 498
imp 499 8
imp 500 8
all 501
imp 502 8
= 13 4
imp 503 504
imp 292 505
imp 78 506
imp 49 507
imp 11 508
all 509
all 510
all 511
all 512"
noncomputable def certificate : BertrandSupportKernel.Proof :=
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
= 7 17
imp 252 89
all 253
imp 254 89
imp 215 255
all 256
all 257
s 142
+ 259 1
v n5
s 261
= 260 262
imp 263 89
all 264
imp 265 89
* 259 5
+ 267 127
= 268 261
* 259 1
+ 270 17
= 271 261
imp 272 219
imp 269 273
imp 266 274
all 275
all 276
all 277
all 278
all 279
all 280
s 127
= 184 282
imp 283 89
all 284
imp 285 89
* 282 1
+ 287 17
= 288 142
imp 289 89
all 290
imp 291 89
imp 292 89
imp 286 293
imp 294 89
= 7 282
imp 296 89
all 297
imp 298 89
+ 287 5
= 300 142
imp 301 89
all 302
imp 303 89
imp 304 89
imp 299 305
imp 306 89
imp 307 119
imp 295 308
all 309
all 310
all 311
all 312
* 183 127
s 314
= 7 315
imp 316 89
all 317
imp 318 89
* 1 315
+ 320 5
= 142 321
imp 322 89
all 323
imp 324 89
imp 325 89
imp 319 326
imp 327 89
* 315 1
+ 329 5
= 330 142
imp 331 89
all 332
imp 333 89
imp 334 89
imp 319 335
imp 336 89
imp 328 337
all 338
all 339
all 340
all 341
* 282 142
s 343
= 184 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 17
= 261 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 7 344
imp 358 89
all 359
imp 360 89
+ 349 5
= 261 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 361 367
imp 368 89
imp 369 119
imp 357 370
all 371
all 372
all 373
all 374
all 375
s 51
+ 377 1
* 51 5
s 379
= 378 380
imp 381 89
all 382
imp 383 89
* 1 380
+ 385 51
= 17 386
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
= 184 0
imp 394 89
all 395
imp 396 89
* 5 261
s 398
+ 399 1
s 183
* 401 127
s 402
= 400 403
imp 404 89
all 405
imp 406 89
* 1 403
+ 408 398
= 142 409
imp 410 89
all 411
imp 412 89
imp 413 89
imp 407 414
imp 415 89
imp 328 416
imp 397 417
all 418
all 419
imp 393 89
imp 420 421
imp 422 89
imp 423 89
imp 393 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 429 89
all 430
imp 431 89
all 432
= 246 17
imp 434 89
all 435
imp 436 89
= 246 5
imp 438 89
all 439
imp 440 89
= 246 69
imp 442 89
all 443
imp 444 89
imp 441 445
imp 437 446
all 447
all 448
* 127 1
= 450 17
imp 451 89
all 452
imp 453 89
= 450 69
imp 455 89
all 456
imp 457 89
imp 454 458
all 459
all 460
all 461
imp 188 123
all 463
all 464
= 25 69
imp 466 89
all 467
imp 468 89
imp 441 469
all 470
all 471
= 8 127
imp 473 89
all 474
imp 475 89
= 59 17
imp 477 89
all 478
imp 479 89
imp 476 480
imp 441 481
all 482
imp 136 89
imp 483 484
imp 485 89
imp 486 89
imp 441 487
imp 488 89
imp 489 89
all 490
imp 491 89
all 492
all 493
= 300 17
imp 495 89
all 496
imp 497 89
imp 498 89
imp 299 499
imp 500 89
imp 501 89
all 502
imp 503 89
all 504
all 505
imp 337 328
all 507
all 508
all 509
all 510
imp 328 89
all 512
imp 513 89
all 514
all 515
all 516
imp 441 212
all 518
* 5 5
* 5 520
s 521
= 58 522
imp 523 89
all 524
imp 525 89
imp 441 526
all 527
* 127 17
* 529 59
* 163 70
= 530 531
all 532
all 533
all 534
all 535
= 246 142
imp 537 89
all 538
imp 539 89
= 8 142
imp 541 89
all 542
imp 543 89
= 59 261
imp 545 89
all 546
imp 547 89
imp 544 548
imp 441 549
all 550
= 25 127
imp 552 89
all 553
imp 554 89
* 183 261
s 556
* 557 5
* 282 261
s 559
* 560 1
s 561
= 558 562
imp 563 89
all 564
imp 565 89
imp 566 89
all 567
imp 568 89
imp 255 569
imp 555 570
imp 551 571
imp 540 572
all 573
all 574
all 575
all 576
s 70
* 5 578
+ 579 1
* 17 580
s 581
s 69
* 583 578
= 582 584
all 585
all 586
all 587
= 59 127
imp 589 89
all 590
imp 591 89
imp 219 592
imp 441 593
all 594
= 7 127
imp 596 89
all 597
imp 598 89
* 6 142
s 600
* 601 1
* 344 17
s 603
= 602 604
imp 605 89
all 606
imp 607 89
imp 599 608
all 609
imp 610 89
all 611
imp 612 89
imp 595 613
imp 437 614
all 615
all 616
s 287
+ 529 5
* 618 619
+ 17 620
* 1 619
+ 622 17
* 623 282
+ 624 5
= 621 625
all 626
all 627
all 628
all 629
* 344 1
= 631 5
imp 632 89
all 633
imp 634 89
+ 261 5
= 636 350
imp 637 89
all 638
imp 639 89
imp 640 89
imp 348 641
imp 642 89
imp 635 643
imp 357 644
all 645
all 646
all 647
all 648
all 649
= 246 127
imp 651 89
all 652
imp 653 89
= 59 142
imp 655 89
all 656
imp 657 89
imp 476 658
imp 441 659
all 660
= 5 350
imp 662 89
all 663
imp 664 89
imp 665 89
imp 348 666
imp 667 89
= 184 261
imp 669 89
all 670
imp 671 89
v n6
* 183 673
s 674
= 7 675
imp 676 89
all 677
imp 678 89
v n7
* 1 675
+ 681 5
= 680 682
imp 683 89
all 684
imp 685 89
imp 686 89
imp 679 687
imp 688 89
= 127 682
imp 690 89
all 691
imp 692 89
imp 693 89
imp 679 694
imp 695 89
imp 689 696
imp 672 697
all 698
all 699
imp 700 89
imp 668 701
imp 702 89
imp 703 89
all 704
imp 705 89
imp 476 706
imp 661 707
imp 654 708
all 709
all 710
all 711
all 712
imp 328 544
all 714
all 715
all 716
all 717
= 143 5
imp 719 89
all 720
imp 721 89
* 183 142
s 723
= 7 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 5
= 127 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
imp 689 737
imp 672 738
all 739
all 740
imp 741 89
all 742
imp 743 89
imp 722 744
imp 483 745
imp 441 746
all 747
all 748
all 749
all 750
+ 282 1
s 267
= 752 753
imp 754 89
all 755
imp 756 89
* 1 753
+ 758 127
= 17 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 757 764
imp 765 89
= 184 673
imp 767 89
all 768
imp 769 89
* 183 680
s 771
= 7 772
imp 773 89
all 774
imp 775 89
v n8
* 1 772
+ 778 5
= 777 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 776 784
imp 785 89
imp 786 328
imp 770 787
all 788
all 789
imp 790 89
imp 766 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
all 799
all 800
all 801
all 802
* 183 777
s 804
= 7 805
imp 806 89
all 807
imp 808 89
v n9
* 1 805
+ 811 5
= 810 812
imp 813 89
all 814
imp 815 89
imp 816 89
imp 809 817
imp 818 89
imp 819 689
imp 672 820
all 821
all 822
= 184 127
imp 824 89
all 825
imp 826 89
= 261 730
imp 828 89
all 829
imp 830 89
imp 831 89
imp 728 832
imp 833 89
imp 834 689
imp 827 835
imp 823 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
* 5 680
s 845
+ 846 1
= 847 403
imp 848 89
all 849
imp 850 89
+ 408 845
= 142 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 851 857
imp 858 89
imp 328 859
imp 770 860
all 861
all 862
imp 766 89
imp 863 864
imp 865 89
imp 866 89
imp 393 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
s 673
= 184 876
imp 877 89
all 878
imp 879 89
imp 880 860
all 881
all 882
* 127 261
s 884
+ 885 1
s 259
* 887 5
s 888
= 886 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 884
= 17 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
imp 902 89
imp 883 903
imp 904 89
imp 905 89
imp 393 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 875 914
all 915
all 916
all 917
imp 875 89
all 919
imp 920 89
all 921
all 922
= 70 5
imp 924 89
all 925
imp 926 89
= 450 5
imp 928 89
all 929
imp 930 89
imp 927 931
imp 454 932
all 933
all 934
all 935
* 5 673
s 937
+ 938 1
= 939 403
imp 940 89
all 941
imp 942 89
+ 408 937
= 142 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 943 949
imp 950 89
imp 328 951
imp 397 952
all 953
all 954
= 752 380
imp 956 89
all 957
imp 958 89
+ 385 127
= 17 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 967 89
imp 955 968
imp 969 89
imp 970 89
imp 393 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
= 1 51
imp 979 980
all 981
all 982
= 752 889
imp 984 89
all 985
imp 986 89
+ 894 127
= 17 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 987 993
imp 994 89
imp 995 89
imp 883 996
imp 997 89
imp 998 89
imp 393 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
= 184 680
imp 1008 89
all 1009
imp 1010 89
* 5 777
s 1012
+ 1013 1
= 1014 403
imp 1015 89
all 1016
imp 1017 89
+ 408 1012
= 142 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 1018 1024
imp 1025 89
imp 328 1026
imp 1011 1027
all 1028
all 1029
* 262 5
s 1031
= 752 1032
imp 1033 89
all 1034
imp 1035 89
* 1 1032
+ 1037 127
= 17 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 1036 1043
imp 1044 89
imp 1045 89
imp 1030 1046
imp 1047 89
imp 1048 89
imp 393 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
* 1 127
= 5 1058
imp 1059 89
imp 1057 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1007 1065
all 1066
all 1067
all 1068
= 260 1032
imp 1070 89
all 1071
imp 1072 89
+ 1037 142
= 17 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1073 1079
imp 1080 89
imp 1081 89
imp 1030 1082
imp 1083 89
imp 1084 89
imp 393 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1057 119
imp 1093 1094
all 1095
all 1096
all 1097
all 1098
* 5 810
s 1100
+ 1101 1
= 1102 403
imp 1103 89
all 1104
imp 1105 89
+ 408 1100
= 142 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1106 1112
imp 1113 89
imp 328 1114
imp 770 1115
all 1116
all 1117
imp 1118 864
imp 1119 89
imp 1120 89
imp 393 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
+ 777 673
= 184 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 1115
all 1135
all 1136
* 261 127
s 1138
+ 1139 1
+ 673 142
s 1141
* 1142 5
s 1143
= 1140 1144
imp 1145 89
all 1146
imp 1147 89
* 1 1144
+ 1149 1138
= 17 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1148 1155
imp 1156 89
imp 1157 89
imp 1137 1158
imp 1159 89
imp 1160 89
imp 393 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1129 1169
all 1170
all 1171
imp 875 1172
all 1173
all 1174
all 1175
= 184 777
imp 1177 89
all 1178
imp 1179 89
imp 1180 1115
all 1181
all 1182
* 876 5
s 1184
= 260 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 142
= 17 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
imp 1198 89
imp 1183 1199
imp 1200 89
imp 1201 89
imp 393 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1011 1115
all 1211
all 1212
imp 1213 1046
imp 1214 89
imp 1215 89
imp 393 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 927
imp 1210 1225
imp 147 1226
all 1227
all 1228
all 1229
all 1230
all 1231
= 17 0
imp 1233 89
* 529 1
= 1235 163
imp 1236 89
all 1237
imp 1238 89
imp 1239 927
imp 1234 1240
all 1241
all 1242
all 1243
= 378 261
imp 1245 89
all 1246
imp 1247 89
v n10
* 5 1249
s 1250
+ 1251 1
= 1252 403
imp 1253 89
all 1254
imp 1255 89
+ 408 1250
= 142 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1256 1262
imp 1263 89
imp 328 1264
imp 1011 1265
all 1266
all 1267
imp 1268 1046
imp 1269 89
imp 1270 89
imp 393 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
= 64 127
imp 1279 1280
all 1281
* 261 1
= 1283 5
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
= 184 810
imp 1289 89
all 1290
imp 1291 89
imp 1292 1265
all 1293
all 1294
s 680
* 1296 5
s 1297
= 752 1298
imp 1299 89
all 1300
imp 1301 89
* 1 1298
+ 1303 127
= 17 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1302 1309
imp 1310 89
imp 1311 89
imp 1295 1312
imp 1313 89
imp 1314 89
imp 393 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 658
all 1324
= 143 17
imp 1326 89
all 1327
imp 1328 89
imp 1325 1329
imp 1329 1325
imp 1331 89
imp 1330 1332
imp 1333 89
imp 1288 1334
imp 1282 1335
imp 1234 1336
imp 1248 1337
all 1338
all 1339
all 1340
all 1341
all 1342
+ 261 1
= 1344 51
imp 1345 89
all 1346
imp 1347 89
imp 1348 1233
= 127 0
imp 1350 1233
imp 1180 1265
all 1352
all 1353
= 752 1185
imp 1355 89
all 1356
imp 1357 89
+ 1190 127
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 1366 89
imp 1354 1367
imp 1368 89
imp 1369 89
imp 393 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
* 1 17
= 1379 142
imp 1380 89
imp 1378 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1350 89
= 1283 17
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1387 1392
imp 1248 1393
imp 1394 89
imp 1386 1395
imp 1396 89
imp 1397 89
imp 1351 1398
imp 1399 89
imp 1400 89
imp 1349 1401
imp 1402 89
imp 1224 1280
imp 1403 1404
all 1405
all 1406
all 1407
all 1408
all 1409
= 143 51
imp 1411 89
all 1412
imp 1413 89
= 5 0
imp 1414 1415
imp 1233 1415
imp 1280 89
imp 1224 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
= 378 142
imp 1424 89
all 1425
imp 1426 89
* 142 1
= 1428 5
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1234 1433
imp 1427 1434
imp 1435 89
imp 1423 1436
imp 1437 89
imp 1438 89
imp 1417 1439
imp 1440 89
imp 1441 89
imp 1416 1442
imp 1443 89
all 1404
imp 1444 1445
all 1446
all 1447
all 1448
all 1449
imp 1444 1435
all 1451
all 1452
all 1453
all 1454
imp 1224 658
all 1456
imp 1444 1457
all 1458
all 1459
all 1460
all 1461
= 128 51
imp 1463 89
all 1464
imp 1465 89
imp 1466 1415
= 0 0
imp 1468 1415
= 64 0
imp 1470 89
imp 1057 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
= 378 127
imp 1477 89
all 1478
imp 1479 89
imp 1468 89
imp 931 89
imp 1481 1482
imp 1480 1483
imp 1484 89
imp 1476 1485
imp 1486 89
imp 1487 89
imp 1469 1488
imp 1489 89
imp 1490 89
imp 1467 1491
imp 1492 89
imp 1493 1415
all 1494
all 1495
all 1496
imp 1444 1416
all 1498
all 1499
all 1500
all 1501
+ 673 1
= 1503 51
imp 1504 89
all 1505
imp 1506 89
imp 1507 1350
= 142 0
imp 1509 1350
v n11
* 5 1511
s 1512
+ 1513 1
= 1514 403
imp 1515 89
all 1516
imp 1517 89
+ 408 1512
= 142 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
imp 328 1526
imp 1292 1527
all 1528
all 1529
imp 1530 1312
imp 1531 89
imp 1532 89
imp 393 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 1058 261
imp 1542 89
imp 1541 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
= 378 673
imp 1549 89
all 1550
imp 1551 89
imp 1509 89
* 673 1
= 1554 127
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 1553 1559
imp 1552 1560
imp 1561 89
imp 1548 1562
imp 1563 89
imp 1564 89
imp 1510 1565
imp 1566 89
imp 1567 89
imp 1508 1568
imp 1569 89
imp 1507 1415
imp 1509 1415
imp 1011 1527
all 1573
all 1574
imp 1575 1046
imp 1576 89
imp 1577 89
imp 393 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
= 64 261
imp 1587 89
imp 1586 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
= 1554 5
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1553 1598
imp 1552 1599
imp 1600 89
imp 1593 1601
imp 1602 89
imp 1603 89
imp 1572 1604
imp 1605 89
imp 1606 89
imp 1571 1607
imp 1608 89
= 127 5
imp 1609 1610
imp 1570 1611
all 1612
all 1613
all 1614
all 1615
all 1616
all 1617
imp 927 89
imp 1444 89
all 1620
imp 1621 89
imp 1622 206
all 1623
imp 1619 1624
all 1625
all 1626
imp 207 123
imp 927 1628
all 1629
all 1630
= 48 5
imp 1632 89
all 1633
imp 1634 89
imp 1635 206
all 1636
imp 480 119
imp 927 1638
all 1639
all 1640
= 59 51
imp 1642 89
all 1643
imp 1644 89
imp 1645 980
all 1646
= 25 51
imp 1648 89
all 1649
imp 1650 89
imp 1651 1624
all 1652
all 1653
= 51 0
imp 1655 1415
= 64 51
imp 1657 89
imp 1057 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1655 89
imp 1664 1482
imp 1480 1665
imp 1666 89
imp 1663 1667
imp 1668 89
imp 1669 89
imp 1656 1670
imp 1671 89
imp 1672 89
imp 1467 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 206
all 1679
all 1680
= 378 17
imp 1682 89
all 1683
imp 1684 89
imp 980 89
= 1 17
imp 1686 1687
imp 592 1688
all 1689
imp 1690 89
imp 1685 1691
imp 1692 89
imp 1693 1678
imp 1693 89
imp 1695 206
imp 1696 89
imp 1694 1697
imp 1698 89
imp 1699 206
all 1700
all 1701
imp 875 441
all 1703
all 1704
imp 441 1705
all 1706
= 1 127
imp 1686 1708
imp 658 1709
all 1710
imp 1711 89
imp 1480 1712
imp 1713 89
imp 1414 1233
imp 1509 1233
imp 1183 1367
imp 1717 89
imp 1718 89
imp 393 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 1588
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1553 1433
imp 1427 1733
imp 1734 89
imp 1732 1735
imp 1736 89
imp 1737 89
imp 1716 1738
imp 1739 89
imp 1740 89
imp 1715 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1714 1746
imp 1714 89
imp 1748 1415
imp 1749 89
imp 1747 1750
imp 1751 89
imp 1752 1703
all 1753
all 1754
all 1755
all 1756
= 260 127
imp 1758 89
all 1759
imp 1760 89
s 161
+ 1762 1
= 1763 163
imp 1764 89
all 1765
imp 1766 89
imp 123 1767
imp 437 1768
imp 1761 1769
all 1770
all 1771
all 1772
all 1773
imp 1622 89
all 1775
imp 1776 89
all 1777
all 1778
imp 1350 1415
= 64 142
imp 1781 89
imp 1057 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1387 1482
imp 1480 1788
imp 1789 89
imp 1787 1790
imp 1791 89
imp 1792 89
imp 1780 1793
imp 1794 89
imp 1795 89
imp 1467 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1693 1801
imp 1802 1697
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
all 1807
all 1808
imp 1609 89
all 1810
imp 1811 89
imp 1812 1687
all 1813
imp 1444 1814
all 1815
all 1816
all 1817
all 1818
imp 231 89
all 1820
imp 1821 89
imp 1822 206
all 1823
imp 480 480
imp 102 1825
all 1826
imp 1827 89
imp 92 1828
imp 1829 89
imp 1830 89
imp 102 1831
imp 1832 89
all 1833
+ 69 1
= 1835 127
imp 1836 89
imp 599 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 441 1845
all 1846
all 1847
imp 1233 1708
+ 450 5
= 1850 142
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
imp 599 1855
imp 1856 89
imp 654 1857
imp 1858 89
imp 1849 1859
imp 1860 89
imp 1839 1861
all 1862
all 1863
all 1864
all 1865
imp 1415 1687
+ 70 5
= 1868 127
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
imp 255 1873
imp 1874 89
imp 437 1875
imp 1876 89
imp 1867 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
all 1882
all 1883
imp 592 480
imp 658 1885
all 1886
imp 1887 89
imp 480 1888
imp 1889 89
imp 1890 89
imp 592 1891
imp 1892 89
imp 658 480
imp 592 1894
all 1895
imp 1896 89
imp 592 1897
imp 1898 89
imp 1899 89
imp 480 1900
imp 1901 89
imp 1893 1902
all 1903
all 1904
all 1905
= 450 18
imp 1907 89
all 1908
imp 1909 89
imp 1910 931
imp 454 1911
all 1912
all 1913
all 1914
imp 1910 454
imp 931 1916
all 1917
all 1918
all 1919
+ 17 163
+ 0 450
= 1921 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1929 927
all 1930
all 1931
* 261 5
+ 142 1933
+ 127 1283
= 1934 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
+ 127 1933
+ 17 1283
= 1943 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
= 1934 1944
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1951 1958
imp 1942 1959
all 1960
all 1961
all 1962
all 1963
* 142 5
+ 127 1965
+ 17 1428
= 1966 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
+ 17 1965
+ 127 1428
= 1975 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1974 1983
all 1984
all 1985
all 1986
= 1428 127
imp 1988 89
all 1989
imp 1990 89
imp 1974 1951
imp 1991 1992
all 1993
all 1994
all 1995
all 1996
imp 927 1929
all 1998
all 1999
imp 548 480
imp 658 2001
all 2002
imp 2003 89
imp 658 2004
imp 2005 89
imp 2006 89
imp 592 2007
imp 2008 89
imp 592 2001
all 2010
imp 2011 89
imp 658 2012
imp 2013 89
imp 2014 89
imp 480 2015
imp 2016 89
imp 2009 2017
imp 1942 2018
all 2019
all 2020
all 2021
all 2022
= 7 142
imp 2024 89
all 2025
imp 2026 89
+ 529 1
= 2028 142
imp 2029 89
imp 2027 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 654 2035
imp 2036 89
imp 1417 2037
imp 2038 89
imp 1839 2039
all 2040
all 2041
all 2042
all 2043
imp 1415 206
imp 437 1842
imp 2046 89
imp 2045 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
all 2052
all 2053
= 752 261
imp 2055 89
all 2056
imp 2057 89
* 142 127
+ 2059 17
= 2060 261
imp 2061 89
imp 2058 2062
imp 2063 89
= 7 261
imp 2065 89
all 2066
imp 2067 89
+ 1965 1
= 2069 261
imp 2070 89
imp 2068 2071
imp 2072 89
= 17 1
imp 2074 89
imp 1610 2075
imp 2076 89
imp 2073 2077
imp 2064 2078
all 2079
all 2080
all 2081
all 2082
all 2083
all 2084
imp 1861 1839
imp 2039 2086
imp 654 2087
all 2088
all 2089
all 2090
all 2091
imp 1861 1836
imp 2039 2093
all 2094
all 2095
all 2096
all 2097
+ 142 450
= 1921 2099
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 1879 2106
all 2107
all 2108
all 2109
= 5 17
imp 1350 2111
= 184 142
imp 2113 89
all 2114
imp 2115 89
+ 1428 17
= 2117 127
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2116 2122
imp 2123 89
imp 540 2124
imp 2125 89
imp 2112 2126
imp 2127 89
imp 548 1894
all 2129
imp 2130 89
imp 592 2131
imp 2132 89
imp 2133 89
imp 658 2134
imp 2135 89
imp 2017 2136
imp 2128 2137
all 2138
all 2139
all 2140
all 2141
imp 1893 89
all 2143
imp 2144 89
imp 555 2145
all 2146
all 2147
all 2148
all 2145
all 2150
imp 927 1239
all 2152
all 2153
all 2154
= 450 261
imp 2156 89
all 2157
imp 2158 89
= 450 142
imp 2160 89
all 2161
imp 2162 89
= 59 673
imp 2164 89
all 2165
imp 2166 89
imp 548 658
imp 2167 2168
all 2169
imp 2170 89
imp 2163 2171
imp 2172 89
imp 2173 89
imp 2159 2174
imp 2175 89
* 17 261
= 59 2177
imp 2178 89
all 2179
imp 2180 89
* 17 142
= 59 2182
imp 2183 89
all 2184
imp 2185 89
* 17 127
= 59 2187
imp 2188 89
all 2189
imp 2190 89
imp 2186 2191
imp 2181 2192
imp 2176 2193
all 2194
all 2195
all 2196
all 2197
all 2198
imp 119 927
all 2200
all 2201
imp 480 980
imp 592 2203
all 2204
= 55 17
imp 2206 89
all 2207
imp 2208 89
imp 480 1645
imp 592 2210
all 2211
imp 2212 89
imp 97 2213
imp 2214 89
imp 2215 89
imp 2209 2216
imp 2217 89
imp 2205 2218
all 2219
all 2220
imp 592 980
imp 480 2222
all 2223
= 59 529
imp 2225 89
all 2226
imp 2227 89
imp 2228 592
imp 592 2228
imp 2230 89
imp 2229 2231
imp 2232 89
imp 2224 2233
all 2234
all 2235
all 2236
imp 658 980
imp 480 2238
all 2239
imp 2228 480
imp 480 2228
imp 2242 89
imp 2241 2243
imp 2244 89
imp 2240 2245
all 2246
all 2247
all 2248
imp 454 89
imp 458 89
imp 1482 2251
imp 2250 2252
imp 1714 2253
all 2254
all 2255
all 2256
= 378 680
imp 2258 89
all 2259
imp 2260 89
= 59 777
imp 2262 89
all 2263
imp 2264 89
= 1 680
imp 1686 2266
imp 2265 2267
all 2268
imp 2269 89
imp 2261 2270
imp 2271 89
= 261 0
imp 2273 89
+ 680 1
= 2275 51
imp 2276 89
all 2277
imp 2278 89
imp 2279 1350
imp 2273 1350
v n12
* 5 2282
s 2283
+ 2284 1
= 2285 403
imp 2286 89
all 2287
imp 2288 89
+ 408 2283
= 142 2290
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 2289 2295
imp 2296 89
imp 328 2297
imp 1292 2298
all 2299
all 2300
imp 2301 1312
imp 2302 89
imp 2303 89
imp 393 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
= 1379 673
imp 2313 89
imp 2312 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
* 680 1
= 2320 17
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 2274 2325
imp 2261 2326
imp 2327 89
imp 2319 2328
imp 2329 89
imp 2330 89
imp 2281 2331
imp 2332 89
imp 2333 89
imp 2280 2334
imp 2335 89
imp 2279 1233
imp 1180 2298
all 2338
all 2339
imp 2340 1367
imp 2341 89
imp 2342 89
imp 393 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 1588
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
= 2320 5
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
imp 1553 2361
imp 2261 2362
imp 2363 89
imp 2356 2364
imp 2365 89
imp 2366 89
imp 1716 2367
imp 2368 89
imp 2369 89
imp 2337 2370
imp 2371 89
+ 127 17
= 2373 0
imp 2279 2374
* 261 142
= 2376 0
imp 2377 2374
+ 810 777
= 184 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 2298
all 2384
all 2385
+ 680 673
s 2387
* 2388 5
s 2389
= 752 2390
imp 2391 89
all 2392
imp 2393 89
* 1 2390
+ 2395 127
= 17 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 2394 2401
imp 2402 89
imp 2403 89
imp 2386 2404
imp 2405 89
imp 2406 89
imp 393 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
* 1 69
* 673 261
= 2416 2417
imp 2418 89
imp 2415 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2377 89
= 2320 69
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
imp 2425 2430
imp 2261 2431
imp 2432 89
imp 2424 2433
imp 2434 89
imp 2435 89
imp 2378 2436
imp 2437 89
imp 2438 89
imp 2375 2439
imp 2440 89
imp 2372 2441
imp 2336 2442
imp 1553 2443
imp 2274 2444
imp 2272 2445
all 2446
all 2447
all 2448
all 2449
all 2450
all 2451
all 2452
imp 1415 89
imp 2377 1350
= 64 2417
imp 2456 89
imp 2312 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2425 2361
imp 2261 2463
imp 2464 89
imp 2462 2465
imp 2466 89
imp 2467 89
imp 2455 2468
imp 2469 89
imp 2470 89
imp 2280 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2273 1233
= 64 673
imp 2478 89
imp 2351 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2274 2361
imp 2261 2485
imp 2486 89
imp 2484 2487
imp 2488 89
imp 2489 89
imp 2477 2490
imp 2491 89
imp 2492 89
imp 2337 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2279 1415
imp 1011 2298
all 2500
all 2501
imp 2502 1046
imp 2503 89
imp 2504 89
imp 393 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 1588
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 2364
imp 2519 89
imp 2520 89
imp 1572 2521
imp 2522 89
imp 2523 89
imp 2499 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
= 17 8
imp 2529 2530
imp 2498 2531
imp 2476 2532
all 2533
all 2534
all 2535
imp 207 2536
imp 2454 2537
imp 1714 2538
all 2539
all 2540
all 2541
= 59 680
imp 2543 89
all 2544
imp 2545 89
= 1 673
imp 1686 2547
imp 2546 2548
all 2549
imp 2550 89
imp 1552 2551
imp 2552 89
imp 2553 2476
imp 2553 89
imp 2555 1233
imp 2556 89
imp 2554 2557
imp 2558 89
imp 2553 2498
imp 2555 1415
imp 2561 89
imp 2560 2562
imp 2563 89
imp 2553 2529
imp 2555 206
imp 2566 89
imp 2565 2567
imp 2568 89
imp 2569 2530
imp 2564 2570
imp 2559 2571
all 2572
all 2573
all 2574
imp 207 2575
imp 2454 2576
all 2577
all 2578
all 2579
= 378 5
imp 2581 89
all 2582
imp 2583 89
= 1 5
imp 1686 2585
imp 480 2586
all 2587
imp 2588 89
imp 2584 2589
imp 2590 89
imp 2591 89
imp 1804 206
all 2593
imp 2592 2594
all 2595
all 2596
imp 480 89
imp 2598 2594
all 2599
all 2600
imp 1645 89
imp 2591 2602
all 2603
imp 875 1433
all 2605
all 2606
imp 1619 2607
imp 1693 2608
all 2609
all 2610
imp 927 119
imp 2200 89
imp 2612 2613
imp 2614 89
imp 2591 2615
imp 1693 2616
all 2617
all 2618
= 1 142
imp 1686 2620
imp 548 2621
all 2622
imp 2623 89
imp 1427 2624
imp 2625 89
= 127 142
imp 2627 89
= 1 261
imp 1686 2629
imp 2167 2630
all 2631
imp 2632 89
imp 1248 2633
imp 2634 89
= 673 0
imp 2636 1350
= 64 680
imp 2638 89
imp 1541 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2636 89
imp 2645 1598
imp 1552 2646
imp 2647 89
imp 2644 2648
imp 2649 89
imp 2650 89
imp 2637 2651
imp 2652 89
imp 2653 89
imp 1508 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2635 2659
imp 2635 89
imp 2661 1233
imp 2662 89
imp 2660 2663
imp 2664 89
imp 1213 1082
imp 2666 89
imp 2667 89
imp 393 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 1348 1415
imp 1279 1418
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 1234 1288
imp 1248 2683
imp 2684 89
imp 2682 2685
imp 2686 89
imp 2687 89
imp 1417 2688
imp 2689 89
imp 2690 89
imp 2677 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2626 2696
imp 2626 89
imp 2698 206
imp 2699 89
imp 2697 2700
imp 2701 89
imp 2702 206
imp 2676 2703
imp 2665 2704
imp 2628 2705
imp 2626 2706
all 2707
all 2708
all 2709
all 2710
all 2711
all 2712
imp 206 1415
= 52 5
imp 2715 89
imp 1057 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
= 450 51
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 207 2726
imp 1480 2727
imp 2728 89
imp 2721 2729
imp 2730 89
imp 2731 89
imp 2714 2732
imp 2733 89
imp 2734 89
imp 1467 2735
imp 2736 89
imp 875 2737
imp 1480 2738
all 2739
all 2740
all 2741
imp 2696 1687
imp 1093 2743
all 2744
all 2745
imp 1685 2746
all 2747
all 2748
imp 1804 1801
imp 1693 2750
all 2751
all 2752
all 2753
imp 2702 1687
imp 1093 2755
all 2756
all 2757
imp 1693 2758
all 2759
all 2760
imp 1348 1350
imp 1323 2479
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2274 1288
imp 1248 2768
imp 2769 89
imp 2767 2770
imp 2771 89
imp 2772 89
imp 2281 2773
imp 2774 89
imp 2775 89
imp 2762 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2626 2781
imp 2698 1233
imp 2783 89
imp 2782 2784
imp 2785 89
imp 2786 2756
imp 2626 2787
all 2788
all 2789
all 2790
all 2791
all 2792
imp 1378 1782
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 1387 1288
imp 1248 2799
imp 2800 89
imp 2798 2801
imp 2802 89
imp 2803 89
imp 1351 2804
imp 2805 89
imp 2806 89
imp 1349 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 1279 1782
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 2801
imp 2818 89
imp 2819 89
imp 1780 2820
imp 2821 89
imp 2822 89
imp 2677 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 119
imp 2812 2829
all 2830
all 2831
all 2832
all 2833
imp 1224 1588
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 1735
imp 2840 89
imp 2841 89
imp 1572 2842
imp 2843 89
imp 2844 89
imp 1416 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 1714 2850
imp 1748 206
imp 2852 89
imp 2851 2853
imp 2854 89
imp 2855 119
imp 1752 2856
all 2857
all 2858
all 2859
all 2860
= 810 0
imp 2862 1233
= 64 1249
imp 2864 89
imp 1378 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2862 89
imp 2871 1288
imp 1248 2872
imp 2873 89
imp 2870 2874
imp 2875 89
imp 2876 89
imp 2863 2877
imp 2878 89
imp 2879 89
imp 1349 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2626 2885
imp 2698 1415
imp 2887 89
imp 2886 2888
imp 2889 89
imp 770 1027
all 2891
all 2892
imp 2893 864
imp 2894 89
imp 2895 89
imp 393 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
s 163
+ 2905 1
* 887 261
s 2907
= 2906 2908
imp 2909 89
all 2910
imp 2911 89
* 1 2908
+ 2913 163
= 673 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2912 2919
imp 2920 89
imp 2921 89
imp 2904 2922
imp 2923 89
imp 2924 89
imp 2890 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 328 2933
imp 770 2934
all 2935
all 2936
imp 2937 89
imp 766 2938
imp 2939 89
imp 2940 89
imp 393 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2636 1233
imp 1727 2639
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2645 1433
imp 1427 2956
imp 2957 89
imp 2955 2958
imp 2959 89
imp 2960 89
imp 2950 2961
imp 2962 89
imp 2963 89
imp 1715 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 1714 2969
imp 2970 1750
imp 2971 89
imp 2058 2585
= 1344 127
imp 2974 89
all 2975
imp 2976 89
imp 2977 206
imp 2978 89
imp 2973 2979
imp 2980 89
imp 2855 2981
imp 2972 2982
imp 1714 2983
all 2984
all 2985
all 2986
imp 2987 89
imp 207 2988
imp 2989 89
imp 2949 2990
all 2991
all 2992
all 2993
imp 2585 89
imp 2995 89
imp 1686 2996
imp 2997 89
imp 2998 89
imp 480 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 2592 3004
imp 2584 3005
all 3006
imp 207 2454
imp 927 3008
all 3009
all 3010
imp 255 89
imp 2584 3012
imp 3013 89
imp 3014 89
imp 480 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 2592 3020
imp 2584 3021
all 3022
* 0 0
+ 3024 1
= 3025 0
imp 3026 89
all 3027
imp 3028 89
* 51 51
= 246 3030
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3029 3035
imp 3036 89
imp 201 89
imp 3038 219
all 3039
all 3040
s 520
+ 3042 1
* 6 6
= 3043 3044
imp 3045 89
all 3046
imp 3047 89
all 3048
+ 520 1
= 3050 520
imp 3051 89
all 3052
imp 3053 89
imp 3048 89
imp 3054 3055
imp 3056 89
all 3057
= 3050 17
imp 3059 89
all 3060
imp 3061 89
= 184 3044
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3062 3067
imp 3068 89
= 3050 282
imp 3070 89
all 3071
imp 3072 89
s 282
+ 3074 1
= 3075 3044
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3073 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3069 3085
all 3086
all 3087
imp 3069 89
all 3089
imp 3090 89
all 3091
= 5 51
imp 3093 89
imp 202 2592
imp 3094 3095
imp 927 3096
all 3097
all 3098
imp 201 2592
imp 1685 3100
imp 927 3101
all 3102
all 3103
= 7 520
imp 3105 89
all 3106
imp 3107 89
imp 2584 3108
all 3109
imp 3069 255
imp 1685 3111
all 3112
all 3113
all 3111
imp 2584 3115
all 3116
* 17 17
+ 3118 1
= 3119 127
imp 3120 89
all 3121
imp 3122 89
= 3050 127
imp 3124 89
all 3125
imp 3126 89
= 752 3044
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
imp 3127 3132
imp 3133 89
imp 3134 123
imp 3123 3135
all 3136
all 3137
all 3138
all 3135
imp 3140 2598
imp 2584 3141
all 3142
imp 3143 89
imp 2584 3144
imp 3145 89
imp 2591 3146
imp 3146 2591
imp 3148 89
imp 3147 3149
imp 3150 89
all 3151
imp 592 89
imp 219 3153
imp 2584 3154
all 3155
imp 3156 1693
imp 3066 3157
imp 1685 3158
all 3159
all 3160
= 378 377
imp 3162 89
all 3163
imp 3164 89
= 59 377
imp 3166 89
all 3167
imp 3168 89
= 1 377
imp 1686 3170
imp 3169 3171
all 3172
imp 3173 89
imp 3165 3174
imp 3175 89
imp 2591 2598
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 1686 3181
all 3182
imp 1804 441
all 3184
imp 3185 480
all 3186
all 3187
imp 1057 480
all 3189
imp 2696 136
all 3191
imp 3190 3192
imp 3192 3190
imp 3194 89
imp 3193 3195
imp 3196 89
imp 207 3197
imp 1480 3198
all 3199
all 3200
all 3201
imp 2702 136
all 3203
imp 3190 3204
imp 3204 3190
imp 3206 89
imp 3205 3207
imp 3208 89
imp 207 3209
imp 1714 3210
all 3211
all 3212
all 3213
= 184 51
imp 3215 89
all 3216
imp 3217 89
imp 3218 417
all 3219
all 3220
* 377 5
s 3222
= 752 3223
imp 3224 89
all 3225
imp 3226 89
* 1 3223
+ 3228 127
= 17 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 3227 3234
imp 3235 89
imp 3236 89
imp 3221 3237
imp 3238 89
imp 3239 89
imp 393 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
all 3248
imp 1714 1622
imp 3250 2853
imp 3251 89
imp 3252 441
all 3253
imp 927 3254
imp 3254 927
imp 3256 89
imp 3255 3257
imp 3258 89
imp 207 3259
imp 1693 3260
all 3261
all 3262
imp 480 3185
imp 2454 3264
imp 2591 3265
all 3266
all 3267
imp 1727 2479
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 2274 1433
imp 1427 3274
imp 3275 89
imp 3273 3276
imp 3277 89
imp 3278 89
imp 2477 3279
imp 3280 89
imp 3281 89
imp 1715 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 1714 3287
imp 3288 1750
imp 3289 89
imp 3290 2856
imp 1714 3291
all 3292
all 3293
all 3294
imp 3295 119
imp 207 3296
imp 2454 3297
all 3298
all 3299
imp 2273 1415
imp 1057 2479
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 2274 1482
imp 1480 3307
imp 3308 89
imp 3306 3309
imp 3310 89
imp 3311 89
imp 3301 3312
imp 3313 89
imp 3314 89
imp 1467 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 1693 3320
imp 3321 1697
imp 3322 89
imp 3323 206
imp 1329 3324
imp 1693 3325
all 3326
all 3327
imp 2949 1687
imp 3328 3329
imp 1234 3330
all 3331
all 3332
all 3333
* 183 5
s 3335
+ 3336 1
= 3337 403
imp 3338 89
all 3339
imp 3340 89
+ 408 3335
= 142 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3341 3347
imp 3348 89
imp 328 3349
imp 397 3350
all 3351
all 3352
imp 3353 421
imp 3354 89
imp 3355 89
imp 393 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 770 3350
all 3365
all 3366
imp 3367 864
imp 3368 89
imp 3369 89
imp 393 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 880 3350
all 3379
all 3380
* 259 127
s 3382
+ 3383 1
= 3384 889
imp 3385 89
all 3386
imp 3387 89
+ 894 3382
= 17 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 3388 3394
imp 3395 89
imp 3396 89
imp 3381 3397
imp 3398 89
imp 3399 89
imp 393 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3378 3408
all 3409
all 3410
imp 3378 89
all 3412
imp 3413 89
all 3414
imp 3353 968
imp 3416 89
imp 3417 89
imp 393 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 980
all 3427
imp 3381 996
imp 3429 89
imp 3430 89
imp 393 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 1011 3350
all 3440
all 3441
imp 3442 1046
imp 3443 89
imp 3444 89
imp 393 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
* 183 1
= 5 3454
imp 3455 89
imp 3453 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3439 3461
all 3462
all 3463
imp 3378 441
all 3465
all 3466
imp 3442 1082
imp 3468 89
imp 3469 89
imp 393 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3453 119
imp 3478 3479
all 3480
all 3481
all 3482
+ 1296 1
= 3484 673
imp 3485 89
all 3486
imp 3487 89
imp 3488 1509
= 1503 680
imp 3490 89
all 3491
imp 3492 89
+ 810 127
= 3494 1249
v n15
= 184 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 3350
all 3501
all 3502
+ 262 1
v n13
s 3505
* 3506 5
s 3507
= 3504 3508
imp 3509 89
all 3510
imp 3511 89
* 1 3508
+ 3513 261
= 17 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3512 3519
imp 3520 89
imp 3521 89
imp 3503 3522
imp 3523 89
imp 3524 89
imp 393 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
v n14
= 184 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 3350
all 3539
all 3540
s 2282
* 3542 5
s 3543
= 260 3544
imp 3545 89
all 3546
imp 3547 89
* 1 3544
+ 3549 142
= 17 3550
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
imp 3548 3555
imp 3556 89
imp 3557 89
imp 3541 3558
imp 3559 89
imp 3560 89
imp 393 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 1180 3350
all 3570
all 3571
imp 3572 1367
imp 3573 89
imp 3574 89
imp 393 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
* 59 777
= 3584 17
imp 3585 89
imp 3583 3586
imp 3587 89
imp 3588 89
imp 3569 3589
imp 3590 89
imp 3591 89
imp 3533 3592
imp 3593 89
imp 3594 89
imp 3495 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3493 3609
imp 3610 89
imp 3489 3611
imp 3612 89
+ 261 127
= 3614 673
= 184 1511
imp 3616 89
all 3617
imp 3618 89
imp 3619 3350
all 3620
all 3621
s 810
* 3623 5
s 3624
= 3504 3625
imp 3626 89
all 3627
imp 3628 89
* 1 3625
+ 3630 261
= 17 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 3629 3636
imp 3637 89
imp 3638 89
imp 3622 3639
imp 3640 89
imp 3641 89
imp 393 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
= 184 1249
imp 3651 89
all 3652
imp 3653 89
imp 3654 3350
all 3655
all 3656
s 777
* 3658 5
s 3659
= 260 3660
imp 3661 89
all 3662
imp 3663 89
* 1 3660
+ 3665 142
= 17 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3664 3671
imp 3672 89
imp 3673 89
imp 3657 3674
imp 3675 89
imp 3676 89
imp 393 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
* 59 142
= 3686 17
imp 3583 3687
imp 3685 3688
imp 3650 3689
imp 3615 3690
imp 3613 3691
all 3692
all 3693
all 3694
all 3695
all 3696
all 3697
all 3698
= 752 17
imp 3700 89
all 3701
imp 3702 89
imp 3703 206
imp 3687 89
imp 3583 3705
imp 3706 89
imp 3707 89
imp 3685 3708
imp 3709 89
imp 3710 89
imp 3650 3711
imp 3712 89
imp 3713 89
imp 3615 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 555 3728
imp 3729 89
imp 3704 3730
imp 3731 89
imp 3732 441
imp 555 3733
all 3734
all 3735
all 3736
imp 931 132
imp 3378 3738
all 3739
all 3740
imp 2591 3741
all 3742
imp 3378 927
imp 437 3744
all 3745
all 3746
imp 1134 3350
all 3748
all 3749
= 752 1144
imp 3751 89
all 3752
imp 3753 89
+ 1149 127
= 17 3755
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 3754 3760
imp 3761 89
imp 3762 89
imp 3750 3763
imp 3764 89
imp 3765 89
imp 393 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 931
all 3775
all 3776
imp 3378 3777
all 3778
all 3779
imp 3572 1199
imp 3781 89
imp 3782 89
imp 393 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3453 927
imp 3791 3792
all 3793
all 3794
imp 123 3795
all 3796
all 3797
imp 3378 931
all 3799
imp 123 3800
imp 437 3801
all 3802
all 3803
all 3792
imp 3805 219
imp 219 3805
imp 3807 89
imp 3806 3808
imp 3809 89
imp 2591 3810
all 3811
all 3812
imp 1493 89
all 3814
imp 3815 89
imp 3816 206
all 3817
all 3818
imp 1693 3816
imp 3820 1697
imp 3821 89
imp 3822 206
all 3823
all 3824
imp 3732 206
imp 3703 3826
all 3827
all 3828
all 3829
imp 1761 1415
= 128 142
imp 3832 89
all 3833
imp 3834 89
+ 673 127
= 3836 680
= 184 2282
imp 3838 89
all 3839
imp 3840 89
imp 3841 3350
all 3842
all 3843
s 1249
* 3845 5
s 3846
= 3504 3847
imp 3848 89
all 3849
imp 3850 89
* 1 3847
+ 3852 261
= 17 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
imp 3851 3858
imp 3859 89
imp 3860 89
imp 3844 3861
imp 3862 89
imp 3863 89
imp 393 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
= 260 3625
imp 3873 89
all 3874
imp 3875 89
+ 3630 142
= 17 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 3876 3882
imp 3883 89
imp 3884 89
imp 3622 3885
imp 3886 89
imp 3887 89
imp 393 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
* 59 261
= 3897 17
imp 3898 89
imp 3583 3899
imp 3900 89
imp 3901 89
imp 3896 3902
imp 3903 89
imp 3904 89
imp 3872 3905
imp 3906 89
imp 3907 89
imp 3837 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3835 3922
imp 3923 89
imp 3831 3924
imp 3925 89
imp 1586 1418
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 1234 1598
imp 1552 3932
imp 3933 89
imp 3931 3934
imp 3935 89
imp 3936 89
imp 1417 3937
imp 3938 89
imp 3939 89
imp 1571 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 2635 3945
imp 2661 206
imp 3947 89
imp 3946 3948
imp 3949 89
imp 3950 206
imp 3926 3951
all 3952
all 3953
imp 827 3954
all 3955
all 3956
all 3957
+ 3223 1
= 3959 17
imp 3960 89
all 3961
imp 3962 89
* 377 127
s 3964
+ 3965 1
= 3966 127
imp 3967 89
all 3968
imp 3969 89
imp 3970 1415
= 128 3964
imp 3972 89
all 3973
imp 3974 89
* 377 673
= 3836 3976
* 377 1511
= 184 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 3350
all 3983
all 3984
* 377 810
s 3986
* 3987 5
s 3988
= 3504 3989
imp 3990 89
all 3991
imp 3992 89
* 1 3989
+ 3994 261
= 17 3995
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
imp 3993 4000
imp 4001 89
imp 4002 89
imp 3985 4003
imp 4004 89
imp 4005 89
imp 393 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4014 3905
imp 4015 89
imp 4016 89
imp 3977 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 3975 4031
imp 4032 89
imp 3971 4033
imp 4034 89
imp 4035 2703
all 4036
all 4037
imp 3963 4038
all 4039
all 4040
all 3826
imp 201 4042
all 4043
all 4044
imp 555 216
imp 132 206
imp 4047 89
imp 4046 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
all 4053
all 4054
imp 1415 1233
= 64 17
imp 4057 89
imp 1727 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 2454 1433
imp 1427 4064
imp 4065 89
imp 4063 4066
imp 4067 89
imp 4068 89
imp 4056 4069
imp 4070 89
imp 4071 89
imp 1715 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 1714 4077
imp 4078 1750
imp 4079 89
imp 4080 89
imp 3583 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
all 4089
all 4090
imp 1292 3350
all 4092
all 4093
imp 4094 1312
imp 4095 89
imp 4096 89
imp 393 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 1415 1350
imp 1323 4058
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 2454 1288
imp 1248 4112
imp 4113 89
imp 4111 4114
imp 4115 89
imp 4116 89
imp 4106 4117
imp 4118 89
imp 4119 89
imp 2762 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 2626 4125
imp 4126 2784
imp 4127 89
imp 4128 89
imp 4105 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 1378 4058
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 4114
imp 4140 89
imp 4141 89
imp 4056 4142
imp 4143 89
imp 4144 89
imp 1349 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 2626 4150
imp 4151 2888
imp 4152 89
imp 4153 89
imp 4105 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 119
imp 4134 4160
all 4161
all 4162
all 4163
all 4164
= 752 3660
imp 4166 89
all 4167
imp 4168 89
+ 3665 127
= 17 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 4169 4175
imp 4176 89
imp 4177 89
imp 3657 4178
imp 4179 89
imp 4180 89
imp 393 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 1507 1509
imp 1415 1509
imp 3654 1527
all 4192
all 4193
imp 4194 4178
imp 4195 89
imp 4196 89
imp 393 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4205 4058
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 2454 1598
imp 1552 4211
imp 4212 89
imp 4210 4213
imp 4214 89
imp 4215 89
imp 4191 4216
imp 4217 89
imp 4218 89
imp 4190 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 2635 4224
imp 2661 1350
imp 4226 89
imp 4225 4227
imp 4228 89
imp 4229 89
imp 4189 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
= 184 3845
imp 4236 89
all 4237
imp 4238 89
imp 4239 3350
all 4240
all 4241
s 3658
* 4243 5
s 4244
= 752 4245
imp 4246 89
all 4247
imp 4248 89
* 1 4245
+ 4250 127
= 17 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 4249 4256
imp 4257 89
imp 4258 89
imp 4242 4259
imp 4260 89
imp 4261 89
imp 393 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 1541 4058
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 4213
imp 4276 89
imp 4277 89
imp 4106 4278
imp 4279 89
imp 4280 89
imp 1508 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 2635 4286
imp 4287 2663
imp 4288 89
imp 4289 89
imp 4270 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
= 262 0
imp 4296 1415
= 64 876
imp 4298 89
imp 1279 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4296 89
imp 4305 1288
imp 1248 4306
imp 4307 89
imp 4304 4308
imp 4309 89
imp 4310 89
imp 4297 4311
imp 4312 89
imp 4313 89
imp 2677 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 2626 4319
imp 4320 2700
imp 4321 89
= 5 25
imp 4322 4323
imp 4295 4324
imp 4235 4325
all 4326
all 4327
all 4328
all 4329
all 4330
= 2060 0
imp 4332 1415
+ 2376 127
= 64 4334
imp 4335 89
imp 1279 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4332 89
imp 4342 1288
imp 1248 4343
imp 4344 89
imp 4341 4345
imp 4346 89
imp 4347 89
imp 4333 4348
imp 4349 89
imp 4350 89
imp 2677 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 2626 4356
imp 4357 2700
imp 4358 89
imp 4359 206
all 4360
imp 599 4361
imp 441 4362
all 4363
all 4364
all 4365
* 1249 810
+ 4367 777
= 184 4368
imp 4369 89
all 4370
imp 4371 89
imp 4372 3350
all 4373
all 4374
* 777 680
+ 4376 673
s 4377
* 4378 5
s 4379
= 752 4380
imp 4381 89
all 4382
imp 4383 89
* 1 4380
+ 4385 127
= 17 4386
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
imp 4384 4391
imp 4392 89
imp 4393 89
imp 4375 4394
imp 4395 89
imp 4396 89
imp 393 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 2312 4058
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 2454 2361
imp 2261 4411
imp 4412 89
imp 4410 4413
imp 4414 89
imp 4415 89
imp 4106 4416
imp 4417 89
imp 4418 89
imp 2280 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 2553 4424
imp 4425 2557
imp 4426 89
imp 4427 89
imp 4405 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
= 184 4367
imp 4434 89
all 4435
imp 4436 89
imp 4437 3350
all 4438
all 4439
s 4376
* 4441 5
s 4442
= 752 4443
imp 4444 89
all 4445
imp 4446 89
* 1 4443
+ 4448 127
= 17 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 4447 4454
imp 4455 89
imp 4456 89
imp 4440 4457
imp 4458 89
imp 4459 89
imp 393 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 2351 4058
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 4413
imp 4474 89
imp 4475 89
imp 4056 4476
imp 4477 89
imp 4478 89
imp 2337 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 2553 4484
imp 4485 2562
imp 4486 89
imp 4487 89
imp 4468 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 119
imp 4433 4494
all 4495
all 4496
imp 599 4497
all 4498
all 4499
all 4500
imp 770 1265
all 4502
all 4503
imp 4504 864
imp 4505 89
imp 4506 89
imp 393 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
= 150 0
imp 1507 4516
* 1 142
= 4518 0
imp 4519 4516
+ 810 680
= 184 4521
imp 4522 89
all 4523
imp 4524 89
imp 4525 1527
all 4526
all 4527
+ 680 261
s 4529
* 4530 5
s 4531
= 752 4532
imp 4533 89
all 4534
imp 4535 89
* 1 4532
+ 4537 127
= 17 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 4536 4543
imp 4544 89
imp 4545 89
imp 4528 4546
imp 4547 89
imp 4548 89
imp 393 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
= 1058 398
imp 4558 89
imp 4557 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4519 89
imp 4565 1559
imp 1552 4566
imp 4567 89
imp 4564 4568
imp 4569 89
imp 4570 89
imp 4520 4571
imp 4572 89
imp 4573 89
imp 4517 4574
imp 4575 89
imp 4515 4576
imp 1570 4577
imp 1553 4578
imp 1552 4579
all 4580
all 4581
all 4582
all 4583
all 4584
all 4585
= 3504 1185
imp 4587 89
all 4588
imp 4589 89
+ 1190 261
= 17 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 4590 4596
imp 4597 89
imp 4598 89
imp 1354 4599
imp 4600 89
imp 4601 89
imp 393 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
= 884 0
imp 4611 1233
* 142 673
= 64 4613
imp 4614 89
imp 2351 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4611 89
imp 4621 2361
imp 2261 4622
imp 4623 89
imp 4620 4624
imp 4625 89
imp 4626 89
imp 4612 4627
imp 4628 89
imp 4629 89
imp 2337 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 2513 2479
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 2487
imp 4641 89
imp 4642 89
imp 3301 4643
imp 4644 89
imp 4645 89
imp 2499 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
+ 1 127
= 5 4652
imp 4651 4653
imp 4635 4654
imp 4610 4655
all 4656
all 4657
all 4658
imp 2454 4659
imp 1480 4660
all 4661
all 4662
all 4663
= 2059 0
imp 4665 1233
= 64 2376
imp 4667 89
imp 1378 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4665 89
imp 4674 1288
imp 1248 4675
imp 4676 89
imp 4673 4677
imp 4678 89
imp 4679 89
imp 4666 4680
imp 4681 89
imp 4682 89
imp 1349 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
+ 1 51
= 5 4689
imp 2828 4690
imp 4688 4691
all 4692
all 4693
imp 207 4694
imp 1685 4695
all 4696
all 4697
* 1249 3623
= 184 4699
imp 4700 89
all 4701
imp 4702 89
imp 4703 3350
all 4704
all 4705
* 777 1296
s 4707
* 4708 5
s 4709
= 752 4710
imp 4711 89
all 4712
imp 4713 89
* 1 4710
+ 4715 127
= 17 4716
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
imp 4714 4721
imp 4722 89
imp 4723 89
imp 4706 4724
imp 4725 89
imp 4726 89
imp 393 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 2279 1509
imp 3654 2298
all 4737
all 4738
imp 4739 4178
imp 4740 89
imp 4741 89
imp 393 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 4058
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4755 4413
imp 4756 89
imp 4757 89
imp 4191 4758
imp 4759 89
imp 4760 89
imp 4736 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 2553 4766
imp 2555 1350
imp 4768 89
imp 4767 4769
imp 4770 89
imp 4771 89
imp 4735 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4468 4428
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
= 259 0
imp 4783 1415
= 64 262
imp 4785 89
imp 1586 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 4783 89
imp 4792 1598
imp 1552 4793
imp 4794 89
imp 4791 4795
imp 4796 89
imp 4797 89
imp 4784 4798
imp 4799 89
imp 4800 89
imp 1571 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 2635 4806
imp 4807 3948
imp 4808 89
+ 8 51
= 17 4810
imp 4809 4811
imp 4782 4812
imp 4777 4813
all 4814
all 4815
all 4816
imp 1693 4817
all 4818
all 4819
* 810 777
= 184 4821
imp 4822 89
all 4823
imp 4824 89
imp 4825 3350
all 4826
all 4827
* 680 673
s 4829
* 4830 5
s 4831
= 752 4832
imp 4833 89
all 4834
imp 4835 89
* 1 4832
+ 4837 127
= 17 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4836 4843
imp 4844 89
imp 4845 89
imp 4828 4846
imp 4847 89
imp 4848 89
imp 393 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 4290
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 1507 1233
imp 1180 1527
all 4864
all 4865
imp 4866 1367
imp 4867 89
imp 4868 89
imp 393 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 4058
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 4213
imp 4883 89
imp 4884 89
imp 4056 4885
imp 4886 89
imp 4887 89
imp 4863 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 2635 4893
imp 2661 1415
imp 4895 89
imp 4894 4896
imp 4897 89
imp 4898 89
imp 3583 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
= 5 42
imp 4904 4905
imp 4862 4906
all 4907
all 4908
all 4909
imp 2591 4910
all 4911
imp 1233 206
+ 163 1
= 4914 17
imp 4915 89
imp 2027 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 654 4921
imp 4922 89
imp 4913 4923
imp 4924 89
imp 4105 4428
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 3583 4488
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 4905
imp 4930 4936
all 4937
all 4938
imp 4925 4939
imp 1714 4940
all 4941
all 4942
all 4943
imp 3478 2703
all 4945
all 4946
imp 255 4947
all 4948
all 4949
imp 3453 4154
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 206
imp 827 4956
all 4957
all 4958
all 4959
all 1837
imp 4961 89
imp 2049 4962
all 4963
all 4964
all 4965
s 148
+ 4967 1
= 4968 150
imp 4969 89
all 4970
imp 4971 89
imp 123 4972
imp 1761 4973
all 4974
all 4975
all 4976
all 4977
* 17 6
= 752 4979
imp 4980 89
all 4981
imp 4982 89
imp 2049 4983
imp 437 4984
all 4985
all 4986
all 4987
= 4914 142
imp 4989 89
all 4990
imp 4991 89
imp 219 4992
imp 4992 219
imp 4994 89
imp 4993 4995
imp 4996 89
imp 2039 4997
imp 654 4998
all 4999
all 5000
all 5001
all 5002
= 162 127
imp 5004 89
all 5005
imp 5006 89
* 142 183
= 752 5008
imp 5009 89
all 5010
imp 5011 89
imp 1350 206
= 2069 127
imp 5014 89
imp 2068 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 540 5020
imp 5021 89
imp 5013 5022
imp 5023 89
imp 5024 2585
imp 5012 5025
imp 5007 5026
imp 540 5027
all 5028
all 5029
all 5030
all 5031
imp 4904 2585
imp 5012 5033
imp 5007 5034
imp 2116 5035
imp 2626 5036
all 5037
all 5038
all 5039
all 5040
+ 673 261
s 5042
+ 5043 1
= 5044 261
imp 5045 89
all 5046
imp 5047 89
imp 5048 1350
= 1344 5042
imp 5050 89
all 5051
imp 5052 89
+ 777 127
= 5054 2379
+ 3534 3505
= 184 5056
imp 5057 89
all 5058
imp 5059 89
imp 5060 3350
all 5061
all 5062
+ 2282 1511
s 5064
* 5065 5
s 5066
= 3504 5067
imp 5068 89
all 5069
imp 5070 89
* 1 5067
+ 5072 261
= 17 5073
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 5071 5078
imp 5079 89
imp 5080 89
imp 5063 5081
imp 5082 89
imp 5083 89
imp 393 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
= 184 3505
imp 5093 89
all 5094
imp 5095 89
imp 5096 3350
all 5097
all 5098
s 1511
* 5100 5
s 5101
= 260 5102
imp 5103 89
all 5104
imp 5105 89
* 1 5102
+ 5107 142
= 17 5108
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
imp 5106 5113
imp 5114 89
imp 5115 89
imp 5099 5116
imp 5117 89
imp 5118 89
imp 393 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
* 59 680
= 5128 17
imp 5129 89
imp 3583 5130
imp 5131 89
imp 5132 89
imp 5127 5133
imp 5134 89
imp 5135 89
imp 5092 5136
imp 5137 89
imp 5138 89
imp 5055 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 5053 5153
imp 5154 89
imp 5049 5155
imp 5156 89
= 3504 3660
imp 5158 89
all 5159
imp 5160 89
+ 3665 261
= 17 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 5161 5167
imp 5168 89
imp 5169 89
imp 3657 5170
imp 5171 89
imp 5172 89
imp 393 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
= 260 1298
imp 5182 89
all 5183
imp 5184 89
+ 1303 142
= 17 5186
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 5185 5191
imp 5192 89
imp 5193 89
imp 4094 5194
imp 5195 89
imp 5196 89
imp 393 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
+ 1249 810
= 184 5206
imp 5207 89
all 5208
imp 5209 89
imp 5210 3350
all 5211
all 5212
+ 777 680
s 5214
* 5215 5
s 5216
= 752 5217
imp 5218 89
all 5219
imp 5220 89
* 1 5217
+ 5222 127
= 17 5223
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
imp 5221 5228
imp 5229 89
imp 5230 89
imp 5213 5231
imp 5232 89
imp 5233 89
imp 393 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
* 529 5
= 5243 1
imp 5242 5244
imp 5205 5245
imp 5181 5246
imp 5157 5247
all 5248
all 5249
all 5250
all 5251
all 5252
all 5253
= 127 377
imp 5255 89
s 377
* 5257 142
= 752 5258
imp 5259 89
all 5260
imp 5261 89
= 3504 142
imp 5263 89
all 5264
imp 5265 89
imp 5266 1415
= 143 261
imp 5268 89
all 5269
imp 5270 89
+ 680 127
= 5272 777
= 3504 5102
imp 5274 89
all 5275
imp 5276 89
+ 5107 261
= 17 5278
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 5277 5283
imp 5284 89
imp 5285 89
imp 5099 5286
imp 5287 89
imp 5288 89
imp 393 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
= 260 3847
imp 5298 89
all 5299
imp 5300 89
+ 3852 142
= 17 5302
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
imp 5301 5307
imp 5308 89
imp 5309 89
imp 3844 5310
imp 5311 89
imp 5312 89
imp 393 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 3902
imp 5322 89
imp 5323 89
imp 5297 5324
imp 5325 89
imp 5326 89
imp 5273 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5271 5341
imp 5342 89
imp 5267 5343
imp 5344 89
imp 2513 1418
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 1234 2361
imp 2261 5351
imp 5352 89
imp 5350 5353
imp 5354 89
imp 5355 89
imp 1417 5356
imp 5357 89
imp 5358 89
imp 2499 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 2553 5364
imp 5365 2567
imp 5366 89
imp 5367 206
imp 5345 5368
all 5369
all 5370
imp 5262 5371
imp 216 5372
imp 722 5373
imp 1329 5374
imp 5256 5375
imp 2626 5376
all 5377
all 5378
all 5379
all 5380
imp 4050 4046
all 5382
all 5383
all 5384
= 17 377
imp 5386 89
imp 4050 722
all 5388
* 5257 127
= 184 5390
imp 5391 89
all 5392
imp 5393 89
imp 5394 3954
imp 5389 5395
imp 136 5396
imp 5387 5397
all 5398
all 5399
all 5400
= 128 2373
imp 5402 89
all 5403
imp 5404 89
= 25 18
imp 5405 5406
+ 2373 1
= 5408 127
imp 5409 89
all 5410
imp 5411 89
imp 5412 206
imp 5413 89
imp 5407 5414
imp 5415 89
imp 5416 2585
all 5417
all 5418
all 5419
+ 5257 1
= 5421 5
imp 5422 89
all 5423
imp 5424 89
* 5257 17
= 3959 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 4038
imp 123 5431
imp 5425 5432
all 5433
all 5434
= 5421 127
imp 5436 89
all 5437
imp 5438 89
= 260 5
imp 5440 89
all 5441
imp 5442 89
* 377 142
s 5444
+ 5445 1
= 5446 5
imp 5447 89
all 5448
imp 5449 89
imp 5443 5450
imp 2591 5451
all 5452
= 5257 0
imp 5454 1415
= 246 5257
imp 5456 89
all 5457
imp 5458 89
= 7 5257
imp 5460 89
all 5461
imp 5462 89
+ 5426 1
= 5464 3964
imp 5465 89
imp 5463 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5459 5471
imp 5472 89
imp 5455 5473
imp 5474 89
imp 3970 206
imp 3896 3708
imp 5477 89
imp 5478 89
imp 4014 5479
imp 5480 89
imp 5481 89
imp 3977 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 3975 5496
imp 5497 89
imp 5476 5498
imp 5499 89
= 260 17
imp 5501 89
all 5502
imp 5503 89
imp 5504 2593
imp 1693 5505
all 5506
all 5507
imp 5500 5508
imp 5475 5509
imp 5453 5510
imp 5439 5511
all 5512
all 5513
all 5514
s 262
* 5516 5
s 5517
= 752 5518
imp 5519 89
all 5520
imp 5521 89
* 1 5518
+ 5523 127
= 17 5524
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
imp 5522 5529
imp 5530 89
= 184 1296
imp 5532 89
all 5533
imp 5534 89
= 777 0
imp 5536 1233
= 64 810
imp 5538 89
imp 1378 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5536 89
imp 5545 1288
imp 1248 5546
imp 5547 89
imp 5544 5548
imp 5549 89
imp 5550 89
imp 5537 5551
imp 5552 89
imp 5553 89
imp 1349 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 2626 5559
imp 5560 2888
imp 5561 89
imp 5562 2925
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 328 5570
imp 5535 5571
all 5572
all 5573
imp 5574 89
imp 5531 5575
imp 5576 89
imp 5577 89
imp 393 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
= 3504 17
imp 5587 89
all 5588
imp 5589 89
imp 1057 1588
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 1553 1482
imp 1480 5596
imp 5597 89
imp 5595 5598
imp 5599 89
imp 5600 89
imp 1572 5601
imp 5602 89
imp 5603 89
imp 1467 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 1693 5609
imp 5610 1697
imp 5611 89
imp 5612 206
imp 5590 5613
imp 1693 5614
all 5615
all 5616
+ 876 1
= 5618 17
imp 5619 89
all 5620
imp 5621 89
imp 5622 3324
imp 1693 5623
all 5624
all 5625
s 876
* 5627 5
s 5628
= 752 5629
imp 5630 89
all 5631
imp 5632 89
* 1 5629
+ 5634 127
= 17 5635
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 5633 5640
imp 5641 89
= 184 3658
imp 5643 89
all 5644
imp 5645 89
imp 5646 2934
all 5647
all 5648
imp 5649 89
imp 5642 5650
imp 5651 89
imp 5652 89
imp 393 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 1687
imp 5626 5662
imp 1234 5663
imp 2636 1415
imp 1057 2639
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 2645 1482
imp 1480 5671
imp 5672 89
imp 5670 5673
imp 5674 89
imp 5675 89
imp 5665 5676
imp 5677 89
imp 5678 89
imp 1467 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 1693 5684
imp 5685 1697
imp 5686 89
imp 5687 206
imp 1329 5688
imp 1693 5689
all 5690
all 5691
= 1249 0
imp 5693 1233
= 64 1511
imp 5695 89
imp 1378 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5693 89
imp 5702 1288
imp 1248 5703
imp 5704 89
imp 5701 5705
imp 5706 89
imp 5707 89
imp 5694 5708
imp 5709 89
imp 5710 89
imp 1349 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 2626 5716
imp 5717 2888
imp 5718 89
imp 5719 2925
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 328 5727
imp 770 5728
all 5729
all 5730
imp 5731 89
imp 766 5732
imp 5733 89
imp 5734 89
imp 393 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 1708
imp 5692 5744
imp 1387 5745
all 5746
hyp
spec 3333 5 5748
spec 5747 183 5749
spec 5664 1 5750
= 0 5
= 0 1
imp 5753 89
imp 441 5754
spec 204 0 5748
spec 5755 5 5756
= 5446 142
imp 5758 89
all 5759
imp 5760 89
imp 5761 1415
= 143 5444
imp 5763 89
all 5764
imp 5765 89
* 377 680
= 5272 5767
* 377 2282
= 184 5769
imp 5770 89
all 5771
imp 5772 89
imp 5773 3350
all 5774
all 5775
* 377 1249
s 5777
* 5778 5
s 5779
= 3504 5780
imp 5781 89
all 5782
imp 5783 89
* 1 5780
+ 5785 261
= 17 5786
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
imp 5784 5791
imp 5792 89
imp 5793 89
imp 5776 5794
imp 5795 89
imp 5796 89
imp 393 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 5324
imp 5806 89
imp 5807 89
imp 5768 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5766 5822
imp 5823 89
imp 5762 5824
imp 5825 89
* 377 261
= 1344 5827
imp 5828 89
all 5829
imp 5830 89
s 5827
+ 5832 1
= 5833 261
imp 5834 89
all 5835
imp 5836 89
imp 5837 206
* 377 777
= 5054 5839
* 377 3505
= 184 5841
imp 5842 89
all 5843
imp 5844 89
imp 5845 3350
all 5846
all 5847
s 3978
* 5849 5
s 5850
= 3504 5851
imp 5852 89
all 5853
imp 5854 89
* 1 5851
+ 5856 261
= 17 5857
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
imp 5855 5862
imp 5863 89
imp 5864 89
imp 5848 5865
imp 5866 89
imp 5867 89
imp 393 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5127 3708
imp 5877 89
imp 5878 89
imp 5876 5879
imp 5880 89
imp 5881 89
imp 5840 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5831 5896
imp 5897 89
imp 5838 5898
imp 5899 89
imp 5900 441
imp 5831 5901
= 25 3976
imp 5903 89
all 5904
imp 5905 89
s 3976
+ 5907 1
= 5908 17
imp 5909 89
all 5910
imp 5911 89
imp 5912 206
= 3614 3986
* 377 3534
= 184 5915
imp 5916 89
all 5917
imp 5918 89
imp 5919 3350
all 5920
all 5921
s 5769
* 5923 5
s 5924
= 3504 5925
imp 5926 89
all 5927
imp 5928 89
* 1 5925
+ 5930 261
= 17 5931
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
imp 5929 5936
imp 5937 89
imp 5938 89
imp 5922 5939
imp 5940 89
imp 5941 89
imp 393 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 3711
imp 5951 89
imp 5952 89
imp 5914 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5906 5967
imp 5968 89
imp 5913 5969
imp 5970 89
imp 5971 441
imp 5906 5972
all 5973
spec 3736 3964 5748
spec 5974 127 5975
spec 5902 5 5976
+ 127 127
= 5978 3964
spec 5764 127 5748
= 1 5444
= 5444 1
+ 51 51
* 5983 127
* 5983 142
= 5985 1
* 51 127
+ 5987 5987
* 51 142
+ 5989 5989
= 5990 1
+ 127 5987
+ 142 5989
= 5993 143
spec 56 127 5748
refl 5992
law 5996
subst 5994 5987 127 5995 5997
+ 1 5989
= 5990 5999
refl 5988
law 6001
subst 6000 5987 127 5995 6002
subst 5991 5992 5978 5998 6003
* 5983 1
+ 55 55
= 6005 6006
+ 51 5
* 6008 1
+ 55 59
= 6009 6010
all 6011
spec 80 51 5748
spec 6012 51 6013
spec 6007 127 6014
subst 5986 5988 5978 6004 6015
= 5444 4518
= 1 5983
= 5983 1
+ 51 0
s 6020
= 6021 208
add0 51
law 6023
refl 6021
law 6025
subst 6022 6020 51 6024 6026
addS 51 0
law 6028
subst 6019 6021 377 6027 6029
refl 5983
law 6031
subst 6018 5983 377 6030 6032
refl 3964
law 6034
subst 6017 377 5983 6033 6035
subst 5982 5984 5978 6016 6036
subst 5981 3964 5978 6037 6035
mp 5979 5980 6038
intro 6039
mp 5766 5977 6040
mp 5826 6041 5748
mp 437 5757 6042
refl 5
law 6044
subst 1687 5 0 5748 6045
mp 5752 6043 6046
intro 6047
mp 2454 5751 6048
imp 5454 1233
+ 5390 1
= 6051 5444
imp 6052 89
imp 5463 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 5459 6058
imp 6059 89
imp 6050 6060
imp 6061 89
= 3504 5
imp 6063 89
all 6064
imp 6065 89
= 5833 5
imp 6067 89
all 6068
imp 6069 89
imp 6066 6070
imp 2591 6071
all 6072
= 5421 142
imp 6074 89
all 6075
imp 6076 89
= 5421 261
imp 6078 89
all 6079
imp 6080 89
= 5618 5
imp 6082 89
all 6083
imp 6084 89
= 5908 5
imp 6086 89
all 6087
imp 6088 89
imp 6085 6089
imp 2591 6090
all 6091
imp 5454 1350
+ 5258 1
= 6094 5827
imp 6095 89
imp 5463 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 5459 6101
imp 6102 89
imp 6093 6103
imp 6104 89
imp 5622 2593
imp 1693 6106
all 6107
all 6108
imp 5900 6109
imp 6105 6110
imp 6092 6111
imp 6081 6112
= 5421 673
imp 6114 89
all 6115
imp 6116 89
= 3484 5
imp 6118 89
all 6119
imp 6120 89
s 5767
+ 6122 1
= 6123 5
imp 6124 89
all 6125
imp 6126 89
imp 6121 6127
imp 2591 6128
all 6129
= 5464 3976
imp 6131 89
imp 5463 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 5459 6137
imp 6138 89
imp 5455 6139
imp 6140 89
= 5908 673
imp 6142 89
all 6143
imp 6144 89
imp 6145 206
= 1503 3976
imp 6147 89
all 6148
imp 6149 89
= 3494 3986
imp 3569 3708
imp 6152 89
imp 6153 89
imp 5950 6154
imp 6155 89
imp 6156 89
imp 6151 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6150 6171
imp 6172 89
imp 6146 6173
imp 6174 89
imp 6175 5508
imp 6141 6176
imp 6130 6177
imp 6117 6178
all 6179
spec 5514 127 5748
spec 6180 17 6181
spec 6113 5 6182
mp 6077 6183 5748
mp 6073 6184 5748
mp 6062 6185 5748
mp 5826 6186 5748
mp 5617 6049 6187
mp 5586 6188 5748
refl 1
law 6190
subst 2585 1 5 6189 6191
intro 6192
intro 6193
intro 6194
intro 6195
intro 6196
gen 6197
gen 6198
gen 6199
gen 6200
intro 6201
= 25 261
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
imp 5837 1233
* 59 673
= 6209 17
imp 6210 89
imp 3583 6211
imp 6212 89
imp 6213 89
imp 5127 6214
imp 6215 89
imp 6216 89
imp 5876 6217
imp 6218 89
imp 6219 89
imp 5840 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 5831 6234
imp 6235 89
imp 6208 6236
imp 6237 89
imp 6145 1350
imp 3569 5133
imp 6240 89
imp 6241 89
imp 5950 6242
imp 6243 89
imp 6244 89
imp 6151 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6150 6259
imp 6260 89
imp 6239 6261
imp 6262 89
imp 2855 206
imp 6263 6264
= 6123 680
imp 6266 89
all 6267
imp 6268 89
imp 6269 1415
= 2275 5767
imp 6271 89
all 6272
imp 6273 89
+ 1249 127
= 6275 5777
* 377 3496
= 184 6277
imp 6278 89
all 6279
imp 6280 89
imp 6281 3350
all 6282
all 6283
s 5841
* 6285 5
s 6286
= 3504 6287
imp 6288 89
all 6289
imp 6290 89
* 1 6287
+ 6292 261
= 17 6293
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
imp 6291 6298
imp 6299 89
imp 6300 89
imp 6284 6301
imp 6302 89
imp 6303 89
imp 393 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
= 260 3508
imp 6313 89
all 6314
imp 6315 89
+ 3513 142
= 17 6317
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 6316 6322
imp 6323 89
imp 6324 89
imp 3503 6325
imp 6326 89
imp 6327 89
imp 393 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 3902
imp 6337 89
imp 6338 89
imp 6312 6339
imp 6340 89
imp 6341 89
imp 6276 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6274 6356
imp 6357 89
imp 6270 6358
imp 6359 89
imp 6360 2703
all 6361
= 5833 17
imp 6363 89
all 6364
imp 6365 89
= 3959 127
imp 6367 89
all 6368
imp 6369 89
imp 4035 3951
all 6371
all 6372
imp 6370 6373
spec 4040 5 5748
spec 6374 142 6375
spec 6091 5 5748
mp 1693 6377 5748
imp 484 599
spec 257 5 5748
spec 6379 142 6380
mp 6207 6381 5748
mp 5590 6378 6382
mp 6366 6376 6383
spec 6362 17 6384
spec 6265 1 6385
mp 6238 6386 5748
mp 1804 6387 5748
mp 206 5748 6388
intro 6389
= 5833 5426
imp 6391 89
all 6392
imp 6393 89
= 3959 5390
imp 6395 89
all 6396
imp 6397 89
imp 6398 6373
imp 136 6399
imp 5425 6400
spec 5434 5 5748
spec 6401 142 6402
mp 6081 6403 5748
mp 6206 6404 5748
* 5257 259
+ 6406 1
= 6407 5426
imp 6408 89
all 6409
imp 6410 89
= 5833 6406
imp 6412 89
all 6413
imp 6414 89
* 5257 262
= 5908 6416
imp 6417 89
all 6418
imp 6419 89
+ 6416 1
= 6421 5
imp 6422 89
all 6423
imp 6424 89
imp 6425 6089
imp 6420 6426
* 5257 5
= 6123 17
imp 6429 89
all 6430
imp 6431 89
imp 123 6127
imp 6432 6433
all 6434
* 5257 282
spec 140 5445 5748
spec 6435 6436 6437
spec 6427 6428 6438
imp 5454 206
+ 6428 1
= 6441 3976
imp 6442 89
imp 5463 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 5459 6448
imp 6449 89
imp 6440 6450
imp 6451 89
* 5257 6
= 5908 6453
imp 6454 89
all 6455
imp 6456 89
imp 6452 6457
imp 5459 6458
= 1835 5767
imp 6460 89
imp 599 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 437 6466
imp 6467 89
imp 2045 6468
imp 6469 89
= 6123 4979
imp 6471 89
all 6472
imp 6473 89
imp 6470 6474
imp 437 6475
all 6476
spec 4987 5444 5748
spec 6477 5257 6478
spec 6459 127 6479
spec 250 377 5748
mp 5459 6480 6481
mp 6105 6482 5748
mp 6415 6439 6483
= 5421 5257
imp 6485 89
all 6486
imp 6487 89
= 6421 6428
imp 6489 89
all 6490
imp 6491 89
imp 6066 6492
imp 6488 6493
= 5464 6428
imp 6495 89
all 6496
imp 6497 89
imp 123 6498
imp 6488 6499
all 6500
= 5464 163
imp 6502 89
all 6503
imp 6504 89
imp 123 6505
imp 5439 6506
all 6507
all 6508
spec 172 5257 5748
spec 6509 5257 6510
spec 6501 282 6511
spec 6494 5 6512
spec 107 5257 5748
mp 6488 6513 6514
mp 5504 6515 5748
mp 6411 6484 6516
mp 6394 6405 6517
spec 6362 17 6518
spec 6265 1 6519
mp 6238 6520 5748
mp 1804 6521 5748
mp 206 5748 6522
intro 6523
mp 6207 6390 6524
intro 6525
dne 6526
intro 6527
intro 6528
intro 6529
gen 6530
gen 6531
intro 6532
intro 6533
intro 6534
intro 6535
gen 6536
gen 6537
gen 6538
mp 5515 6202 6539
intro 6540
imp 5761 1233
imp 5321 6214
imp 6543 89
imp 6544 89
imp 5805 6545
imp 6546 89
imp 6547 89
imp 5768 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 5766 6562
imp 6563 89
imp 6542 6564
imp 6565 89
imp 1586 1782
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 1387 1598
imp 1552 6572
imp 6573 89
imp 6571 6574
imp 6575 89
imp 6576 89
imp 1780 6577
imp 6578 89
imp 6579 89
imp 1571 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
imp 2635 6585
imp 6586 3948
imp 6587 89
imp 6588 206
imp 6566 6589
imp 5837 1415
imp 5127 3902
imp 6592 89
imp 6593 89
imp 5876 6594
imp 6595 89
imp 6596 89
imp 5840 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 5831 6611
imp 6612 89
imp 6591 6613
imp 6614 89
imp 6615 5368
all 6616
= 3966 5258
imp 6618 89
all 6619
imp 6620 89
imp 5766 3972
+ 5444 1
= 6623 142
imp 6624 89
all 6625
imp 6626 89
imp 6627 206
imp 6628 89
imp 6622 6629
imp 6630 89
= 1344 5
imp 6632 89
all 6633
imp 6634 89
imp 6631 6635
all 6636
= 142 377
imp 6638 89
= 25 5827
imp 6640 89
all 6641
imp 6642 89
= 8 5444
imp 6643 6644
+ 5827 1
= 6646 17
imp 6647 89
all 6648
imp 6649 89
imp 6650 206
imp 6651 89
imp 6645 6652
imp 6653 89
= 1503 5
imp 6655 89
all 6656
imp 6657 89
imp 6654 6658
all 6659
* 5257 261
= 5446 6661
imp 6662 89
all 6663
imp 6664 89
= 5908 127
imp 6666 89
all 6667
imp 6668 89
imp 6669 1415
= 128 3976
imp 6671 89
all 6672
imp 6673 89
= 3836 3986
imp 5950 3905
imp 6676 89
imp 6677 89
imp 6675 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6674 6692
imp 6693 89
imp 6670 6694
imp 6695 89
+ 777 1
= 6697 51
imp 6698 89
all 6699
imp 6700 89
imp 6701 1415
* 5 3505
s 6703
+ 6704 1
= 6705 403
imp 6706 89
all 6707
imp 6708 89
+ 408 6703
= 142 6710
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 6709 6715
imp 6716 89
imp 328 6717
imp 1011 6718
all 6719
all 6720
imp 6721 1046
imp 6722 89
imp 6723 89
imp 393 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 6732 1418
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
= 378 777
imp 6738 89
all 6739
imp 6740 89
* 777 1
= 6742 5
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
imp 1234 6747
imp 6741 6748
imp 6749 89
imp 6737 6750
imp 6751 89
imp 6752 89
imp 1417 6753
imp 6754 89
imp 6755 89
imp 6702 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 2272 6761
imp 2272 89
imp 6763 206
imp 6764 89
imp 6762 6765
imp 6766 89
imp 6767 206
imp 6696 6768
all 6769
all 6770
imp 6665 6771
imp 6660 6772
imp 6635 6773
imp 6639 6774
= 261 377
imp 6776 89
= 2275 5
imp 6778 89
all 6779
imp 6780 89
imp 4050 6781
all 6782
* 5257 673
= 184 6784
imp 6785 89
all 6786
imp 6787 89
= 59 810
imp 6789 89
all 6790
imp 6791 89
= 1 777
imp 1686 6793
imp 6792 6794
all 6795
imp 6796 89
imp 6741 6797
imp 6798 89
+ 810 1
= 6800 51
imp 6801 89
all 6802
imp 6803 89
imp 6804 1415
* 5 3534
s 6806
+ 6807 1
= 6808 403
imp 6809 89
all 6810
imp 6811 89
+ 408 6806
= 142 6813
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
imp 6812 6818
imp 6819 89
imp 328 6820
imp 1011 6821
all 6822
all 6823
imp 6824 1046
imp 6825 89
imp 6826 89
imp 393 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 1418
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
= 378 810
imp 6841 89
all 6842
imp 6843 89
* 810 1
= 6845 5
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 1234 6850
imp 6844 6851
imp 6852 89
imp 6840 6853
imp 6854 89
imp 6855 89
imp 1417 6856
imp 6857 89
imp 6858 89
imp 6805 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6799 6864
imp 6799 89
imp 6866 206
imp 6867 89
imp 6865 6868
imp 6869 89
imp 6870 206
imp 3926 6871
all 6872
all 6873
imp 6788 6874
imp 6783 6875
imp 6658 6876
imp 6777 6877
all 6878
* 377 17
spec 5400 127 5748
spec 6879 6880 6881
spec 6775 17 6882
= 3966 3964
imp 6884 89
all 6885
imp 6886 89
spec 196 6880 5748
= 6094 3964
imp 6889 89
all 6890
imp 6891 89
+ 6661 1
= 6893 5
imp 6894 89
all 6895
imp 6896 89
imp 6897 5450
imp 6665 6898
imp 123 6070
imp 6366 6900
all 6901
s 6880
spec 140 6903 5748
spec 6902 5390 6904
spec 6899 6880 6905
mp 6621 6906 5748
* 377 5257
+ 6908 1
= 6909 3964
imp 6910 89
all 6911
imp 6912 89
= 6094 6908
imp 6914 89
all 6915
imp 6916 89
= 6893 6908
imp 6918 89
all 6919
imp 6920 89
= 6909 5
imp 6922 89
all 6923
imp 6924 89
imp 6925 6897
imp 6921 6926
+ 6784 1
= 6928 17
imp 6929 89
all 6930
imp 6931 89
= 6928 5
imp 6933 89
all 6934
imp 6935 89
imp 123 6936
imp 6932 6937
all 6938
spec 140 5390 5748
spec 6939 6908 6940
spec 6927 6880 6941
= 5390 6908
= 5258 1
imp 6944 6897
spec 125 5390 5748
spec 6945 6908 6946
* 5257 1
= 6948 6908
refl 127
law 6950
subst 2620 127 377 5748 6951
* 5257 377
= 6953 1
+ 51 5983
+ 51 6955
+ 51 6956
+ 51 6957
= 1 6908
= 6908 1
* 5983 6955
= 6961 1
+ 6955 6955
= 6963 1
+ 5983 6955
+ 51 6965
= 6966 246
+ 5983 1
+ 51 246
= 6968 6969
+ 6008 1
+ 51 8
= 6971 6972
all 6973
spec 23 51 5748
spec 6974 51 6975
spec 6970 6955 6976
refl 6966
law 6978
subst 6967 6965 6957 6977 6979
+ 6955 1
+ 51 6968
= 6981 6982
spec 6974 5983 6975
spec 6983 6955 6984
subst 6964 6966 6958 6980 6985
* 51 6955
+ 6987 6987
= 6988 1
+ 6955 6987
= 6990 6981
= 6987 1
* 51 5983
+ 3030 6993
= 6994 1
+ 51 6993
= 6996 246
= 6993 1
+ 3030 3030
= 6999 1
+ 51 3030
= 7001 246
spec 56 51 5748
refl 7001
law 7004
subst 7002 3030 51 7003 7005
+ 1 3030
= 6999 7007
refl 6999
law 7009
subst 7008 3030 51 7003 7010
subst 7000 7001 5983 7006 7011
* 51 246
+ 3030 55
= 7013 7014
* 51 8
+ 379 55
= 7016 7017
all 7018
spec 74 51 5748
spec 7019 51 7020
spec 7015 51 7021
subst 6998 6999 5983 7012 7022
refl 6996
law 7024
subst 6997 6993 5983 7023 7025
+ 1 6993
= 6994 7027
refl 6994
law 7029
subst 7028 3030 51 7003 7030
subst 6995 6996 6955 7026 7031
spec 7015 5983 7021
subst 6992 6994 6955 7032 7033
refl 6990
law 7035
subst 6991 6987 6955 7034 7036
+ 1 6987
= 6988 7038
refl 6988
law 7040
subst 7039 6987 6955 7034 7041
subst 6989 6990 6963 7037 7042
spec 6007 6955 6014
subst 6962 6988 6963 7043 7044
subst 6962 6963 6958 6986 7045
* 5983 5257
= 7047 6005
= 5257 1
+ 5983 51
spec 6970 51 6976
s 5983
= 1 7050
= 7050 1
+ 5983 0
s 7055
= 7056 208
add0 5983
law 7058
refl 7056
law 7060
subst 7057 7055 5983 7059 7061
addS 5983 0
law 7063
subst 7054 7056 7052 7062 7064
refl 7050
law 7066
subst 7053 7050 7052 7065 7067
= 5257 208
refl 5257
law 7070
subst 7069 377 5983 6033 7071
subst 7049 7052 7050 7068 7072
subst 7049 7050 6955 7051 7073
refl 7047
law 7075
subst 7048 5257 6955 7074 7076
* 1 5257
= 6908 7078
refl 6908
law 7080
subst 7079 377 5983 6033 7081
subst 6960 7047 6961 7077 7082
subst 6960 6961 6958 7046 7083
subst 6959 6908 6958 7084 7081
* 6955 5983
= 7086 1
+ 5983 6956
spec 6970 6956 6976
* 5983 5983
+ 6993 7090
= 7091 1
+ 5983 7090
= 7093 6968
= 7090 1
+ 5983 5983
spec 6970 5983 6976
+ 6993 6993
= 7098 1
+ 5983 6993
= 7100 6968
refl 7100
law 7102
subst 7101 6993 5983 7023 7103
= 7098 7027
refl 7098
law 7106
subst 7105 6993 5983 7023 7107
subst 7099 7100 7096 7104 7108
spec 6007 5983 6014
subst 7095 7098 7096 7109 7110
subst 7095 7096 6956 7097 7111
refl 7093
law 7113
subst 7094 7090 6956 7112 7114
+ 1 7090
= 7091 7116
refl 7091
law 7118
subst 7117 6993 5983 7023 7119
subst 7092 7093 7088 7115 7120
* 6955 1
+ 55 6005
= 7122 7123
spec 6012 5983 6013
spec 7124 5983 7125
subst 7087 7091 7088 7121 7126
subst 7087 7088 6958 7089 7127
* 6955 377
= 7129 7122
refl 7129
law 7131
subst 7130 377 5983 6033 7132
* 1 377
= 6953 7134
refl 6953
law 7136
subst 7135 5257 6955 7074 7137
subst 6954 7129 7086 7133 7138
subst 6954 7086 6958 7128 7139
subst 6954 6958 6908 7085 7140
subst 6949 377 127 6952 7141
mp 6943 6947 7142
mp 6917 6942 7143
+ 3964 1
= 7145 3964
imp 7146 89
all 7147
imp 7148 89
= 6909 5444
imp 7150 89
all 7151
imp 7152 89
= 6623 5
imp 7154 89
all 7155
imp 7156 89
imp 7157 6925
imp 7153 7158
= 6909 17
imp 7160 89
all 7161
imp 7162 89
imp 123 6925
imp 7163 7164
all 7165
spec 140 6908 5748
spec 7166 6880 7167
spec 7159 6880 7168
= 6909 3222
imp 7170 89
all 7171
imp 7172 89
imp 5425 7173
imp 3165 7174
+ 6880 1
= 7176 3222
imp 7177 89
all 7178
imp 7179 89
imp 123 7180
imp 3165 7181
all 7182
= 7176 163
imp 7184 89
all 7185
imp 7186 89
imp 123 7187
imp 1480 7188
all 7189
all 7190
spec 172 377 5748
spec 7191 377 7192
spec 7183 5257 7193
spec 7175 17 7194
spec 107 377 5748
mp 3165 7195 7196
mp 5439 7197 5748
mp 6913 7169 7198
= 6880 6880
= 3964 1
imp 7201 7157
spec 125 6880 5748
spec 7202 6880 7203
refl 6880
law 7205
mp 7200 7204 7206
mp 7149 7199 7207
mp 6913 7144 7208
mp 6892 6907 7209
mp 6887 6888 7210
intro 7211
mp 5256 6883 7212
mp 147 7213 5748
+ 142 142
= 143 7215
imp 7216 89
all 7217
imp 7218 89
= 128 5978
imp 7219 7220
+ 7215 1
= 7222 142
imp 7223 89
all 7224
imp 7225 89
imp 7226 206
imp 7227 89
imp 7221 7228
imp 7229 89
+ 261 261
= 1344 7231
imp 7232 89
all 7233
imp 7234 89
imp 7235 7216
+ 7231 1
= 7237 261
imp 7238 89
all 7239
imp 7240 89
imp 7241 206
imp 7242 89
imp 7236 7243
imp 7244 89
imp 7245 2620
+ 673 17
= 1503 7247
imp 7248 89
all 7249
imp 7250 89
= 1344 636
imp 7251 7252
+ 7247 1
= 7254 673
imp 7255 89
all 7256
imp 7257 89
imp 7258 206
imp 7259 89
imp 7253 7260
imp 7261 89
imp 7262 2585
all 7263
spec 5419 127 5748
spec 7264 127 7265
spec 7246 1 7266
+ 142 5
= 7268 1
imp 6635 7269
= 8 261
imp 7271 89
all 7272
imp 7273 89
imp 7274 1415
imp 7275 89
imp 7270 7276
imp 7277 89
subst 7278 3964 5978 6037 5748
mp 7230 7267 7279
subst 2585 1 127 7280 6191
subst 6658 127 1 7281 5748
intro 7282
gen 7283
mp 6637 7214 7284
mp 6621 7285 5748
spec 6617 5 7286
spec 6590 1 7287
mp 4035 7288 5748
mp 2702 7289 5748
intro 7290
intro 7291
gen 7292
gen 7293
intro 7294
intro 7295
intro 7296
gen 7297
gen 7298
mp 5435 6541 7299
intro 7300
= 13 42
imp 7302 2111
spec 46 1 5748
spec 45 5 7304
spec 7303 17 7305
mp 5407 5748 5748
intro 7307
intro 7308
mp 5415 5748 7309
intro 7310
dne 7311
= 18 18
spec 5403 5 5748
refl 18
law 7315
mp 7313 7314 7316
intro 7317
mp 5405 7312 7318
mp 5406 7306 7319
intro 7320
gen 7321
gen 7322
gen 7323
mp 5420 7301 7324
intro 7325
imp 2513 1782
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 1387 2361
imp 2261 7332
imp 7333 89
imp 7331 7334
imp 7335 89
imp 7336 89
imp 1780 7337
imp 7338 89
imp 7339 89
imp 2499 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 2553 7345
imp 7346 2567
imp 7347 89
imp 7348 206
all 5613
imp 2592 7350
spec 2596 5 5748
spec 7351 142 7352
mp 2661 7353 5748
spec 7349 1 7354
mp 3950 7355 5748
mp 206 5748 7356
intro 7357
imp 3835 89
imp 1586 1471
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 1481 1598
imp 1552 7365
imp 7366 89
imp 7364 7367
imp 7368 89
imp 7369 89
imp 1469 7370
imp 7371 89
imp 7372 89
imp 1571 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 2635 7378
imp 7379 3948
imp 7380 89
imp 2513 1471
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 1481 2361
imp 2261 7387
imp 7388 89
imp 7386 7389
imp 7390 89
imp 7391 89
imp 1469 7392
imp 7393 89
imp 7394 89
imp 2499 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 2553 7400
imp 7401 2567
imp 7402 89
imp 7403 206
spec 3824 142 5748
spec 7404 1 7405
imp 5266 206
imp 5321 3708
imp 7408 89
imp 7409 89
imp 5297 7410
imp 7411 89
imp 7412 89
imp 5273 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 5271 7427
imp 7428 89
imp 7407 7429
imp 7430 89
imp 7431 206
imp 5622 206
= 25 673
imp 7434 89
all 7435
imp 7436 89
= 3614 810
= 3504 3544
imp 7439 89
all 7440
imp 7441 89
+ 3549 261
= 17 7443
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
imp 7442 7448
imp 7449 89
imp 7450 89
imp 3541 7451
imp 7452 89
imp 7453 89
imp 393 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7462 3711
imp 7463 89
imp 7464 89
imp 7438 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7437 7479
imp 7480 89
imp 7433 7481
imp 7482 89
imp 7483 206
all 7484
imp 6066 7485
spec 4044 127 5748
spec 7486 17 7487
mp 1761 7488 5748
spec 7432 5 7489
mp 3926 7490 5748
subst 4487 5 0 7491 5748
mp 7381 7406 7492
intro 7493
imp 722 89
imp 7495 2027
spec 257 17 5748
spec 7496 127 7497
mp 7359 7498 5748
mp 1761 7494 7499
mp 206 5748 7500
intro 7501
imp 5271 3832
= 1344 142
imp 7504 89
all 7505
imp 7506 89
imp 7507 206
imp 7508 89
imp 7503 7509
imp 7510 89
imp 7511 89
all 7512
imp 7437 7271
= 1503 17
imp 7515 89
all 7516
imp 7517 89
imp 7518 206
imp 7519 89
imp 7514 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
spec 4054 127 5748
spec 7525 17 7526
imp 2351 1782
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 7532 7334
imp 7533 89
imp 7534 89
imp 1351 7535
imp 7536 89
imp 7537 89
imp 2337 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 2553 7543
imp 7544 2562
imp 7545 89
imp 5266 1233
imp 5297 6545
imp 7548 89
imp 7549 89
imp 5273 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
imp 5271 7564
imp 7565 89
imp 7547 7566
imp 7567 89
= 5618 261
imp 7569 89
all 7570
imp 7571 89
imp 7572 1350
= 1344 673
imp 7574 89
all 7575
imp 7576 89
= 5054 810
imp 7462 5136
imp 7579 89
imp 7580 89
imp 7578 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 7577 7595
imp 7596 89
imp 7573 7597
imp 7598 89
imp 6732 1588
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
imp 1553 6747
imp 6741 7605
imp 7606 89
imp 7604 7607
imp 7608 89
imp 7609 89
imp 1572 7610
imp 7611 89
imp 7612 89
imp 6702 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
imp 2272 7618
imp 7619 6765
imp 7620 89
imp 7621 206
imp 7599 7622
imp 3488 1415
imp 3569 3902
imp 7625 89
imp 7626 89
imp 3533 7627
imp 7628 89
imp 7629 89
imp 3495 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 3493 7644
imp 7645 89
imp 7624 7646
imp 7647 89
imp 7648 6871
all 7649
= 3504 6784
imp 7651 89
all 7652
imp 7653 89
= 1503 142
imp 7655 89
all 7656
imp 7657 89
= 673 377
imp 7659 89
= 2275 261
imp 7661 89
all 7662
imp 7663 89
* 5257 680
= 5618 7665
imp 7666 89
all 7667
imp 7668 89
+ 3658 1
= 7670 680
imp 7671 89
all 7672
imp 7673 89
imp 7674 1415
= 2275 777
imp 7676 89
all 7677
imp 7678 89
= 6275 1511
v n16
= 184 7681
imp 7682 89
all 7683
imp 7684 89
imp 7685 3350
all 7686
all 7687
s 3534
* 7689 5
s 7690
= 3504 7691
imp 7692 89
all 7693
imp 7694 89
* 1 7691
+ 7696 261
= 17 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 7695 7702
imp 7703 89
imp 7704 89
imp 7688 7705
imp 7706 89
imp 7707 89
imp 393 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 6339
imp 7717 89
imp 7718 89
imp 7680 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7679 7733
imp 7734 89
imp 7675 7735
imp 7736 89
= 59 1249
imp 7738 89
all 7739
imp 7740 89
= 1 810
imp 1686 7742
imp 7741 7743
all 7744
imp 7745 89
imp 6844 7746
imp 7747 89
+ 1249 1
= 7749 51
imp 7750 89
all 7751
imp 7752 89
imp 7753 1415
* 5 3496
s 7755
+ 7756 1
= 7757 403
imp 7758 89
all 7759
imp 7760 89
+ 408 7755
= 142 7762
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 7761 7767
imp 7768 89
imp 328 7769
imp 1011 7770
all 7771
all 7772
imp 7773 1046
imp 7774 89
imp 7775 89
imp 393 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 7784 1418
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
= 378 1249
imp 7790 89
all 7791
imp 7792 89
* 1249 1
= 7794 5
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
imp 1234 7799
imp 7793 7800
imp 7801 89
imp 7789 7802
imp 7803 89
imp 7804 89
imp 1417 7805
imp 7806 89
imp 7807 89
imp 7754 7808
imp 7809 89
imp 7810 89
all 7811
imp 7812 89
imp 7748 7813
imp 7748 89
imp 7815 206
imp 7816 89
imp 7814 7817
imp 7818 89
imp 7819 206
imp 7737 7820
all 7821
all 7822
imp 7669 7823
imp 5268 7824
imp 6781 7825
imp 7664 7826
imp 7660 7827
imp 2272 7828
= 680 377
imp 7830 89
= 6697 17
imp 7832 89
all 7833
imp 7834 89
= 6697 5
imp 7836 89
all 7837
imp 7838 89
= 8 673
* 5257 777
= 3484 7841
imp 7842 89
all 7843
imp 7844 89
+ 3623 1
= 7846 142
imp 7847 89
all 7848
imp 7849 89
imp 7850 1415
= 143 810
imp 7852 89
all 7853
imp 7854 89
= 5272 2282
v n17
= 184 7857
imp 7858 89
all 7859
imp 7860 89
imp 7861 3350
all 7862
all 7863
s 3496
* 7865 5
s 7866
= 3504 7867
imp 7868 89
all 7869
imp 7870 89
* 1 7867
+ 7872 261
= 17 7873
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
imp 7871 7878
imp 7879 89
imp 7880 89
imp 7864 7881
imp 7882 89
imp 7883 89
imp 393 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 5324
imp 7893 89
imp 7894 89
imp 7856 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
imp 7855 7909
imp 7910 89
imp 7851 7911
imp 7912 89
= 59 1511
imp 7914 89
all 7915
imp 7916 89
= 1 1249
imp 1686 7918
imp 7917 7919
all 7920
imp 7921 89
imp 7793 7922
imp 7923 89
+ 1511 1
= 7925 51
imp 7926 89
all 7927
imp 7928 89
imp 7929 1415
* 5 7681
s 7931
+ 7932 1
= 7933 403
imp 7934 89
all 7935
imp 7936 89
+ 408 7931
= 142 7938
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
imp 7937 7943
imp 7944 89
imp 328 7945
imp 1011 7946
all 7947
all 7948
imp 7949 1046
imp 7950 89
imp 7951 89
imp 393 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 7960 1418
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
= 378 1511
imp 7966 89
all 7967
imp 7968 89
* 1511 1
= 7970 5
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
imp 1234 7975
imp 7969 7976
imp 7977 89
imp 7965 7978
imp 7979 89
imp 7980 89
imp 1417 7981
imp 7982 89
imp 7983 89
imp 7930 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7924 7989
imp 7924 89
imp 7991 206
imp 7992 89
imp 7990 7993
imp 7994 89
imp 7995 206
imp 7913 7996
all 7997
all 7998
imp 7845 7999
imp 7840 8000
imp 7839 8001
imp 7835 8002
imp 7831 8003
imp 6799 8004
all 8005
= 777 377
imp 8007 89
= 6800 17
imp 8009 89
all 8010
imp 8011 89
= 6800 5
imp 8013 89
all 8014
imp 8015 89
* 5257 810
= 752 8017
imp 8018 89
all 8019
imp 8020 89
= 59 2282
imp 8022 89
all 8023
imp 8024 89
= 1 1511
imp 1686 8026
imp 8025 8027
all 8028
imp 8029 89
imp 7969 8030
imp 8031 89
+ 2282 1
= 8033 51
imp 8034 89
all 8035
imp 8036 89
imp 8037 1415
* 5 7857
s 8039
+ 8040 1
= 8041 403
imp 8042 89
all 8043
imp 8044 89
+ 408 8039
= 142 8046
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 8045 8051
imp 8052 89
imp 328 8053
imp 1011 8054
all 8055
all 8056
imp 8057 1046
imp 8058 89
imp 8059 89
imp 393 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
imp 8068 1418
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
= 378 2282
imp 8074 89
all 8075
imp 8076 89
* 2282 1
= 8078 5
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
imp 1234 8083
imp 8077 8084
imp 8085 89
imp 8073 8086
imp 8087 89
imp 8088 89
imp 1417 8089
imp 8090 89
imp 8091 89
imp 8038 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8032 8097
imp 8032 89
imp 8099 206
imp 8100 89
imp 8098 8101
imp 8102 89
imp 8103 206
imp 5345 8104
all 8105
all 8106
imp 8021 8107
imp 216 8108
imp 8016 8109
imp 8012 8110
imp 8008 8111
imp 7748 8112
all 8113
all 8114
spec 5380 261 5748
spec 8115 142 8116
spec 8006 127 8117
spec 7829 1 8118
mp 2553 8119 5748
mp 6777 8120 5748
mp 7658 8121 5748
imp 7577 5268
= 1503 261
imp 8124 89
all 8125
imp 8126 89
imp 8127 206
imp 8128 89
imp 8123 8129
imp 8130 89
imp 8131 6781
spec 8132 1 5748
mp 7511 8133 5748
mp 6658 8122 8134
imp 8131 8123
= 25 680
imp 8137 89
all 8138
imp 8139 89
imp 8140 7840
= 2275 17
imp 8142 89
all 8143
imp 8144 89
imp 8145 206
imp 8146 89
imp 8141 8147
imp 8148 89
imp 8149 8141
all 8150
spec 5384 142 5748
spec 8151 127 8152
spec 8136 1 8153
mp 7511 8154 5748
mp 5271 8155 5748
mp 3832 8135 8156
mp 7654 8157 5748
spec 7650 17 8158
spec 7623 5 8159
mp 7568 8160 5748
mp 7546 8161 5748
mp 1415 5748 8162
intro 8163
gen 8164
mp 7513 7527 8165
intro 8166
dne 8167
mp 206 5748 8168
intro 8169
mp 7359 7502 8170
intro 8171
dne 8172
mp 206 5748 8173
intro 8174
mp 2661 7358 8175
intro 8176
dne 8177
intro 8178
intro 8179
gen 8180
gen 8181
intro 8182
intro 8183
intro 8184
intro 8185
gen 8186
gen 8187
gen 8188
mp 5401 7326 8189
intro 8190
mp 4046 5748 5748
intro 8192
intro 8193
mp 4049 5748 8194
intro 8195
dne 8196
mp 555 8197 5748
intro 8198
intro 8199
gen 8200
gen 8201
gen 8202
mp 5385 8191 8203
intro 8204
imp 4189 89
all 8206
spec 3414 142 5748
imp 7960 1588
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 1553 7975
imp 7969 8214
imp 8215 89
imp 8213 8216
imp 8217 89
imp 8218 89
imp 1572 8219
imp 8220 89
imp 8221 89
imp 7930 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 7924 8227
imp 8228 7993
imp 8229 89
imp 8230 89
all 8231
imp 3323 89
all 8233
imp 8234 89
spec 1808 17 5748
spec 8235 777 8236
imp 8068 1588
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 1553 8083
imp 8077 8243
imp 8244 89
imp 8242 8245
imp 8246 89
imp 8247 89
imp 1572 8248
imp 8249 89
imp 8250 89
imp 8038 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 8032 8256
imp 8257 8101
imp 8258 89
imp 8259 89
all 8260
spec 8235 810 8236
= 59 3505
imp 8263 89
all 8264
imp 8265 89
= 1 2282
imp 1686 8267
imp 8266 8268
all 8269
imp 8270 89
imp 8077 8271
imp 8272 89
+ 3505 1
= 8274 51
imp 8275 89
all 8276
imp 8277 89
imp 8278 1415
v n18
* 5 8280
s 8281
+ 8282 1
= 8283 403
imp 8284 89
all 8285
imp 8286 89
+ 408 8281
= 142 8288
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
imp 8287 8293
imp 8294 89
imp 328 8295
imp 1011 8296
all 8297
all 8298
imp 8299 1046
imp 8300 89
imp 8301 89
imp 393 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
imp 8310 1588
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
= 378 3505
imp 8316 89
all 8317
imp 8318 89
* 3505 1
= 8320 5
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 1553 8325
imp 8319 8326
imp 8327 89
imp 8315 8328
imp 8329 89
imp 8330 89
imp 1572 8331
imp 8332 89
imp 8333 89
imp 8279 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
imp 8273 8339
imp 8273 89
imp 8341 206
imp 8342 89
imp 8340 8343
imp 8344 89
imp 8345 89
all 8346
spec 8235 1249 8236
= 59 3534
imp 8349 89
all 8350
imp 8351 89
= 1 3505
imp 1686 8353
imp 8352 8354
all 8355
imp 8356 89
imp 8319 8357
imp 8358 89
+ 3534 1
= 8360 51
imp 8361 89
all 8362
imp 8363 89
imp 8364 1415
* 810 261
= 8366 0
imp 8367 1415
v n19
* 5 8369
s 8370
+ 8371 1
= 8372 403
imp 8373 89
all 8374
imp 8375 89
+ 408 8370
= 142 8377
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 8376 8382
imp 8383 89
imp 328 8384
imp 1011 8385
all 8386
all 8387
imp 8388 1046
imp 8389 89
imp 8390 89
imp 393 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
* 1249 673
= 64 8400
imp 8401 89
imp 8399 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
= 378 3534
imp 8408 89
all 8409
imp 8410 89
imp 8367 89
* 3534 1
= 8413 5
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 8412 8418
imp 8411 8419
imp 8420 89
imp 8407 8421
imp 8422 89
imp 8423 89
imp 8368 8424
imp 8425 89
imp 8426 89
imp 8365 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
imp 8359 8432
imp 8359 89
imp 8434 206
imp 8435 89
imp 8433 8436
imp 8437 89
imp 8438 89
all 8439
= 8400 0
imp 8441 1415
* 1511 680
= 64 8443
imp 8444 89
imp 1057 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
imp 8441 89
imp 8451 1482
imp 1480 8452
imp 8453 89
imp 8450 8454
imp 8455 89
imp 8456 89
imp 8442 8457
imp 8458 89
imp 8459 89
imp 1467 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
imp 1693 8465
imp 8466 1697
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
* 680 127
spec 1808 8472 5748
spec 8471 1511 8473
= 680 0
= 7925 2282
imp 8476 89
all 8477
imp 8478 89
= 6697 0
imp 8480 89
all 8481
imp 8482 89
spec 1823 680 5748
+ 777 377
+ 8485 1
+ 0 377
= 8486 8487
imp 8488 89
all 8489
imp 8490 89
+ 810 5
+ 8492 1
+ 0 5
= 8493 8494
imp 8495 89
all 8496
imp 8497 89
= 6800 0
imp 8499 89
all 8500
imp 8501 89
imp 8498 8502
+ 1249 5
+ 8504 1
= 8505 18
imp 8506 89
all 8507
imp 8508 89
= 7749 17
imp 8510 89
all 8511
imp 8512 89
imp 8509 8513
all 8514
spec 181 680 5748
spec 8515 0 8516
spec 8503 377 8517
= 8486 8485
imp 8519 89
all 8520
imp 8521 89
+ 810 377
+ 8523 1
= 8524 8523
imp 8525 89
all 8526
imp 8527 89
= 8524 5
imp 8529 89
all 8530
imp 8531 89
imp 8532 8532
imp 8528 8533
+ 1249 377
+ 8535 1
= 8536 17
imp 8537 89
all 8538
imp 8539 89
= 8536 5
imp 8541 89
all 8542
imp 8543 89
imp 123 8544
imp 8540 8545
all 8546
+ 680 377
spec 140 8548 5748
spec 8547 8548 8549
spec 8534 8487 8550
= 8548 8548
= 8485 1
imp 8553 8532
spec 125 8548 5748
spec 8554 8548 8555
refl 8548
law 8557
mp 8552 8556 8558
mp 8522 8551 8559
= 378 8487
imp 8561 89
all 8562
imp 8563 89
= 8486 377
imp 8565 89
all 8566
imp 8567 89
= 8524 377
imp 8569 89
all 8570
imp 8571 89
imp 2584 8532
imp 8572 8573
spec 8547 377 8549
spec 8574 8487 8575
= 8548 377
spec 8554 377 8555
+ 680 18
+ 777 2373
= 8580 1
= 752 7867
imp 8582 89
all 8583
imp 8584 89
+ 7872 127
= 17 8586
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
imp 8585 8591
imp 8592 89
imp 8593 89
imp 7864 8594
imp 8595 89
imp 8596 89
imp 393 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
= 59 3496
imp 8606 89
all 8607
imp 8608 89
= 1 3534
imp 1686 8610
imp 8609 8611
all 8612
imp 8613 89
imp 8411 8614
imp 8615 89
+ 3496 1
= 8617 51
imp 8618 89
all 8619
imp 8620 89
imp 8621 2273
imp 1415 2273
v n20
* 5 8624
s 8625
+ 8626 1
= 8627 403
imp 8628 89
all 8629
imp 8630 89
+ 408 8625
= 142 8632
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
imp 8631 8637
imp 8638 89
imp 328 8639
imp 3619 8640
all 8641
all 8642
= 752 3625
imp 8644 89
all 8645
imp 8646 89
+ 3630 127
= 17 8648
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
imp 8647 8653
imp 8654 89
imp 8655 89
imp 8643 8656
imp 8657 89
imp 8658 89
imp 393 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8667 4058
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
= 378 3496
imp 8673 89
all 8674
imp 8675 89
* 3496 1
= 8677 5
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
imp 2454 8682
imp 8676 8683
imp 8684 89
imp 8672 8685
imp 8686 89
imp 8687 89
imp 8623 8688
imp 8689 89
imp 8690 89
imp 8622 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
imp 8616 8696
imp 8616 89
imp 8698 1509
imp 8699 89
imp 8697 8700
imp 8701 89
imp 8702 89
imp 8605 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
+ 3542 1
* 3505 5257
= 8709 8710
imp 8711 89
all 8712
imp 8713 89
* 3505 377
+ 8715 1
= 8716 2282
imp 8717 89
all 8718
imp 8719 89
= 5421 3505
imp 8721 89
all 8722
imp 8723 89
= 5421 3534
imp 8725 89
all 8726
imp 8727 89
* 3534 377
+ 8729 1
= 8730 3505
imp 8731 89
all 8732
imp 8733 89
+ 3506 1
* 3534 5257
= 8735 8736
imp 8737 89
all 8738
imp 8739 89
= 184 8280
imp 8741 89
all 8742
imp 8743 89
imp 8744 3350
all 8745
all 8746
s 7681
* 8748 5
s 8749
= 752 8750
imp 8751 89
all 8752
imp 8753 89
* 1 8750
+ 8755 127
= 17 8756
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
imp 8754 8761
imp 8762 89
imp 8763 89
imp 8747 8764
imp 8765 89
imp 8766 89
imp 393 8767
imp 8768 89
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
all 8773
imp 8774 89
= 59 7681
imp 8776 89
all 8777
imp 8778 89
= 1 3496
imp 1686 8780
imp 8779 8781
all 8782
imp 8783 89
imp 8676 8784
imp 8785 89
+ 7681 1
= 8787 51
imp 8788 89
all 8789
imp 8790 89
imp 8791 1233
v n21
* 5 8793
s 8794
+ 8795 1
= 8796 403
imp 8797 89
all 8798
imp 8799 89
+ 408 8794
= 142 8801
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
imp 8800 8806
imp 8807 89
imp 328 8808
imp 1180 8809
all 8810
all 8811
imp 8812 1367
imp 8813 89
imp 8814 89
imp 393 8815
imp 8816 89
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 8823 4058
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
= 378 7681
imp 8829 89
all 8830
imp 8831 89
* 7681 1
= 8833 5
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
imp 2454 8838
imp 8832 8839
imp 8840 89
imp 8828 8841
imp 8842 89
imp 8843 89
imp 4056 8844
imp 8845 89
imp 8846 89
imp 8792 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 8786 8852
imp 8786 89
imp 8854 1415
imp 8855 89
imp 8853 8856
imp 8857 89
imp 8858 89
imp 8775 8859
imp 8860 89
imp 8861 89
all 8862
imp 8863 89
imp 8864 3170
imp 8740 8865
imp 8734 8866
imp 8728 8867
imp 8616 8868
* 3496 17
+ 8870 1
= 8871 3534
imp 8872 89
all 8873
imp 8874 89
+ 7689 1
* 3496 183
= 8876 8877
imp 8878 89
all 8879
imp 8880 89
= 184 8369
imp 8882 89
all 8883
imp 8884 89
imp 8885 3350
all 8886
all 8887
s 7857
* 8889 5
s 8890
= 752 8891
imp 8892 89
all 8893
imp 8894 89
* 1 8891
+ 8896 127
= 17 8897
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
imp 8895 8902
imp 8903 89
imp 8904 89
imp 8888 8905
imp 8906 89
imp 8907 89
imp 393 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
= 59 7857
imp 8917 89
all 8918
imp 8919 89
= 1 7681
imp 1686 8921
imp 8920 8922
all 8923
imp 8924 89
imp 8832 8925
imp 8926 89
+ 7857 1
= 8928 51
imp 8929 89
all 8930
imp 8931 89
imp 8932 1233
v n22
* 5 8934
s 8935
+ 8936 1
= 8937 403
imp 8938 89
all 8939
imp 8940 89
+ 408 8935
= 142 8942
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
imp 8941 8947
imp 8948 89
imp 328 8949
imp 1180 8950
all 8951
all 8952
imp 8953 1367
imp 8954 89
imp 8955 89
imp 393 8956
imp 8957 89
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
imp 8964 4058
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
= 378 7857
imp 8970 89
all 8971
imp 8972 89
* 7857 1
= 8974 5
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 2454 8979
imp 8973 8980
imp 8981 89
imp 8969 8982
imp 8983 89
imp 8984 89
imp 4056 8985
imp 8986 89
imp 8987 89
imp 8933 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 8927 8993
imp 8927 89
imp 8995 1415
imp 8996 89
imp 8994 8997
imp 8998 89
imp 8999 89
imp 8916 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
imp 9005 2585
imp 8881 9006
imp 8875 9007
imp 3500 9008
imp 8786 9009
all 9010
* 7681 17
+ 9012 1
= 9013 127
imp 9014 89
all 9015
imp 9016 89
* 7681 183
= 752 9018
imp 9019 89
all 9020
imp 9021 89
= 59 8280
imp 9023 89
all 9024
imp 9025 89
= 1 7857
imp 1686 9027
imp 9026 9028
all 9029
imp 9030 89
imp 8973 9031
imp 9032 89
+ 8280 1
= 9034 51
imp 9035 89
all 9036
imp 9037 89
imp 9038 1233
v n23
* 5 9040
s 9041
+ 9042 1
= 9043 403
imp 9044 89
all 9045
imp 9046 89
+ 408 9041
= 142 9048
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
imp 9047 9053
imp 9054 89
imp 328 9055
imp 1180 9056
all 9057
all 9058
imp 9059 1367
imp 9060 89
imp 9061 89
imp 393 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 9070 4058
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
= 378 8280
imp 9076 89
all 9077
imp 9078 89
* 8280 1
= 9080 5
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
imp 2454 9085
imp 9079 9086
imp 9087 89
imp 9075 9088
imp 9089 89
imp 9090 89
imp 4056 9091
imp 9092 89
imp 9093 89
imp 9039 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
imp 9033 9099
imp 9033 89
imp 9101 1415
imp 9102 89
imp 9100 9103
imp 9104 89
imp 9105 89
imp 3583 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
imp 9111 2585
imp 9022 9112
imp 9017 9113
imp 7685 9114
imp 8927 9115
all 9116
all 9117
spec 5040 2282 5748
spec 9118 1511 9119
spec 9011 377 9120
spec 8869 127 9121
mp 8359 9122 5748
= 8274 377
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
= 8360 5
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
= 7 3534
imp 9134 89
all 9135
imp 9136 89
imp 9133 9137
spec 257 2282 5748
spec 9138 377 9139
= 2282 377
= 8 3534
imp 9142 89
all 9143
imp 9144 89
= 3505 1
imp 9145 9146
imp 9132 9147
spec 229 2282 5748
spec 9148 377 9149
mp 9127 9150 5748
mp 8319 5748 5748
intro 9152
intro 9153
mp 8358 5748 9154
intro 9155
dne 9156
mp 8319 9151 9157
mp 9141 5748 9158
intro 9159
mp 9128 9140 9160
mp 8724 9123 9161
+ 3505 3505
+ 9163 1
= 9164 2282
imp 9165 89
all 9166
imp 9167 89
= 8716 9163
imp 9169 89
all 9170
imp 9171 89
+ 3534 3534
= 8730 9173
imp 9174 89
all 9175
imp 9176 89
+ 9173 1
= 9178 5
imp 9179 89
all 9180
imp 9181 89
= 8730 5
imp 9183 89
all 9184
imp 9185 89
imp 9182 9186
imp 9177 9187
* 3496 377
+ 9189 1
= 9190 17
imp 9191 89
all 9192
imp 9193 89
= 9190 5
imp 9195 89
all 9196
imp 9197 89
imp 123 9198
imp 9194 9199
all 9200
+ 2282 2282
* 2282 377
spec 140 9203 5748
spec 9201 9202 9204
spec 9188 1511 9205
= 9203 9202
= 8715 1
imp 9208 9186
spec 125 9203 5748
spec 9209 9202 9210
* 2282 5983
* 3505 5983
= 9213 1
* 2282 51
+ 9215 9215
* 3505 51
+ 9217 9217
= 9218 1
+ 2282 9215
+ 3505 9217
= 9221 8274
spec 53 2282 5748
refl 9220
law 9224
subst 9222 9215 2282 9223 9225
+ 1 9217
= 9218 9227
refl 9216
law 9229
subst 9228 9215 2282 9223 9230
subst 9219 9220 9202 9226 9231
* 3505 246
+ 9217 8320
= 9233 9234
* 3534 8
* 3534 5
+ 9237 8413
= 9236 9238
all 9239
spec 74 2282 5748
spec 9240 51 9241
spec 9235 51 9242
subst 9214 9216 9202 9232 9243
= 8715 8320
refl 9203
law 9246
subst 9245 377 5983 6033 9247
subst 9208 9212 9202 9244 9248
mp 9207 9211 9249
mp 9172 9206 9250
+ 1511 1249
+ 9252 1
= 9253 2282
imp 9254 89
all 9255
imp 9256 89
= 9164 9252
imp 9258 89
all 9259
imp 9260 89
= 9178 5064
imp 9262 89
all 9263
imp 9264 89
+ 5064 1
= 9266 5
imp 9267 89
all 9268
imp 9269 89
imp 9270 9182
imp 9265 9271
+ 3496 3496
+ 9273 1
= 9274 17
imp 9275 89
all 9276
imp 9277 89
= 9274 5
imp 9279 89
all 9280
imp 9281 89
imp 123 9282
imp 9278 9283
all 9284
spec 140 9202 5748
spec 9285 5206 9286
spec 9272 1511 9287
= 8274 1249
imp 9289 89
all 9290
imp 9291 89
= 8274 1511
imp 9293 89
all 9294
imp 9295 89
= 8360 2282
imp 9297 89
all 9298
imp 9299 89
+ 2282 5
= 9178 9301
imp 9302 89
all 9303
imp 9304 89
imp 9132 9305
imp 9300 9306
= 8617 3505
imp 9308 89
all 9309
imp 9310 89
+ 3496 17
+ 9312 1
+ 3505 5
= 9313 9314
imp 9315 89
all 9316
imp 9317 89
imp 123 9318
imp 9311 9319
all 9320
= 8787 127
imp 9322 89
all 9323
imp 9324 89
+ 7681 17
+ 9326 1
= 9327 150
imp 9328 89
all 9329
imp 9330 89
imp 123 9331
imp 9325 9332
all 9333
all 9334
spec 159 2282 5748
spec 9335 1249 9336
spec 9321 2282 9337
spec 9307 810 9338
mp 9296 9339 5748
mp 9292 9340 5748
mp 9261 9288 9341
= 5206 1511
= 9252 1
imp 9344 9270
spec 125 5206 5748
spec 9345 1511 9346
mp 9343 9347 5748
mp 9257 9342 9348
mp 9168 9251 9349
mp 8720 9162 9350
= 8735 5
imp 9352 89
all 9353
imp 9354 89
* 5257 2282
* 2282 5257
* 5257 3505
= 9358 1
+ 2282 9202
= 1 8710
= 8710 1
* 2282 6955
* 3505 6955
= 9364 1
+ 9215 9212
+ 9217 9213
= 9367 1
+ 2282 9212
+ 3505 9213
= 9370 8274
refl 9369
law 9372
subst 9371 9212 9202 9244 9373
+ 1 9213
= 9367 9375
refl 9366
law 9377
subst 9376 9215 2282 9223 9378
subst 9368 9369 9360 9374 9379
spec 9235 5983 9242
subst 9365 9366 9360 9380 9381
= 8710 8320
refl 9357
law 9384
subst 9383 5257 6955 7074 9385
subst 9362 9363 9360 9382 9386
subst 9361 9357 9360 9387 9385
* 6955 2282
* 6955 3505
= 9390 1
* 51 2282
* 5983 2282
+ 9392 9393
* 51 3505
* 5983 3505
+ 9395 9396
= 9397 1
+ 2282 9393
+ 3505 9396
= 9400 8274
= 9396 1
+ 9392 9392
+ 9395 9395
= 9404 1
+ 2282 9392
+ 3505 9395
= 9407 8274
spec 56 2282 5748
refl 9406
law 9410
subst 9408 9392 2282 9409 9411
+ 1 9395
= 9404 9413
refl 9403
law 9415
subst 9414 9392 2282 9409 9416
subst 9405 9406 9202 9412 9417
spec 6007 2282 6014
subst 9402 9403 9202 9418 9419
refl 9399
law 9421
subst 9401 9393 9202 9420 9422
+ 1 9396
= 9397 9424
refl 9394
law 9426
subst 9425 9392 2282 9409 9427
subst 9398 9399 9360 9423 9428
spec 7124 2282 7125
subst 9391 9394 9360 9429 9430
* 1 3505
= 9358 9432
refl 9356
law 9434
subst 9433 5257 6955 7074 9435
subst 9359 9389 9360 9431 9436
subst 9359 9360 9357 9388 9437
subst 9355 9356 9357 9438 5748
mp 8714 9351 9439
= 7846 7691
imp 9441 89
all 9442
imp 9443 89
+ 7696 810
= 17 9445
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
imp 9444 9450
imp 9451 89
imp 9452 89
imp 7688 9453
imp 9454 89
imp 9455 89
imp 393 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 8364 1509
imp 8475 1509
imp 3654 8385
all 9467
all 9468
imp 9469 4178
imp 9470 89
imp 9471 89
imp 393 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
= 64 777
imp 9481 89
imp 9480 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
imp 8475 89
imp 9488 8418
imp 8411 9489
imp 9490 89
imp 9487 9491
imp 9492 89
imp 9493 89
imp 9466 9494
imp 9495 89
imp 9496 89
imp 9465 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
imp 8359 9502
imp 8434 1350
imp 9504 89
imp 9503 9505
imp 9506 89
imp 9507 89
imp 9464 9508
imp 9509 89
spec 8706 673 5748
mp 9464 5748 5748
mp 9507 9512 5748
intro 9513
mp 9510 9511 9514
intro 9515
mp 8708 9440 9516
= 142 1
+ 5 127
= 9519 1
+ 680 5
+ 9521 17
+ 777 17
+ 9523 127
= 9524 1
+ 17 680
+ 5 9526
= 1 8580
+ 5 17
+ 680 9529
+ 17 127
+ 777 9531
= 9532 1
+ 680 17
+ 5 9534
+ 17 5054
= 9536 25
+ 1 777
= 6697 9538
spec 15 680 5748
spec 9539 17 9540
refl 9535
law 9542
subst 9537 9534 9526 9541 9543
+ 777 25
+ 17 6697
= 9545 9546
+ 810 8
+ 5 6800
= 9548 9549
all 9550
spec 34 680 5748
spec 9551 5 9552
spec 9547 17 9553
subst 9533 9535 9527 9544 9554
= 8580 6697
= 128 4652
spec 15 17 5748
spec 9557 5 9558
refl 8579
law 9560
subst 9556 18 9529 9559 9561
subst 8581 9530 9527 9555 9562
subst 9528 8579 9527 9563 9561
+ 5 680
+ 9565 17
+ 17 777
+ 9567 127
= 9568 1
+ 9567 1
= 9570 9546
+ 127 8
= 174 9572
all 9573
spec 23 5 5748
spec 9574 680 9575
spec 9571 17 9576
subst 9569 9535 9527 9544 9577
= 9524 4652
spec 9539 5 9540
refl 9522
law 9581
subst 9579 9521 9565 9580 9582
subst 9525 9566 9527 9578 9583
subst 9525 9527 8579 9564 9584
= 9519 4652
imp 8364 1233
imp 1180 8385
all 9588
all 9589
imp 9590 1367
imp 9591 89
imp 9592 89
imp 393 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
imp 9601 2479
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 2274 8418
imp 8411 9607
imp 9608 89
imp 9606 9609
imp 9610 89
imp 9611 89
imp 2477 9612
imp 9613 89
imp 9614 89
imp 9587 9615
imp 9616 89
imp 9617 89
all 9618
imp 9619 89
imp 8359 9620
imp 8434 1415
imp 9622 89
imp 9621 9623
imp 9624 89
imp 8364 5536
imp 2862 5536
imp 3538 8385
all 9628
all 9629
= 752 3544
imp 9631 89
all 9632
imp 9633 89
+ 3549 127
= 17 9635
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
imp 9634 9640
imp 9641 89
imp 9642 89
imp 9630 9643
imp 9644 89
imp 9645 89
imp 393 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
imp 9654 2865
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 2871 8418
imp 8411 9660
imp 9661 89
imp 9659 9662
imp 9663 89
imp 9664 89
imp 9627 9665
imp 9666 89
imp 9667 89
imp 9626 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 8359 9673
imp 8434 8475
imp 9675 89
imp 9674 9676
imp 9677 89
imp 8621 1233
imp 8441 1233
imp 1180 8640
all 9681
all 9682
imp 9683 1367
imp 9684 89
imp 9685 89
imp 393 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 9694 8445
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 8451 8682
imp 8676 9700
imp 9701 89
imp 9699 9702
imp 9703 89
imp 9704 89
imp 9680 9705
imp 9706 89
imp 9707 89
imp 9679 9708
imp 9709 89
imp 9710 89
all 9711
imp 9712 89
imp 8616 9713
imp 8698 1415
imp 9715 89
imp 9714 9716
imp 9717 89
imp 8621 2862
imp 5693 2862
imp 3500 8640
all 9721
all 9722
= 752 3508
imp 9724 89
all 9725
imp 9726 89
+ 3513 127
= 17 9728
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
imp 9727 9733
imp 9734 89
imp 9735 89
imp 9723 9736
imp 9737 89
imp 9738 89
imp 393 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 9747 5696
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
imp 5702 8682
imp 8676 9753
imp 9754 89
imp 9752 9755
imp 9756 89
imp 9757 89
imp 9720 9758
imp 9759 89
imp 9760 89
imp 9719 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 8616 9766
imp 8698 5536
imp 9768 89
imp 9767 9769
imp 9770 89
imp 8621 1415
imp 1011 8640
all 9773
all 9774
imp 9775 1046
imp 9776 89
imp 9777 89
imp 393 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
imp 9786 2639
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
imp 2645 8682
imp 8676 9792
imp 9793 89
imp 9791 9794
imp 9795 89
imp 9796 89
imp 5665 9797
imp 9798 89
imp 9799 89
imp 9772 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 8616 9805
imp 8698 206
imp 9807 89
imp 9806 9808
imp 9809 89
= 5 6697
imp 9810 9811
imp 9771 9812
imp 9718 9813
imp 8791 1350
= 8443 0
imp 9816 1350
imp 1292 8809
all 9818
all 9819
imp 9820 1312
imp 9821 89
imp 9822 89
imp 393 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
* 2282 777
= 64 9832
imp 9833 89
imp 9831 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
imp 9816 89
imp 9840 8838
imp 8832 9841
imp 9842 89
imp 9839 9843
imp 9844 89
imp 9845 89
imp 9817 9846
imp 9847 89
imp 9848 89
imp 9815 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
imp 8786 9854
imp 8854 1233
imp 9856 89
imp 9855 9857
imp 9858 89
= 1511 0
imp 9860 1233
= 64 2282
imp 9862 89
imp 8823 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 9860 89
imp 9869 8838
imp 8832 9870
imp 9871 89
imp 9868 9872
imp 9873 89
imp 9874 89
imp 9861 9875
imp 9876 89
imp 9877 89
imp 8792 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 8786 9883
imp 9884 8856
imp 9885 89
imp 8791 1415
imp 8475 1415
imp 1011 8809
all 9889
all 9890
imp 9891 1046
imp 9892 89
imp 9893 89
imp 393 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
imp 9902 9482
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 9488 8838
imp 8832 9908
imp 9909 89
imp 9907 9910
imp 9911 89
imp 9912 89
imp 9888 9913
imp 9914 89
imp 9915 89
imp 9887 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
imp 8786 9921
imp 8854 206
imp 9923 89
imp 9922 9924
imp 9925 89
imp 9926 2530
imp 9886 9927
imp 9859 9928
all 9929
imp 8932 1350
= 9832 0
imp 9932 1350
imp 1292 8950
all 9934
all 9935
imp 9936 1312
imp 9937 89
imp 9938 89
imp 393 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
* 3505 810
= 64 9948
imp 9949 89
imp 9947 9950
imp 9951 89
imp 9952 89
all 9953
imp 9954 89
imp 9932 89
imp 9956 8979
imp 8973 9957
imp 9958 89
imp 9955 9959
imp 9960 89
imp 9961 89
imp 9933 9962
imp 9963 89
imp 9964 89
imp 9931 9965
imp 9966 89
imp 9967 89
all 9968
imp 9969 89
imp 8927 9970
imp 8995 1233
imp 9972 89
imp 9971 9973
imp 9974 89
= 2282 0
imp 9976 1233
= 64 3505
imp 9978 89
imp 8964 9979
imp 9980 89
imp 9981 89
all 9982
imp 9983 89
imp 9976 89
imp 9985 8979
imp 8973 9986
imp 9987 89
imp 9984 9988
imp 9989 89
imp 9990 89
imp 9977 9991
imp 9992 89
imp 9993 89
imp 8933 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
imp 8927 9999
imp 10000 8997
imp 10001 89
imp 8932 1415
imp 5536 1415
imp 1011 8950
all 10005
all 10006
imp 10007 1046
imp 10008 89
imp 10009 89
imp 393 10010
imp 10011 89
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
all 10016
imp 10017 89
imp 10018 5539
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 5545 8979
imp 8973 10024
imp 10025 89
imp 10023 10026
imp 10027 89
imp 10028 89
imp 10004 10029
imp 10030 89
imp 10031 89
imp 10003 10032
imp 10033 89
imp 10034 89
all 10035
imp 10036 89
imp 8927 10037
imp 8995 206
imp 10039 89
imp 10038 10040
imp 10041 89
imp 10042 2530
imp 10002 10043
imp 9975 10044
all 10045
all 10046
imp 9038 1350
* 3505 142
= 10049 0
imp 10050 1350
imp 1292 9056
all 10052
all 10053
imp 10054 1312
imp 10055 89
imp 10056 89
imp 393 10057
imp 10058 89
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
* 3534 261
= 64 10066
imp 10067 89
imp 10065 10068
imp 10069 89
imp 10070 89
all 10071
imp 10072 89
imp 10050 89
imp 10074 9085
imp 9079 10075
imp 10076 89
imp 10073 10077
imp 10078 89
imp 10079 89
imp 10051 10080
imp 10081 89
imp 10082 89
imp 10048 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
imp 9033 10088
imp 9101 1233
imp 10090 89
imp 10089 10091
imp 10092 89
= 3505 0
imp 10094 1233
= 64 3534
imp 10096 89
imp 9070 10097
imp 10098 89
imp 10099 89
all 10100
imp 10101 89
imp 10094 89
imp 10103 9085
imp 9079 10104
imp 10105 89
imp 10102 10106
imp 10107 89
imp 10108 89
imp 10095 10109
imp 10110 89
imp 10111 89
imp 9039 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
imp 9033 10117
imp 10118 9103
imp 10119 89
imp 9038 1415
imp 1011 9056
all 10122
all 10123
imp 10124 1046
imp 10125 89
imp 10126 89
imp 393 10127
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
imp 10135 1588
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
imp 1553 9085
imp 9079 10141
imp 10142 89
imp 10140 10143
imp 10144 89
imp 10145 89
imp 1572 10146
imp 10147 89
imp 10148 89
imp 10121 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
imp 9033 10154
imp 9101 206
imp 10156 89
imp 10155 10157
imp 10158 89
imp 10159 2530
imp 10120 10160
imp 10093 10161
all 10162
all 10163
all 10164
imp 207 10165
imp 2871 10166
= 59 8369
imp 10168 89
all 10169
imp 10170 89
= 1 8280
imp 1686 10172
imp 10171 10173
all 10174
imp 10175 89
imp 9079 10176
imp 10177 89
+ 8369 1
= 10179 51
imp 10180 89
all 10181
imp 10182 89
imp 10183 1350
v n24
* 5 10185
s 10186
+ 10187 1
= 10188 403
imp 10189 89
all 10190
imp 10191 89
+ 408 10186
= 142 10193
imp 10194 89
all 10195
imp 10196 89
imp 10197 89
imp 10192 10198
imp 10199 89
imp 328 10200
imp 1292 10201
all 10202
all 10203
imp 10204 1312
imp 10205 89
imp 10206 89
imp 393 10207
imp 10208 89
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
all 10213
imp 10214 89
imp 10215 2457
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
= 378 8369
imp 10221 89
all 10222
imp 10223 89
* 8369 1
= 10225 5
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
imp 2425 10230
imp 10224 10231
imp 10232 89
imp 10220 10233
imp 10234 89
imp 10235 89
imp 2455 10236
imp 10237 89
imp 10238 89
imp 10184 10239
imp 10240 89
imp 10241 89
all 10242
imp 10243 89
imp 10178 10244
imp 10178 89
imp 10246 1233
imp 10247 89
imp 10245 10248
imp 10249 89
imp 10183 1233
imp 1180 10201
all 10252
all 10253
imp 10254 1367
imp 10255 89
imp 10256 89
imp 393 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
imp 10265 2479
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 2274 10230
imp 10224 10271
imp 10272 89
imp 10270 10273
imp 10274 89
imp 10275 89
imp 2477 10276
imp 10277 89
imp 10278 89
imp 10251 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
imp 10178 10284
imp 10246 1415
imp 10286 89
imp 10285 10287
imp 10288 89
imp 10183 1415
imp 1011 10201
all 10291
all 10292
imp 10293 1046
imp 10294 89
imp 10295 89
imp 393 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 10304 1588
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 1553 10230
imp 10224 10310
imp 10311 89
imp 10309 10312
imp 10313 89
imp 10314 89
imp 1572 10315
imp 10316 89
imp 10317 89
imp 10290 10318
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
imp 10178 10323
imp 10246 206
imp 10325 89
imp 10324 10326
imp 10327 89
imp 10328 2530
imp 10289 10329
imp 10250 10330
all 10331
all 10332
all 10333
imp 207 10334
imp 2454 10335
all 10336
spec 2579 2282 5748
spec 10337 777 10338
spec 10167 142 10339
= 0 777
= 246 810
imp 10342 89
all 10343
imp 10344 89
spec 5755 777 5756
= 8709 1511
imp 10347 89
all 10348
imp 10349 89
imp 10350 5536
+ 3534 127
= 10352 3496
= 184 8624
imp 10354 89
all 10355
imp 10356 89
imp 10357 3350
all 10358
all 10359
s 8280
* 10361 5
s 10362
= 3504 10363
imp 10364 89
all 10365
imp 10366 89
* 1 10363
+ 10368 261
= 17 10369
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
imp 10367 10374
imp 10375 89
imp 10376 89
imp 10360 10377
imp 10378 89
imp 10379 89
imp 393 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
= 260 8891
imp 10389 89
all 10390
imp 10391 89
+ 8896 142
= 17 10393
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
imp 10392 10398
imp 10399 89
imp 10400 89
imp 8888 10401
imp 10402 89
imp 10403 89
imp 393 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
all 10410
imp 10411 89
* 59 2282
= 10413 17
imp 10414 89
imp 3583 10415
imp 10416 89
imp 10417 89
imp 10412 10418
imp 10419 89
imp 10420 89
imp 10388 10421
imp 10422 89
imp 10423 89
imp 10353 10424
imp 10425 89
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
imp 8479 10438
imp 10439 89
imp 10351 10440
imp 10441 89
= 8033 3505
imp 10443 89
all 10444
imp 10445 89
= 8735 2282
imp 10447 89
all 10448
imp 10449 89
imp 10450 206
+ 3496 127
= 10452 7681
= 184 8793
imp 10454 89
all 10455
imp 10456 89
imp 10457 3350
all 10458
all 10459
s 8369
* 10461 5
s 10462
= 3504 10463
imp 10464 89
all 10465
imp 10466 89
* 1 10463
+ 10468 261
= 17 10469
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
imp 10467 10474
imp 10475 89
imp 10476 89
imp 10460 10477
imp 10478 89
imp 10479 89
imp 393 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
= 260 10363
imp 10489 89
all 10490
imp 10491 89
+ 10368 142
= 17 10493
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
imp 10492 10498
imp 10499 89
imp 10500 89
imp 10360 10501
imp 10502 89
imp 10503 89
imp 393 10504
imp 10505 89
imp 10506 89
all 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
imp 10512 3708
imp 10513 89
imp 10514 89
imp 10488 10515
imp 10516 89
imp 10517 89
imp 10453 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
imp 10446 10532
imp 10533 89
imp 10451 10534
imp 10535 89
imp 10536 441
imp 10446 10537
= 25 3534
imp 10539 89
all 10540
imp 10541 89
= 8876 17
imp 10543 89
all 10544
imp 10545 89
imp 10546 206
= 3614 7857
= 184 8934
imp 10549 89
all 10550
imp 10551 89
imp 10552 3350
all 10553
all 10554
s 8624
* 10556 5
s 10557
= 3504 10558
imp 10559 89
all 10560
imp 10561 89
* 1 10558
+ 10563 261
= 17 10564
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
imp 10562 10569
imp 10570 89
imp 10571 89
imp 10555 10572
imp 10573 89
imp 10574 89
imp 393 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 10583 3711
imp 10584 89
imp 10585 89
imp 10548 10586
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
all 10592
imp 10593 89
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
imp 10542 10600
imp 10601 89
imp 10547 10602
imp 10603 89
imp 10604 441
imp 10542 10605
all 10606
spec 3736 1511 5748
spec 10607 1249 10608
spec 10538 777 10609
mp 8479 10610 5748
mp 10442 10611 5748
mp 10345 10346 10612
refl 777
law 10614
subst 7742 777 0 5748 10615
mp 10341 10613 10616
intro 10617
mp 5545 10340 10618
= 0 142
= 246 261
imp 10621 89
all 10622
imp 10623 89
spec 5755 142 5756
= 3484 3544
imp 10626 89
all 10627
imp 10628 89
+ 3549 680
= 17 10630
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
imp 10629 10635
imp 10636 89
imp 10637 89
imp 3541 10638
imp 10639 89
imp 10640 89
imp 393 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
imp 3503 9736
imp 10650 89
imp 10651 89
imp 393 10652
imp 10653 89
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
imp 10660 441
spec 3466 810 5748
spec 10661 142 10662
mp 10649 10663 5748
mp 10624 10625 10664
refl 142
law 10666
subst 2629 142 0 5748 10667
mp 10620 10665 10668
intro 10669
mp 1553 10619 10670
spec 10047 1 10671
spec 9930 680 10672
spec 9814 5 10673
mp 8438 10674 5748
mp 9678 10675 5748
mp 9625 10676 5748
refl 42
law 10678
subst 9586 1 9521 10677 10679
subst 9520 9522 8579 9585 10680
imp 8364 1350
imp 1292 8385
all 10683
all 10684
imp 10685 1312
imp 10686 89
imp 10687 89
imp 393 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 10696 2639
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
imp 2645 8418
imp 8411 10702
imp 10703 89
imp 10701 10704
imp 10705 89
imp 10706 89
imp 2637 10707
imp 10708 89
imp 10709 89
imp 10682 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
imp 8359 10715
imp 8434 1233
imp 10717 89
imp 10716 10718
imp 10719 89
* 8366 673
= 10721 0
imp 10722 1509
* 8400 680
= 64 10724
imp 10725 89
imp 9480 10726
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
imp 10722 89
imp 10732 8418
imp 8411 10733
imp 10734 89
imp 10731 10735
imp 10736 89
imp 10737 89
imp 10723 10738
imp 10739 89
imp 10740 89
imp 9465 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 8359 10746
imp 10747 9505
imp 10748 89
= 10724 0
imp 10750 2273
* 8443 777
= 64 10752
imp 10753 89
imp 8667 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
imp 10750 89
imp 10760 8682
imp 8676 10761
imp 10762 89
imp 10759 10763
imp 10764 89
imp 10765 89
imp 10751 10766
imp 10767 89
imp 10768 89
imp 8622 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
imp 8616 10774
imp 10775 8700
imp 10776 89
imp 9786 9482
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 9488 8682
imp 8676 10783
imp 10784 89
imp 10782 10785
imp 10786 89
imp 10787 89
imp 9888 10788
imp 10789 89
imp 10790 89
imp 9772 10791
imp 10792 89
imp 10793 89
all 10794
imp 10795 89
imp 8616 10796
imp 10797 9808
imp 10798 89
= 142 8
imp 10799 10800
imp 9718 10801
imp 10777 10802
imp 8791 2636
= 10752 0
imp 10805 2636
imp 3841 8809
all 10807
all 10808
= 752 3847
imp 10810 89
all 10811
imp 10812 89
+ 3852 127
= 17 10814
imp 10815 89
all 10816
imp 10817 89
imp 10818 89
imp 10813 10819
imp 10820 89
imp 10821 89
imp 10809 10822
imp 10823 89
imp 10824 89
imp 393 10825
imp 10826 89
imp 10827 89
all 10828
imp 10829 89
imp 10830 89
all 10831
imp 10832 89
* 9832 810
= 64 10834
imp 10835 89
imp 10833 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
imp 10805 89
imp 10842 8838
imp 8832 10843
imp 10844 89
imp 10841 10845
imp 10846 89
imp 10847 89
imp 10806 10848
imp 10849 89
imp 10850 89
imp 10804 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
imp 8786 10856
imp 8854 2273
imp 10858 89
imp 10857 10859
imp 10860 89
imp 9816 1233
imp 8823 9834
imp 10863 89
imp 10864 89
all 10865
imp 10866 89
imp 10867 9843
imp 10868 89
imp 10869 89
imp 10862 10870
imp 10871 89
imp 10872 89
imp 8792 10873
imp 10874 89
imp 10875 89
all 10876
imp 10877 89
imp 8786 10878
imp 10879 8856
imp 10880 89
imp 9902 5539
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
imp 5545 8838
imp 8832 10887
imp 10888 89
imp 10886 10889
imp 10890 89
imp 10891 89
imp 10004 10892
imp 10893 89
imp 10894 89
imp 9887 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
imp 8786 10900
imp 10901 9924
imp 10902 89
= 261 8
imp 10903 10904
imp 10881 10905
imp 10861 10906
all 10907
= 10834 0
imp 10909 1350
* 9948 1249
= 64 10911
imp 10912 89
imp 9947 10913
imp 10914 89
imp 10915 89
all 10916
imp 10917 89
imp 10909 89
imp 10919 8979
imp 8973 10920
imp 10921 89
imp 10918 10922
imp 10923 89
imp 10924 89
imp 10910 10925
imp 10926 89
imp 10927 89
imp 9931 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
imp 8927 10933
imp 10934 9973
imp 10935 89
imp 9932 1233
imp 8964 9950
imp 10938 89
imp 10939 89
all 10940
imp 10941 89
imp 10942 9959
imp 10943 89
imp 10944 89
imp 10937 10945
imp 10946 89
imp 10947 89
imp 8933 10948
imp 10949 89
imp 10950 89
all 10951
imp 10952 89
imp 8927 10953
imp 10954 8997
imp 10955 89
imp 2862 1415
imp 10018 2865
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
imp 2871 8979
imp 8973 10963
imp 10964 89
imp 10962 10965
imp 10966 89
imp 10967 89
imp 10957 10968
imp 10969 89
imp 10970 89
imp 10003 10971
imp 10972 89
imp 10973 89
all 10974
imp 10975 89
imp 8927 10976
imp 10977 10040
imp 10978 89
imp 10979 2530
imp 10956 10980
imp 10936 10981
all 10982
all 10983
* 777 142
= 10985 0
imp 10986 89
* 9948 142
= 10988 0
imp 10989 1350
* 3534 1249
* 10991 261
= 64 10992
imp 10993 89
imp 10065 10994
imp 10995 89
imp 10996 89
all 10997
imp 10998 89
imp 10989 89
imp 11000 9085
imp 9079 11001
imp 11002 89
imp 10999 11003
imp 11004 89
imp 11005 89
imp 10990 11006
imp 11007 89
imp 11008 89
imp 10048 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
imp 9033 11014
imp 11015 10091
imp 11016 89
= 9948 0
imp 11018 1233
= 64 10991
imp 11020 89
imp 9070 11021
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
imp 11018 89
imp 11027 9085
imp 9079 11028
imp 11029 89
imp 11026 11030
imp 11031 89
imp 11032 89
imp 11019 11033
imp 11034 89
imp 11035 89
imp 9039 11036
imp 11037 89
imp 11038 89
all 11039
imp 11040 89
imp 9033 11041
imp 11042 9103
imp 11043 89
imp 11044 10160
imp 11017 11045
all 11046
all 11047
all 11048
imp 207 11049
imp 8412 11050
spec 10337 10985 10338
spec 11051 261 11052
= 0 10985
= 246 8366
imp 11055 89
all 11056
imp 11057 89
spec 5755 10985 5756
= 246 1249
imp 11060 89
all 11061
imp 11062 89
* 1249 5
= 246 11064
imp 11065 89
all 11066
imp 11067 89
imp 441 11068
imp 11063 11069
spec 448 777 5748
spec 11070 142 11071
mp 10345 11072 10612
mp 10624 11073 10664
mp 11058 11059 11074
= 1 8366
refl 10985
law 11077
subst 11076 10985 0 5748 11078
mp 11054 11075 11079
intro 11080
mp 10987 11053 11081
= 0 261
= 246 673
imp 11084 89
all 11085
imp 11086 89
spec 5755 261 5756
= 7670 3508
imp 11089 89
all 11090
imp 11091 89
+ 3513 777
= 17 11093
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
imp 11092 11098
imp 11099 89
imp 11100 89
imp 3503 11101
imp 11102 89
imp 11103 89
imp 393 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
= 752 7691
imp 11113 89
all 11114
imp 11115 89
+ 7696 127
= 17 11117
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
imp 11116 11122
imp 11123 89
imp 11124 89
imp 7688 11125
imp 11126 89
imp 11127 89
imp 393 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 11136 441
spec 3466 1249 5748
spec 11137 261 11138
mp 11112 11139 5748
mp 11087 11088 11140
refl 261
law 11142
subst 2547 261 0 5748 11143
mp 11083 11141 11144
intro 11145
mp 2274 11082 11146
spec 10984 127 11147
spec 10908 1 11148
spec 10803 17 11149
* 10985 261
= 1 10721
+ 3534 3496
= 184 11153
imp 11154 89
all 11155
imp 11156 89
imp 11157 3350
all 11158
all 11159
+ 2282 3505
s 11161
* 11162 5
s 11163
= 7846 11164
imp 11165 89
all 11166
imp 11167 89
* 1 11164
+ 11169 810
= 17 11170
imp 11171 89
all 11172
imp 11173 89
imp 11174 89
imp 11168 11175
imp 11176 89
imp 11177 89
imp 11160 11178
imp 11179 89
imp 11180 89
imp 393 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
+ 1249 1511
s 11190
+ 11191 1
= 11192 1511
imp 11193 89
all 11194
imp 11195 89
imp 11196 5536
= 7925 11190
imp 11198 89
all 11199
imp 11200 89
+ 3505 3534
= 10352 11202
+ 8280 8369
= 184 11204
imp 11205 89
all 11206
imp 11207 89
imp 11208 3350
all 11209
all 11210
+ 7681 7857
s 11212
* 11213 5
s 11214
= 3504 11215
imp 11216 89
all 11217
imp 11218 89
* 1 11215
+ 11220 261
= 17 11221
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
imp 11219 11226
imp 11227 89
imp 11228 89
imp 11211 11229
imp 11230 89
imp 11231 89
imp 393 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 11240 10421
imp 11241 89
imp 11242 89
imp 11203 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
all 11255
imp 11256 89
imp 11201 11257
imp 11258 89
imp 11197 11259
imp 11260 89
+ 1511 2282
s 11262
+ 11263 1
= 11264 2282
imp 11265 89
all 11266
imp 11267 89
imp 11268 2862
= 8033 11262
imp 11270 89
all 11271
imp 11272 89
= 10452 11153
+ 8369 8624
= 184 11275
imp 11276 89
all 11277
imp 11278 89
imp 11279 3350
all 11280
all 11281
+ 7857 8280
s 11283
* 11284 5
s 11285
= 3504 11286
imp 11287 89
all 11288
imp 11289 89
* 1 11286
+ 11291 261
= 17 11292
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
imp 11290 11297
imp 11298 89
imp 11299 89
imp 11282 11300
imp 11301 89
imp 11302 89
imp 393 11303
imp 11304 89
imp 11305 89
all 11306
imp 11307 89
imp 11308 89
all 11309
imp 11310 89
* 59 3505
= 11312 17
imp 11313 89
imp 3583 11314
imp 11315 89
imp 11316 89
imp 10512 11317
imp 11318 89
imp 11319 89
imp 11311 11320
imp 11321 89
imp 11322 89
imp 11274 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
imp 11273 11337
imp 11338 89
imp 11269 11339
imp 11340 89
+ 3496 7681
= 184 11342
imp 11343 89
all 11344
imp 11345 89
imp 11346 3350
all 11347
all 11348
s 11202
* 11350 5
s 11351
= 752 11352
imp 11353 89
all 11354
imp 11355 89
* 1 11352
+ 11357 127
= 17 11358
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
imp 11356 11363
imp 11364 89
imp 11365 89
imp 11349 11366
imp 11367 89
imp 11368 89
imp 393 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
imp 11374 89
all 11375
imp 11376 89
= 10721 1
imp 11377 11378
imp 9464 11379
imp 11112 11380
imp 11341 11381
+ 11162 1
= 11383 3505
imp 11384 89
all 11385
imp 11386 89
imp 11387 5693
= 8274 11161
imp 11389 89
all 11390
imp 11391 89
+ 7681 127
= 11393 11342
+ 8624 8793
= 184 11395
imp 11396 89
all 11397
imp 11398 89
imp 11399 3350
all 11400
all 11401
s 11204
* 11403 5
s 11404
= 3504 11405
imp 11406 89
all 11407
imp 11408 89
* 1 11405
+ 11410 261
= 17 11411
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 11409 11416
imp 11417 89
imp 11418 89
imp 11402 11419
imp 11420 89
imp 11421 89
imp 393 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
= 260 10463
imp 11431 89
all 11432
imp 11433 89
+ 10468 142
= 17 11435
imp 11436 89
all 11437
imp 11438 89
imp 11439 89
imp 11434 11440
imp 11441 89
imp 11442 89
imp 10460 11443
imp 11444 89
imp 11445 89
imp 393 11446
imp 11447 89
imp 11448 89
all 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
* 59 3534
= 11455 17
imp 11456 89
imp 3583 11457
imp 11458 89
imp 11459 89
imp 11454 11460
imp 11461 89
imp 11462 89
imp 11430 11463
imp 11464 89
imp 11465 89
imp 11394 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
imp 11392 11480
imp 11481 89
imp 11388 11482
imp 11483 89
= 260 7867
imp 11485 89
all 11486
imp 11487 89
+ 7872 142
= 17 11489
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
imp 11488 11494
imp 11495 89
imp 11496 89
imp 7864 11497
imp 11498 89
imp 11499 89
imp 393 11500
imp 11501 89
imp 11502 89
all 11503
imp 11504 89
imp 11505 89
all 11506
imp 11507 89
= 184 11212
imp 11509 89
all 11510
imp 11511 89
imp 11512 3350
all 11513
all 11514
s 11153
* 11516 5
s 11517
= 752 11518
imp 11519 89
all 11520
imp 11521 89
* 1 11518
+ 11523 127
= 17 11524
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
imp 11522 11529
imp 11530 89
imp 11531 89
imp 11515 11532
imp 11533 89
imp 11534 89
imp 393 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
all 11541
imp 11542 89
* 8400 5
= 11544 1
imp 11543 11545
imp 11508 11546
imp 9464 11547
imp 11484 11548
all 11549
+ 11350 1
= 11551 3534
imp 11552 89
all 11553
imp 11554 89
imp 11555 9860
= 8360 11202
imp 11557 89
all 11558
imp 11559 89
+ 7857 127
= 11561 11212
+ 8793 8934
= 184 11563
imp 11564 89
all 11565
imp 11566 89
imp 11567 3350
all 11568
all 11569
s 11275
* 11571 5
s 11572
= 3504 11573
imp 11574 89
all 11575
imp 11576 89
* 1 11573
+ 11578 261
= 17 11579
imp 11580 89
all 11581
imp 11582 89
imp 11583 89
imp 11577 11584
imp 11585 89
imp 11586 89
imp 11570 11587
imp 11588 89
imp 11589 89
imp 393 11590
imp 11591 89
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
= 260 10558
imp 11599 89
all 11600
imp 11601 89
+ 10563 142
= 17 11603
imp 11604 89
all 11605
imp 11606 89
imp 11607 89
imp 11602 11608
imp 11609 89
imp 11610 89
imp 10555 11611
imp 11612 89
imp 11613 89
imp 393 11614
imp 11615 89
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
all 11620
imp 11621 89
* 59 3496
= 11623 17
imp 11624 89
imp 3583 11625
imp 11626 89
imp 11627 89
imp 11622 11628
imp 11629 89
imp 11630 89
imp 11598 11631
imp 11632 89
imp 11633 89
imp 11562 11634
imp 11635 89
imp 11636 89
all 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
imp 11560 11648
imp 11649 89
imp 11556 11650
imp 11651 89
= 260 8750
imp 11653 89
all 11654
imp 11655 89
+ 8755 142
= 17 11657
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
imp 11656 11662
imp 11663 89
imp 11664 89
imp 8747 11665
imp 11666 89
imp 11667 89
imp 393 11668
imp 11669 89
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
= 184 11283
imp 11677 89
all 11678
imp 11679 89
imp 11680 3350
all 11681
all 11682
s 11342
* 11684 5
s 11685
= 752 11686
imp 11687 89
all 11688
imp 11689 89
* 1 11686
+ 11691 127
= 17 11692
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
imp 11690 11697
imp 11698 89
imp 11699 89
imp 11683 11700
imp 11701 89
imp 11702 89
imp 393 11703
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
all 11709
imp 11710 89
* 1511 17
* 11712 5
= 11713 1
imp 11711 11714
imp 11676 11715
imp 7892 11716
imp 11652 11717
all 11718
all 11719
+ 11516 1
= 11721 3496
imp 11722 89
all 11723
imp 11724 89
imp 11725 1350
= 8617 11153
imp 11727 89
all 11728
imp 11729 89
+ 8280 127
= 11731 11283
+ 8934 9040
= 184 11733
imp 11734 89
all 11735
imp 11736 89
imp 11737 3350
all 11738
all 11739
s 11395
* 11741 5
s 11742
= 3504 11743
imp 11744 89
all 11745
imp 11746 89
* 1 11743
+ 11748 261
= 17 11749
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
imp 11747 11754
imp 11755 89
imp 11756 89
imp 11740 11757
imp 11758 89
imp 11759 89
imp 393 11760
imp 11761 89
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
= 184 9040
imp 11769 89
all 11770
imp 11771 89
imp 11772 3350
all 11773
all 11774
s 8793
* 11776 5
s 11777
= 260 11778
imp 11779 89
all 11780
imp 11781 89
* 1 11778
+ 11783 142
= 17 11784
imp 11785 89
all 11786
imp 11787 89
imp 11788 89
imp 11782 11789
imp 11790 89
imp 11791 89
imp 11775 11792
imp 11793 89
imp 11794 89
imp 393 11795
imp 11796 89
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
all 11801
imp 11802 89
imp 11803 5133
imp 11804 89
imp 11805 89
imp 11768 11806
imp 11807 89
imp 11808 89
imp 11732 11809
imp 11810 89
imp 11811 89
all 11812
imp 11813 89
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
imp 11730 11823
imp 11824 89
imp 11726 11825
imp 11826 89
= 3504 8750
imp 11828 89
all 11829
imp 11830 89
+ 8755 261
= 17 11832
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
imp 11831 11837
imp 11838 89
imp 11839 89
imp 8747 11840
imp 11841 89
imp 11842 89
imp 393 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
all 11849
imp 11850 89
= 752 11215
imp 11852 89
all 11853
imp 11854 89
+ 11220 127
= 17 11856
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
imp 11855 11861
imp 11862 89
imp 11863 89
imp 11211 11864
imp 11865 89
imp 11866 89
imp 393 11867
imp 11868 89
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
all 11873
imp 11874 89
imp 11875 5244
imp 10412 11876
imp 11851 11877
imp 11827 11878
all 11879
all 11880
all 11881
+ 3496 261
s 11883
+ 11884 1
= 11885 261
imp 11886 89
all 11887
imp 11888 89
imp 11889 1350
= 1344 11883
imp 11891 89
all 11892
imp 11893 89
+ 8280 777
= 5054 11895
+ 9040 3505
= 184 11897
imp 11898 89
all 11899
imp 11900 89
imp 11901 3350
all 11902
all 11903
+ 8793 1511
s 11905
* 11906 5
s 11907
= 3504 11908
imp 11909 89
all 11910
imp 11911 89
* 1 11908
+ 11913 261
= 17 11914
imp 11915 89
all 11916
imp 11917 89
imp 11918 89
imp 11912 11919
imp 11920 89
imp 11921 89
imp 11904 11922
imp 11923 89
imp 11924 89
imp 393 11925
imp 11926 89
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
all 11931
imp 11932 89
imp 11933 5136
imp 11934 89
imp 11935 89
imp 11896 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
all 11942
imp 11943 89
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 11894 11950
imp 11951 89
imp 11890 11952
imp 11953 89
= 3504 8891
imp 11955 89
all 11956
imp 11957 89
+ 8896 261
= 17 11959
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
imp 11958 11964
imp 11965 89
imp 11966 89
imp 8888 11967
imp 11968 89
imp 11969 89
imp 393 11970
imp 11971 89
imp 11972 89
all 11973
imp 11974 89
imp 11975 89
all 11976
imp 11977 89
+ 8369 810
= 184 11979
imp 11980 89
all 11981
imp 11982 89
imp 11983 3350
all 11984
all 11985
+ 7857 680
s 11987
* 11988 5
s 11989
= 752 11990
imp 11991 89
all 11992
imp 11993 89
* 1 11990
+ 11995 127
= 17 11996
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
imp 11994 12001
imp 12002 89
imp 12003 89
imp 11986 12004
imp 12005 89
imp 12006 89
imp 393 12007
imp 12008 89
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
all 12013
imp 12014 89
imp 12015 5244
imp 5205 12016
imp 11978 12017
imp 11954 12018
all 12019
all 12020
all 12021
all 12022
spec 5253 810 5748
spec 12023 1249 12024
spec 11882 777 12025
spec 11720 142 12026
spec 11550 261 12027
spec 11382 673 12028
= 7 2282
imp 12030 89
all 12031
imp 12032 89
imp 12033 2862
= 8033 5
imp 12035 89
all 12036
imp 12037 89
= 10452 142
= 3504 1298
imp 12040 89
all 12041
imp 12042 89
+ 1303 261
= 17 12044
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
imp 12043 12049
imp 12050 89
imp 12051 89
imp 4094 12052
imp 12053 89
imp 12054 89
imp 393 12055
imp 12056 89
imp 12057 89
all 12058
imp 12059 89
imp 12060 89
all 12061
imp 12062 89
imp 12063 11320
imp 12064 89
imp 12065 89
imp 12039 12066
imp 12067 89
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
all 12072
imp 12073 89
imp 12074 89
all 12075
imp 12076 89
imp 12077 89
all 12078
imp 12079 89
imp 12038 12080
imp 12081 89
imp 12034 12082
imp 12083 89
+ 810 1249
= 2282 1
+ 1 1511
= 7925 12087
spec 15 1249 5748
spec 12088 810 12089
= 1 9252
refl 5206
law 12092
subst 12091 5206 1511 5748 12093
subst 12086 5206 12085 12090 12094
subst 12084 1511 12085 12095 5748
mp 11261 12029 12096
mp 10649 12097 5748
mp 11112 12098 5748
imp 672 3350
all 12100
all 12101
+ 3845 1
* 282 5
s 12104
= 12103 12105
imp 12106 89
all 12107
imp 12108 89
* 1 12105
+ 12110 1249
= 17 12111
imp 12112 89
all 12113
imp 12114 89
imp 12115 89
imp 12109 12116
imp 12117 89
imp 12118 89
imp 12102 12119
imp 12120 89
imp 12121 89
imp 393 12122
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
all 12128
imp 12129 89
subst 12130 1511 12085 12095 5748
mp 11189 12099 12131
refl 11151
law 12133
subst 11152 11151 673 12132 12134
subst 8702 673 11151 12135 5748
mp 10749 11150 12136
mp 8438 12137 5748
mp 10720 12138 5748
subst 9518 42 8579 10681 12139
subst 2620 127 8579 12140 6951
subst 8581 127 377 9517 12141
+ 777 42
= 8485 12143
imp 8621 1509
imp 3654 8640
all 12146
all 12147
imp 12148 4178
imp 12149 89
imp 12150 89
imp 393 12151
imp 12152 89
imp 12153 89
all 12154
imp 12155 89
imp 12156 89
all 12157
imp 12158 89
imp 12159 4058
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
imp 12164 8685
imp 12165 89
imp 12166 89
imp 4191 12167
imp 12168 89
imp 12169 89
imp 12145 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
imp 8616 12175
imp 8698 1350
imp 12177 89
imp 12176 12178
imp 12179 89
imp 12180 89
imp 11136 12181
imp 12182 89
imp 12183 89
all 12184
imp 12185 89
+ 5100 1
= 12187 8715
imp 12188 89
all 12189
imp 12190 89
+ 9217 1
= 12192 1511
imp 12193 89
all 12194
imp 12195 89
* 3534 51
+ 12197 1
= 12198 2282
imp 12199 89
all 12200
imp 12201 89
= 8709 8729
imp 12203 89
all 12204
imp 12205 89
imp 8605 8859
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 12211 980
imp 12206 12212
imp 12202 12213
imp 8411 12214
imp 8616 12215
= 8871 3505
imp 12217 89
all 12218
imp 12219 89
= 8735 8877
imp 12221 89
all 12222
imp 12223 89
imp 8775 9000
imp 12225 89
imp 12226 89
all 12227
imp 12228 89
imp 12229 2585
imp 12224 12230
imp 12220 12231
imp 3500 12232
imp 8786 12233
all 12234
spec 9118 1249 9119
spec 12235 51 12236
spec 12216 17 12237
mp 8359 12238 5748
mp 8319 12239 9157
= 12192 3505
imp 12241 89
all 12242
imp 12243 89
= 12198 3534
imp 12245 89
all 12246
imp 12247 89
= 12198 5
imp 12249 89
all 12250
imp 12251 89
imp 9132 12252
imp 12248 12253
* 3496 51
+ 12255 1
= 12256 17
imp 12257 89
all 12258
imp 12259 89
= 12256 5
imp 12261 89
all 12262
imp 12263 89
imp 123 12264
imp 12260 12265
all 12266
spec 140 9215 5748
spec 12267 2282 12268
spec 12254 1249 12269
= 9215 2282
= 9217 1
imp 12272 12252
spec 125 9215 5748
spec 12273 2282 12274
mp 12271 12275 9223
mp 12244 12270 12276
= 7925 1511
imp 12278 89
all 12279
imp 12280 89
imp 12038 9132
imp 9300 12282
= 8617 17
imp 12284 89
all 12285
imp 12286 89
= 8617 5
imp 12288 89
all 12289
imp 12290 89
imp 123 12291
imp 12287 12292
all 12293
spec 140 2282 5748
spec 12294 1249 12295
spec 12283 1249 12296
mp 9296 12297 5748
= 1249 1249
= 1511 1
imp 12300 12038
spec 125 1249 5748
spec 12301 1249 12302
refl 1249
law 12304
mp 12299 12303 12305
mp 12281 12298 12306
mp 9296 12277 12307
mp 12196 12240 12308
= 8709 5
imp 12310 89
all 12311
imp 12312 89
= 5841 1
= 1 8715
subst 12315 9203 9202 9249 9247
= 5841 9432
refl 5769
law 12318
subst 12317 377 5983 6033 12319
subst 12314 9393 9202 9420 12320
subst 12314 9202 9203 12316 12321
+ 5841 1
= 12323 1511
imp 12324 89
all 12325
imp 12326 89
imp 12327 89
+ 5915 1
= 12329 5
imp 12330 89
all 12331
imp 12332 89
imp 12333 89
= 7 5915
imp 12335 89
all 12336
imp 12337 89
imp 12334 12338
spec 257 5769 5748
spec 12339 1249 12340
= 8709 2282
imp 12342 89
all 12343
imp 12344 89
spec 196 1511 5748
+ 9358 1
= 12347 2282
imp 12348 89
all 12349
imp 12350 89
= 8709 9358
imp 12352 89
all 12353
imp 12354 89
* 5257 3534
= 8735 12356
imp 12357 89
all 12358
imp 12359 89
+ 12356 1
= 12361 5
imp 12362 89
all 12363
imp 12364 89
imp 12365 9355
imp 12360 12366
= 8876 5
imp 12368 89
all 12369
imp 12370 89
imp 123 12371
imp 10546 12372
all 12373
spec 140 5100 5748
spec 12374 9356 12375
spec 12367 1511 12376
mp 12355 12377 5748
+ 5841 3505
+ 12379 1
= 12380 2282
imp 12381 89
all 12382
imp 12383 89
= 12347 12379
imp 12385 89
all 12386
imp 12387 89
+ 5915 3534
= 12361 12389
imp 12390 89
all 12391
imp 12392 89
+ 12389 1
= 12394 5
imp 12395 89
all 12396
imp 12397 89
imp 12398 12365
imp 12393 12399
* 5257 3496
+ 12401 1
= 12402 17
imp 12403 89
all 12404
imp 12405 89
= 12402 5
imp 12407 89
all 12408
imp 12409 89
imp 123 12410
imp 12406 12411
all 12412
+ 5769 2282
spec 140 9356 5748
spec 12413 12414 12415
spec 12400 1511 12416
= 9356 12414
imp 9359 12365
spec 125 9356 5748
spec 12419 12414 12420
= 1 12379
= 12379 1
+ 9202 2282
+ 3505 8274
= 9164 12425
+ 3534 5
+ 12427 1
+ 3534 8
= 12428 12429
all 12430
spec 23 2282 5748
spec 12431 2282 12432
spec 12426 2282 12433
+ 1 3505
= 12379 12435
refl 12414
law 12437
subst 12436 5769 9202 12321 12438
subst 12423 12424 9360 12434 12439
subst 12422 12414 9360 12440 12438
subst 9359 9360 12414 12441 9437
mp 12418 12421 12442
mp 12388 12417 12443
= 12380 9252
imp 12445 89
all 12446
imp 12447 89
= 12394 5064
imp 12449 89
all 12450
imp 12451 89
imp 9270 12398
imp 12452 12453
+ 6277 3496
+ 12455 1
= 12456 17
imp 12457 89
all 12458
imp 12459 89
= 12456 5
imp 12461 89
all 12462
imp 12463 89
imp 123 12464
imp 12460 12465
all 12466
spec 140 12414 5748
spec 12467 5206 12468
spec 12454 1511 12469
= 12329 2282
imp 12471 89
all 12472
imp 12473 89
= 12394 9301
imp 12475 89
all 12476
imp 12477 89
imp 9132 12478
imp 12474 12479
+ 6277 1
= 12481 3505
imp 12482 89
all 12483
imp 12484 89
+ 6277 17
+ 12486 1
= 12487 9314
imp 12488 89
all 12489
imp 12490 89
imp 123 12491
imp 12485 12492
all 12493
* 377 7681
+ 12495 1
= 12496 127
imp 12497 89
all 12498
imp 12499 89
+ 12495 17
+ 12501 1
= 12502 150
imp 12503 89
all 12504
imp 12505 89
imp 123 12506
imp 12500 12507
all 12508
all 12509
spec 159 5769 5748
spec 12510 1249 12511
spec 12494 2282 12512
spec 12480 810 12513
mp 12327 12514 5748
mp 9292 12515 5748
mp 12448 12470 12516
mp 9257 12517 9348
mp 12384 12444 12518
mp 12351 12378 12519
mp 12345 12346 12520
intro 12521
mp 12328 12341 12522
subst 12313 5769 9203 12322 12523
mp 12191 12309 12524
imp 10720 89
imp 11112 12526
imp 12527 89
spec 12184 261 5748
mp 11112 5748 5748
mp 10720 12530 5748
intro 12531
mp 12528 12529 12532
intro 12533
mp 12186 12525 12534
refl 17
law 12536
subst 1708 17 51 12535 12537
+ 777 246
= 8485 12539
imp 8621 1350
imp 1292 8640
all 12542
all 12543
imp 12544 1312
imp 12545 89
imp 12546 89
imp 393 12547
imp 12548 89
imp 12549 89
all 12550
imp 12551 89
imp 12552 89
all 12553
imp 12554 89
imp 12555 4058
imp 12556 89
imp 12557 89
all 12558
imp 12559 89
imp 12560 8685
imp 12561 89
imp 12562 89
imp 4106 12563
imp 12564 89
imp 12565 89
imp 12541 12566
imp 12567 89
imp 12568 89
all 12569
imp 12570 89
imp 8616 12571
imp 8698 1233
imp 12573 89
imp 12572 12574
imp 12575 89
imp 12576 89
imp 10660 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
= 12103 8715
imp 12583 89
all 12584
imp 12585 89
= 12192 1249
imp 12587 89
all 12588
imp 12589 89
= 12198 1511
imp 12591 89
all 12592
imp 12593 89
= 12187 8729
imp 12595 89
all 12596
imp 12597 89
imp 11136 8859
imp 12599 89
imp 12600 89
all 12601
imp 12602 89
imp 12603 980
imp 12598 12604
imp 12594 12605
imp 8411 12606
imp 8616 12607
= 8871 2282
imp 12609 89
all 12610
imp 12611 89
= 8709 8877
imp 12613 89
all 12614
imp 12615 89
imp 8605 9000
imp 12617 89
imp 12618 89
all 12619
imp 12620 89
imp 12621 2585
imp 12616 12622
imp 12612 12623
imp 3500 12624
imp 8786 12625
all 12626
spec 9118 810 9119
spec 12627 51 12628
spec 12608 5 12629
mp 8359 12630 5748
mp 8319 12631 9157
spec 12254 810 12269
mp 12244 12633 12276
= 7749 1249
imp 12635 89
all 12636
imp 12637 89
= 8360 1511
imp 12639 89
all 12640
imp 12641 89
= 7925 5
imp 12643 89
all 12644
imp 12645 89
imp 12646 9132
imp 12642 12647
spec 12294 810 12295
spec 12648 810 12649
mp 9292 12650 5748
= 810 810
= 1249 1
imp 12653 12646
spec 125 810 5748
spec 12654 810 12655
refl 810
law 12657
mp 12652 12656 12658
mp 12638 12651 12659
mp 9292 12634 12660
mp 12590 12632 12661
= 12187 5
imp 12663 89
all 12664
imp 12665 89
= 12323 1249
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
spec 12339 810 12340
+ 3505 5841
+ 12673 1
= 12674 2282
imp 12675 89
all 12676
imp 12677 89
= 12347 12673
imp 12679 89
all 12680
imp 12681 89
+ 3534 5915
= 12361 12683
imp 12684 89
all 12685
imp 12686 89
+ 12683 1
= 12688 5
imp 12689 89
all 12690
imp 12691 89
imp 12692 12365
imp 12687 12693
+ 2282 5769
spec 12413 12695 12415
spec 12694 1511 12696
= 9356 12695
spec 12419 12695 12420
= 1 12673
= 12673 8274
refl 12695
law 12702
subst 12701 5769 9202 12321 12703
subst 12700 12695 9360 12704 12703
subst 9359 9360 12695 12705 9437
mp 12698 12699 12706
mp 12682 12697 12707
= 12674 9252
imp 12709 89
all 12710
imp 12711 89
= 12688 5064
imp 12713 89
all 12714
imp 12715 89
imp 9270 12692
imp 12716 12717
+ 3496 6277
+ 12719 1
= 12720 17
imp 12721 89
all 12722
imp 12723 89
= 12720 5
imp 12725 89
all 12726
imp 12727 89
imp 123 12728
imp 12724 12729
all 12730
spec 140 12695 5748
spec 12731 5206 12732
spec 12718 1511 12733
= 12688 9301
imp 12735 89
all 12736
imp 12737 89
imp 12333 12738
imp 9300 12739
spec 9321 5769 9337
spec 12740 810 12741
mp 9296 12742 5748
mp 12670 12743 5748
mp 12712 12734 12744
mp 9257 12745 9348
mp 12678 12708 12746
mp 12351 12378 12747
mp 12345 12346 12748
intro 12749
mp 12671 12672 12750
subst 12666 5769 9203 12322 12751
mp 12586 12662 12752
imp 9625 89
imp 10649 12754
imp 12755 89
spec 12580 142 5748
mp 10649 5748 5748
mp 9625 12758 5748
intro 12759
mp 12756 12757 12760
intro 12761
mp 12582 12753 12762
subst 1687 5 51 12763 6045
+ 51 680
+ 51 12765
+ 680 5983
+ 777 5983
= 1 12768
= 12768 1
+ 680 51
+ 51 12771
+ 777 51
+ 51 12773
= 12774 246
spec 9539 51 9540
refl 12772
law 12777
subst 12775 12771 12765 12776 12778
+ 51 6697
= 12539 12780
spec 9551 51 9552
spec 12781 51 12782
subst 12770 12772 12766 12779 12783
refl 12767
law 12785
subst 12769 12767 12766 12784 12786
= 8485 6697
subst 12788 377 5983 6033 8558
subst 8553 12767 12766 12784 12789
subst 8553 12766 12767 12787 12790
subst 12540 51 5 12764 12791
subst 12144 51 17 12538 12792
subst 8553 8579 377 12142 12793
mp 8577 8578 12794
mp 8568 8576 12795
= 377 8487
= 377 1
imp 12798 2584
spec 125 377 5748
spec 12799 8487 12800
= 1 8487
= 8487 1
+ 0 5983
spec 3 5983 5748
= 8487 2
refl 8487
law 12807
subst 12806 377 5983 6033 12808
subst 12803 12804 5983 12805 12809
subst 12802 8487 5983 12810 12808
subst 12798 5983 8487 12811 6033
mp 12797 12801 12812
mp 8564 12796 12813
mp 8491 8560 12814
mp 8491 8518 12815
mp 8483 8484 12816
intro 12817
+ 1511 0
+ 12819 1
= 12820 9252
imp 12821 89
all 12822
imp 12823 89
= 7925 12819
imp 12825 89
all 12826
imp 12827 89
+ 2282 0
= 8033 12829
imp 12830 89
all 12831
imp 12832 89
+ 12829 1
= 12834 5
imp 12835 89
all 12836
imp 12837 89
imp 12838 12038
imp 12833 12839
= 8274 17
imp 12841 89
all 12842
imp 12843 89
= 8274 5
imp 12845 89
all 12846
imp 12847 89
imp 123 12848
imp 12844 12849
all 12850
+ 1249 0
spec 140 1249 5748
spec 12851 12852 12853
spec 12840 5206 12854
= 1249 12852
spec 12301 12852 12302
= 1 12819
add0 1249
law 12859
refl 12852
law 12861
subst 12858 12852 1249 12860 12862
mp 12856 12857 12863
mp 12828 12855 12864
= 9253 9252
imp 12866 89
all 12867
imp 12868 89
= 12834 5064
imp 12870 89
all 12871
imp 12872 89
imp 9270 12838
imp 12873 12874
+ 3505 0
+ 12876 1
= 12877 17
imp 12878 89
all 12879
imp 12880 89
= 12877 5
imp 12882 89
all 12883
imp 12884 89
imp 123 12885
imp 12881 12886
all 12887
spec 140 12852 5748
spec 12888 5206 12889
spec 12875 5206 12890
= 2 1249
imp 12892 89
all 12893
imp 12894 89
= 8033 2282
imp 12896 89
all 12897
imp 12898 89
= 12834 9301
imp 12900 89
all 12901
imp 12902 89
imp 112 12903
imp 12899 12904
= 8274 3505
imp 12906 89
all 12907
imp 12908 89
+ 3505 17
+ 12910 1
= 12911 9314
imp 12912 89
all 12913
imp 12914 89
imp 123 12915
imp 12909 12916
all 12917
= 8360 127
imp 12919 89
all 12920
imp 12921 89
+ 3534 17
+ 12923 1
= 12924 150
imp 12925 89
all 12926
imp 12927 89
imp 123 12928
imp 12922 12929
all 12930
all 12931
spec 159 1249 5748
spec 12932 1249 12933
spec 12918 0 12934
spec 12905 810 12935
spec 107 1249 5748
mp 12281 12936 12937
spec 112 810 5748
mp 12895 12938 12939
mp 12824 12891 12940
= 5206 5206
spec 9345 5206 9346
mp 12942 12943 12093
mp 12869 12941 12944
mp 12824 12865 12945
subst 12038 5206 1511 5748 12946
mp 8479 12818 12947
mp 8475 5748 12948
intro 12949
gen 12950
mp 8440 8474 12951
intro 12952
dne 12953
mp 2636 5748 12954
intro 12955
gen 12956
mp 8347 8348 12957
intro 12958
dne 12959
mp 2273 5748 12960
intro 12961
gen 12962
mp 8261 8262 12963
intro 12964
dne 12965
mp 1509 5748 12966
intro 12967
gen 12968
mp 8232 8237 12969
intro 12970
dne 12971
mp 1350 5748 12972
intro 12973
gen 12974
mp 8207 8208 12975
intro 12976
dne 12977
mp 1233 5748 12978
intro 12979
gen 12980
mp 8207 8208 12981
intro 12982
dne 12983
mp 1415 5748 12984
intro 12985
gen 12986
mp 8207 8208 12987
intro 12988
dne 12989
intro 12990
intro 12991
gen 12992
gen 12993
intro 12994
intro 12995
intro 12996
intro 12997
intro 12998
intro 12999
gen 13000
gen 13001
gen 13002
gen 13003
mp 5381 8205 13004
intro 13005
* 2059 17
= 13007 1
* 69 127
* 529 142
= 13010 1
* 5 17
* 13012 127
+ 142 261
+ 261 142
= 13014 13015
+ 2388 1
= 13017 673
imp 13018 89
all 13019
imp 13020 89
imp 13021 1509
= 1503 2387
imp 13023 89
all 13024
imp 13025 89
= 3494 5206
+ 3496 3534
= 184 13028
imp 13029 89
all 13030
imp 13031 89
imp 13032 3350
all 13033
all 13034
+ 3505 2282
s 13036
* 13037 5
s 13038
= 3504 13039
imp 13040 89
all 13041
imp 13042 89
* 1 13039
+ 13044 261
= 17 13045
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
imp 13043 13050
imp 13051 89
imp 13052 89
imp 13035 13053
imp 13054 89
imp 13055 89
imp 393 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
all 13062
imp 13063 89
imp 13064 3592
imp 13065 89
imp 13066 89
imp 13027 13067
imp 13068 89
imp 13069 89
all 13070
imp 13071 89
imp 13072 89
all 13073
imp 13074 89
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
all 13079
imp 13080 89
imp 13026 13081
imp 13082 89
imp 13022 13083
imp 13084 89
+ 261 673
= 13086 5042
= 184 9252
imp 13088 89
all 13089
imp 13090 89
imp 13091 3350
all 13092
all 13093
s 2379
* 13095 5
s 13096
= 260 13097
imp 13098 89
all 13099
imp 13100 89
* 1 13097
+ 13102 142
= 17 13103
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
imp 13101 13108
imp 13109 89
imp 13110 89
imp 13094 13111
imp 13112 89
imp 13113 89
imp 393 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
imp 3622 8656
imp 13123 89
imp 13124 89
imp 393 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
* 70 142
= 13134 5
imp 13133 13135
imp 5181 13136
imp 13122 13137
imp 13087 13138
imp 13085 13139
+ 5215 1
= 13141 680
imp 13142 89
all 13143
imp 13144 89
imp 13145 2273
= 2275 5214
imp 13147 89
all 13148
imp 13149 89
= 6275 9252
+ 7681 3496
= 184 13152
imp 13153 89
all 13154
imp 13155 89
imp 13156 3350
all 13157
all 13158
s 5056
* 13160 5
s 13161
= 3504 13162
imp 13163 89
all 13164
imp 13165 89
* 1 13162
+ 13167 261
= 17 13168
imp 13169 89
all 13170
imp 13171 89
imp 13172 89
imp 13166 13173
imp 13174 89
imp 13175 89
imp 13159 13176
imp 13177 89
imp 13178 89
imp 393 13179
imp 13180 89
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
all 13185
imp 13186 89
* 59 810
= 13188 17
imp 13189 89
imp 3583 13190
imp 13191 89
imp 13192 89
imp 6336 13193
imp 13194 89
imp 13195 89
imp 13187 13196
imp 13197 89
imp 13198 89
imp 13151 13199
imp 13200 89
imp 13201 89
all 13202
imp 13203 89
imp 13204 89
all 13205
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
imp 13150 13213
imp 13214 89
imp 13146 13215
imp 13216 89
+ 673 680
= 13218 2387
= 184 5064
imp 13220 89
all 13221
imp 13222 89
imp 13223 3350
all 13224
all 13225
s 5206
* 13227 5
s 13228
= 3504 13229
imp 13230 89
all 13231
imp 13232 89
* 1 13229
+ 13234 261
= 17 13235
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
imp 13233 13240
imp 13241 89
imp 13242 89
imp 13226 13243
imp 13244 89
imp 13245 89
imp 393 13246
imp 13247 89
imp 13248 89
all 13249
imp 13250 89
imp 13251 89
all 13252
imp 13253 89
imp 3844 10822
imp 13255 89
imp 13256 89
imp 393 13257
imp 13258 89
imp 13259 89
all 13260
imp 13261 89
imp 13262 89
all 13263
imp 13264 89
imp 13265 3898
imp 3896 13266
imp 13254 13267
imp 13219 13268
imp 13217 13269
all 13270
+ 13095 1
= 13272 777
imp 13273 89
all 13274
imp 13275 89
imp 13276 2636
= 6697 2379
imp 13278 89
all 13279
imp 13280 89
+ 1511 127
= 13282 5064
+ 7857 7681
= 184 13284
imp 13285 89
all 13286
imp 13287 89
imp 13288 3350
all 13289
all 13290
s 13028
* 13292 5
s 13293
= 3504 13294
imp 13295 89
all 13296
imp 13297 89
* 1 13294
+ 13299 261
= 17 13300
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
imp 13298 13305
imp 13306 89
imp 13307 89
imp 13291 13308
imp 13309 89
imp 13310 89
imp 393 13311
imp 13312 89
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
= 260 7691
imp 13320 89
all 13321
imp 13322 89
+ 7696 142
= 17 13324
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
imp 13323 13329
imp 13330 89
imp 13331 89
imp 7688 13332
imp 13333 89
imp 13334 89
imp 393 13335
imp 13336 89
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
all 13341
imp 13342 89
* 59 1249
= 13344 17
imp 13345 89
imp 3583 13346
imp 13347 89
imp 13348 89
imp 13343 13349
imp 13350 89
imp 13351 89
imp 13319 13352
imp 13353 89
imp 13354 89
imp 13283 13355
imp 13356 89
imp 13357 89
all 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
all 13367
imp 13368 89
imp 13281 13369
imp 13370 89
imp 13277 13371
imp 13372 89
+ 680 777
= 13374 5214
= 184 13036
imp 13376 89
all 13377
imp 13378 89
imp 13379 3350
all 13380
all 13381
s 9252
* 13383 5
s 13384
= 3504 13385
imp 13386 89
all 13387
imp 13388 89
* 1 13385
+ 13390 261
= 17 13391
imp 13392 89
all 13393
imp 13394 89
imp 13395 89
imp 13389 13396
imp 13397 89
imp 13398 89
imp 13382 13399
imp 13400 89
imp 13401 89
imp 393 13402
imp 13403 89
imp 13404 89
all 13405
imp 13406 89
imp 13407 89
all 13408
imp 13409 89
= 752 5102
imp 13411 89
all 13412
imp 13413 89
+ 5107 127
= 17 13415
imp 13416 89
all 13417
imp 13418 89
imp 13419 89
imp 13414 13420
imp 13421 89
imp 13422 89
imp 5099 13423
imp 13424 89
imp 13425 89
imp 393 13426
imp 13427 89
imp 13428 89
all 13429
imp 13430 89
imp 13431 89
all 13432
imp 13433 89
imp 13434 6210
imp 5321 13435
imp 13410 13436
imp 13375 13437
imp 13373 13438
all 13439
all 13440
+ 13227 1
= 13442 810
imp 13443 89
all 13444
imp 13445 89
imp 13446 8475
= 6800 5206
imp 13448 89
all 13449
imp 13450 89
+ 2282 127
= 13452 13036
+ 8280 7857
= 184 13454
imp 13455 89
all 13456
imp 13457 89
imp 13458 3350
all 13459
all 13460
s 13152
* 13462 5
s 13463
= 3504 13464
imp 13465 89
all 13466
imp 13467 89
* 1 13464
+ 13469 261
= 17 13470
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
imp 13468 13475
imp 13476 89
imp 13477 89
imp 13461 13478
imp 13479 89
imp 13480 89
imp 393 13481
imp 13482 89
imp 13483 89
all 13484
imp 13485 89
imp 13486 89
all 13487
imp 13488 89
* 59 1511
= 13490 17
imp 13491 89
imp 3583 13492
imp 13493 89
imp 13494 89
imp 11508 13495
imp 13496 89
imp 13497 89
imp 13489 13498
imp 13499 89
imp 13500 89
imp 13453 13501
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
all 13510
imp 13511 89
imp 13512 89
all 13513
imp 13514 89
imp 13451 13515
imp 13516 89
imp 13447 13517
imp 13518 89
imp 3583 5129
imp 5127 13520
imp 5092 13521
imp 5055 13522
imp 13519 13523
all 13524
all 13525
all 13526
+ 13383 1
= 13528 1249
imp 13529 89
all 13530
imp 13531 89
imp 13532 1509
= 7749 9252
imp 13534 89
all 13535
imp 13536 89
+ 3505 127
= 13538 5056
+ 8369 8280
= 184 13540
imp 13541 89
all 13542
imp 13543 89
imp 13544 3350
all 13545
all 13546
s 13284
* 13548 5
s 13549
= 3504 13550
imp 13551 89
all 13552
imp 13553 89
* 1 13550
+ 13555 261
= 17 13556
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
imp 13554 13561
imp 13562 89
imp 13563 89
imp 13547 13564
imp 13565 89
imp 13566 89
imp 393 13567
imp 13568 89
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
all 13573
imp 13574 89
imp 11676 3589
imp 13576 89
imp 13577 89
imp 13575 13578
imp 13579 89
imp 13580 89
imp 13539 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
imp 13586 89
all 13587
imp 13588 89
imp 13589 89
all 13590
imp 13591 89
imp 13592 89
all 13593
imp 13594 89
imp 13537 13595
imp 13596 89
imp 13533 13597
imp 13598 89
imp 3569 3688
imp 13064 13600
imp 13027 13601
imp 13599 13602
all 13603
all 13604
all 13605
all 13606
+ 5065 1
= 13608 673
imp 13609 89
all 13610
imp 13611 89
imp 13612 1509
= 1503 5064
imp 13614 89
all 13615
imp 13616 89
= 3494 13028
+ 8624 8369
= 184 13619
imp 13620 89
all 13621
imp 13622 89
imp 13623 3350
all 13624
all 13625
s 13454
* 13627 5
s 13628
= 3504 13629
imp 13630 89
all 13631
imp 13632 89
* 1 13629
+ 13634 261
= 17 13635
imp 13636 89
all 13637
imp 13638 89
imp 13639 89
imp 13633 13640
imp 13641 89
imp 13642 89
imp 13626 13643
imp 13644 89
imp 13645 89
imp 393 13646
imp 13647 89
imp 13648 89
all 13649
imp 13650 89
imp 13651 89
all 13652
imp 13653 89
imp 13654 3592
imp 13655 89
imp 13656 89
imp 13618 13657
imp 13658 89
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
imp 13665 89
all 13666
imp 13667 89
imp 13668 89
all 13669
imp 13670 89
imp 13617 13671
imp 13672 89
imp 13613 13673
imp 13674 89
= 3614 9252
imp 13187 3689
imp 13676 13677
imp 13675 13678
all 13679
all 13680
all 13681
all 13682
all 13683
spec 3698 13015 5748
spec 13684 142 13685
spec 13607 127 13686
spec 13527 261 13687
spec 13441 1 13688
spec 13271 5 13689
spec 13140 17 13690
mp 5157 13691 5748
= 1 5042
+ 1 673
= 1503 13694
spec 15 261 5748
spec 13695 142 13696
refl 13015
law 13698
subst 13693 13015 13014 13697 13699
mp 13016 13692 13700
mp 5242 13701 5748
mp 5205 13702 5748
mp 5181 13703 5748
* 5 2187
* 2187 142
= 1 13706
* 2187 1
* 17 450
= 13708 13709
* 163 1
* 127 59
= 13711 13712
all 13713
spec 86 5 5748
spec 13714 17 13715
spec 13710 127 13716
refl 13013
law 13718
subst 13707 13013 13705 13717 13719
= 13010 4518
= 450 1058
spec 66 17 5748
spec 13722 5 13723
refl 13009
law 13725
subst 13721 69 13012 13724 13726
subst 13011 13013 13705 13717 13727
subst 13011 13705 13013 13720 13728
subst 13011 13013 1 13704 13729
= 1 13010
subst 13731 13009 13705 13728 13726
* 2187 5
* 127 142
* 13734 17
= 13735 1
* 5 127
* 17 13737
* 127 2182
= 13739 1
* 127 70
= 1235 13741
* 1965 1
* 142 59
= 13743 13744
all 13745
spec 86 17 5748
spec 13746 5 13747
spec 13742 127 13748
subst 13731 13009 13738 13749 13726
subst 13740 13009 13013 13727 13750
subst 13740 13013 13705 13717 13751
* 17 163
* 127 161
= 13754 450
= 1428 4518
spec 66 127 5748
spec 13756 5 13757
refl 13753
law 13759
subst 13755 163 13737 13758 13760
* 13734 1
* 127 1428
= 13762 13763
spec 13746 127 13747
spec 13764 5 13765
subst 13736 13753 13738 13761 13766
subst 13736 13738 13705 13752 13767
= 13007 1379
spec 13756 17 13757
refl 5243
law 13771
subst 13769 529 2187 13770 13772
subst 13008 13733 13705 13768 13773
subst 13008 13705 13009 13732 13774
subst 13008 13009 1 13730 13775
intro 13776
intro 13777
intro 13778
intro 13779
gen 13780
gen 13781
gen 13782
gen 13783
gen 13784
gen 13785
mp 5254 13006 13786
intro 13787
imp 1509 206
= 7 673
imp 13790 89
all 13791
imp 13792 89
+ 1933 1
= 13794 142
imp 13795 89
imp 13793 13796
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
imp 10624 13801
imp 13802 89
imp 13789 13803
imp 13804 89
imp 13805 89
all 13806
= 1835 261
imp 13808 89
imp 599 13809
imp 13810 89
imp 13811 89
all 13812
imp 13813 89
imp 437 13814
imp 13815 89
imp 2045 13816
imp 13817 89
imp 13818 89
all 13819
imp 13820 89
spec 2053 17 5748
spec 13821 127 13822
imp 6701 1233
imp 1180 6718
all 13825
all 13826
imp 13827 1367
imp 13828 89
imp 13829 89
imp 393 13830
imp 13831 89
imp 13832 89
all 13833
imp 13834 89
imp 13835 89
all 13836
imp 13837 89
imp 13838 4058
imp 13839 89
imp 13840 89
all 13841
imp 13842 89
imp 2454 6747
imp 6741 13844
imp 13845 89
imp 13843 13846
imp 13847 89
imp 13848 89
imp 4056 13849
imp 13850 89
imp 13851 89
imp 13824 13852
imp 13853 89
imp 13854 89
all 13855
imp 13856 89
imp 2272 13857
imp 6763 1415
imp 13859 89
imp 13858 13860
imp 13861 89
imp 13862 89
imp 3453 13863
imp 13864 89
imp 13865 89
all 13866
imp 13867 89
imp 13868 89
all 13869
spec 4090 1 5748
spec 4089 142 13871
= 17 127
= 127 1
= 42 142
imp 4105 13863
imp 13876 89
imp 13877 89
all 13878
imp 13879 89
= 260 673
imp 13881 89
all 13882
imp 13883 89
= 3504 680
imp 13885 89
all 13886
imp 13887 89
imp 6804 1233
imp 1180 6821
all 13890
all 13891
imp 13892 1367
imp 13893 89
imp 13894 89
imp 393 13895
imp 13896 89
imp 13897 89
all 13898
imp 13899 89
imp 13900 89
all 13901
imp 13902 89
imp 13903 4058
imp 13904 89
imp 13905 89
all 13906
imp 13907 89
imp 2454 6850
imp 6844 13909
imp 13910 89
imp 13908 13911
imp 13912 89
imp 13913 89
imp 4056 13914
imp 13915 89
imp 13916 89
imp 13889 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
imp 6799 13922
imp 6866 1415
imp 13924 89
imp 13923 13925
imp 13926 89
imp 13927 89
imp 4189 13928
imp 13929 89
imp 13930 89
all 13931
imp 13932 89
imp 13933 206
imp 13888 13934
imp 7753 1233
imp 1180 7770
all 13937
all 13938
imp 13939 1367
imp 13940 89
imp 13941 89
imp 393 13942
imp 13943 89
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
all 13948
imp 13949 89
imp 13950 4058
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
imp 2454 7799
imp 7793 13956
imp 13957 89
imp 13955 13958
imp 13959 89
imp 13960 89
imp 4056 13961
imp 13962 89
imp 13963 89
imp 13936 13964
imp 13965 89
imp 13966 89
all 13967
imp 13968 89
imp 7748 13969
imp 7815 1415
imp 13971 89
imp 13970 13972
imp 13973 89
imp 13974 89
imp 3453 13975
imp 13976 89
imp 13977 89
all 13978
imp 13979 89
imp 13980 206
imp 1180 13981
all 13982
spec 4959 261 5748
spec 13983 127 13984
spec 13935 1 13985
mp 13884 13986 5748
imp 6804 1350
imp 1292 6821
all 13989
all 13990
imp 13991 1312
imp 13992 89
imp 13993 89
imp 393 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
imp 13999 89
all 14000
imp 14001 89
imp 14002 4058
imp 14003 89
imp 14004 89
all 14005
imp 14006 89
imp 14007 13911
imp 14008 89
imp 14009 89
imp 4106 14010
imp 14011 89
imp 14012 89
imp 13988 14013
imp 14014 89
imp 14015 89
all 14016
imp 14017 89
imp 6799 14018
imp 6866 1233
imp 14020 89
imp 14019 14021
imp 14022 89
imp 14023 89
imp 3378 14024
imp 14025 89
imp 14026 89
all 14027
imp 14028 89
= 7 680
imp 14030 89
all 14031
imp 14032 89
* 673 17
+ 14034 1
= 14035 261
imp 14036 89
imp 14033 14037
imp 14038 89
imp 14039 89
all 14040
imp 14041 89
imp 11087 14042
imp 14043 89
imp 3301 14044
imp 14045 89
* 673 259
= 3504 14047
imp 14048 89
all 14049
imp 14050 89
* 673 142
+ 14052 1
= 14053 261
imp 14054 89
all 14055
imp 14056 89
= 246 680
imp 14058 89
all 14059
imp 14060 89
* 680 261
+ 14062 1
= 14063 673
imp 14064 89
all 14065
imp 14066 89
* 680 262
= 5618 14068
imp 14069 89
all 14070
imp 14071 89
imp 2636 206
= 7 777
imp 14074 89
all 14075
imp 14076 89
* 680 5
+ 14078 1
= 14079 673
imp 14080 89
imp 14077 14081
imp 14082 89
imp 14083 89
all 14084
imp 14085 89
imp 14061 14086
imp 14087 89
imp 14073 14088
imp 14089 89
imp 14090 2620
imp 14072 14091
imp 14067 14092
imp 14061 14093
= 246 777
imp 14095 89
all 14096
imp 14097 89
* 777 17
+ 14099 1
= 14100 680
imp 14101 89
all 14102
imp 14103 89
* 777 183
= 3484 14105
imp 14106 89
all 14107
imp 14108 89
imp 8475 206
= 7 810
imp 14111 89
all 14112
imp 14113 89
* 777 5
+ 14115 1
= 14116 680
imp 14117 89
imp 14114 14118
imp 14119 89
imp 14120 89
all 14121
imp 14122 89
imp 14098 14123
imp 14124 89
imp 14110 14125
imp 14126 89
imp 14127 2585
imp 14109 14128
imp 14104 14129
imp 14098 14130
all 14131
* 810 17
+ 14133 1
= 14134 127
imp 14135 89
all 14136
imp 14137 89
* 810 183
= 752 14139
imp 14140 89
all 14141
imp 14142 89
imp 5536 206
= 7 1249
imp 14145 89
all 14146
imp 14147 89
* 810 5
+ 14149 1
= 14150 127
imp 14151 89
imp 14148 14152
imp 14153 89
imp 14154 89
all 14155
imp 14156 89
imp 10345 14157
imp 14158 89
imp 14144 14159
imp 14160 89
imp 14161 2585
imp 14143 14162
imp 14138 14163
imp 10345 14164
all 14165
all 14166
spec 5031 261 5748
spec 14167 142 14168
spec 14132 127 14169
spec 14094 5 14170
= 246 377
imp 14172 89
all 14173
imp 14174 89
imp 2584 441
imp 14175 14176
imp 123 441
imp 437 14178
all 14179
spec 140 51 5748
spec 14180 377 14181
spec 14177 261 14182
= 2 51
imp 14184 89
all 14185
imp 14186 89
imp 112 250
spec 190 0 5748
spec 14188 51 14189
spec 112 51 5748
mp 14187 14190 14191
mp 14175 14183 14192
mp 1552 5748 5748
intro 14194
intro 14195
mp 2552 5748 14196
intro 14197
dne 14198
mp 1552 14193 14199
mp 11087 14171 14200
mp 14057 14201 5748
mp 14051 14202 5748
mp 14046 14203 5748
subst 14029 5 127 14204 5748
mp 13880 13987 14205
subst 2585 1 0 14206 6191
= 2 142
subst 1687 5 127 14204 6045
spec 3 127 5748
subst 14208 127 5 14209 14210
subst 13875 0 1 14207 14211
imp 6701 1509
imp 3654 6718
all 14214
all 14215
imp 14216 4178
imp 14217 89
imp 14218 89
imp 393 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
imp 14227 4058
imp 14228 89
imp 14229 89
all 14230
imp 14231 89
imp 14232 13846
imp 14233 89
imp 14234 89
imp 4191 14235
imp 14236 89
imp 14237 89
imp 14213 14238
imp 14239 89
imp 14240 89
all 14241
imp 14242 89
imp 2272 14243
imp 6763 1350
imp 14245 89
imp 14244 14246
imp 14247 89
imp 14248 89
imp 4189 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
imp 6804 2273
imp 3619 6821
all 14256
all 14257
imp 14258 8656
imp 14259 89
imp 14260 89
imp 393 14261
imp 14262 89
imp 14263 89
all 14264
imp 14265 89
imp 14266 89
all 14267
imp 14268 89
imp 14269 4058
imp 14270 89
imp 14271 89
all 14272
imp 14273 89
imp 14274 13911
imp 14275 89
imp 14276 89
imp 8623 14277
imp 14278 89
imp 14279 89
imp 14255 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
imp 6799 14285
imp 6866 1509
imp 14287 89
imp 14286 14288
imp 14289 89
imp 14290 89
imp 13133 14291
imp 14292 89
imp 14293 89
all 14294
imp 14295 89
imp 3583 13928
imp 14297 89
imp 14298 89
all 14299
imp 14300 89
= 127 42
imp 14301 14302
imp 14296 14303
imp 7753 1350
imp 1292 7770
all 14306
all 14307
imp 14308 1312
imp 14309 89
imp 14310 89
imp 393 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
imp 14316 89
all 14317
imp 14318 89
imp 14319 4058
imp 14320 89
imp 14321 89
all 14322
imp 14323 89
imp 14324 13958
imp 14325 89
imp 14326 89
imp 4106 14327
imp 14328 89
imp 14329 89
imp 14305 14330
imp 14331 89
imp 14332 89
all 14333
imp 14334 89
imp 7748 14335
imp 7815 1233
imp 14337 89
imp 14336 14338
imp 14339 89
imp 14340 89
imp 13265 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
imp 4105 13975
imp 14347 89
imp 14348 89
all 14349
imp 14350 89
imp 14351 4653
imp 14346 14352
all 14353
imp 7929 1350
imp 1292 7946
all 14356
all 14357
imp 14358 1312
imp 14359 89
imp 14360 89
imp 393 14361
imp 14362 89
imp 14363 89
all 14364
imp 14365 89
imp 14366 89
all 14367
imp 14368 89
imp 14369 4058
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 2454 7975
imp 7969 14375
imp 14376 89
imp 14374 14377
imp 14378 89
imp 14379 89
imp 4106 14380
imp 14381 89
imp 14382 89
imp 14355 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
imp 7924 14388
imp 7991 1233
imp 14390 89
imp 14389 14391
imp 14392 89
imp 14393 89
imp 13434 14394
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
imp 7929 1233
imp 1180 7946
all 14401
all 14402
imp 14403 1367
imp 14404 89
imp 14405 89
imp 393 14406
imp 14407 89
imp 14408 89
all 14409
imp 14410 89
imp 14411 89
all 14412
imp 14413 89
imp 14414 4058
imp 14415 89
imp 14416 89
all 14417
imp 14418 89
imp 14419 14377
imp 14420 89
imp 14421 89
imp 4056 14422
imp 14423 89
imp 14424 89
imp 14400 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
imp 7924 14430
imp 7991 1415
imp 14432 89
imp 14431 14433
imp 14434 89
imp 14435 89
imp 3583 14436
imp 14437 89
imp 14438 89
all 14439
imp 14440 89
imp 14441 4905
imp 14399 14442
all 14443
all 14444
imp 14090 14445
imp 2272 14446
= 14116 17
imp 14448 89
imp 14114 14449
imp 14450 89
imp 14451 89
all 14452
imp 14453 89
imp 14098 14454
imp 14455 89
imp 14110 14456
imp 14457 89
imp 8037 1350
imp 1292 8054
all 14460
all 14461
imp 14462 1312
imp 14463 89
imp 14464 89
imp 393 14465
imp 14466 89
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
all 14471
imp 14472 89
imp 14473 4058
imp 14474 89
imp 14475 89
all 14476
imp 14477 89
imp 2454 8083
imp 8077 14479
imp 14480 89
imp 14478 14481
imp 14482 89
imp 14483 89
imp 4106 14484
imp 14485 89
imp 14486 89
imp 14459 14487
imp 14488 89
imp 14489 89
all 14490
imp 14491 89
imp 8032 14492
imp 8099 1233
imp 14494 89
imp 14493 14495
imp 14496 89
imp 14497 89
imp 4105 14498
imp 14499 89
imp 14500 89
all 14501
imp 14502 89
imp 8037 1233
imp 1180 8054
all 14505
all 14506
imp 14507 1367
imp 14508 89
imp 14509 89
imp 393 14510
imp 14511 89
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
imp 14518 4058
imp 14519 89
imp 14520 89
all 14521
imp 14522 89
imp 14523 14481
imp 14524 89
imp 14525 89
imp 4056 14526
imp 14527 89
imp 14528 89
imp 14504 14529
imp 14530 89
imp 14531 89
all 14532
imp 14533 89
imp 8032 14534
imp 8099 1415
imp 14536 89
imp 14535 14537
imp 14538 89
imp 14539 89
imp 3583 14540
imp 14541 89
imp 14542 89
all 14543
imp 14544 89
imp 14545 4905
imp 14503 14546
all 14547
all 14548
imp 14458 14549
imp 6799 14550
all 14551
spec 4943 261 5748
spec 14552 142 14553
spec 14447 5 14554
mp 2553 14555 5748
mp 14046 14556 5748
spec 14354 17 14557
spec 14304 1 14558
mp 14254 14559 5748
mp 13868 14560 5748
subst 13874 13 127 14212 14561
mp 13873 5748 14562
intro 14563
gen 14564
mp 13870 13872 14565
intro 14566
dne 14567
mp 2111 5748 14568
intro 14569
gen 14570
mp 13807 13823 14571
intro 14572
dne 14573
intro 14574
intro 14575
intro 14576
intro 14577
intro 14578
gen 14579
gen 14580
gen 14581
gen 14582
mp 5041 13788 14583
intro 14584
spec 229 1 5748
spec 228 5 14586
= 752 5
imp 14588 89
all 14589
imp 14590 89
imp 14591 89
imp 14592 476
spec 3040 5 5748
spec 14593 1 14594
= 752 127
imp 14596 89
all 14597
imp 14598 89
spec 196 17 5748
+ 5008 1
= 14601 127
imp 14602 89
all 14603
imp 14604 89
* 261 282
= 260 14606
imp 14607 89
all 14608
imp 14609 89
+ 14606 1
= 14611 5
imp 14612 89
all 14613
imp 14614 89
imp 14615 5443
imp 14610 14616
imp 123 6066
imp 5590 14618
all 14619
* 127 6
spec 140 183 5748
spec 14620 14621 14622
spec 14617 17 14623
mp 5012 14624 5748
imp 201 14605
imp 14605 201
imp 14627 89
imp 14626 14628
* 261 17
+ 14630 1
= 14631 142
imp 14632 89
imp 13793 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 10624 14638
imp 14639 89
imp 1572 14640
imp 14641 89
all 13796
imp 14643 89
imp 219 14644
imp 14644 219
imp 14646 89
imp 14645 14647
imp 14648 89
imp 14642 14649
imp 10624 14650
* 673 5
+ 14652 1
= 14653 261
imp 14654 89
all 14655
imp 14656 89
imp 219 14657
imp 14657 219
imp 14659 89
imp 14658 14660
imp 14661 89
imp 14046 14662
imp 11087 14663
all 14664
= 2028 673
imp 14666 89
imp 2027 14667
imp 14668 89
imp 14669 89
all 14670
imp 14671 89
imp 654 14672
imp 14673 89
imp 1417 14674
imp 14675 89
= 4914 673
imp 14677 89
all 14678
imp 14679 89
imp 219 14680
imp 14680 219
imp 14682 89
imp 14681 14683
imp 14684 89
imp 14676 14685
imp 654 14686
all 14687
all 14688
spec 5002 17 5748
spec 14689 127 14690
spec 14665 1 14691
spec 14651 6 14692
mp 540 14693 5748
mp 5024 14694 5748
mp 14626 5748 5748
intro 14696
intro 14697
mp 14629 14695 14698
intro 14699
dne 14700
mp 201 14701 5748
mp 14605 14625 14702
mp 14599 14600 14703
intro 14704
mp 3038 14595 14705
mp 219 14587 14706
imp 123 5007
imp 5007 123
imp 14709 89
imp 14708 14710
spec 14651 5 14692
mp 540 14712 5748
mp 5024 14713 5748
mp 14709 5748 5748
intro 14715
intro 14716
mp 14711 14714 14717
intro 14718
dne 14719
mp 5007 14720 5748
mp 123 14707 14721
intro 14722
intro 14723
intro 14724
intro 14725
gen 14726
gen 14727
gen 14728
gen 14729
mp 5032 14585 14730
intro 14731
all 2030
imp 14733 89
= 4914 529
imp 14735 89
all 14736
imp 14737 89
= 162 2059
imp 14739 89
all 14740
imp 14741 89
+ 2059 1
= 14743 5
imp 14744 89
all 14745
imp 14746 89
= 162 5
imp 14748 89
all 14749
imp 14750 89
imp 14747 14751
imp 14742 14752
+ 1138 1
= 14754 17
imp 14755 89
all 14756
imp 14757 89
= 14754 5
imp 14759 89
all 14760
imp 14761 89
imp 123 14762
imp 14758 14763
all 14764
spec 140 70 5748
spec 14765 69 14766
spec 14753 127 14767
= 128 127
imp 14769 89
all 14770
imp 14771 89
= 143 142
imp 14773 89
all 14774
imp 14775 89
= 162 1965
imp 14777 89
all 14778
imp 14779 89
imp 123 14780
imp 14776 14781
= 1344 261
imp 14783 89
all 14784
imp 14785 89
= 14631 1933
imp 14787 89
all 14788
imp 14789 89
imp 123 14790
imp 14786 14791
all 14792
= 1503 127
imp 14794 89
all 14795
imp 14796 89
= 14035 163
imp 14798 89
all 14799
imp 14800 89
imp 123 14801
imp 14797 14802
all 14803
all 14804
spec 172 17 5748
spec 14805 17 14806
spec 14793 1 14807
spec 14782 5 14808
spec 107 17 5748
mp 14772 14809 14810
mp 219 14811 5748
mp 14738 14768 14812
imp 2073 89
all 14814
imp 14815 89
imp 540 14816
imp 14817 89
imp 5013 14818
imp 14819 89
all 2071
imp 14821 89
imp 14820 14822
= 1835 673
imp 14824 89
imp 599 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
imp 437 14830
imp 14831 89
imp 2045 14832
imp 14833 89
all 14825
imp 14835 89
imp 14834 14836
all 14837
spec 4965 127 5748
spec 14838 17 14839
spec 14823 5 14840
mp 2039 14841 5748
mp 14734 14813 14842
intro 14843
mp 4993 5748 14844
= 260 142
imp 14846 89
all 14847
imp 14848 89
spec 196 127 5748
= 260 163
imp 14851 89
all 14852
imp 14853 89
= 3504 161
imp 14855 89
all 14856
imp 14857 89
imp 14751 6066
imp 14858 14859
imp 123 6085
imp 5622 14861
all 14862
spec 140 282 5748
spec 14863 70 14864
spec 14860 127 14865
* 127 183
+ 14867 1
= 14868 163
imp 14869 89
all 14870
imp 14871 89
= 260 14867
imp 14873 89
all 14874
imp 14875 89
* 142 282
= 3504 14877
imp 14878 89
all 14879
imp 14880 89
+ 14877 1
= 14882 5
imp 14883 89
all 14884
imp 14885 89
imp 14886 6066
imp 14881 14887
spec 14863 4979 14864
spec 14888 70 14889
* 142 6
= 3504 14891
imp 14892 89
all 14893
imp 14894 89
imp 14820 14895
imp 540 14896
= 5618 4979
imp 14898 89
all 14899
imp 14900 89
imp 14834 14901
imp 437 14902
all 14903
spec 4987 127 5748
spec 14904 17 14905
spec 14897 5 14906
mp 654 14907 5748
mp 2039 14908 5748
mp 14876 14890 14909
= 14882 1965
imp 14911 89
all 14912
imp 14913 89
imp 14591 14914
imp 14776 14915
spec 14793 6 14807
spec 14916 1 14917
mp 14772 14918 14810
imp 219 89
spec 257 1 5748
spec 256 5 14921
mp 14920 14922 5748
mp 201 14919 14923
mp 14872 14910 14924
mp 14854 14866 14925
mp 4992 14926 5748
mp 14849 14850 14927
intro 14928
dne 14929
intro 14930
mp 4994 14845 14931
intro 14932
intro 14933
intro 14934
gen 14935
gen 14936
gen 14937
gen 14938
mp 5003 14732 14939
intro 14940
mp 2046 5748 5748
intro 14942
intro 14943
mp 2048 5748 14944
intro 14945
dne 14946
mp 437 14947 5748
+ 5 529
s 14949
+ 14950 1
= 14951 14867
imp 14952 89
all 14953
imp 14954 89
= 260 14950
imp 14956 89
all 14957
imp 14958 89
+ 17 2059
s 14960
= 3504 14961
imp 14962 89
all 14963
imp 14964 89
+ 14961 1
= 14966 5
imp 14967 89
all 14968
imp 14969 89
imp 14970 6066
imp 14965 14971
+ 1 69
s 14973
spec 14863 14974 14864
spec 14972 4979 14975
= 282 14974
= 259 1
imp 14978 6066
spec 125 282 5748
spec 14979 14974 14980
= 259 208
= 619 1
+ 1 13012
= 1 14949
= 14949 8
refl 14973
law 14987
subst 14986 69 13012 13724 14988
subst 14985 14973 14984 14989 14988
+ 13012 1
+ 2187 1
+ 1 2187
= 14992 14993
spec 15 13012 5748
spec 14994 1 14995
= 619 13
refl 1835
law 14998
subst 14997 69 13012 13724 14999
subst 14983 14991 14984 14996 15000
subst 14983 14984 14973 14990 15001
= 1 619
subst 15003 1835 127 5748 14999
subst 9518 1835 14973 15002 15004
refl 282
law 15006
subst 14982 127 14973 15005 15007
mp 14977 14981 15008
mp 14959 14976 15009
+ 127 529
+ 15011 1
= 15012 14867
imp 15013 89
all 15014
imp 15015 89
= 14951 15011
imp 15017 89
all 15018
imp 15019 89
+ 142 2059
= 14966 15021
imp 15022 89
all 15023
imp 15024 89
+ 15021 1
= 15026 5
imp 15027 89
all 15028
imp 15029 89
imp 15030 14970
imp 15025 15031
+ 127 2376
s 15033
+ 15034 1
= 15035 17
imp 15036 89
all 15037
imp 15038 89
= 15035 5
imp 15040 89
all 15041
imp 15042 89
imp 123 15043
imp 15039 15044
all 15045
+ 17 69
spec 140 14974 5748
spec 15046 15047 15048
spec 15032 4979 15049
= 2028 529
imp 15051 89
all 15052
imp 15053 89
= 14966 7268
imp 15055 89
all 15056
imp 15057 89
imp 14747 15058
imp 2116 15059
s 2373
+ 15061 1
= 15062 636
imp 15063 89
all 15064
imp 15065 89
imp 123 15066
imp 2058 15067
all 15068
spec 4977 1 5748
spec 4976 17 15070
spec 15069 69 15071
spec 15060 69 15072
mp 599 15073 5748
spec 107 69 5748
mp 15054 15074 15075
mp 15020 15050 15076
= 15047 4979
= 15011 1
imp 15079 15030
spec 125 15047 5748
spec 15080 4979 15081
+ 13012 17
= 1 14867
= 14867 1
* 17 6008
+ 51 17
* 127 15087
= 15088 1
+ 17 13012
spec 9557 13012 9558
* 17 51
+ 15092 69
* 127 51
+ 15094 529
= 15095 1
= 15011 128
refl 15047
law 15098
subst 15097 69 13012 13724 15099
+ 1 529
= 15095 15101
spec 53 17 5748
refl 15093
law 15104
subst 15102 15092 17 15103 15105
subst 15096 15047 15090 15100 15106
* 127 246
+ 15094 450
= 15108 15109
* 142 8
+ 1965 1428
= 15111 15112
all 15113
spec 74 17 5748
spec 15114 51 15115
spec 15110 5 15116
subst 15089 15093 15090 15107 15117
subst 15089 15090 15083 15091 15118
= 14867 450
= 183 1
+ 5 51
= 25 42
spec 15 5 5748
spec 15123 51 15124
+ 17 51
= 1 15126
= 15126 1
+ 5 0
s 15129
+ 17 0
s 15131
= 15132 208
add0 5
law 15134
refl 15130
law 15136
subst 15133 15129 5 15135 15137
addS 5 0
law 15139
subst 15128 15130 6 15138 15140
refl 15122
law 15142
subst 15127 15122 6 15141 15143
subst 15121 15122 6008 15125 15144
refl 4979
law 15146
subst 15120 6 6008 15145 15147
subst 15085 15086 15083 15119 15148
subst 15084 4979 15083 15149 15147
subst 15079 15090 15083 15091 15100
subst 15079 15083 4979 15150 15151
mp 15078 15082 15152
mp 15016 15077 15153
mp 14955 15010 15154
intro 15155
mp 1836 5748 5748
intro 15157
intro 15158
mp 1838 5748 15159
intro 15160
dne 15161
mp 1836 15156 15162
intro 15163
mp 599 5748 5748
intro 15165
intro 15166
mp 1838 5748 15167
intro 15168
dne 15169
mp 599 15164 15170
intro 15171
mp 1839 15172 5748
mp 14876 5748 15173
intro 15174
gen 15175
mp 1841 14948 15176
intro 15177
dne 15178
intro 15179
intro 15180
gen 15181
gen 15182
gen 15183
mp 4988 14941 15184
intro 15185
+ 259 17
+ 15187 1
= 15188 150
imp 15189 89
all 15190
imp 15191 89
= 4968 15187
imp 15193 89
all 15194
imp 15195 89
s 3614
+ 15197 1
+ 262 127
= 15198 15199
imp 15200 89
all 15201
imp 15202 89
+ 15199 1
= 15204 5
imp 15205 89
all 15206
imp 15207 89
= 15198 5
imp 15209 89
all 15210
imp 15211 89
imp 15208 15212
imp 15203 15213
+ 1142 1
= 15215 17
imp 15216 89
all 15217
imp 15218 89
= 15215 5
imp 15220 89
all 15221
imp 15222 89
imp 123 15223
imp 15219 15224
all 15225
+ 282 5
s 150
spec 140 15228 5748
spec 15226 15227 15229
spec 15214 25 15230
= 15228 15227
= 4967 1
imp 15233 15212
spec 125 15228 5748
spec 15234 15227 15235
= 1 15187
s 143
= 260 15238
spec 11 127 5748
spec 15239 5 15240
refl 15227
law 15242
subst 15237 15227 15228 15241 15243
mp 15232 15236 15244
mp 15196 15231 15245
= 15204 7268
imp 15247 89
all 15248
imp 15249 89
imp 136 15250
imp 5266 15251
+ 876 17
+ 15253 1
= 15254 636
imp 15255 89
all 15256
imp 15257 89
imp 123 15258
imp 7572 15259
all 15260
= 3484 127
imp 15262 89
all 15263
imp 15264 89
+ 1296 17
+ 15266 1
= 15267 150
imp 15268 89
all 15269
imp 15270 89
imp 123 15271
imp 15265 15272
all 15273
all 15274
spec 159 282 5748
spec 15275 17 15276
spec 15261 5 15277
spec 15252 1 15278
mp 1761 15279 5748
mp 123 15280 5748
mp 15192 15246 15281
intro 15282
intro 15283
gen 15284
gen 15285
gen 15286
gen 15287
mp 4978 15186 15288
intro 15289
imp 1861 89
all 15291
imp 1415 2620
= 1868 261
imp 15294 89
all 15295
imp 15296 89
imp 15297 89
imp 255 15298
imp 15299 89
imp 437 15300
imp 15301 89
imp 15293 15302
imp 15303 89
imp 15304 89
all 15305
imp 15306 89
spec 1883 17 5748
spec 15307 5 15308
spec 2030 1 5748
= 14743 261
imp 15311 89
imp 2068 15312
imp 15313 89
imp 15314 89
all 15315
imp 15316 89
imp 540 15317
imp 15318 89
imp 1351 15319
imp 15320 89
imp 1350 2620
+ 1428 5
= 15323 261
imp 15324 89
all 15325
imp 15326 89
imp 15327 89
imp 2027 15328
imp 15329 89
imp 540 15330
imp 15331 89
imp 15322 15332
imp 15333 89
imp 15334 2029
imp 15321 15335
= 14631 673
imp 15337 89
imp 13793 15338
imp 15339 89
imp 15340 89
all 15341
imp 15342 89
imp 10624 15343
imp 15344 89
imp 1572 15345
imp 15346 89
imp 1509 2629
+ 1283 5
= 15349 673
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
imp 2068 15354
imp 15355 89
imp 10624 15356
imp 15357 89
imp 15348 15358
imp 15359 89
imp 15360 2070
imp 15347 15361
all 15362
= 2028 680
imp 15364 89
imp 2027 15365
imp 15366 89
imp 15367 89
all 15368
imp 15369 89
imp 654 15370
imp 15371 89
imp 1417 15372
imp 15373 89
imp 1233 2547
= 1850 680
imp 15376 89
all 15377
imp 15378 89
imp 15379 89
imp 599 15380
imp 15381 89
imp 654 15382
imp 15383 89
imp 15375 15384
imp 15385 89
imp 15386 14824
imp 15374 15387
all 15388
all 15389
spec 2097 127 5748
spec 15390 17 15391
spec 15363 5 15392
spec 15336 1 15393
mp 2039 15394 5748
mp 1861 15395 5748
mp 1836 15310 15396
intro 15397
mp 14734 5748 15398
intro 15399
gen 15400
mp 15292 15309 15401
intro 15402
dne 15403
intro 15404
gen 15405
gen 15406
gen 15407
mp 4966 15290 15408
intro 15409
imp 3791 3951
imp 5205 5368
all 15412
= 752 142
imp 15414 89
all 15415
imp 15416 89
imp 3478 6768
all 15418
all 15419
imp 2068 15420
spec 4949 127 5748
spec 15421 17 15422
mp 15417 15423 5748
spec 15413 1 15424
spec 15411 5 15425
mp 3453 15426 5748
mp 4153 15427 5748
intro 15428
mp 4153 5748 5748
intro 15430
intro 15431
mp 4951 5748 15432
intro 15433
dne 15434
mp 4153 15429 15435
intro 15436
mp 3453 5748 5748
intro 15438
intro 15439
mp 4951 5748 15440
intro 15441
dne 15442
mp 3453 15437 15443
intro 15444
mp 4952 15445 5748
mp 1415 5748 15446
intro 15447
gen 15448
mp 4954 5748 15449
intro 15450
dne 15451
intro 15452
intro 15453
gen 15454
gen 15455
gen 15456
mp 4960 15410 15457
intro 15458
mp 2699 5748 5748
intro 15460
intro 15461
mp 2701 5748 15462
intro 15463
dne 15464
mp 2698 15465 5748
mp 206 5748 15466
intro 15467
= 1428 17
imp 15469 89
all 15470
imp 15471 89
imp 15472 89
imp 3153 7350
spec 2600 5 5748
spec 15474 127 15475
= 260 261
imp 15477 89
all 15478
imp 15479 89
imp 6635 5443
imp 15480 15481
spec 14620 127 14622
spec 15482 17 15483
mp 15417 15484 5748
imp 3583 1287
all 15486
imp 15487 147
imp 147 15487
imp 15489 89
imp 15488 15490
imp 4105 927
all 15492
imp 15493 544
imp 544 15493
imp 15495 89
imp 15494 15496
imp 15497 89
imp 2591 15498
spec 3812 17 5748
spec 15499 127 15500
mp 2626 15501 5748
mp 15488 5748 5748
intro 15503
intro 15504
mp 15491 15502 15505
intro 15506
dne 15507
imp 3572 4599
imp 15509 89
imp 15510 89
imp 393 15511
imp 15512 89
imp 15513 89
all 15514
imp 15515 89
imp 15516 89
all 15517
imp 15518 89
= 5618 1298
imp 15520 89
all 15521
imp 15522 89
+ 1303 673
= 17 15524
imp 15525 89
all 15526
imp 15527 89
imp 15528 89
imp 15523 15529
imp 15530 89
imp 15531 89
imp 4094 15532
imp 15533 89
imp 15534 89
imp 393 15535
imp 15536 89
imp 15537 89
all 15538
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
imp 4105 13874
imp 15543 15544
imp 4189 119
imp 3685 15546
all 15547
spec 3482 127 5748
spec 15548 17 15549
spec 15545 1 15550
mp 15519 15551 5748
mp 3583 15552 5748
subst 1597 17 1 15553 5748
intro 15554
gen 15555
mp 15487 15508 15556
mp 147 15485 15557
mp 14599 14600 15558
intro 15559
mp 15473 15476 15560
spec 6589 1 15561
mp 2702 15562 5748
mp 206 5748 15563
intro 15564
mp 2698 15468 15565
intro 15566
dne 15567
intro 15568
intro 15569
gen 15570
gen 15571
intro 15572
gen 15573
gen 15574
mp 4950 15459 15575
intro 15576
imp 2273 2620
+ 1554 5
= 15579 261
imp 15580 89
all 15581
imp 15582 89
imp 15583 89
imp 13793 15584
imp 15585 89
imp 11087 15586
imp 15587 89
imp 15578 15588
imp 15589 89
imp 15590 89
all 15591
imp 1415 2629
= 1868 673
imp 15594 89
all 15595
imp 15596 89
imp 15597 89
imp 255 15598
imp 15599 89
imp 437 15600
imp 15601 89
imp 15593 15602
imp 15603 89
imp 15604 89
all 15605
imp 15606 89
spec 1883 127 5748
spec 15607 142 15608
= 17 9519
* 2282 1249
= 184 15611
imp 15612 89
all 15613
imp 15614 89
imp 15615 3350
all 15616
all 15617
* 1249 777
s 15619
* 15620 5
s 15621
= 752 15622
imp 15623 89
all 15624
imp 15625 89
* 1 15622
+ 15627 127
= 17 15628
imp 15629 89
all 15630
imp 15631 89
imp 15632 89
imp 15626 15633
imp 15634 89
imp 15635 89
imp 15618 15636
imp 15637 89
imp 15638 89
imp 393 15639
imp 15640 89
imp 15641 89
all 15642
imp 15643 89
imp 15644 89
all 15645
imp 15646 89
imp 15647 13928
imp 15648 89
imp 15649 89
all 15650
imp 15651 89
imp 15652 89
all 15653
* 3505 1511
= 184 15655
imp 15656 89
all 15657
imp 15658 89
imp 15659 3350
all 15660
all 15661
* 1511 810
s 15663
* 15664 5
s 15665
= 752 15666
imp 15667 89
all 15668
imp 15669 89
* 1 15666
+ 15671 127
= 17 15672
imp 15673 89
all 15674
imp 15675 89
imp 15676 89
imp 15670 15677
imp 15678 89
imp 15679 89
imp 15662 15680
imp 15681 89
imp 15682 89
imp 393 15683
imp 15684 89
imp 15685 89
all 15686
imp 15687 89
imp 15688 89
all 15689
imp 15690 89
imp 15691 4081
imp 15692 89
imp 15693 89
all 15694
imp 15695 89
imp 15696 89
all 15697
imp 15698 89
spec 4090 1138 5748
spec 15699 261 15700
+ 17 142
= 127 15702
imp 6804 1509
imp 3654 6821
all 15705
all 15706
imp 15707 4178
imp 15708 89
imp 15709 89
imp 393 15710
imp 15711 89
imp 15712 89
all 15713
imp 15714 89
imp 15715 89
all 15716
imp 15717 89
imp 15718 4058
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
imp 15723 13911
imp 15724 89
imp 15725 89
imp 4191 15726
imp 15727 89
imp 15728 89
imp 15704 15729
imp 15730 89
imp 15731 89
all 15732
imp 15733 89
imp 6799 15734
imp 6866 1350
imp 15736 89
imp 15735 15737
imp 15738 89
imp 15739 89
imp 4189 15740
imp 15741 89
imp 15742 89
all 15743
imp 15744 89
imp 15691 14341
imp 15746 89
imp 15747 89
all 15748
imp 15749 89
imp 13133 13975
imp 15751 89
imp 15752 89
all 15753
imp 15754 89
+ 1 261
= 5 15756
imp 15755 15757
imp 15750 15758
* 3534 2282
= 184 15760
imp 15761 89
all 15762
imp 15763 89
imp 15764 3350
all 15765
all 15766
s 15611
* 15768 5
s 15769
= 752 15770
imp 15771 89
all 15772
imp 15773 89
* 1 15770
+ 15775 127
= 17 15776
imp 15777 89
all 15778
imp 15779 89
imp 15780 89
imp 15774 15781
imp 15782 89
imp 15783 89
imp 15767 15784
imp 15785 89
imp 15786 89
imp 393 15787
imp 15788 89
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
all 15793
imp 15794 89
imp 15795 14394
imp 15796 89
imp 15797 89
all 15798
imp 15799 89
imp 13265 14436
imp 15801 89
imp 15802 89
all 15803
imp 15804 89
= 5 13694
imp 15805 15806
imp 15800 15807
all 15808
* 3496 777
= 184 15810
imp 15811 89
all 15812
imp 15813 89
imp 15814 3350
all 15815
all 15816
* 3505 673
s 15818
* 15819 5
s 15820
= 752 15821
imp 15822 89
all 15823
imp 15824 89
* 1 15821
+ 15826 127
= 17 15827
imp 15828 89
all 15829
imp 15830 89
imp 15831 89
imp 15825 15832
imp 15833 89
imp 15834 89
imp 15817 15835
imp 15836 89
imp 15837 89
imp 393 15838
imp 15839 89
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
all 15844
imp 15845 89
imp 15846 14498
imp 15847 89
imp 15848 89
all 15849
imp 15850 89
imp 15851 14546
all 15852
all 15853
spec 4911 673 5748
mp 2272 15855 5748
spec 15854 142 15856
spec 15809 1 15857
spec 15759 17 15858
mp 15652 15859 5748
mp 15745 15860 5748
+ 15611 680
= 184 15862
imp 15863 89
all 15864
imp 15865 89
imp 15866 3350
all 15867
all 15868
+ 15619 261
s 15870
* 15871 5
s 15872
= 752 15873
imp 15874 89
all 15875
imp 15876 89
* 1 15873
+ 15878 127
= 17 15879
imp 15880 89
all 15881
imp 15882 89
imp 15883 89
imp 15877 15884
imp 15885 89
imp 15886 89
imp 15869 15887
imp 15888 89
imp 15889 89
imp 393 15890
imp 15891 89
imp 15892 89
all 15893
imp 15894 89
imp 15895 89
all 15896
imp 15897 89
imp 15898 14291
imp 15899 89
imp 15900 89
all 15901
imp 15902 89
+ 15655 777
= 184 15904
imp 15905 89
all 15906
imp 15907 89
imp 15908 3350
all 15909
all 15910
+ 15663 673
s 15912
* 15913 5
s 15914
= 752 15915
imp 15916 89
all 15917
imp 15918 89
* 1 15915
+ 15920 127
= 17 15921
imp 15922 89
all 15923
imp 15924 89
imp 15925 89
imp 15919 15926
imp 15927 89
imp 15928 89
imp 15911 15929
imp 15930 89
imp 15931 89
imp 393 15932
imp 15933 89
imp 15934 89
all 15935
imp 15936 89
imp 15937 89
all 15938
imp 15939 89
imp 7753 2636
imp 1415 2636
imp 3841 7770
all 15943
all 15944
imp 15945 10822
imp 15946 89
imp 15947 89
imp 393 15948
imp 15949 89
imp 15950 89
all 15951
imp 15952 89
imp 15953 89
all 15954
imp 15955 89
imp 15956 4058
imp 15957 89
imp 15958 89
all 15959
imp 15960 89
imp 15961 13958
imp 15962 89
imp 15963 89
imp 15942 15964
imp 15965 89
imp 15966 89
imp 15941 15967
imp 15968 89
imp 15969 89
all 15970
imp 15971 89
imp 7748 15972
imp 7815 2273
imp 15974 89
imp 15973 15975
imp 15976 89
imp 15977 89
imp 15940 15978
imp 15979 89
imp 15980 89
all 15981
imp 15982 89
imp 15691 13975
imp 15984 89
imp 15985 89
all 15986
imp 15987 89
imp 15988 9518
imp 15983 15989
+ 15760 810
= 184 15991
imp 15992 89
all 15993
imp 15994 89
imp 15995 3350
all 15996
all 15997
s 15862
* 15999 5
s 16000
= 752 16001
imp 16002 89
all 16003
imp 16004 89
* 1 16001
+ 16006 127
= 17 16007
imp 16008 89
all 16009
imp 16010 89
imp 16011 89
imp 16005 16012
imp 16013 89
imp 16014 89
imp 15998 16015
imp 16016 89
imp 16017 89
imp 393 16018
imp 16019 89
imp 16020 89
all 16021
imp 16022 89
imp 16023 89
all 16024
imp 16025 89
imp 16026 14394
imp 16027 89
imp 16028 89
all 16029
imp 16030 89
imp 15795 14436
imp 16032 89
imp 16033 89
all 16034
imp 16035 89
imp 16036 119
imp 16031 16037
all 16038
* 3496 3505
+ 16040 777
= 184 16041
imp 16042 89
all 16043
imp 16044 89
imp 16045 3350
all 16046
all 16047
+ 15655 673
s 16049
* 16050 5
s 16051
= 752 16052
imp 16053 89
all 16054
imp 16055 89
* 1 16052
+ 16057 127
= 17 16058
imp 16059 89
all 16060
imp 16061 89
imp 16062 89
imp 16056 16063
imp 16064 89
imp 16065 89
imp 16048 16066
imp 16067 89
imp 16068 89
imp 393 16069
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
imp 16074 89
all 16075
imp 16076 89
imp 16077 14498
imp 16078 89
imp 16079 89
all 16080
imp 16081 89
= 184 16040
imp 16083 89
all 16084
imp 16085 89
imp 16086 3350
all 16087
all 16088
s 15655
* 16090 5
s 16091
= 752 16092
imp 16093 89
all 16094
imp 16095 89
* 1 16092
+ 16097 127
= 17 16098
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
imp 16096 16103
imp 16104 89
imp 16105 89
imp 16089 16106
imp 16107 89
imp 16108 89
imp 393 16109
imp 16110 89
imp 16111 89
all 16112
imp 16113 89
imp 16114 89
all 16115
imp 16116 89
imp 16117 14540
imp 16118 89
imp 16119 89
all 16120
imp 16121 89
imp 16122 119
imp 16082 16123
all 16124
all 16125
imp 14077 16126
* 7681 810
+ 16128 777
= 184 16129
imp 16130 89
all 16131
imp 16132 89
imp 16133 3350
all 16134
all 16135
* 3534 680
+ 16137 673
s 16138
* 16139 5
s 16140
= 752 16141
imp 16142 89
all 16143
imp 16144 89
* 1 16141
+ 16146 127
= 17 16147
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
imp 16145 16152
imp 16153 89
imp 16154 89
imp 16136 16155
imp 16156 89
imp 16157 89
imp 393 16158
imp 16159 89
imp 16160 89
all 16161
imp 16162 89
imp 16163 89
all 16164
imp 16165 89
imp 8278 1350
imp 1292 8296
all 16168
all 16169
imp 16170 1312
imp 16171 89
imp 16172 89
imp 393 16173
imp 16174 89
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
all 16179
imp 16180 89
imp 16181 4058
imp 16182 89
imp 16183 89
all 16184
imp 16185 89
imp 2454 8325
imp 8319 16187
imp 16188 89
imp 16186 16189
imp 16190 89
imp 16191 89
imp 4106 16192
imp 16193 89
imp 16194 89
imp 16167 16195
imp 16196 89
imp 16197 89
all 16198
imp 16199 89
imp 8273 16200
imp 8341 1233
imp 16202 89
imp 16201 16203
imp 16204 89
imp 16205 89
imp 16166 16206
imp 16207 89
imp 16208 89
all 16209
imp 16210 89
= 184 16128
imp 16212 89
all 16213
imp 16214 89
imp 16215 3350
all 16216
all 16217
s 16137
* 16219 5
s 16220
= 752 16221
imp 16222 89
all 16223
imp 16224 89
* 1 16221
+ 16226 127
= 17 16227
imp 16228 89
all 16229
imp 16230 89
imp 16231 89
imp 16225 16232
imp 16233 89
imp 16234 89
imp 16218 16235
imp 16236 89
imp 16237 89
imp 393 16238
imp 16239 89
imp 16240 89
all 16241
imp 16242 89
imp 16243 89
all 16244
imp 16245 89
imp 8278 1233
imp 1180 8296
all 16248
all 16249
imp 16250 1367
imp 16251 89
imp 16252 89
imp 393 16253
imp 16254 89
imp 16255 89
all 16256
imp 16257 89
imp 16258 89
all 16259
imp 16260 89
imp 16261 4058
imp 16262 89
imp 16263 89
all 16264
imp 16265 89
imp 16266 16189
imp 16267 89
imp 16268 89
imp 4056 16269
imp 16270 89
imp 16271 89
imp 16247 16272
imp 16273 89
imp 16274 89
all 16275
imp 16276 89
imp 8273 16277
imp 8341 1415
imp 16279 89
imp 16278 16280
imp 16281 89
imp 16282 89
imp 16246 16283
imp 16284 89
imp 16285 89
all 16286
imp 16287 89
imp 16288 119
imp 16211 16289
all 16290
all 16291
imp 14114 16292
all 16293
spec 4500 673 5748
spec 16294 142 16295
spec 16127 5 16296
+ 2320 17
= 16298 673
imp 16299 89
all 16300
imp 16301 89
imp 16302 89
imp 1011 16303
= 5 261
imp 2636 16305
imp 16304 89
imp 14061 16307
imp 16308 89
imp 16306 16309
mp 16308 5748 5748
intro 16311
intro 16312
mp 16310 5748 16313
intro 16314
dne 16315
spec 14177 673 14182
spec 117 51 5748
mp 14175 16317 16318
mp 2261 5748 5748
intro 16320
intro 16321
mp 2271 5748 16322
intro 16323
dne 16324
mp 2261 16319 16325
mp 14061 16316 16326
mp 1011 5748 5748
intro 16328
intro 16329
mp 16304 16327 16330
intro 16331
dne 16332
mp 1011 16297 16333
spec 16039 127 16334
spec 15990 1 16335
imp 3378 15978
imp 16337 89
imp 16338 89
all 16339
imp 16340 89
+ 14052 5
+ 14062 17
= 1 16343
imp 16310 89
imp 2636 1509
imp 14077 14065
imp 16347 89
imp 16348 89
all 16349
imp 16350 89
imp 14061 16351
imp 16352 89
imp 16346 16353
imp 16354 89
imp 8475 2273
* 777 673
+ 16357 1
= 16358 680
imp 16359 89
imp 14114 16360
imp 16361 89
imp 16362 89
all 16363
imp 16364 89
imp 14098 16365
imp 16366 89
imp 16356 16367
imp 16368 89
imp 8475 2547
+ 6742 5
= 16371 680
imp 16372 89
all 16373
imp 16374 89
imp 16375 89
imp 14077 16376
imp 16377 89
imp 14098 16378
imp 16379 89
imp 16370 16380
imp 16381 89
imp 16382 14064
imp 16369 16383
= 14134 777
imp 16385 89
imp 14148 16386
imp 16387 89
imp 16388 89
all 16389
imp 16390 89
imp 10345 16391
imp 16392 89
imp 10004 16393
imp 16394 89
imp 5536 2266
+ 6845 5
= 16397 777
imp 16398 89
all 16399
imp 16400 89
imp 16401 89
imp 14114 16402
imp 16403 89
imp 10345 16404
imp 16405 89
imp 16396 16406
imp 16407 89
imp 16408 14117
imp 16395 16409
all 16410
= 2028 810
imp 16412 89
imp 2027 16413
imp 16414 89
imp 16415 89
all 16416
imp 16417 89
imp 654 16418
imp 16419 89
imp 1417 16420
imp 16421 89
imp 1233 6793
= 1850 810
imp 16424 89
all 16425
imp 16426 89
imp 16427 89
imp 599 16428
imp 16429 89
imp 654 16430
imp 16431 89
imp 16423 16432
imp 16433 89
= 1835 777
imp 16434 16435
imp 16422 16436
all 16437
all 16438
spec 2097 261 5748
spec 16439 673 16440
spec 16411 142 16441
spec 16384 5 16442
mp 16355 16443 5748
mp 16345 16444 5748
refl 16342
law 16446
subst 16344 16342 261 16445 16447
subst 16341 261 16342 16448 5748
mp 15903 16336 16449
mp 15652 16450 5748
subst 9518 1 15702 15861 16451
mp 15703 5748 16452
intro 16453
gen 16454
mp 15654 15701 16455
intro 16456
dne 16457
mp 15610 5748 16458
intro 16459
gen 16460
mp 15592 15609 16461
intro 16462
dne 16463
intro 16464
intro 16465
gen 16466
gen 16467
intro 16468
intro 16469
gen 16470
gen 16471
gen 16472
mp 4944 15577 16473
intro 16474
* 810 3658
= 184 16476
imp 16477 89
all 16478
imp 16479 89
imp 16480 3350
all 16481
all 16482
* 680 876
s 16484
* 16485 5
s 16486
= 752 16487
imp 16488 89
all 16489
imp 16490 89
* 1 16487
+ 16492 127
= 17 16493
imp 16494 89
all 16495
imp 16496 89
imp 16497 89
imp 16491 16498
imp 16499 89
imp 16500 89
imp 16483 16501
imp 16502 89
imp 16503 89
imp 393 16504
imp 16505 89
imp 16506 89
all 16507
imp 16508 89
imp 16509 89
all 16510
imp 16511 89
imp 16512 4290
imp 16513 89
imp 16514 89
all 16515
imp 16516 89
imp 5646 3350
all 16518
all 16519
imp 5642 89
imp 16520 16521
imp 16522 89
imp 16523 89
imp 393 16524
imp 16525 89
imp 16526 89
all 16527
imp 16528 89
imp 16529 89
all 16530
imp 16531 89
imp 16532 4899
imp 16533 89
imp 16534 89
all 16535
imp 16536 89
+ 1 183
= 5 16538
imp 16537 16539
imp 16517 16540
all 16541
all 16542
imp 4909 16543
all 16544
* 777 0
= 184 16546
imp 16547 89
all 16548
imp 16549 89
imp 16550 3350
all 16551
all 16552
* 673 0
s 16554
* 16555 5
s 16556
= 752 16557
imp 16558 89
all 16559
imp 16560 89
* 1 16557
+ 16562 127
= 17 16563
imp 16564 89
all 16565
imp 16566 89
imp 16567 89
imp 16561 16568
imp 16569 89
imp 16570 89
imp 16553 16571
imp 16572 89
imp 16573 89
imp 393 16574
imp 16575 89
imp 16576 89
all 16577
imp 16578 89
imp 16579 89
all 16580
imp 16581 89
imp 16582 4129
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
imp 3426 4154
imp 16588 89
imp 16589 89
all 16590
imp 16591 89
+ 1 0
= 5 16593
imp 16592 16594
imp 16587 16595
all 16596
all 16597
ind 4909
= 1 15129
add0 1
law 16601
refl 16593
law 16603
subst 16600 16593 1 16602 16604
imp 3426 4129
imp 16606 89
imp 16607 89
all 16608
imp 16609 89
imp 3426 4230
imp 16611 89
imp 16612 89
all 16613
imp 16614 89
imp 3426 4899
imp 16616 89
imp 16617 89
all 16618
imp 16619 89
imp 16620 2074
imp 16615 16621
imp 3426 4428
imp 16623 89
imp 16624 89
all 16625
imp 16626 89
imp 3426 4488
imp 16628 89
imp 16629 89
all 16630
imp 16631 89
imp 16632 119
imp 16627 16633
all 16634
imp 16592 119
imp 16610 16636
all 16637
all 16638
spec 4164 0 5748
spec 16639 17 16640
spec 16635 5 16641
spec 16622 1 16642
imp 3378 4230
imp 16644 89
imp 16645 89
all 16646
imp 16647 89
* 17 0
mul0 17
law 16650
subst 16648 16649 0 16651 5748
mp 16610 16643 16652
mp 16592 16653 5748
subst 2074 1 16593 16605 16654
intro 16655
intro 16656
gen 16657
gen 16658
mp 16598 16599 16659
imp 4493 89
all 16661
* 1511 1249
= 184 16663
imp 16664 89
all 16665
imp 16666 89
imp 16667 3350
all 16668
all 16669
s 4821
* 16671 5
s 16672
= 752 16673
imp 16674 89
all 16675
imp 16676 89
* 1 16673
+ 16678 127
= 17 16679
imp 16680 89
all 16681
imp 16682 89
imp 16683 89
imp 16677 16684
imp 16685 89
imp 16686 89
imp 16670 16687
imp 16688 89
imp 16689 89
imp 393 16690
imp 16691 89
imp 16692 89
all 16693
imp 16694 89
imp 16695 89
all 16696
imp 16697 89
imp 16698 4081
imp 16699 89
imp 16700 89
all 16701
imp 16702 89
imp 16703 89
all 16704
imp 16705 89
spec 4090 529 5748
spec 16706 127 16707
+ 5 282
= 17 16709
imp 4189 13863
imp 16711 89
imp 16712 89
all 16713
imp 16714 89
imp 16715 89
all 16716
imp 13133 4081
imp 16718 89
imp 16719 89
all 16720
imp 16721 89
imp 16722 89
all 16723
imp 16724 89
spec 4090 127 5748
spec 16725 142 16726
+ 17 259
= 127 16728
= 876 0
imp 16730 1415
= 64 1296
imp 16732 89
imp 6732 16733
imp 16734 89
imp 16735 89
all 16736
imp 16737 89
imp 16730 89
imp 16739 6747
imp 6741 16740
imp 16741 89
imp 16738 16742
imp 16743 89
imp 16744 89
imp 16731 16745
imp 16746 89
imp 16747 89
imp 6702 16748
imp 16749 89
imp 16750 89
all 16751
imp 16752 89
imp 2272 16753
imp 16754 6765
imp 16755 89
imp 16756 89
all 16757
= 1296 0
imp 16759 1415
= 64 3658
imp 16761 89
imp 1057 16762
imp 16763 89
imp 16764 89
all 16765
imp 16766 89
imp 16759 89
imp 16768 1482
imp 1480 16769
imp 16770 89
imp 16767 16771
imp 16772 89
imp 16773 89
imp 16760 16774
imp 16775 89
imp 16776 89
imp 1467 16777
imp 16778 89
imp 16779 89
all 16780
imp 16781 89
imp 1693 16782
imp 16783 1697
imp 16784 89
imp 16785 89
all 16786
imp 16787 89
spec 1808 259 5748
spec 16788 261 16789
+ 127 262
= 142 16791
= 261 1
+ 25 51
+ 13 51
+ 142 876
= 16795 16796
+ 5 261
imp 13133 14024
imp 16799 89
imp 16800 89
all 16801
imp 16802 89
* 2282 1511
= 184 16804
imp 16805 89
all 16806
imp 16807 89
imp 16808 3350
all 16809
all 16810
s 4367
* 16812 5
s 16813
= 752 16814
imp 16815 89
all 16816
imp 16817 89
* 1 16814
+ 16819 127
= 17 16820
imp 16821 89
all 16822
imp 16823 89
imp 16824 89
imp 16818 16825
imp 16826 89
imp 16827 89
imp 16811 16828
imp 16829 89
imp 16830 89
imp 393 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
imp 16836 89
all 16837
imp 16838 89
imp 16839 15740
imp 16840 89
imp 16841 89
all 16842
imp 16843 89
* 3505 2282
= 184 16845
imp 16846 89
all 16847
imp 16848 89
imp 16849 3350
all 16850
all 16851
s 16663
* 16853 5
s 16854
= 752 16855
imp 16856 89
all 16857
imp 16858 89
* 1 16855
+ 16860 127
= 17 16861
imp 16862 89
all 16863
imp 16864 89
imp 16865 89
imp 16859 16866
imp 16867 89
imp 16868 89
imp 16852 16869
imp 16870 89
imp 16871 89
imp 393 16872
imp 16873 89
imp 16874 89
all 16875
imp 16876 89
imp 16877 89
all 16878
imp 16879 89
imp 7753 2273
imp 3619 7770
all 16882
all 16883
imp 16884 8656
imp 16885 89
imp 16886 89
imp 393 16887
imp 16888 89
imp 16889 89
all 16890
imp 16891 89
imp 16892 89
all 16893
imp 16894 89
imp 16895 4058
imp 16896 89
imp 16897 89
all 16898
imp 16899 89
imp 16900 13958
imp 16901 89
imp 16902 89
imp 8623 16903
imp 16904 89
imp 16905 89
imp 16881 16906
imp 16907 89
imp 16908 89
all 16909
imp 16910 89
imp 7748 16911
imp 7815 1509
imp 16913 89
imp 16912 16914
imp 16915 89
imp 16916 89
imp 16880 16917
imp 16918 89
imp 16919 89
all 16920
imp 16921 89
imp 13265 13975
imp 16923 89
imp 16924 89
all 16925
imp 16926 89
= 127 13694
imp 16927 16928
imp 16922 16929
* 3534 3505
= 184 16931
imp 16932 89
all 16933
imp 16934 89
imp 16935 3350
all 16936
all 16937
s 16804
* 16939 5
s 16940
= 752 16941
imp 16942 89
all 16943
imp 16944 89
* 1 16941
+ 16946 127
= 17 16947
imp 16948 89
all 16949
imp 16950 89
imp 16951 89
imp 16945 16952
imp 16953 89
imp 16954 89
imp 16938 16955
imp 16956 89
imp 16957 89
imp 393 16958
imp 16959 89
imp 16960 89
all 16961
imp 16962 89
imp 16963 89
all 16964
imp 16965 89
imp 16966 14394
imp 16967 89
imp 16968 89
all 16969
imp 16970 89
imp 13434 14436
imp 16972 89
imp 16973 89
all 16974
imp 16975 89
+ 1 680
= 5 16977
imp 16976 16978
imp 16971 16979
all 16980
spec 16981 17 5748
spec 16930 5 16982
mp 16844 16983 5748
mp 16803 16984 5748
subst 1708 17 16798 16985 12537
+ 17 673
+ 16987 5
+ 16988 51
+ 1 876
= 16989 16990
= 184 5100
imp 16992 89
all 16993
imp 16994 89
imp 16995 3350
all 16996
all 16997
s 3623
* 16999 5
s 17000
= 752 17001
imp 17002 89
all 17003
imp 17004 89
* 1 17001
+ 17006 127
= 17 17007
imp 17008 89
all 17009
imp 17010 89
imp 17011 89
imp 17005 17012
imp 17013 89
imp 17014 89
imp 16998 17015
imp 17016 89
imp 17017 89
imp 393 17018
imp 17019 89
imp 17020 89
all 17021
imp 17022 89
imp 17023 89
all 17024
imp 17025 89
imp 17026 14291
imp 17027 89
imp 17028 89
all 17029
imp 17030 89
imp 7753 1509
imp 3654 7770
all 17033
all 17034
imp 17035 4178
imp 17036 89
imp 17037 89
imp 393 17038
imp 17039 89
imp 17040 89
all 17041
imp 17042 89
imp 17043 89
all 17044
imp 17045 89
imp 17046 4058
imp 17047 89
imp 17048 89
all 17049
imp 17050 89
imp 17051 13958
imp 17052 89
imp 17053 89
imp 4191 17054
imp 17055 89
imp 17056 89
imp 17032 17057
imp 17058 89
imp 17059 89
all 17060
imp 17061 89
imp 7748 17062
imp 7815 1350
imp 17064 89
imp 17063 17065
imp 17066 89
imp 17067 89
imp 13265 17068
imp 17069 89
imp 17070 89
all 17071
imp 17072 89
= 184 3542
imp 17074 89
all 17075
imp 17076 89
imp 17077 3350
all 17078
all 17079
s 3845
* 17081 5
s 17082
= 752 17083
imp 17084 89
all 17085
imp 17086 89
* 1 17083
+ 17088 127
= 17 17089
imp 17090 89
all 17091
imp 17092 89
imp 17093 89
imp 17087 17094
imp 17095 89
imp 17096 89
imp 17080 17097
imp 17098 89
imp 17099 89
imp 393 17100
imp 17101 89
imp 17102 89
all 17103
imp 17104 89
imp 17105 89
all 17106
imp 17107 89
imp 17108 15978
imp 17109 89
imp 17110 89
all 17111
imp 17112 89
imp 6835 16762
imp 17114 89
imp 17115 89
all 17116
imp 17117 89
imp 16768 6850
imp 6844 17119
imp 17120 89
imp 17118 17121
imp 17122 89
imp 17123 89
imp 16760 17124
imp 17125 89
imp 17126 89
imp 6805 17127
imp 17128 89
imp 17129 89
all 17130
imp 17131 89
imp 6799 17132
imp 17133 6868
imp 17134 89
= 142 25
imp 17135 17136
imp 17113 17137
imp 17073 17138
imp 7929 2273
imp 3619 7946
all 17141
all 17142
imp 17143 8656
imp 17144 89
imp 17145 89
imp 393 17146
imp 17147 89
imp 17148 89
all 17149
imp 17150 89
imp 17151 89
all 17152
imp 17153 89
imp 17154 4058
imp 17155 89
imp 17156 89
all 17157
imp 17158 89
imp 17159 14377
imp 17160 89
imp 17161 89
imp 8623 17162
imp 17163 89
imp 17164 89
imp 17140 17165
imp 17166 89
imp 17167 89
all 17168
imp 17169 89
imp 7924 17170
imp 7991 1509
imp 17172 89
imp 17171 17173
imp 17174 89
imp 17175 89
imp 13434 17176
imp 17177 89
imp 17178 89
all 17179
imp 17180 89
= 184 3506
imp 17182 89
all 17183
imp 17184 89
imp 17185 3350
all 17186
all 17187
s 5100
* 17189 5
s 17190
= 752 17191
imp 17192 89
all 17193
imp 17194 89
* 1 17191
+ 17196 127
= 17 17197
imp 17198 89
all 17199
imp 17200 89
imp 17201 89
imp 17195 17202
imp 17203 89
imp 17204 89
imp 17188 17205
imp 17206 89
imp 17207 89
imp 393 17208
imp 17209 89
imp 17210 89
all 17211
imp 17212 89
imp 17213 89
all 17214
imp 17215 89
imp 17216 14394
imp 17217 89
imp 17218 89
all 17219
imp 17220 89
= 3658 0
imp 17222 1415
= 64 3623
imp 17224 89
imp 7784 17225
imp 17226 89
imp 17227 89
all 17228
imp 17229 89
imp 17222 89
imp 17231 7799
imp 7793 17232
imp 17233 89
imp 17230 17234
imp 17235 89
imp 17236 89
imp 17223 17237
imp 17238 89
imp 17239 89
imp 7754 17240
imp 17241 89
imp 17242 89
all 17243
imp 17244 89
imp 7748 17245
imp 17246 7817
imp 17247 89
= 5 128
imp 17248 17249
imp 17221 17250
imp 17181 17251
all 17252
imp 3541 9643
imp 17254 89
imp 17255 89
imp 393 17256
imp 17257 89
imp 17258 89
all 17259
imp 17260 89
imp 17261 89
all 17262
imp 17263 89
imp 8037 1509
imp 3654 8054
all 17266
all 17267
imp 17268 4178
imp 17269 89
imp 17270 89
imp 393 17271
imp 17272 89
imp 17273 89
all 17274
imp 17275 89
imp 17276 89
all 17277
imp 17278 89
imp 17279 4058
imp 17280 89
imp 17281 89
all 17282
imp 17283 89
imp 17284 14481
imp 17285 89
imp 17286 89
imp 4191 17287
imp 17288 89
imp 17289 89
imp 17265 17290
imp 17291 89
imp 17292 89
all 17293
imp 17294 89
imp 8032 17295
imp 8099 1350
imp 17297 89
imp 17296 17298
imp 17299 89
imp 17300 89
imp 17264 17301
imp 17302 89
imp 17303 89
all 17304
imp 17305 89
= 184 7689
imp 17307 89
all 17308
imp 17309 89
imp 17310 3350
all 17311
all 17312
s 3542
* 17314 5
s 17315
= 752 17316
imp 17317 89
all 17318
imp 17319 89
* 1 17316
+ 17321 127
= 17 17322
imp 17323 89
all 17324
imp 17325 89
imp 17326 89
imp 17320 17327
imp 17328 89
imp 17329 89
imp 17313 17330
imp 17331 89
imp 17332 89
imp 393 17333
imp 17334 89
imp 17335 89
all 17336
imp 17337 89
imp 17338 89
all 17339
imp 17340 89
imp 17341 14498
imp 17342 89
imp 17343 89
all 17344
imp 17345 89
= 3623 0
imp 17347 1415
= 64 3845
imp 17349 89
imp 7960 17350
imp 17351 89
imp 17352 89
all 17353
imp 17354 89
imp 17347 89
imp 17356 7975
imp 7969 17357
imp 17358 89
imp 17355 17359
imp 17360 89
imp 17361 89
imp 17348 17362
imp 17363 89
imp 17364 89
imp 7930 17365
imp 17366 89
imp 17367 89
all 17368
imp 17369 89
imp 7924 17370
imp 17371 7993
imp 17372 89
imp 17373 4323
imp 17346 17374
imp 17306 17375
all 17376
all 17377
imp 10660 4230
imp 17379 89
imp 17380 89
all 17381
imp 17382 89
= 184 7865
imp 17384 89
all 17385
imp 17386 89
imp 17387 3350
all 17388
all 17389
s 3506
* 17391 5
s 17392
= 752 17393
imp 17394 89
all 17395
imp 17396 89
* 1 17393
+ 17398 127
= 17 17399
imp 17400 89
all 17401
imp 17402 89
imp 17403 89
imp 17397 17404
imp 17405 89
imp 17406 89
imp 17390 17407
imp 17408 89
imp 17409 89
imp 393 17410
imp 17411 89
imp 17412 89
all 17413
imp 17414 89
imp 17415 89
all 17416
imp 17417 89
imp 17418 4290
imp 17419 89
imp 17420 89
all 17421
imp 17422 89
= 3845 0
imp 17424 1415
= 64 5100
imp 17426 89
imp 1279 17427
imp 17428 89
imp 17429 89
all 17430
imp 17431 89
imp 17424 89
imp 17433 1288
imp 1248 17434
imp 17435 89
imp 17432 17436
imp 17437 89
imp 17438 89
imp 17425 17439
imp 17440 89
imp 17441 89
imp 2677 17442
imp 17443 89
imp 17444 89
all 17445
imp 17446 89
imp 2626 17447
imp 17448 2700
imp 17449 89
imp 17450 4323
imp 17423 17451
imp 17383 17452
all 17453
all 17454
all 17455
spec 4330 261 5748
spec 17456 673 17457
spec 17378 5 17458
spec 17253 127 17459
spec 17139 1 17460
mp 16803 17461 5748
mp 17031 17462 5748
mp 16756 17463 5748
subst 2620 127 8 17464 6951
= 16989 1
+ 1 16798
+ 51 17467
+ 8 262
+ 18 876
= 1 17470
= 17470 1
+ 51 261
+ 13 17473
+ 51 673
+ 9529 17475
= 17476 1
+ 51 16798
+ 1 17478
+ 5 246
= 17480 6972
spec 34 1 5748
spec 33 51 17482
spec 17481 16798 17483
+ 5 17473
+ 1 17485
+ 17 17475
+ 5 17487
= 17488 8
+ 17 246
+ 51 25
= 17490 17491
+ 5 128
= 9572 17493
all 17494
spec 34 5 5748
spec 17495 51 17496
spec 17492 261 17497
refl 17486
law 17499
subst 17489 17485 17478 17498 17500
+ 9529 1
= 17502 31
spec 23 1 5748
spec 22 5 17504
spec 17503 17473 17505
subst 17477 17486 17479 17501 17506
subst 17477 17479 17468 17484 17507
+ 13 262
+ 9529 876
= 17510 17502
= 876 1
+ 261 51
spec 13695 51 13696
+ 673 51
= 1 17515
= 17515 1
+ 261 0
s 17518
+ 673 0
s 17520
= 17521 208
add0 261
law 17523
refl 17519
law 17525
subst 17522 17518 261 17524 17526
addS 261 0
law 17528
subst 17517 17519 262 17527 17529
refl 17513
law 17531
subst 17516 17513 262 17530 17532
subst 17512 17513 17473 17514 17533
refl 17509
law 17535
subst 17511 262 17473 17534 17536
= 17470 16990
spec 15123 1 15124
refl 17469
law 17540
subst 17538 8 13 17539 17541
subst 17472 17509 17474 17537 17542
subst 17472 17474 17468 17508 17543
subst 17471 17469 17468 17544 17541
+ 17467 51
+ 5 16987
+ 17547 51
= 17548 1
+ 16798 51
+ 1 17550
+ 16987 51
+ 5 17552
= 17553 8
= 17552 1
+ 5 17513
+ 17 17515
= 17557 25
refl 17556
law 17559
subst 17558 17513 17473 17514 17560
+ 16987 1
+ 17 1503
= 17562 17563
spec 9574 261 9575
spec 17564 51 17565
subst 17555 17556 17485 17561 17566
subst 17555 17485 17478 17498 17567
refl 17551
law 17569
subst 17554 17550 17478 17568 17570
+ 17547 1
+ 5 17562
= 17572 17573
spec 22 16798 17504
spec 17574 51 17575
subst 17549 17551 17479 17571 17576
subst 17549 17479 17468 17484 17577
= 16989 4689
+ 16798 1
= 16988 1
+ 5 15756
spec 17495 1 17496
spec 32 261 17583
+ 5 1344
+ 673 5
+ 17 17586
= 17587 25
spec 13695 1 13696
refl 17585
law 17590
subst 17588 1344 15756 17589 17591
spec 17564 1 17565
subst 17581 17585 17582 17592 17593
subst 17581 17582 17467 17584 17594
+ 17580 51
refl 17596
law 17597
subst 17579 17580 17467 17595 17598
subst 17466 17546 17468 17578 17599
subst 17466 17468 17469 17545 17600
subst 16991 8 127 17465 17601
subst 16797 16798 17 16986 17602
* 2282 5100
= 184 17604
imp 17605 89
all 17606
imp 17607 89
imp 17608 3350
all 17609
all 17610
s 4699
* 17612 5
s 17613
= 752 17614
imp 17615 89
all 17616
imp 17617 89
* 1 17614
+ 17619 127
= 17 17620
imp 17621 89
all 17622
imp 17623 89
imp 17624 89
imp 17618 17625
imp 17626 89
imp 17627 89
imp 17611 17628
imp 17629 89
imp 17630 89
imp 393 17631
imp 17632 89
imp 17633 89
all 17634
imp 17635 89
imp 17636 89
all 17637
imp 17638 89
imp 6804 2636
imp 3841 6821
all 17641
all 17642
imp 17643 10822
imp 17644 89
imp 17645 89
imp 393 17646
imp 17647 89
imp 17648 89
all 17649
imp 17650 89
imp 17651 89
all 17652
imp 17653 89
imp 17654 4058
imp 17655 89
imp 17656 89
all 17657
imp 17658 89
imp 17659 13911
imp 17660 89
imp 17661 89
imp 15942 17662
imp 17663 89
imp 17664 89
imp 17640 17665
imp 17666 89
imp 17667 89
all 17668
imp 17669 89
imp 6799 17670
imp 6866 2273
imp 17672 89
imp 17671 17673
imp 17674 89
imp 17675 89
imp 17639 17676
imp 17677 89
imp 17678 89
all 17679
imp 17680 89
* 3505 3542
= 184 17682
imp 17683 89
all 17684
imp 17685 89
imp 17686 3350
all 17687
all 17688
* 1511 3845
s 17690
* 17691 5
s 17692
= 752 17693
imp 17694 89
all 17695
imp 17696 89
* 1 17693
+ 17698 127
= 17 17699
imp 17700 89
all 17701
imp 17702 89
imp 17703 89
imp 17697 17704
imp 17705 89
imp 17706 89
imp 17689 17707
imp 17708 89
imp 17709 89
imp 393 17710
imp 17711 89
imp 17712 89
all 17713
imp 17714 89
imp 17715 89
all 17716
imp 17717 89
imp 7753 8475
imp 1415 8475
imp 5096 7770
all 17721
all 17722
imp 17723 13423
imp 17724 89
imp 17725 89
imp 393 17726
imp 17727 89
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
all 17732
imp 17733 89
imp 17734 4058
imp 17735 89
imp 17736 89
all 17737
imp 17738 89
imp 17739 13958
imp 17740 89
imp 17741 89
imp 17720 17742
imp 17743 89
imp 17744 89
imp 17719 17745
imp 17746 89
imp 17747 89
all 17748
imp 17749 89
imp 7748 17750
imp 7815 2636
imp 17752 89
imp 17751 17753
imp 17754 89
imp 17755 89
imp 17718 17756
imp 17757 89
imp 17758 89
all 17759
imp 17760 89
+ 128 51
= 261 17762
imp 17135 17763
imp 16922 17764
imp 17761 17765
* 3534 3506
= 184 17767
imp 17768 89
all 17769
imp 17770 89
imp 17771 3350
all 17772
all 17773
s 17604
* 17775 5
s 17776
= 752 17777
imp 17778 89
all 17779
imp 17780 89
* 1 17777
+ 17782 127
= 17 17783
imp 17784 89
all 17785
imp 17786 89
imp 17787 89
imp 17781 17788
imp 17789 89
imp 17790 89
imp 17774 17791
imp 17792 89
imp 17793 89
imp 393 17794
imp 17795 89
imp 17796 89
all 17797
imp 17798 89
imp 17799 89
all 17800
imp 17801 89
imp 7929 5536
imp 1415 5536
imp 3538 7946
all 17805
all 17806
imp 17807 9643
imp 17808 89
imp 17809 89
imp 393 17810
imp 17811 89
imp 17812 89
all 17813
imp 17814 89
imp 17815 89
all 17816
imp 17817 89
imp 17818 4058
imp 17819 89
imp 17820 89
all 17821
imp 17822 89
imp 17823 14377
imp 17824 89
imp 17825 89
imp 17804 17826
imp 17827 89
imp 17828 89
imp 17803 17829
imp 17830 89
imp 17831 89
all 17832
imp 17833 89
imp 7924 17834
imp 7991 8475
imp 17836 89
imp 17835 17837
imp 17838 89
imp 17839 89
imp 17802 17840
imp 17841 89
imp 17842 89
all 17843
imp 17844 89
= 673 4810
imp 17248 17846
imp 16971 17847
imp 17845 17848
all 17849
* 3496 7689
= 184 17851
imp 17852 89
all 17853
imp 17854 89
imp 17855 3350
all 17856
all 17857
s 17682
* 17859 5
s 17860
= 752 17861
imp 17862 89
all 17863
imp 17864 89
* 1 17861
+ 17866 127
= 17 17867
imp 17868 89
all 17869
imp 17870 89
imp 17871 89
imp 17865 17872
imp 17873 89
imp 17874 89
imp 17858 17875
imp 17876 89
imp 17877 89
imp 393 17878
imp 17879 89
imp 17880 89
all 17881
imp 17882 89
imp 17883 89
all 17884
imp 17885 89
imp 17886 17301
imp 17887 89
imp 17888 89
all 17889
imp 17890 89
* 3496 3534
= 184 17892
imp 17893 89
all 17894
imp 17895 89
imp 17896 3350
all 17897
all 17898
s 16845
* 17900 5
s 17901
= 752 17902
imp 17903 89
all 17904
imp 17905 89
* 1 17902
+ 17907 127
= 17 17908
imp 17909 89
all 17910
imp 17911 89
imp 17912 89
imp 17906 17913
imp 17914 89
imp 17915 89
imp 17899 17916
imp 17917 89
imp 17918 89
imp 393 17919
imp 17920 89
imp 17921 89
all 17922
imp 17923 89
imp 17924 89
all 17925
imp 17926 89
imp 17927 14498
imp 17928 89
imp 17929 89
all 17930
imp 17931 89
imp 17373 4811
imp 17932 17933
imp 17891 17934
all 17935
all 17936
* 7681 3623
= 184 17938
imp 17939 89
all 17940
imp 17941 89
imp 17942 3350
all 17943
all 17944
* 3534 1296
s 17946
* 17947 5
s 17948
= 752 17949
imp 17950 89
all 17951
imp 17952 89
* 1 17949
+ 17954 127
= 17 17955
imp 17956 89
all 17957
imp 17958 89
imp 17959 89
imp 17953 17960
imp 17961 89
imp 17962 89
imp 17945 17963
imp 17964 89
imp 17965 89
imp 393 17966
imp 17967 89
imp 17968 89
all 17969
imp 17970 89
imp 17971 89
all 17972
imp 17973 89
imp 8278 1509
imp 3654 8296
all 17976
all 17977
imp 17978 4178
imp 17979 89
imp 17980 89
imp 393 17981
imp 17982 89
imp 17983 89
all 17984
imp 17985 89
imp 17986 89
all 17987
imp 17988 89
imp 17989 4058
imp 17990 89
imp 17991 89
all 17992
imp 17993 89
imp 17994 16189
imp 17995 89
imp 17996 89
imp 4191 17997
imp 17998 89
imp 17999 89
imp 17975 18000
imp 18001 89
imp 18002 89
all 18003
imp 18004 89
imp 8273 18005
imp 8341 1350
imp 18007 89
imp 18006 18008
imp 18009 89
imp 18010 89
imp 17974 18011
imp 18012 89
imp 18013 89
all 18014
imp 18015 89
imp 16246 16206
imp 18017 89
imp 18018 89
all 18019
imp 18020 89
imp 8068 4786
imp 18022 89
imp 18023 89
all 18024
imp 18025 89
imp 4792 8083
imp 8077 18027
imp 18028 89
imp 18026 18029
imp 18030 89
imp 18031 89
imp 4784 18032
imp 18033 89
imp 18034 89
imp 8038 18035
imp 18036 89
imp 18037 89
all 18038
imp 18039 89
imp 8032 18040
imp 18041 8101
imp 18042 89
imp 18043 4811
imp 18021 18044
imp 18016 18045
all 18046
all 18047
all 18048
imp 6799 18049
spec 4819 673 5748
spec 18050 261 18051
mp 2272 18052 5748
spec 17937 142 18053
spec 17850 17 18054
spec 17766 1 18055
mp 17681 18056 5748
mp 16844 18057 5748
mp 16756 18058 5748
subst 16793 16794 16791 17603 18059
mp 16792 5748 18060
intro 18061
gen 18062
mp 16758 16790 18063
intro 18064
dne 18065
mp 16729 5748 18066
intro 18067
gen 18068
mp 16717 16727 18069
intro 18070
dne 18071
mp 16710 5748 18072
intro 18073
gen 18074
mp 16662 16708 18075
intro 18076
dne 18077
intro 18078
intro 18079
gen 18080
gen 18081
intro 18082
gen 18083
mp 16545 16660 18084
intro 18085
gen 18086
mp 4912 16475 18087
intro 18088
= 261 208
imp 18090 89
all 18091
spec 518 142 5748
spec 14177 142 14182
mp 14175 18094 16318
mp 1248 5748 5748
intro 18096
intro 18097
mp 2634 5748 18098
intro 18099
dne 18100
mp 1248 18095 18101
mp 10624 18093 18102
+ 18 51
= 127 18104
+ 16804 680
= 184 18106
imp 18107 89
all 18108
imp 18109 89
imp 18110 3350
all 18111
all 18112
+ 4367 261
s 18114
* 18115 5
s 18116
= 752 18117
imp 18118 89
all 18119
imp 18120 89
* 1 18117
+ 18122 127
= 17 18123
imp 18124 89
all 18125
imp 18126 89
imp 18127 89
imp 18121 18128
imp 18129 89
imp 18130 89
imp 18113 18131
imp 18132 89
imp 18133 89
imp 393 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
imp 18139 89
all 18140
imp 18141 89
imp 18142 13928
imp 18143 89
imp 18144 89
all 18145
imp 18146 89
imp 18147 89
all 18148
+ 16845 777
= 184 18150
imp 18151 89
all 18152
imp 18153 89
imp 18154 3350
all 18155
all 18156
+ 16663 673
s 18158
* 18159 5
s 18160
= 752 18161
imp 18162 89
all 18163
imp 18164 89
* 1 18161
+ 18166 127
= 17 18167
imp 18168 89
all 18169
imp 18170 89
imp 18171 89
imp 18165 18172
imp 18173 89
imp 18174 89
imp 18157 18175
imp 18176 89
imp 18177 89
imp 393 18178
imp 18179 89
imp 18180 89
all 18181
imp 18182 89
imp 18183 89
all 18184
imp 18185 89
imp 18186 4081
imp 18187 89
imp 18188 89
all 18189
imp 18190 89
imp 18191 89
all 18192
imp 18193 89
+ 2376 1
spec 4090 18195 5748
spec 18194 261 18196
+ 2373 51
= 142 18198
= 4707 0
imp 18200 1415
= 64 16476
imp 18202 89
imp 6835 18203
imp 18204 89
imp 18205 89
all 18206
imp 18207 89
imp 18200 89
imp 18209 6850
imp 6844 18210
imp 18211 89
imp 18208 18212
imp 18213 89
imp 18214 89
imp 18201 18215
imp 18216 89
imp 18217 89
imp 6805 18218
imp 18219 89
imp 18220 89
all 18221
imp 18222 89
imp 6799 18223
imp 18224 6868
imp 18225 89
imp 18226 89
all 18227
= 16476 0
imp 18229 1415
= 64 4699
imp 18231 89
imp 1057 18232
imp 18233 89
imp 18234 89
all 18235
imp 18236 89
imp 18229 89
imp 18238 1482
imp 1480 18239
imp 18240 89
imp 18237 18241
imp 18242 89
imp 18243 89
imp 18230 18244
imp 18245 89
imp 18246 89
imp 1467 18247
imp 18248 89
imp 18249 89
all 18250
imp 18251 89
imp 1693 18252
imp 18253 1697
imp 18254 89
imp 18255 89
all 18256
imp 18257 89
* 673 262
spec 1808 18259 5748
spec 18258 673 18260
+ 142 127
+ 18262 51
= 261 18263
= 673 1
+ 13015 51
= 13 18266
imp 16880 15978
imp 18268 89
imp 18269 89
all 18270
imp 18271 89
imp 18186 14341
imp 18273 89
imp 18274 89
all 18275
imp 18276 89
+ 16931 810
= 184 18278
imp 18279 89
all 18280
imp 18281 89
imp 18282 3350
all 18283
all 18284
s 18106
* 18286 5
s 18287
= 752 18288
imp 18289 89
all 18290
imp 18291 89
* 1 18288
+ 18293 127
= 17 18294
imp 18295 89
all 18296
imp 18297 89
imp 18298 89
imp 18292 18299
imp 18300 89
imp 18301 89
imp 18285 18302
imp 18303 89
imp 18304 89
imp 393 18305
imp 18306 89
imp 18307 89
all 18308
imp 18309 89
imp 18310 89
all 18311
imp 18312 89
imp 7929 1509
imp 3654 7946
all 18315
all 18316
imp 18317 4178
imp 18318 89
imp 18319 89
imp 393 18320
imp 18321 89
imp 18322 89
all 18323
imp 18324 89
imp 18325 89
all 18326
imp 18327 89
imp 18328 4058
imp 18329 89
imp 18330 89
all 18331
imp 18332 89
imp 18333 14377
imp 18334 89
imp 18335 89
imp 4191 18336
imp 18337 89
imp 18338 89
imp 18314 18339
imp 18340 89
imp 18341 89
all 18342
imp 18343 89
imp 7924 18344
imp 7991 1350
imp 18346 89
imp 18345 18347
imp 18348 89
imp 18349 89
imp 18313 18350
imp 18351 89
imp 18352 89
all 18353
imp 18354 89
imp 16966 14436
imp 18356 89
imp 18357 89
all 18358
imp 18359 89
imp 18360 2074
imp 18355 18361
+ 17892 1249
= 184 18363
imp 18364 89
all 18365
imp 18366 89
imp 18367 3350
all 18368
all 18369
s 18150
* 18371 5
s 18372
= 752 18373
imp 18374 89
all 18375
imp 18376 89
* 1 18373
+ 18378 127
= 17 18379
imp 18380 89
all 18381
imp 18382 89
imp 18383 89
imp 18377 18384
imp 18385 89
imp 18386 89
imp 18370 18387
imp 18388 89
imp 18389 89
imp 393 18390
imp 18391 89
imp 18392 89
all 18393
imp 18394 89
imp 18395 89
all 18396
imp 18397 89
imp 18398 14498
imp 18399 89
imp 18400 89
all 18401
imp 18402 89
imp 17927 14540
imp 18404 89
imp 18405 89
all 18406
imp 18407 89
imp 18408 119
imp 18403 18409
all 18410
= 752 777
imp 18412 89
all 18413
imp 18414 89
* 7681 3496
+ 18416 777
= 184 18417
imp 18418 89
all 18419
imp 18420 89
imp 18421 3350
all 18422
all 18423
+ 16931 673
s 18425
* 18426 5
s 18427
= 752 18428
imp 18429 89
all 18430
imp 18431 89
* 1 18428
+ 18433 127
= 17 18434
imp 18435 89
all 18436
imp 18437 89
imp 18438 89
imp 18432 18439
imp 18440 89
imp 18441 89
imp 18424 18442
imp 18443 89
imp 18444 89
imp 393 18445
imp 18446 89
imp 18447 89
all 18448
imp 18449 89
imp 18450 89
all 18451
imp 18452 89
imp 18453 16206
imp 18454 89
imp 18455 89
all 18456
imp 18457 89
= 184 18416
imp 18459 89
all 18460
imp 18461 89
imp 18462 3350
all 18463
all 18464
s 16931
* 18466 5
s 18467
= 752 18468
imp 18469 89
all 18470
imp 18471 89
* 1 18468
+ 18473 127
= 17 18474
imp 18475 89
all 18476
imp 18477 89
imp 18478 89
imp 18472 18479
imp 18480 89
imp 18481 89
imp 18465 18482
imp 18483 89
imp 18484 89
imp 393 18485
imp 18486 89
imp 18487 89
all 18488
imp 18489 89
imp 18490 89
all 18491
imp 18492 89
imp 18493 16283
imp 18494 89
imp 18495 89
all 18496
imp 18497 89
imp 18498 119
imp 18458 18499
all 18500
all 18501
imp 14114 18502
* 7857 810
+ 18504 777
= 184 18505
imp 18506 89
all 18507
imp 18508 89
imp 18509 3350
all 18510
all 18511
* 3496 680
+ 18513 673
s 18514
* 18515 5
s 18516
= 752 18517
imp 18518 89
all 18519
imp 18520 89
* 1 18517
+ 18522 127
= 17 18523
imp 18524 89
all 18525
imp 18526 89
imp 18527 89
imp 18521 18528
imp 18529 89
imp 18530 89
imp 18512 18531
imp 18532 89
imp 18533 89
imp 393 18534
imp 18535 89
imp 18536 89
all 18537
imp 18538 89
imp 18539 89
all 18540
imp 18541 89
imp 10696 4058
imp 18543 89
imp 18544 89
all 18545
imp 18546 89
imp 2454 8418
imp 8411 18548
imp 18549 89
imp 18547 18550
imp 18551 89
imp 18552 89
imp 4106 18553
imp 18554 89
imp 18555 89
imp 10682 18556
imp 18557 89
imp 18558 89
all 18559
imp 18560 89
imp 8359 18561
imp 18562 10718
imp 18563 89
imp 18564 89
imp 18542 18565
imp 18566 89
imp 18567 89
all 18568
imp 18569 89
= 184 18504
imp 18571 89
all 18572
imp 18573 89
imp 18574 3350
all 18575
all 18576
s 18513
* 18578 5
s 18579
= 752 18580
imp 18581 89
all 18582
imp 18583 89
* 1 18580
+ 18585 127
= 17 18586
imp 18587 89
all 18588
imp 18589 89
imp 18590 89
imp 18584 18591
imp 18592 89
imp 18593 89
imp 18577 18594
imp 18595 89
imp 18596 89
imp 393 18597
imp 18598 89
imp 18599 89
all 18600
imp 18601 89
imp 18602 89
all 18603
imp 18604 89
imp 9601 4058
imp 18606 89
imp 18607 89
all 18608
imp 18609 89
imp 18610 18550
imp 18611 89
imp 18612 89
imp 4056 18613
imp 18614 89
imp 18615 89
imp 9587 18616
imp 18617 89
imp 18618 89
all 18619
imp 18620 89
imp 8359 18621
imp 18622 9623
imp 18623 89
imp 18624 89
imp 18605 18625
imp 18626 89
imp 18627 89
all 18628
imp 18629 89
imp 18630 119
imp 18570 18631
all 18632
all 18633
imp 14148 18634
all 18635
spec 4500 680 5748
spec 18636 673 18637
spec 18503 17 18638
refl 680
law 18640
subst 6793 680 183 5748 18641
spec 107 183 5748
subst 5443 183 680 18642 18643
mp 18415 18639 18644
spec 18411 5 18645
spec 18362 142 18646
mp 18277 18647 5748
mp 18272 18648 5748
subst 1687 5 142 18649 6045
= 1344 18266
+ 127 51
imp 16759 1509
imp 15718 16762
imp 18654 89
imp 18655 89
all 18656
imp 18657 89
imp 18658 17121
imp 18659 89
imp 18660 89
imp 18653 18661
imp 18662 89
imp 18663 89
imp 15704 18664
imp 18665 89
imp 18666 89
all 18667
imp 18668 89
imp 18229 1233
imp 13950 18232
imp 18671 89
imp 18672 89
all 18673
imp 18674 89
imp 18238 7799
imp 7793 18676
imp 18677 89
imp 18675 18678
imp 18679 89
imp 18680 89
imp 18670 18681
imp 18682 89
imp 18683 89
imp 13936 18684
imp 18685 89
imp 18686 89
all 18687
imp 18688 89
imp 17245 4690
imp 18689 18690
= 4699 0
imp 18692 1233
= 64 17690
imp 18694 89
imp 14414 18695
imp 18696 89
imp 18697 89
all 18698
imp 18699 89
imp 18692 89
imp 18701 7975
imp 7969 18702
imp 18703 89
imp 18700 18704
imp 18705 89
imp 18706 89
imp 18693 18707
imp 18708 89
imp 18709 89
imp 14400 18710
imp 18711 89
imp 18712 89
all 18713
imp 18714 89
imp 17370 4690
imp 18715 18716
all 18717
* 1511 127
= 18719 0
imp 18720 1233
* 2282 142
= 64 18722
imp 18723 89
imp 14518 18724
imp 18725 89
imp 18726 89
all 18727
imp 18728 89
imp 18720 89
imp 18730 8083
imp 8077 18731
imp 18732 89
imp 18729 18733
imp 18734 89
imp 18735 89
imp 18721 18736
imp 18737 89
imp 18738 89
imp 14504 18739
imp 18740 89
imp 18741 89
all 18742
imp 18743 89
imp 8068 1782
imp 18745 89
imp 18746 89
all 18747
imp 18748 89
imp 1387 8083
imp 8077 18750
imp 18751 89
imp 18749 18752
imp 18753 89
imp 18754 89
imp 1780 18755
imp 18756 89
imp 18757 89
imp 8038 18758
imp 18759 89
imp 18760 89
all 18761
imp 18762 89
imp 18763 4690
imp 18744 18764
all 18765
all 18766
imp 207 18767
imp 6844 18768
spec 4697 680 5748
spec 18769 876 18770
mp 6741 5748 5748
intro 18772
intro 18773
mp 6798 5748 18774
intro 18775
dne 18776
mp 6741 18771 18777
= 0 876
= 246 1296
imp 18780 89
all 18781
imp 18782 89
spec 5755 876 5756
spec 250 673 5748
mp 18783 18784 18785
= 1 1296
refl 876
law 18788
subst 18787 876 0 5748 18789
mp 18779 18786 18790
intro 18791
mp 16739 18778 18792
spec 18718 1 18793
spec 18691 127 18794
mp 18224 5748 5748
intro 18796
intro 18797
mp 18225 5748 18798
intro 18799
dne 18800
mp 6799 18801 5748
mp 18223 18795 18802
imp 6799 18669
imp 18804 15737
mp 18804 5748 5748
intro 18806
intro 18807
mp 18805 5748 18808
intro 18809
dne 18810
mp 6799 18811 5748
mp 18669 18803 18812
subst 2585 1 18652 18813 6191
+ 142 51
+ 261 18815
= 18816 1
+ 127 142
+ 51 18818
= 1 18266
= 18266 1
+ 18818 51
+ 13014 51
= 18823 1
+ 51 142
+ 127 18825
+ 142 246
+ 51 143
= 18827 18828
+ 261 8
= 18830 17585
all 18831
spec 34 127 5748
spec 18832 51 18833
spec 18829 142 18834
+ 127 18815
+ 142 17513
= 18837 143
= 1344 15756
spec 15 142 5748
spec 18839 51 18840
refl 18836
law 18842
subst 18838 18815 18825 18841 18843
+ 13014 1
+ 142 1344
= 18845 18846
+ 636 1
= 18848 18830
all 18849
spec 23 127 5748
spec 18850 142 18851
spec 18847 51 18852
subst 18824 18836 18826 18844 18853
subst 18824 18826 18819 18835 18854
= 18266 4689
spec 18839 127 18840
refl 18263
law 18858
subst 18856 18262 18818 18857 18859
subst 18821 18822 18819 18855 18860
subst 18820 18263 18819 18861 18859
+ 51 127
+ 142 18863
+ 261 18825
= 18865 1
+ 51 18262
+ 51 13015
= 18868 246
refl 18867
law 18870
subst 18869 18262 18818 18857 18871
+ 261 246
+ 51 1344
= 18873 18874
+ 673 8
+ 5 1503
= 18876 18877
all 18878
spec 34 142 5748
spec 18879 51 18880
spec 18875 127 18881
subst 18866 18867 18819 18872 18882
= 18816 1344
+ 1 142
= 143 18885
spec 15 127 5748
spec 18886 51 18887
+ 142 18652
refl 18889
law 18890
subst 18884 18652 18863 18888 18891
subst 18817 18864 18819 18883 18892
subst 18817 18819 18263 18862 18893
subst 18651 18652 1 18814 18894
subst 18267 142 5 18650 18895
+ 4376 127
s 18897
= 18898 0
imp 18899 1415
+ 4821 142
s 18901
= 64 18902
imp 18903 89
imp 6835 18904
imp 18905 89
imp 18906 89
all 18907
imp 18908 89
imp 18899 89
imp 18910 6850
imp 6844 18911
imp 18912 89
imp 18909 18913
imp 18914 89
imp 18915 89
imp 18900 18916
imp 18917 89
imp 18918 89
imp 6805 18919
imp 18920 89
imp 18921 89
all 18922
imp 18923 89
imp 6799 18924
imp 18925 6868
imp 18926 89
= 184 18371
imp 18928 89
all 18929
imp 18930 89
imp 18931 3350
all 18932
all 18933
s 18159
* 18935 5
s 18936
= 752 18937
imp 18938 89
all 18939
imp 18940 89
* 1 18937
+ 18942 127
= 17 18943
imp 18944 89
all 18945
imp 18946 89
imp 18947 89
imp 18941 18948
imp 18949 89
imp 18950 89
imp 18934 18951
imp 18952 89
imp 18953 89
imp 393 18954
imp 18955 89
imp 18956 89
all 18957
imp 18958 89
imp 18959 89
all 18960
imp 18961 89
imp 18962 17756
imp 18963 89
imp 18964 89
all 18965
imp 18966 89
s 18278
= 184 18968
imp 18969 89
all 18970
imp 18971 89
imp 18972 3350
all 18973
all 18974
s 18286
* 18976 5
s 18977
= 752 18978
imp 18979 89
all 18980
imp 18981 89
* 1 18978
+ 18983 127
= 17 18984
imp 18985 89
all 18986
imp 18987 89
imp 18988 89
imp 18982 18989
imp 18990 89
imp 18991 89
imp 18975 18992
imp 18993 89
imp 18994 89
imp 393 18995
imp 18996 89
imp 18997 89
all 18998
imp 18999 89
imp 19000 89
all 19001
imp 19002 89
imp 19003 17840
imp 19004 89
imp 19005 89
all 19006
imp 19007 89
= 18902 0
imp 19009 1415
= 64 18115
imp 19011 89
imp 7784 19012
imp 19013 89
imp 19014 89
all 19015
imp 19016 89
imp 19009 89
imp 19018 7799
imp 7793 19019
imp 19020 89
imp 19017 19021
imp 19022 89
imp 19023 89
imp 19010 19024
imp 19025 89
imp 19026 89
imp 7754 19027
imp 19028 89
imp 19029 89
all 19030
imp 19031 89
imp 7748 19032
imp 19033 7817
imp 19034 89
= 673 25
imp 19035 19036
imp 19008 19037
imp 18355 19038
imp 8037 2273
imp 3619 8054
all 19041
all 19042
imp 19043 8656
imp 19044 89
imp 19045 89
imp 393 19046
imp 19047 89
imp 19048 89
all 19049
imp 19050 89
imp 19051 89
all 19052
imp 19053 89
imp 19054 4058
imp 19055 89
imp 19056 89
all 19057
imp 19058 89
imp 19059 14481
imp 19060 89
imp 19061 89
imp 8623 19062
imp 19063 89
imp 19064 89
imp 19040 19065
imp 19066 89
imp 19067 89
all 19068
imp 19069 89
imp 8032 19070
imp 8099 1509
imp 19072 89
imp 19071 19073
imp 19074 89
imp 19075 89
imp 18398 19076
imp 19077 89
imp 19078 89
all 19079
imp 19080 89
s 18363
= 184 19082
imp 19083 89
all 19084
imp 19085 89
imp 19086 3350
all 19087
all 19088
s 18371
* 19090 5
s 19091
= 752 19092
imp 19093 89
all 19094
imp 19095 89
* 1 19092
+ 19097 127
= 17 19098
imp 19099 89
all 19100
imp 19101 89
imp 19102 89
imp 19096 19103
imp 19104 89
imp 19105 89
imp 19089 19106
imp 19107 89
imp 19108 89
imp 393 19109
imp 19110 89
imp 19111 89
all 19112
imp 19113 89
imp 19114 89
all 19115
imp 19116 89
imp 19117 14498
imp 19118 89
imp 19119 89
all 19120
imp 19121 89
= 18115 0
imp 19123 1415
= 64 18159
imp 19125 89
imp 7960 19126
imp 19127 89
imp 19128 89
all 19129
imp 19130 89
imp 19123 89
imp 19132 7975
imp 7969 19133
imp 19134 89
imp 19131 19135
imp 19136 89
imp 19137 89
imp 19124 19138
imp 19139 89
imp 19140 89
imp 7930 19141
imp 19142 89
imp 19143 89
all 19144
imp 19145 89
imp 7924 19146
imp 19147 7993
imp 19148 89
imp 19149 17249
imp 19122 19150
imp 19081 19151
all 19152
+ 18416 1511
= 184 19154
imp 19155 89
all 19156
imp 19157 89
imp 19158 3350
all 19159
all 19160
* 18968 5
s 19162
= 752 19163
imp 19164 89
all 19165
imp 19166 89
* 1 19163
+ 19168 127
= 17 19169
imp 19170 89
all 19171
imp 19172 89
imp 19173 89
imp 19167 19174
imp 19175 89
imp 19176 89
imp 19161 19177
imp 19178 89
imp 19179 89
imp 393 19180
imp 19181 89
imp 19182 89
all 19183
imp 19184 89
imp 19185 89
all 19186
imp 19187 89
imp 19188 18011
imp 19189 89
imp 19190 89
all 19191
imp 19192 89
s 19154
= 184 19194
imp 19195 89
all 19196
imp 19197 89
imp 19198 3350
all 19199
all 19200
s 18968
* 19202 5
s 19203
= 752 19204
imp 19205 89
all 19206
imp 19207 89
* 1 19204
+ 19209 127
= 17 19210
imp 19211 89
all 19212
imp 19213 89
imp 19214 89
imp 19208 19215
imp 19216 89
imp 19217 89
imp 19201 19218
imp 19219 89
imp 19220 89
imp 393 19221
imp 19222 89
imp 19223 89
all 19224
imp 19225 89
imp 19226 89
all 19227
imp 19228 89
imp 19229 16206
imp 19230 89
imp 19231 89
all 19232
imp 19233 89
= 18159 0
imp 19235 1415
= 64 18286
imp 19237 89
imp 8068 19238
imp 19239 89
imp 19240 89
all 19241
imp 19242 89
imp 19235 89
imp 19244 8083
imp 8077 19245
imp 19246 89
imp 19243 19247
imp 19248 89
imp 19249 89
imp 19236 19250
imp 19251 89
imp 19252 89
imp 8038 19253
imp 19254 89
imp 19255 89
all 19256
imp 19257 89
imp 8032 19258
imp 19259 8101
imp 19260 89
imp 19261 4323
imp 19234 19262
imp 19193 19263
all 19264
all 19265
* 7857 7681
+ 19267 2282
= 184 19268
imp 19269 89
all 19270
imp 19271 89
imp 19272 3350
all 19273
all 19274
* 19082 5
s 19276
= 752 19277
imp 19278 89
all 19279
imp 19280 89
* 1 19277
+ 19282 127
= 17 19283
imp 19284 89
all 19285
imp 19286 89
imp 19287 89
imp 19281 19288
imp 19289 89
imp 19290 89
imp 19275 19291
imp 19292 89
imp 19293 89
imp 393 19294
imp 19295 89
imp 19296 89
all 19297
imp 19298 89
imp 19299 89
all 19300
imp 19301 89
imp 19302 4230
imp 19303 89
imp 19304 89
all 19305
imp 19306 89
s 19268
= 184 19308
imp 19309 89
all 19310
imp 19311 89
imp 19312 3350
all 19313
all 19314
s 19082
* 19316 5
s 19317
= 752 19318
imp 19319 89
all 19320
imp 19321 89
* 1 19318
+ 19323 127
= 17 19324
imp 19325 89
all 19326
imp 19327 89
imp 19328 89
imp 19322 19329
imp 19330 89
imp 19331 89
imp 19315 19332
imp 19333 89
imp 19334 89
imp 393 19335
imp 19336 89
imp 19337 89
all 19338
imp 19339 89
imp 19340 89
all 19341
imp 19342 89
imp 19343 4290
imp 19344 89
imp 19345 89
all 19346
imp 19347 89
= 18286 0
imp 19349 1415
= 64 18371
imp 19351 89
imp 1279 19352
imp 19353 89
imp 19354 89
all 19355
imp 19356 89
imp 19349 89
imp 19358 1288
imp 1248 19359
imp 19360 89
imp 19357 19361
imp 19362 89
imp 19363 89
imp 19350 19364
imp 19365 89
imp 19366 89
imp 2677 19367
imp 19368 89
imp 19369 89
all 19370
imp 19371 89
imp 2626 19372
imp 19373 2700
imp 19374 89
imp 19375 4323
imp 19348 19376
imp 19307 19377
all 19378
all 19379
all 19380
+ 4829 17
spec 4330 19382 5748
spec 19381 680 19383
spec 19266 5 19384
spec 19153 261 19385
spec 19039 1 19386
mp 18277 19387 5748
imp 3378 17840
imp 19389 89
imp 19390 89
all 19391
imp 19392 89
s 19382
= 1 18898
* 1 680
+ 19396 127
s 19397
* 1 1296
= 19398 19399
* 282 680
+ 19401 127
s 19402
= 19403 1
* 17 673
+ 19405 673
+ 17 19406
+ 51 19407
* 183 876
* 282 1296
= 1 19410
= 19410 1
* 15087 17475
* 18863 12765
= 19414 1
+ 17 19405
+ 17475 19416
* 127 680
+ 127 19418
+ 12765 19419
= 19420 1
+ 673 19416
+ 51 19422
+ 680 19419
+ 51 19424
= 19425 246
= 19424 1
+ 673 19405
+ 17 19428
+ 680 19418
+ 127 19430
= 19431 128
= 2275 16977
spec 15 673 5748
spec 19433 19405 19434
refl 19429
law 19436
subst 19432 19428 19406 19435 19437
+ 680 128
+ 127 2275
= 19439 19440
+ 777 8
+ 5 6697
= 19442 19443
all 19444
spec 34 673 5748
spec 19445 17 19446
spec 19441 19405 19447
subst 19427 19429 19407 19438 19448
refl 19423
law 19450
subst 19426 19422 19407 19449 19451
+ 12765 1
+ 51 2275
= 19453 19454
spec 6974 673 6975
spec 19455 19416 19456
subst 19421 19423 19408 19452 19457
* 51 17475
* 17 17475
+ 19459 19460
* 51 12765
* 127 12765
+ 19462 19463
= 19464 1
+ 17475 19460
+ 12765 19463
= 19467 19453
= 19463 1
+ 15092 19405
+ 15094 19418
+ 1 19418
= 19471 19472
refl 19470
law 19474
subst 19473 15092 17 15103 19475
spec 15110 673 15116
subst 19469 19470 19416 19476 19477
refl 19466
law 19479
subst 19468 19460 19416 19478 19480
+ 1 19463
= 19464 19482
= 19462 1
* 51 673
+ 3030 19485
* 51 680
+ 3030 19487
= 19488 1
+ 51 19485
+ 51 19487
= 19491 246
spec 56 673 5748
refl 19490
law 19494
subst 19492 19485 673 19493 19495
+ 1 19487
= 19488 19497
refl 19486
law 19499
subst 19498 3030 51 7003 19500
subst 19489 19490 17475 19496 19501
spec 7015 673 7021
subst 19484 19486 17475 19502 19503
refl 19461
law 19505
subst 19483 19459 17475 19504 19506
subst 19465 19466 19417 19481 19507
* 18863 1
+ 55 450
= 19509 19510
spec 6012 17 6013
spec 19511 17475 19512
subst 19415 19461 19417 19508 19513
subst 19415 19417 19408 19458 19514
* 15087 876
* 18863 1296
= 19517 19509
= 1296 1
spec 19433 51 19434
= 1 12771
= 12771 1
+ 680 0
s 19523
= 19524 208
add0 673
law 19526
refl 17521
law 19528
subst 19525 17520 673 19527 19529
addS 673 0
law 19531
subst 19522 17521 876 19530 19532
refl 17515
law 19534
subst 19521 17515 876 19533 19535
subst 19519 17515 17475 19520 19536
refl 19516
law 19538
subst 19518 876 17475 19537 19539
= 19410 19399
= 282 1
spec 9557 51 9558
= 1 18652
= 18652 1
+ 127 0
s 19546
= 19547 208
add0 17
law 19549
refl 15132
law 19551
subst 19548 15131 17 19550 19552
addS 17 0
law 19554
subst 19545 15132 183 19553 19555
refl 15126
law 19557
subst 19544 15126 183 19556 19558
subst 19542 15126 15087 19543 19559
refl 19409
law 19561
subst 19541 183 15087 19560 19562
subst 19412 19516 19413 19540 19563
subst 19412 19413 19408 19515 19564
subst 19411 19409 19408 19565 19562
+ 19407 51
+ 19418 680
+ 127 19568
+ 19569 51
= 19570 1
+ 51 19406
+ 17 19572
+ 127 246
+ 51 128
= 19574 19575
+ 142 8
+ 5 143
= 19577 19578
all 19579
spec 34 17 5748
spec 19580 51 19581
spec 19576 19406 19582
+ 19406 51
+ 17 19584
+ 19568 51
+ 127 19586
= 19587 128
= 19586 1
+ 19405 17475
+ 19418 246
+ 19418 1
+ 51 19592
= 19591 19593
* 142 777
+ 19595 8
+ 19595 1
+ 5 19597
= 19596 19598
all 19599
spec 34 19405 5748
spec 19600 51 19601
spec 19594 673 19602
+ 19405 17515
+ 19418 12771
= 19605 19592
refl 19604
law 19607
subst 19606 17515 17475 19520 19608
+ 19568 1
+ 19418 2275
= 19610 19611
+ 19595 5
+ 19613 1
= 19614 19596
all 19615
spec 23 19405 5748
spec 19616 673 19617
spec 19612 51 19618
subst 19589 19604 19590 19609 19619
subst 19589 19590 19572 19603 19620
refl 19585
law 19622
subst 19588 19584 19572 19621 19623
+ 19569 1
+ 127 19610
= 19625 19626
+ 7268 1
= 19628 19577
all 19629
spec 23 17 5748
spec 19630 19406 19631
spec 19627 51 19632
subst 19571 19585 19573 19624 19633
subst 19571 19573 19408 19583 19634
s 19407
= 1 19570
+ 19407 0
s 19638
+ 19569 0
s 19640
= 19641 208
add0 19407
law 19643
refl 19639
law 19645
subst 19642 19638 19407 19644 19646
addS 19407 0
law 19648
subst 19571 19639 19636 19647 19649
refl 19567
law 19651
subst 19637 19567 19636 19650 19652
= 19403 208
+ 674 17
= 19402 1
+ 19406 17
+ 19568 127
= 19658 1
+ 19405 16987
+ 19418 128
+ 127 19592
= 19661 19662
spec 19600 17 19601
spec 19663 673 19664
+ 19405 7247
+ 19418 5272
= 19667 19592
spec 19433 17 19434
refl 19666
law 19670
subst 19668 7247 16987 19669 19671
spec 19612 17 19618
subst 19659 19666 19660 19672 19673
subst 19659 19660 19407 19665 19674
= 19402 4652
= 19401 1
* 15087 673
* 18863 680
= 19679 1
+ 19485 19405
+ 19487 19418
= 19682 19472
refl 19681
law 19684
subst 19683 19485 673 19493 19685
spec 19511 673 19512
subst 19680 19681 19428 19686 19687
subst 19680 19428 19406 19435 19688
= 19401 19396
refl 674
law 19691
subst 19690 183 15087 19560 19692
subst 19677 19678 19406 19689 19693
refl 19655
law 19695
subst 19676 674 19406 19694 19696
subst 19656 19657 19407 19675 19697
s 19655
refl 19699
law 19700
subst 19654 19655 19407 19698 19701
subst 19404 19636 19567 19653 19702
subst 19404 19567 19408 19635 19703
subst 19404 19408 19409 19566 19704
subst 19400 183 680 18642 19705
refl 19394
law 19707
subst 19395 19394 16484 19706 19708
subst 19393 16484 19394 19709 5748
mp 18967 19388 19710
subst 13974 16484 19394 19709 5748
mp 18927 19711 19712
subst 18265 8 18263 18896 19713
mp 18264 5748 19714
intro 19715
gen 19716
mp 18228 18261 19717
intro 19718
dne 19719
mp 18199 5748 19720
intro 19721
gen 19722
mp 18149 18197 19723
intro 19724
dne 19725
mp 18105 5748 19726
intro 19727
gen 19728
mp 18092 18103 19729
intro 19730
dne 19731
intro 19732
intro 19733
intro 19734
gen 19735
gen 19736
gen 19737
intro 19738
gen 19739
gen 19740
mp 4820 18089 19741
intro 19742
imp 3218 1027
all 19744
all 19745
= 5618 3223
imp 19747 89
all 19748
imp 19749 89
+ 3228 673
= 17 19751
imp 19752 89
all 19753
imp 19754 89
imp 19755 89
imp 19750 19756
imp 19757 89
imp 19758 89
imp 19746 19759
imp 19760 89
imp 19761 89
imp 393 19762
imp 19763 89
imp 19764 89
all 19765
imp 19766 89
imp 19767 89
all 19768
imp 19769 89
imp 3218 1115
all 19771
all 19772
= 3484 3223
imp 19774 89
all 19775
imp 19776 89
+ 3228 680
= 17 19778
imp 19779 89
all 19780
imp 19781 89
imp 19782 89
imp 19777 19783
imp 19784 89
imp 19785 89
imp 19773 19786
imp 19787 89
imp 19788 89
imp 393 19789
imp 19790 89
imp 19791 89
all 19792
imp 19793 89
imp 19794 89
all 19795
imp 19796 89
imp 1541 2457
imp 19798 89
imp 19799 89
all 19800
imp 19801 89
imp 2425 1598
imp 1552 19803
imp 19804 89
imp 19802 19805
imp 19806 89
imp 19807 89
imp 2455 19808
imp 19809 89
imp 19810 89
imp 1508 19811
imp 19812 89
imp 19813 89
all 19814
imp 19815 89
= 17 4689
imp 1812 19817
imp 19816 19818
imp 19797 19819
imp 3218 1265
all 19821
all 19822
= 7670 3223
imp 19824 89
all 19825
imp 19826 89
+ 3228 777
= 17 19828
imp 19829 89
all 19830
imp 19831 89
imp 19832 89
imp 19827 19833
imp 19834 89
imp 19835 89
imp 19823 19836
imp 19837 89
imp 19838 89
imp 393 19839
imp 19840 89
imp 19841 89
all 19842
imp 19843 89
imp 19844 89
all 19845
imp 19846 89
= 2417 0
imp 19848 1233
= 64 4829
imp 19850 89
imp 2351 19851
imp 19852 89
imp 19853 89
all 19854
imp 19855 89
imp 19848 89
imp 19857 2361
imp 2261 19858
imp 19859 89
imp 19856 19860
imp 19861 89
imp 19862 89
imp 19849 19863
imp 19864 89
imp 19865 89
imp 2337 19866
imp 19867 89
imp 19868 89
all 19869
imp 19870 89
imp 4651 4690
imp 19871 19872
imp 19847 19873
all 19874
imp 3218 1527
all 19876
all 19877
= 3504 3223
imp 19879 89
all 19880
imp 19881 89
+ 3228 261
= 17 19883
imp 19884 89
all 19885
imp 19886 89
imp 19887 89
imp 19882 19888
imp 19889 89
imp 19890 89
imp 19878 19891
imp 19892 89
imp 19893 89
imp 393 19894
imp 19895 89
imp 19896 89
all 19897
imp 19898 89
imp 19899 89
all 19900
imp 19901 89
* 127 673
= 19903 0
imp 19904 1233
* 142 680
= 64 19906
imp 19907 89
imp 13838 19908
imp 19909 89
imp 19910 89
all 19911
imp 19912 89
imp 19904 89
imp 19914 6747
imp 6741 19915
imp 19916 89
imp 19913 19917
imp 19918 89
imp 19919 89
imp 19905 19920
imp 19921 89
imp 19922 89
imp 13824 19923
imp 19924 89
imp 19925 89
all 19926
imp 19927 89
imp 6732 2639
imp 19929 89
imp 19930 89
all 19931
imp 19932 89
imp 2645 6747
imp 6741 19934
imp 19935 89
imp 19933 19936
imp 19937 89
imp 19938 89
imp 5665 19939
imp 19940 89
imp 19941 89
imp 6702 19942
imp 19943 89
imp 19944 89
all 19945
imp 19946 89
imp 19947 4690
imp 19928 19948
imp 19902 19949
all 19950
all 19951
imp 2340 4599
imp 19953 89
imp 19954 89
imp 393 19955
imp 19956 89
imp 19957 89
all 19958
imp 19959 89
imp 19960 89
all 19961
imp 19962 89
= 19418 0
imp 19964 1233
= 64 19595
imp 19966 89
imp 13903 19967
imp 19968 89
imp 19969 89
all 19970
imp 19971 89
imp 19964 89
imp 19973 6850
imp 6844 19974
imp 19975 89
imp 19972 19976
imp 19977 89
imp 19978 89
imp 19965 19979
imp 19980 89
imp 19981 89
imp 13889 19982
imp 19983 89
imp 19984 89
all 19985
imp 19986 89
imp 6835 9482
imp 19988 89
imp 19989 89
all 19990
imp 19991 89
imp 9488 6850
imp 6844 19993
imp 19994 89
imp 19992 19995
imp 19996 89
imp 19997 89
imp 9888 19998
imp 19999 89
imp 20000 89
imp 6805 20001
imp 20002 89
imp 20003 89
all 20004
imp 20005 89
imp 20006 4653
imp 19987 20007
imp 19963 20008
all 20009
all 20010
all 20011
imp 1387 20012
imp 1248 20013
imp 13827 4599
imp 20015 89
imp 20016 89
imp 393 20017
imp 20018 89
imp 20019 89
all 20020
imp 20021 89
imp 20022 89
all 20023
imp 20024 89
imp 13950 4615
imp 20026 89
imp 20027 89
all 20028
imp 20029 89
imp 4621 7799
imp 7793 20031
imp 20032 89
imp 20030 20033
imp 20034 89
imp 20035 89
imp 4612 20036
imp 20037 89
imp 20038 89
imp 13936 20039
imp 20040 89
imp 20041 89
all 20042
imp 20043 89
imp 7784 2479
imp 20045 89
imp 20046 89
all 20047
imp 20048 89
imp 2274 7799
imp 7793 20050
imp 20051 89
imp 20049 20052
imp 20053 89
imp 20054 89
imp 3301 20055
imp 20056 89
imp 20057 89
imp 7754 20058
imp 20059 89
imp 20060 89
all 20061
imp 20062 89
imp 20063 4653
imp 20044 20064
imp 20025 20065
all 20066
all 20067
all 20068
imp 2454 20069
imp 1552 20070
all 20071
spec 4663 127 5748
spec 20072 17 20073
spec 20014 51 20074
mp 1427 20075 5748
mp 1234 20076 5748
spec 19952 127 20077
spec 19875 5 20078
spec 19820 1 20079
spec 3248 127 5748
mp 19770 20080 20081
mp 4688 20082 5748
mp 2828 20083 5748
intro 20084
intro 20085
gen 20086
gen 20087
intro 20088
intro 20089
gen 20090
gen 20091
mp 4698 19743 20092
intro 20093
+ 5 142
= 17 20095
imp 6701 1350
= 4613 0
imp 20098 1350
imp 1292 6718
all 20100
all 20101
imp 20102 1312
imp 20103 89
imp 20104 89
imp 393 20105
imp 20106 89
imp 20107 89
all 20108
imp 20109 89
imp 20110 89
all 20111
imp 20112 89
* 261 680
= 64 20114
imp 20115 89
imp 20113 20116
imp 20117 89
imp 20118 89
all 20119
imp 20120 89
imp 20098 89
imp 20122 6747
imp 6741 20123
imp 20124 89
imp 20121 20125
imp 20126 89
imp 20127 89
imp 20099 20128
imp 20129 89
imp 20130 89
imp 20097 20131
imp 20132 89
imp 20133 89
all 20134
imp 20135 89
= 20114 0
imp 20137 1415
* 673 777
= 64 20139
imp 20140 89
imp 6835 20141
imp 20142 89
imp 20143 89
all 20144
imp 20145 89
imp 20137 89
imp 20147 6850
imp 6844 20148
imp 20149 89
imp 20146 20150
imp 20151 89
imp 20152 89
imp 20138 20153
imp 20154 89
imp 20155 89
imp 6805 20156
imp 20157 89
imp 20158 89
all 20159
imp 20160 89
+ 17 261
= 1 20162
imp 20161 20163
= 20095 0
imp 2279 20165
imp 4611 20165
+ 680 1249
= 184 20168
imp 20169 89
all 20170
imp 20171 89
imp 20172 2298
all 20173
all 20174
+ 261 777
s 20176
* 20177 5
s 20178
= 752 20179
imp 20180 89
all 20181
imp 20182 89
* 1 20179
+ 20184 127
= 17 20185
imp 20186 89
all 20187
imp 20188 89
imp 20189 89
imp 20183 20190
imp 20191 89
imp 20192 89
imp 20175 20193
imp 20194 89
imp 20195 89
imp 393 20196
imp 20197 89
imp 20198 89
all 20199
imp 20200 89
imp 20201 89
all 20202
imp 20203 89
imp 20204 4615
imp 20205 89
imp 20206 89
all 20207
imp 20208 89
imp 20209 4624
imp 20210 89
imp 20211 89
imp 20167 20212
imp 20213 89
imp 20214 89
imp 20166 20215
imp 20216 89
= 20162 0
imp 6701 20218
imp 20098 20218
+ 777 1511
= 184 20221
imp 20222 89
all 20223
imp 20224 89
imp 20225 6718
all 20226
all 20227
+ 673 810
s 20229
* 20230 5
s 20231
= 752 20232
imp 20233 89
all 20234
imp 20235 89
* 1 20232
+ 20237 127
= 17 20238
imp 20239 89
all 20240
imp 20241 89
imp 20242 89
imp 20236 20243
imp 20244 89
imp 20245 89
imp 20228 20246
imp 20247 89
imp 20248 89
imp 393 20249
imp 20250 89
imp 20251 89
all 20252
imp 20253 89
imp 20254 89
all 20255
imp 20256 89
imp 20257 20116
imp 20258 89
imp 20259 89
all 20260
imp 20261 89
imp 20262 20125
imp 20263 89
imp 20264 89
imp 20220 20265
imp 20266 89
imp 20267 89
imp 20219 20268
imp 20269 89
= 20139 0
imp 20271 1415
* 680 810
= 64 20273
imp 20274 89
imp 7784 20275
imp 20276 89
imp 20277 89
all 20278
imp 20279 89
imp 20271 89
imp 20281 7799
imp 7793 20282
imp 20283 89
imp 20280 20284
imp 20285 89
imp 20286 89
imp 20272 20287
imp 20288 89
imp 20289 89
imp 7754 20290
imp 20291 89
imp 20292 89
all 20293
imp 20294 89
+ 127 673
= 1 20296
imp 20295 20297
all 20298
imp 20270 20299
= 20273 0
imp 20301 1415
* 777 1249
= 64 20303
imp 20304 89
imp 7960 20305
imp 20306 89
imp 20307 89
all 20308
imp 20309 89
imp 20301 89
imp 20311 7975
imp 7969 20312
imp 20313 89
imp 20310 20314
imp 20315 89
imp 20316 89
imp 20302 20317
imp 20318 89
imp 20319 89
imp 7930 20320
imp 20321 89
imp 20322 89
all 20323
imp 20324 89
imp 20325 1687
all 20326
imp 20158 20327
all 20328
imp 8256 1687
all 20330
imp 7810 20331
all 20332
all 20333
spec 1818 673 5748
spec 20334 884 20335
spec 20329 20095 20336
spec 20300 1 20337
imp 1530 15532
imp 20339 89
imp 20340 89
imp 393 20341
imp 20342 89
imp 20343 89
all 20344
imp 20345 89
imp 20346 89
all 20347
imp 20348 89
= 1379 680
imp 20350 89
imp 13838 20351
imp 20352 89
imp 20353 89
all 20354
imp 20355 89
= 6742 17
imp 20357 89
all 20358
imp 20359 89
imp 20360 89
imp 2645 20361
imp 6741 20362
imp 20363 89
imp 20356 20364
imp 20365 89
imp 20366 89
imp 2950 20367
imp 20368 89
imp 20369 89
imp 13824 20370
imp 20371 89
* 1 673
= 20373 0
imp 20374 20218
= 1379 845
imp 20376 89
imp 20257 20377
imp 20378 89
imp 20379 89
all 20380
imp 20381 89
imp 20374 89
imp 20383 20361
imp 6741 20384
imp 20385 89
imp 20382 20386
imp 20387 89
imp 20388 89
imp 20375 20389
imp 20390 89
imp 20391 89
imp 20219 20392
imp 20393 89
imp 4750 20394
imp 20372 20395
imp 2645 20396
imp 6741 20397
imp 8475 1350
= 1058 777
imp 20400 89
imp 14002 20401
imp 20402 89
imp 20403 89
all 20404
imp 20405 89
= 6845 127
imp 20407 89
all 20408
imp 20409 89
imp 20410 89
imp 9488 20411
imp 6844 20412
imp 20413 89
imp 20406 20414
imp 20415 89
imp 20416 89
imp 20399 20417
imp 20418 89
imp 20419 89
imp 13988 20420
imp 20421 89
imp 770 6718
all 20423
all 20424
imp 20425 864
imp 20426 89
imp 20427 89
imp 393 20428
imp 20429 89
imp 20430 89
all 20431
imp 20432 89
imp 20433 89
all 20434
imp 20435 89
imp 6804 4516
= 19396 0
imp 20438 4516
imp 4525 6821
all 20440
all 20441
imp 20442 4546
imp 20443 89
imp 20444 89
imp 393 20445
imp 20446 89
imp 20447 89
all 20448
imp 20449 89
imp 20450 89
all 20451
imp 20452 89
= 1058 1012
imp 20454 89
imp 20453 20455
imp 20456 89
imp 20457 89
all 20458
imp 20459 89
imp 20438 89
imp 20461 20411
imp 6844 20462
imp 20463 89
imp 20460 20464
imp 20465 89
imp 20466 89
imp 20439 20467
imp 20468 89
imp 20469 89
imp 20437 20470
imp 20471 89
imp 20436 20472
imp 20422 20473
imp 9488 20474
imp 6844 20475
all 20476
imp 5536 1509
= 1058 810
imp 20479 89
imp 17046 20480
imp 20481 89
imp 20482 89
all 20483
imp 20484 89
= 7794 127
imp 20486 89
all 20487
imp 20488 89
imp 20489 89
imp 5545 20490
imp 7793 20491
imp 20492 89
imp 20485 20493
imp 20494 89
imp 20495 89
imp 20478 20496
imp 20497 89
imp 20498 89
imp 17032 20499
imp 20500 89
imp 770 6821
all 20502
all 20503
imp 20504 864
imp 20505 89
imp 20506 89
imp 393 20507
imp 20508 89
imp 20509 89
all 20510
imp 20511 89
imp 20512 89
all 20513
imp 20514 89
= 7268 0
imp 7753 20516
* 1 777
= 20518 0
imp 20519 20516
+ 1249 680
= 184 20521
imp 20522 89
all 20523
imp 20524 89
imp 20525 7770
all 20526
all 20527
+ 777 261
s 20529
* 20530 5
s 20531
= 752 20532
imp 20533 89
all 20534
imp 20535 89
* 1 20532
+ 20537 127
= 17 20538
imp 20539 89
all 20540
imp 20541 89
imp 20542 89
imp 20536 20543
imp 20544 89
imp 20545 89
imp 20528 20546
imp 20547 89
imp 20548 89
imp 393 20549
imp 20550 89
imp 20551 89
all 20552
imp 20553 89
imp 20554 89
all 20555
imp 20556 89
= 1058 1100
imp 20558 89
imp 20557 20559
imp 20560 89
imp 20561 89
all 20562
imp 20563 89
imp 20519 89
imp 20565 20490
imp 7793 20566
imp 20567 89
imp 20564 20568
imp 20569 89
imp 20570 89
imp 20520 20571
imp 20572 89
imp 20573 89
imp 20517 20574
imp 20575 89
imp 20515 20576
imp 20501 20577
imp 5545 20578
imp 7793 20579
all 20580
all 20581
imp 2862 1350
= 1058 1249
imp 20584 89
imp 14369 20585
imp 20586 89
imp 20587 89
all 20588
imp 20589 89
= 7970 127
imp 20591 89
all 20592
imp 20593 89
imp 20594 89
imp 2871 20595
imp 7969 20596
imp 20597 89
imp 20590 20598
imp 20599 89
imp 20600 89
imp 20583 20601
imp 20602 89
imp 20603 89
imp 14355 20604
imp 20605 89
imp 770 7770
all 20607
all 20608
imp 20609 864
imp 20610 89
imp 20611 89
imp 393 20612
imp 20613 89
imp 20614 89
all 20615
imp 20616 89
imp 20617 89
all 20618
imp 20619 89
imp 7929 4516
* 1 810
= 20622 0
imp 20623 4516
imp 4525 7946
all 20625
all 20626
imp 20627 4546
imp 20628 89
imp 20629 89
imp 393 20630
imp 20631 89
imp 20632 89
all 20633
imp 20634 89
imp 20635 89
all 20636
imp 20637 89
= 1058 1250
imp 20639 89
imp 20638 20640
imp 20641 89
imp 20642 89
all 20643
imp 20644 89
imp 20623 89
imp 20646 20595
imp 7969 20647
imp 20648 89
imp 20645 20649
imp 20650 89
imp 20651 89
imp 20624 20652
imp 20653 89
imp 20654 89
imp 20621 20655
imp 20656 89
imp 20620 20657
imp 20606 20658
imp 2871 20659
imp 7969 20660
all 20661
all 20662
all 20663
imp 14473 1543
imp 20665 89
imp 20666 89
all 20667
imp 20668 89
= 8078 127
imp 20670 89
all 20671
imp 20672 89
imp 20673 89
imp 1553 20674
imp 8077 20675
imp 20676 89
imp 20669 20677
imp 20678 89
imp 20679 89
imp 1510 20680
imp 20681 89
imp 20682 89
imp 14459 20683
imp 20684 89
imp 770 7946
all 20686
all 20687
imp 20688 864
imp 20689 89
imp 20690 89
imp 393 20691
imp 20692 89
imp 20693 89
all 20694
imp 20695 89
imp 20696 89
all 20697
imp 20698 89
imp 8037 4516
imp 4525 8054
all 20701
all 20702
imp 20703 4546
imp 20704 89
imp 20705 89
imp 393 20706
imp 20707 89
imp 20708 89
all 20709
imp 20710 89
imp 20711 89
all 20712
imp 20713 89
imp 20714 4559
imp 20715 89
imp 20716 89
all 20717
imp 20718 89
imp 4565 20674
imp 8077 20720
imp 20721 89
imp 20719 20722
imp 20723 89
imp 20724 89
imp 4520 20725
imp 20726 89
imp 20727 89
imp 20700 20728
imp 20729 89
imp 20699 20730
imp 20685 20731
imp 1553 20732
imp 8077 20733
all 20734
all 20735
all 20736
all 20737
spec 4585 673 5748
spec 20738 261 20739
spec 20664 5 20740
spec 20582 1 20741
spec 20477 142 20742
spec 20398 127 20743
mp 2261 20744 5748
mp 2274 20745 5748
mp 4648 20746 5748
mp 20349 20747 5748
mp 20217 20338 20748
spec 20164 17 20749
mp 20136 20750 5748
mp 20096 5748 20751
intro 20752
gen 20753
mp 4650 5748 20754
intro 20755
dne 20756
intro 20757
intro 20758
intro 20759
gen 20760
gen 20761
gen 20762
intro 20763
intro 20764
gen 20765
gen 20766
gen 20767
mp 4664 20094 20768
intro 20769
= 148 0
imp 2279 20771
= 398 0
imp 20773 20771
+ 1249 777
= 184 20775
imp 20776 89
all 20777
imp 20778 89
imp 20779 2298
all 20780
all 20781
s 1130
* 20783 5
s 20784
= 752 20785
imp 20786 89
all 20787
imp 20788 89
* 1 20785
+ 20790 127
= 17 20791
imp 20792 89
all 20793
imp 20794 89
imp 20795 89
imp 20789 20796
imp 20797 89
imp 20798 89
imp 20782 20799
imp 20800 89
imp 20801 89
imp 393 20802
imp 20803 89
imp 20804 89
all 20805
imp 20806 89
imp 20807 89
all 20808
imp 20809 89
= 4518 19405
imp 20811 89
imp 20810 20812
imp 20813 89
imp 20814 89
all 20815
imp 20816 89
imp 20773 89
= 2320 142
imp 20819 89
all 20820
imp 20821 89
imp 20822 89
imp 20818 20823
imp 2261 20824
imp 20825 89
imp 20817 20826
imp 20827 89
imp 20828 89
imp 20774 20829
imp 20830 89
imp 20831 89
imp 20772 20832
imp 20833 89
= 378 51
imp 20835 89
all 20836
imp 20837 89
spec 196 51 5748
imp 7839 2584
imp 6741 20840
imp 123 2584
imp 1685 20842
all 20843
spec 140 377 5748
spec 20844 673 20845
spec 20841 51 20846
mp 2261 20847 5748
mp 2279 20848 5748
mp 20838 20839 20849
intro 20850
dne 20851
intro 20852
mp 20772 5748 20853
= 0 398
= 246 19405
imp 20856 89
all 20857
imp 20858 89
spec 5755 398 5756
= 246 163
imp 20861 89
all 20862
imp 20863 89
imp 441 20864
imp 654 20865
spec 448 5 5748
spec 20866 261 20867
imp 1575 1082
imp 20869 89
imp 20870 89
imp 393 20871
imp 20872 89
imp 20873 89
all 20874
imp 20875 89
imp 20876 89
all 20877
imp 20878 89
imp 2351 441
imp 20436 441
all 20881
spec 1706 673 5748
mp 2261 16319 5748
mp 14061 20883 20884
spec 20882 17 20885
spec 20880 5 20886
mp 20879 20887 5748
mp 437 20868 20888
imp 11083 89
= 2 673
imp 20891 89
all 20892
imp 20893 89
imp 5754 441
imp 112 20895
spec 225 0 5748
spec 20896 261 20897
spec 112 261 5748
mp 20894 20898 20899
refl 0
law 20901
subst 206 0 261 5748 20902
mp 2273 5748 20903
intro 20904
mp 20890 20900 20905
mp 11087 20889 20906
mp 20859 20860 20907
= 1 19405
refl 398
law 20910
subst 20909 398 0 5748 20911
mp 20855 20908 20912
intro 20913
mp 20773 20914 5748
intro 20915
dne 20916
intro 20917
mp 20774 5748 20918
s 13734
+ 20920 1
= 20921 4532
imp 20922 89
all 20923
imp 20924 89
+ 4537 13734
= 17 20926
imp 20927 89
all 20928
imp 20929 89
imp 20930 89
imp 20925 20931
imp 20932 89
imp 20933 89
imp 4528 20934
imp 20935 89
imp 20936 89
imp 393 20937
imp 20938 89
imp 20939 89
all 20940
imp 20941 89
imp 20942 89
all 20943
imp 20944 89
* 64 127
= 20946 398
imp 20947 89
imp 20945 20948
imp 20949 89
spec 20815 64 5748
s 2059
+ 20952 1
= 20953 20785
imp 20954 89
all 20955
imp 20956 89
+ 20790 2059
= 17 20958
imp 20959 89
all 20960
imp 20961 89
imp 20962 89
imp 20957 20963
imp 20964 89
imp 20965 89
imp 20782 20966
imp 20967 89
imp 20968 89
imp 393 20969
imp 20970 89
imp 20971 89
all 20972
imp 20973 89
imp 20974 89
all 20975
imp 20976 89
imp 2351 20977
+ 1511 673
= 184 20979
imp 20980 89
all 20981
imp 20982 89
imp 20983 6718
all 20984
all 20985
+ 810 142
s 20987
* 20988 5
s 20989
= 1140 20990
imp 20991 89
all 20992
imp 20993 89
* 1 20990
+ 20995 1138
= 17 20996
imp 20997 89
all 20998
imp 20999 89
imp 21000 89
imp 20994 21001
imp 21002 89
imp 21003 89
imp 20986 21004
imp 21005 89
imp 21006 89
imp 393 21007
imp 21008 89
imp 21009 89
all 21010
imp 21011 89
imp 21012 89
all 21013
imp 21014 89
imp 20436 21015
all 21016
+ 2282 673
= 184 21018
imp 21019 89
all 21020
imp 21021 89
imp 21022 6821
all 21023
all 21024
+ 1249 142
s 21026
* 21027 5
s 21028
= 1140 21029
imp 21030 89
all 21031
imp 21032 89
* 1 21029
+ 21034 1138
= 17 21035
imp 21036 89
all 21037
imp 21038 89
imp 21039 89
imp 21033 21040
imp 21041 89
imp 21042 89
imp 21025 21043
imp 21044 89
imp 21045 89
imp 393 21046
imp 21047 89
imp 21048 89
all 21049
imp 21050 89
imp 21051 89
all 21052
imp 21053 89
imp 20515 21054
all 21055
all 21056
imp 4750 21057
imp 1134 7770
all 21059
all 21060
imp 21061 1158
imp 21062 89
imp 21063 89
imp 393 21064
imp 21065 89
imp 21066 89
all 21067
imp 21068 89
imp 21069 89
all 21070
imp 21071 89
imp 20620 21072
all 21073
all 21074
imp 20436 21075
all 21076
spec 1175 673 5748
spec 21077 142 21078
spec 21058 1 21079
mp 1541 21080 5748
spec 21017 17 21081
spec 20978 5 21082
mp 20879 21083 5748
mp 20945 5748 21084
* 13012 142
= 21086 1
* 5 1058
* 5 142
* 17 21089
= 21090 70
refl 21088
law 21092
subst 21091 1058 261 5748 21093
* 1 13737
= 1 21090
= 21090 1
* 13012 1
* 5 70
= 21098 21099
spec 86 1 5748
spec 85 5 21101
spec 21100 127 21102
* 59 127
* 69 142
= 21105 4518
= 70 1379
spec 66 5 5748
spec 21107 1 21108
refl 21104
law 21110
subst 21106 59 64 21109 21111
= 1 21105
spec 13714 1 13715
spec 84 127 21114
subst 21113 21104 21088 21115 21111
subst 21097 21104 20946 21112 21116
subst 21097 20946 21095 21103 21117
subst 21096 21088 21095 21118 21093
subst 21087 21095 21088 21119 21103
subst 21087 21088 398 21094 21120
mp 20947 21085 21121
intro 21122
mp 20950 20951 21123
intro 21124
mp 20817 5748 21125
imp 2273 1509
= 4518 673
imp 21128 89
imp 4750 21129
imp 21130 89
imp 21131 89
all 21132
imp 21133 89
imp 2274 20823
imp 2261 21135
imp 21136 89
imp 21134 21137
imp 21138 89
imp 21139 89
imp 21127 21140
imp 21141 89
imp 21142 89
imp 4736 21143
imp 21144 89
imp 6701 2273
imp 2636 2273
imp 3619 6718
all 21148
all 21149
imp 21150 8656
imp 21151 89
imp 21152 89
imp 393 21153
imp 21154 89
imp 21155 89
all 21156
imp 21157 89
imp 21158 89
all 21159
imp 21160 89
imp 21161 2639
imp 21162 89
imp 21163 89
all 21164
imp 21165 89
imp 21166 19936
imp 21167 89
imp 21168 89
imp 21147 21169
imp 21170 89
imp 21171 89
imp 21146 21172
imp 21173 89
imp 21174 19935
imp 20003 19994
all 21176
imp 7810 7801
all 21178
all 21179
spec 1454 673 5748
spec 21180 261 21181
spec 21177 142 21182
spec 21175 127 21183
mp 21145 21184 5748
mp 2261 21185 5748
mp 2274 21186 5748
intro 21187
intro 21188
mp 20825 21126 21189
intro 21190
mp 20828 20919 21191
intro 21192
mp 20831 20854 21193
intro 21194
intro 21195
mp 1542 5748 5748
intro 21197
intro 21198
mp 1544 5748 21199
intro 21200
dne 21201
mp 1542 21196 21202
intro 21203
mp 1541 5748 5748
intro 21205
intro 21206
mp 1544 5748 21207
intro 21208
dne 21209
mp 1541 21204 21210
intro 21211
mp 1545 21212 5748
mp 20834 5748 21213
intro 21214
gen 21215
mp 1547 5748 21216
intro 21217
dne 21218
intro 21219
mp 1561 5748 5748
intro 21221
intro 21222
mp 1563 5748 21223
intro 21224
dne 21225
mp 1561 21220 21226
intro 21227
mp 1548 5748 5748
intro 21229
intro 21230
mp 1563 5748 21231
intro 21232
dne 21233
mp 1548 21228 21234
intro 21235
mp 1564 5748 5748
intro 21237
intro 21238
mp 1566 5748 21239
intro 21240
dne 21241
mp 1564 21236 21242
intro 21243
mp 1510 5748 5748
intro 21245
intro 21246
mp 1566 5748 21247
intro 21248
dne 21249
mp 1510 21244 21250
intro 21251
mp 1567 5748 5748
intro 21253
intro 21254
mp 1569 5748 21255
intro 21256
dne 21257
mp 1567 21252 21258
intro 21259
mp 1508 5748 5748
intro 21261
intro 21262
mp 1569 5748 21263
intro 21264
dne 21265
mp 1508 21260 21266
intro 21267
mp 1570 21268 5748
intro 21269
intro 21270
intro 21271
intro 21272
gen 21273
gen 21274
gen 21275
gen 21276
gen 21277
gen 21278
mp 4586 20770 21279
intro 21280
s 6
+ 21282 1
= 21283 127
imp 21284 89
all 21285
imp 21286 89
+ 4367 3658
= 184 21288
imp 21289 89
all 21290
imp 21291 89
imp 21292 3350
all 21293
all 21294
+ 4376 876
s 21296
* 21297 5
s 21298
= 752 21299
imp 21300 89
all 21301
imp 21302 89
* 1 21299
+ 21304 127
= 17 21305
imp 21306 89
all 21307
imp 21308 89
imp 21309 89
imp 21303 21310
imp 21311 89
imp 21312 89
imp 21295 21313
imp 21314 89
imp 21315 89
imp 393 21316
imp 21317 89
imp 21318 89
all 21319
imp 21320 89
imp 21321 89
all 21322
imp 21323 89
imp 21324 4428
imp 21325 89
imp 21326 89
all 21327
imp 21328 89
imp 21329 4494
all 21330
all 21331
imp 21287 21332
imp 4498 21333
all 21334
+ 4821 0
= 184 21336
imp 21337 89
all 21338
imp 21339 89
imp 21340 3350
all 21341
all 21342
+ 4829 0
s 21344
* 21345 5
s 21346
= 752 21347
imp 21348 89
all 21349
imp 21350 89
* 1 21347
+ 21352 127
= 17 21353
imp 21354 89
all 21355
imp 21356 89
imp 21357 89
imp 21351 21358
imp 21359 89
imp 21360 89
imp 21343 21361
imp 21362 89
imp 21363 89
imp 393 21364
imp 21365 89
imp 21366 89
all 21367
imp 21368 89
imp 21369 89
all 21370
imp 21371 89
imp 21372 4290
imp 21373 89
imp 21374 89
all 21375
imp 21376 89
imp 4857 4899
imp 21378 89
imp 21379 89
all 21380
imp 21381 89
imp 21382 119
imp 21377 21383
all 21384
all 21385
imp 437 21386
ind 4498
imp 4468 4772
imp 21389 89
imp 21390 89
all 21391
imp 21392 89
imp 4493 2074
imp 21393 21394
imp 20113 4058
imp 21396 89
imp 21397 89
all 21398
imp 21399 89
imp 21400 13846
imp 21401 89
imp 21402 89
imp 4106 21403
imp 21404 89
imp 21405 89
imp 20097 21406
imp 21407 89
imp 21408 89
all 21409
imp 21410 89
imp 2272 21411
imp 6763 1233
imp 21413 89
imp 21412 21414
imp 21415 89
imp 21416 89
imp 16698 21417
imp 21418 89
imp 21419 89
all 21420
imp 21421 89
imp 16698 13863
imp 21423 89
imp 21424 89
all 21425
imp 21426 89
imp 21427 119
imp 21422 21428
all 21429
imp 16839 4129
imp 21431 89
imp 21432 89
all 21433
imp 21434 89
imp 16839 4154
imp 21436 89
imp 21437 89
all 21438
imp 21439 89
imp 21440 119
imp 21435 21441
all 21442
all 21443
spec 4164 529 5748
spec 21444 127 21445
spec 21430 5 21446
spec 21395 1 21447
imp 3378 4772
imp 21449 89
imp 21450 89
all 21451
imp 21452 89
+ 529 0
+ 2059 0
= 21455 1
= 1 2059
refl 529
law 21458
subst 21457 529 2187 13770 21459
+ 2187 0
add0 2187
law 21462
= 21455 16593
refl 21454
law 21465
subst 21464 529 2187 13770 21466
subst 21456 21461 2187 21463 21467
subst 21456 2187 529 21460 21468
subst 21453 21454 529 21469 5748
mp 4862 21448 21470
mp 21382 21471 5748
intro 21472
intro 21473
gen 21474
gen 21475
intro 21476
mp 21387 21388 21477
+ 16663 810
= 184 21479
imp 21480 89
all 21481
imp 21482 89
imp 21483 3350
all 21484
all 21485
+ 4821 680
s 21487
* 21488 5
s 21489
= 752 21490
imp 21491 89
all 21492
imp 21493 89
* 1 21490
+ 21495 127
= 17 21496
imp 21497 89
all 21498
imp 21499 89
imp 21500 89
imp 21494 21501
imp 21502 89
imp 21503 89
imp 21486 21504
imp 21505 89
imp 21506 89
imp 393 21507
imp 21508 89
imp 21509 89
all 21510
imp 21511 89
imp 21512 89
all 21513
imp 21514 89
imp 21515 13863
imp 21516 89
imp 21517 89
all 21518
imp 21519 89
imp 21520 89
all 21521
+ 16804 1249
= 184 21523
imp 21524 89
all 21525
imp 21526 89
imp 21527 3350
all 21528
all 21529
s 4368
* 21531 5
s 21532
= 752 21533
imp 21534 89
all 21535
imp 21536 89
* 1 21533
+ 21538 127
= 17 21539
imp 21540 89
all 21541
imp 21542 89
imp 21543 89
imp 21537 21544
imp 21545 89
imp 21546 89
imp 21530 21547
imp 21548 89
imp 21549 89
imp 393 21550
imp 21551 89
imp 21552 89
all 21553
imp 21554 89
imp 21555 89
all 21556
imp 21557 89
imp 21558 4081
imp 21559 89
imp 21560 89
all 21561
imp 21562 89
imp 21563 89
all 21564
imp 21565 89
spec 4090 2060 5748
spec 21566 142 21567
+ 4829 262
= 21569 0
imp 21570 1415
= 64 21296
imp 21572 89
imp 6732 21573
imp 21574 89
imp 21575 89
all 21576
imp 21577 89
imp 21570 89
imp 21579 6747
imp 6741 21580
imp 21581 89
imp 21578 21582
imp 21583 89
imp 21584 89
imp 21571 21585
imp 21586 89
imp 21587 89
imp 6702 21588
imp 21589 89
imp 21590 89
all 21591
imp 21592 89
imp 2272 21593
imp 21594 6765
imp 21595 89
imp 21596 89
all 21597
= 21296 0
imp 21599 1415
+ 4821 1296
= 64 21601
imp 21602 89
imp 1057 21603
imp 21604 89
imp 21605 89
all 21606
imp 21607 89
imp 21599 89
imp 21609 1482
imp 1480 21610
imp 21611 89
imp 21608 21612
imp 21613 89
imp 21614 89
imp 21600 21615
imp 21616 89
imp 21617 89
imp 1467 21618
imp 21619 89
imp 21620 89
all 21621
imp 21622 89
imp 1693 21623
imp 21624 1697
imp 21625 89
imp 21626 89
all 21627
imp 21628 89
+ 2376 282
spec 1808 21630 5748
spec 21629 261 21631
= 127 17
= 13 127
imp 21558 14024
imp 21635 89
imp 21636 89
all 21637
imp 21638 89
+ 16845 1511
= 184 21640
imp 21641 89
all 21642
imp 21643 89
imp 21644 3350
all 21645
all 21646
s 21479
* 21648 5
s 21649
= 752 21650
imp 21651 89
all 21652
imp 21653 89
* 1 21650
+ 21655 127
= 17 21656
imp 21657 89
all 21658
imp 21659 89
imp 21660 89
imp 21654 21661
imp 21662 89
imp 21663 89
imp 21647 21664
imp 21665 89
imp 21666 89
imp 393 21667
imp 21668 89
imp 21669 89
all 21670
imp 21671 89
imp 21672 89
all 21673
imp 21674 89
imp 21675 17068
imp 21676 89
imp 21677 89
all 21678
imp 21679 89
imp 16880 13975
imp 21681 89
imp 21682 89
all 21683
imp 21684 89
imp 21685 2074
imp 21680 21686
+ 16931 2282
= 184 21688
imp 21689 89
all 21690
imp 21691 89
imp 21692 3350
all 21693
all 21694
s 21523
* 21696 5
s 21697
= 752 21698
imp 21699 89
all 21700
imp 21701 89
* 1 21698
+ 21703 127
= 17 21704
imp 21705 89
all 21706
imp 21707 89
imp 21708 89
imp 21702 21709
imp 21710 89
imp 21711 89
imp 21695 21712
imp 21713 89
imp 21714 89
imp 393 21715
imp 21716 89
imp 21717 89
all 21718
imp 21719 89
imp 21720 89
all 21721
imp 21722 89
imp 21723 14394
imp 21724 89
imp 21725 89
all 21726
imp 21727 89
imp 18360 119
imp 21728 21729
all 21730
= 3504 262
imp 21732 89
all 21733
imp 21734 89
= 5618 876
imp 21736 89
all 21737
imp 21738 89
imp 6085 6085
imp 21739 21740
= 3484 17
imp 21742 89
all 21743
imp 21744 89
imp 123 6121
imp 21745 21746
all 21747
spec 140 259 5748
spec 21748 259 21749
spec 21741 673 21750
spec 107 259 5748
mp 21735 21751 21752
+ 5516 1
= 21754 680
imp 21755 89
all 21756
imp 21757 89
= 3504 5516
imp 21759 89
all 21760
imp 21761 89
= 5618 5627
imp 21763 89
all 21764
imp 21765 89
+ 5627 1
= 21767 5
imp 21768 89
all 21769
imp 21770 89
imp 21771 6085
imp 21766 21772
spec 21748 887 21749
spec 21773 673 21774
spec 117 259 5748
mp 21762 21775 21776
mp 21758 21777 5748
mp 13888 21753 21778
mp 13888 5748 21779
spec 21731 5 21780
spec 21687 17 21781
mp 21639 21782 5748
mp 16844 21783 5748
subst 1687 5 17 21784 6045
imp 6835 21603
imp 21786 89
imp 21787 89
all 21788
imp 21789 89
imp 21609 6850
imp 6844 21791
imp 21792 89
imp 21790 21793
imp 21794 89
imp 21795 89
imp 21600 21796
imp 21797 89
imp 21798 89
imp 6805 21799
imp 21800 89
imp 21801 89
all 21802
imp 21803 89
imp 6799 21804
imp 21805 6868
imp 21806 89
imp 21807 206
= 246 262
imp 21809 89
all 21810
imp 21811 89
+ 4821 17
= 21813 0
imp 21814 1415
+ 4367 127
= 64 21816
imp 21817 89
imp 7784 21818
imp 21819 89
imp 21820 89
all 21821
imp 21822 89
imp 21814 89
imp 21824 7799
imp 7793 21825
imp 21826 89
imp 21823 21827
imp 21828 89
imp 21829 89
imp 21815 21830
imp 21831 89
imp 21832 89
imp 7754 21833
imp 21834 89
imp 21835 89
all 21836
imp 21837 89
imp 7748 21838
imp 21839 7817
imp 21840 89
imp 21841 206
all 21842
imp 14077 21843
imp 441 21844
* 1249 127
+ 21846 17
= 21847 0
imp 21848 1415
* 1511 142
+ 21850 127
= 64 21851
imp 21852 89
imp 7960 21853
imp 21854 89
imp 21855 89
all 21856
imp 21857 89
imp 21848 89
imp 21859 7975
imp 7969 21860
imp 21861 89
imp 21858 21862
imp 21863 89
imp 21864 89
imp 21849 21865
imp 21866 89
imp 21867 89
imp 7930 21868
imp 21869 89
imp 21870 89
all 21871
imp 21872 89
imp 7924 21873
imp 21874 7993
imp 21875 89
imp 21876 206
all 21877
imp 14114 21878
imp 441 21879
all 21880
spec 4365 673 5748
spec 21881 261 21882
spec 21845 259 21883
spec 250 142 5748
mp 21812 21884 21885
mp 21758 21886 5748
spec 21808 1 21887
mp 21596 21888 5748
subst 2585 1 0 21889 6191
subst 14769 0 1 21890 19550
subst 21634 17 5 21785 21891
+ 4829 261
s 21893
= 21894 0
imp 21895 1415
= 64 4378
imp 21897 89
imp 6732 21898
imp 21899 89
imp 21900 89
all 21901
imp 21902 89
imp 21895 89
imp 21904 6747
imp 6741 21905
imp 21906 89
imp 21903 21907
imp 21908 89
imp 21909 89
imp 21896 21910
imp 21911 89
imp 21912 89
imp 6702 21913
imp 21914 89
imp 21915 89
all 21916
imp 21917 89
imp 2272 21918
imp 21919 6765
imp 21920 89
= 184 21696
imp 21922 89
all 21923
imp 21924 89
imp 21925 3350
all 21926
all 21927
s 21531
* 21929 5
s 21930
= 752 21931
imp 21932 89
all 21933
imp 21934 89
* 1 21931
+ 21936 127
= 17 21937
imp 21938 89
all 21939
imp 21940 89
imp 21941 89
imp 21935 21942
imp 21943 89
imp 21944 89
imp 21928 21945
imp 21946 89
imp 21947 89
imp 393 21948
imp 21949 89
imp 21950 89
all 21951
imp 21952 89
imp 21953 89
all 21954
imp 21955 89
imp 21956 14291
imp 21957 89
imp 21958 89
all 21959
imp 21960 89
s 21640
= 184 21962
imp 21963 89
all 21964
imp 21965 89
imp 21966 3350
all 21967
all 21968
s 21648
* 21970 5
s 21971
= 752 21972
imp 21973 89
all 21974
imp 21975 89
* 1 21972
+ 21977 127
= 17 21978
imp 21979 89
all 21980
imp 21981 89
imp 21982 89
imp 21976 21983
imp 21984 89
imp 21985 89
imp 21969 21986
imp 21987 89
imp 21988 89
imp 393 21989
imp 21990 89
imp 21991 89
all 21992
imp 21993 89
imp 21994 89
all 21995
imp 21996 89
imp 21997 15978
imp 21998 89
imp 21999 89
all 22000
imp 22001 89
= 4378 0
imp 22003 1415
= 64 21488
imp 22005 89
imp 6835 22006
imp 22007 89
imp 22008 89
all 22009
imp 22010 89
imp 22003 89
imp 22012 6850
imp 6844 22013
imp 22014 89
imp 22011 22015
imp 22016 89
imp 22017 89
imp 22004 22018
imp 22019 89
imp 22020 89
imp 6805 22021
imp 22022 89
imp 22023 89
all 22024
imp 22025 89
imp 6799 22026
imp 22027 6868
imp 22028 89
imp 22029 17136
imp 22002 22030
imp 21680 22031
imp 21723 17176
imp 22033 89
imp 22034 89
all 22035
imp 22036 89
s 21688
= 184 22038
imp 22039 89
all 22040
imp 22041 89
imp 22042 3350
all 22043
all 22044
s 21696
* 22046 5
s 22047
= 752 22048
imp 22049 89
all 22050
imp 22051 89
* 1 22048
+ 22053 127
= 17 22054
imp 22055 89
all 22056
imp 22057 89
imp 22058 89
imp 22052 22059
imp 22060 89
imp 22061 89
imp 22045 22062
imp 22063 89
imp 22064 89
imp 393 22065
imp 22066 89
imp 22067 89
all 22068
imp 22069 89
imp 22070 89
all 22071
imp 22072 89
imp 22073 14394
imp 22074 89
imp 22075 89
all 22076
imp 22077 89
= 21488 0
imp 22079 1415
= 64 21531
imp 22081 89
imp 7784 22082
imp 22083 89
imp 22084 89
all 22085
imp 22086 89
imp 22079 89
imp 22088 7799
imp 7793 22089
imp 22090 89
imp 22087 22091
imp 22092 89
imp 22093 89
imp 22080 22094
imp 22095 89
imp 22096 89
imp 7754 22097
imp 22098 89
imp 22099 89
all 22100
imp 22101 89
imp 7748 22102
imp 22103 7817
imp 22104 89
imp 22105 17249
imp 22078 22106
imp 22037 22107
all 22108
+ 17892 3505
= 184 22110
imp 22111 89
all 22112
imp 22113 89
imp 22114 3350
all 22115
all 22116
* 21962 5
s 22118
= 752 22119
imp 22120 89
all 22121
imp 22122 89
* 1 22119
+ 22124 127
= 17 22125
imp 22126 89
all 22127
imp 22128 89
imp 22129 89
imp 22123 22130
imp 22131 89
imp 22132 89
imp 22117 22133
imp 22134 89
imp 22135 89
imp 393 22136
imp 22137 89
imp 22138 89
all 22139
imp 22140 89
imp 22141 89
all 22142
imp 22143 89
imp 22144 17301
imp 22145 89
imp 22146 89
all 22147
imp 22148 89
s 22110
= 184 22150
imp 22151 89
all 22152
imp 22153 89
imp 22154 3350
all 22155
all 22156
s 21962
* 22158 5
s 22159
= 752 22160
imp 22161 89
all 22162
imp 22163 89
* 1 22160
+ 22165 127
= 17 22166
imp 22167 89
all 22168
imp 22169 89
imp 22170 89
imp 22164 22171
imp 22172 89
imp 22173 89
imp 22157 22174
imp 22175 89
imp 22176 89
imp 393 22177
imp 22178 89
imp 22179 89
all 22180
imp 22181 89
imp 22182 89
all 22183
imp 22184 89
imp 22185 14498
imp 22186 89
imp 22187 89
all 22188
imp 22189 89
= 21531 0
imp 22191 1415
= 64 21648
imp 22193 89
imp 7960 22194
imp 22195 89
imp 22196 89
all 22197
imp 22198 89
imp 22191 89
imp 22200 7975
imp 7969 22201
imp 22202 89
imp 22199 22203
imp 22204 89
imp 22205 89
imp 22192 22206
imp 22207 89
imp 22208 89
imp 7930 22209
imp 22210 89
imp 22211 89
all 22212
imp 22213 89
imp 7924 22214
imp 22215 7993
imp 22216 89
imp 22217 4323
imp 22190 22218
imp 22149 22219
all 22220
all 22221
+ 18416 3534
= 184 22223
imp 22224 89
all 22225
imp 22226 89
imp 22227 3350
all 22228
all 22229
* 22038 5
s 22231
= 752 22232
imp 22233 89
all 22234
imp 22235 89
* 1 22232
+ 22237 127
= 17 22238
imp 22239 89
all 22240
imp 22241 89
imp 22242 89
imp 22236 22243
imp 22244 89
imp 22245 89
imp 22230 22246
imp 22247 89
imp 22248 89
imp 393 22249
imp 22250 89
imp 22251 89
all 22252
imp 22253 89
imp 22254 89
all 22255
imp 22256 89
imp 22257 4230
imp 22258 89
imp 22259 89
all 22260
imp 22261 89
s 22223
= 184 22263
imp 22264 89
all 22265
imp 22266 89
imp 22267 3350
all 22268
all 22269
s 22038
* 22271 5
s 22272
= 752 22273
imp 22274 89
all 22275
imp 22276 89
* 1 22273
+ 22278 127
= 17 22279
imp 22280 89
all 22281
imp 22282 89
imp 22283 89
imp 22277 22284
imp 22285 89
imp 22286 89
imp 22270 22287
imp 22288 89
imp 22289 89
imp 393 22290
imp 22291 89
imp 22292 89
all 22293
imp 22294 89
imp 22295 89
all 22296
imp 22297 89
imp 22298 4290
imp 22299 89
imp 22300 89
all 22301
imp 22302 89
= 21648 0
imp 22304 1415
= 64 21696
imp 22306 89
imp 1279 22307
imp 22308 89
imp 22309 89
all 22310
imp 22311 89
imp 22304 89
imp 22313 1288
imp 1248 22314
imp 22315 89
imp 22312 22316
imp 22317 89
imp 22318 89
imp 22305 22319
imp 22320 89
imp 22321 89
imp 2677 22322
imp 22323 89
imp 22324 89
all 22325
imp 22326 89
imp 2626 22327
imp 22328 2700
imp 22329 89
imp 22330 4323
imp 22303 22331
imp 22262 22332
all 22333
all 22334
all 22335
+ 2417 142
spec 4330 22337 5748
spec 22336 673 22338
spec 22222 5 22339
spec 22109 127 22340
spec 22032 1 22341
mp 21639 22342 5748
+ 2417 259
s 22337
= 21569 1
* 261 673
+ 142 22347
+ 51 22348
= 1 21894
= 21894 1
+ 22348 51
* 673 680
+ 261 22353
+ 22354 51
= 22355 1
+ 51 22347
+ 142 22357
spec 18875 22347 18881
+ 22347 51
+ 142 22360
+ 22353 51
+ 261 22362
= 22363 1344
+ 22353 1
+ 1 22353
= 22365 22366
spec 15 22347 5748
spec 22367 51 22368
refl 22361
law 22370
subst 22364 22360 22357 22369 22371
+ 22354 1
+ 261 22365
= 22373 22374
+ 17586 1
= 22376 18876
all 22377
spec 23 142 5748
spec 22378 22347 22379
spec 22375 51 22380
subst 22356 22361 22358 22372 22381
subst 22356 22358 22349 22359 22382
s 22348
= 1 22355
+ 22348 0
s 22386
+ 22354 0
s 22388
= 22389 208
add0 22348
law 22391
refl 22387
law 22393
subst 22390 22386 22348 22392 22394
addS 22348 0
law 22396
subst 22356 22387 22384 22395 22397
refl 22352
law 22399
subst 22385 22352 22384 22398 22400
= 21894 208
= 21893 1
+ 22347 142
spec 22367 142 22368
= 21893 15756
= 2320 19396
spec 66 673 5748
spec 22407 261 22408
refl 22337
law 22410
subst 22406 2417 22347 22409 22411
subst 22403 22404 22348 22405 22412
refl 22345
law 22414
subst 22402 22337 22348 22413 22415
subst 22351 22384 22352 22401 22416
subst 22351 22352 22349 22383 22417
subst 22350 22345 22349 22418 22415
+ 22347 18825
+ 22353 17473
= 22421 1
+ 51 22404
+ 22353 261
+ 51 22424
= 22425 246
refl 22423
law 22427
subst 22426 22404 22348 22405 22428
+ 22353 246
+ 51 22365
= 22430 22431
* 680 777
+ 22433 8
+ 22433 1
+ 5 22435
= 22434 22436
all 22437
spec 34 22347 5748
spec 22438 51 22439
spec 22432 142 22440
subst 22422 22423 22349 22429 22441
+ 22347 259
+ 22353 262
= 22444 22365
= 262 1
= 1 17513
= 17513 1
+ 142 0
s 22449
= 17519 208
add0 142
law 22452
refl 22450
law 22454
subst 22451 22449 142 22453 22455
addS 142 0
law 22457
subst 22448 22450 259 22456 22458
refl 18815
law 22460
subst 22447 18815 259 22459 22461
subst 22446 18815 18825 18841 22462
refl 22443
law 22464
subst 22445 259 18825 22463 22465
+ 1 262
= 21569 22467
refl 22344
law 22469
subst 22468 2417 22347 22409 22470
subst 22346 22443 22420 22466 22471
subst 22346 22420 22349 22442 22472
subst 22346 22349 22345 22419 22473
subst 16341 22344 22345 22474 5748
mp 21961 22343 22475
subst 13927 22344 22345 22474 5748
mp 21921 22476 22477
subst 9518 8 17 21892 22478
mp 21633 5748 22479
intro 22480
gen 22481
mp 21598 21632 22482
intro 22483
dne 22484
mp 37 5748 22485
intro 22486
gen 22487
mp 21522 21568 22488
intro 22489
dne 22490
intro 22491
intro 22492
gen 22493
gen 22494
intro 22495
intro 22496
gen 22497
mp 21335 21478 22498
gen 22499
gen 22500
mp 4501 21281 22501
intro 22502
= 450 619
imp 22504 89
all 22505
imp 22506 89
imp 22507 89
= 59 2060
imp 22509 89
all 22510
imp 22511 89
imp 22512 89
= 4334 0
imp 22514 1415
= 64 22337
imp 22516 89
imp 1057 22517
imp 22518 89
imp 22519 89
all 22520
imp 22521 89
imp 22514 89
imp 22523 1482
imp 1480 22524
imp 22525 89
imp 22522 22526
imp 22527 89
imp 22528 89
imp 22515 22529
imp 22530 89
imp 22531 89
imp 1467 22532
imp 22533 89
imp 22534 89
all 22535
imp 22536 89
imp 1693 22537
imp 22538 1697
imp 22539 89
imp 22540 206
all 22541
imp 22513 22542
spec 2600 1835 5748
spec 22543 17 22544
spec 196 1 5748
imp 722 201
imp 2116 22547
imp 123 14591
imp 3703 22549
all 22550
spec 140 208 5748
spec 22551 17 22552
spec 22548 1 22553
mp 599 22554 5748
imp 207 722
imp 1432 22556
spec 1630 17 5748
spec 22557 1 22558
= 450 529
imp 22560 89
all 22561
imp 22562 89
= 1428 2059
imp 22564 89
all 22565
imp 22566 89
+ 2059 5
= 1428 22568
imp 22569 89
all 22570
imp 22571 89
imp 22572 1432
imp 22567 22573
= 1283 18
imp 22575 89
all 22576
imp 22577 89
imp 22578 1287
imp 1391 22579
all 22580
spec 1914 17 5748
spec 22581 69 22582
spec 22574 1 22583
= 69 69
spec 22561 5 5748
refl 69
law 22587
mp 22585 22586 22588
intro 22589
mp 22563 22584 22590
mp 22507 22591 5748
mp 931 22559 22592
spec 5755 1 5756
mp 441 22594 5748
subst 2585 1 0 5748 6191
mp 5753 22595 22596
intro 22597
mp 207 22593 22598
mp 136 22555 22599
mp 195 22546 22600
intro 22601
mp 22508 22545 22602
intro 22603
intro 22604
gen 22605
gen 22606
gen 22607
mp 4366 22503 22608
intro 22609
= 17 150
imp 17026 4772
imp 22612 89
imp 22613 89
all 22614
= 127 148
= 1 3614
spec 18839 17 18840
refl 148
law 22619
subst 22617 148 15702 22618 22620
imp 2279 2273
imp 1233 2273
imp 3619 2298
all 22624
all 22625
imp 22626 8656
imp 22627 89
imp 22628 89
imp 393 22629
imp 22630 89
imp 22631 89
all 22632
imp 22633 89
imp 22634 89
all 22635
imp 22636 89
imp 22637 1418
imp 22638 89
imp 22639 89
all 22640
imp 22641 89
imp 22642 5353
imp 22643 89
imp 22644 89
imp 22623 22645
imp 22646 89
imp 22647 89
imp 22622 22648
imp 22649 89
imp 22650 89
all 22651
imp 22652 89
imp 2553 22653
imp 2555 1509
imp 22655 89
imp 22654 22656
imp 22657 89
imp 16759 1350
imp 2312 16762
imp 22660 89
imp 22661 89
all 22662
imp 22663 89
imp 16768 2361
imp 2261 22665
imp 22666 89
imp 22664 22667
imp 22668 89
imp 22669 89
imp 22659 22670
imp 22671 89
imp 22672 89
imp 2280 22673
imp 22674 89
imp 22675 89
all 22676
imp 22677 89
imp 2553 22678
imp 22679 2557
imp 22680 89
* 1296 17
= 22682 0
imp 22683 1509
* 3658 127
= 64 22685
imp 22686 89
imp 4750 22687
imp 22688 89
imp 22689 89
all 22690
imp 22691 89
imp 22683 89
imp 22693 2361
imp 2261 22694
imp 22695 89
imp 22692 22696
imp 22697 89
imp 22698 89
imp 22684 22699
imp 22700 89
imp 22701 89
imp 4736 22702
imp 22703 89
imp 22704 89
all 22705
imp 22706 89
imp 2553 22707
imp 22708 4769
imp 22709 89
= 22685 0
imp 22711 2273
* 3623 142
= 64 22713
imp 22714 89
imp 21161 22715
imp 22716 89
imp 22717 89
all 22718
imp 22719 89
imp 22711 89
imp 22721 6747
imp 6741 22722
imp 22723 89
imp 22720 22724
imp 22725 89
imp 22726 89
imp 22712 22727
imp 22728 89
imp 22729 89
imp 21146 22730
imp 22731 89
imp 22732 89
all 22733
imp 22734 89
imp 2272 22735
imp 6763 1509
imp 22737 89
imp 22736 22738
imp 22739 89
imp 17222 1509
imp 14227 17225
imp 22742 89
imp 22743 89
all 22744
imp 22745 89
imp 17231 6747
imp 6741 22747
imp 22748 89
imp 22746 22749
imp 22750 89
imp 22751 89
imp 22741 22752
imp 22753 89
imp 22754 89
imp 14213 22755
imp 22756 89
imp 22757 89
all 22758
imp 22759 89
imp 2272 22760
imp 22761 14246
imp 22762 89
imp 6732 1782
imp 22764 89
imp 22765 89
all 22766
imp 22767 89
imp 1387 6747
imp 6741 22769
imp 22770 89
imp 22768 22771
imp 22772 89
imp 22773 89
imp 1780 22774
imp 22775 89
imp 22776 89
imp 6702 22777
imp 22778 89
imp 22779 89
all 22780
imp 22781 89
imp 2272 22782
imp 22783 6765
imp 22784 89
= 142 128
imp 22785 22786
imp 22763 22787
imp 22740 22788
= 22713 0
imp 22790 2636
* 3845 261
= 64 22792
imp 22793 89
imp 17654 22794
imp 22795 89
imp 22796 89
all 22797
imp 22798 89
imp 22790 89
imp 22800 6850
imp 6844 22801
imp 22802 89
imp 22799 22803
imp 22804 89
imp 22805 89
imp 22791 22806
imp 22807 89
imp 22808 89
imp 17640 22809
imp 22810 89
imp 22811 89
all 22812
imp 22813 89
imp 6799 22814
imp 22815 17673
imp 22816 89
imp 17347 1233
imp 13903 17350
imp 22819 89
imp 22820 89
all 22821
imp 22822 89
imp 17356 6850
imp 6844 22824
imp 22825 89
imp 22823 22826
imp 22827 89
imp 22828 89
imp 22818 22829
imp 22830 89
imp 22831 89
imp 13889 22832
imp 22833 89
imp 22834 89
all 22835
imp 22836 89
imp 6799 22837
imp 22838 13925
imp 22839 89
imp 6835 1588
imp 22841 89
imp 22842 89
all 22843
imp 22844 89
imp 1553 6850
imp 6844 22846
imp 22847 89
imp 22845 22848
imp 22849 89
imp 22850 89
imp 1572 22851
imp 22852 89
imp 22853 89
imp 6805 22854
imp 22855 89
imp 22856 89
all 22857
imp 22858 89
imp 6799 22859
imp 22860 6868
imp 22861 89
imp 22862 10904
imp 22840 22863
imp 22817 22864
all 22865
= 22792 0
imp 22867 1350
* 5100 673
= 64 22869
imp 22870 89
imp 14319 22871
imp 22872 89
imp 22873 89
all 22874
imp 22875 89
imp 22867 89
imp 22877 7799
imp 7793 22878
imp 22879 89
imp 22876 22880
imp 22881 89
imp 22882 89
imp 22868 22883
imp 22884 89
imp 22885 89
imp 14305 22886
imp 22887 89
imp 22888 89
all 22889
imp 22890 89
imp 7748 22891
imp 22892 14338
imp 22893 89
imp 17424 1233
imp 13950 17427
imp 22896 89
imp 22897 89
all 22898
imp 22899 89
imp 17433 7799
imp 7793 22901
imp 22902 89
imp 22900 22903
imp 22904 89
imp 22905 89
imp 22895 22906
imp 22907 89
imp 22908 89
imp 13936 22909
imp 22910 89
imp 22911 89
all 22912
imp 22913 89
imp 7748 22914
imp 22915 13972
imp 22916 89
imp 7748 20063
imp 22918 7817
imp 22919 89
imp 22920 2530
imp 22917 22921
imp 22894 22922
all 22923
all 22924
* 5100 142
= 22926 0
imp 22927 1350
* 3542 261
= 64 22929
imp 22930 89
imp 14369 22931
imp 22932 89
imp 22933 89
all 22934
imp 22935 89
imp 22927 89
imp 22937 7975
imp 7969 22938
imp 22939 89
imp 22936 22940
imp 22941 89
imp 22942 89
imp 22928 22943
imp 22944 89
imp 22945 89
imp 14355 22946
imp 22947 89
imp 22948 89
all 22949
imp 22950 89
imp 7924 22951
imp 22952 14391
imp 22953 89
= 5100 0
imp 22955 1233
= 64 3542
imp 22957 89
imp 14414 22958
imp 22959 89
imp 22960 89
all 22961
imp 22962 89
imp 22955 89
imp 22964 7975
imp 7969 22965
imp 22966 89
imp 22963 22967
imp 22968 89
imp 22969 89
imp 22956 22970
imp 22971 89
imp 22972 89
imp 14400 22973
imp 22974 89
imp 22975 89
all 22976
imp 22977 89
imp 7924 22978
imp 22979 14433
imp 22980 89
imp 8230 2530
imp 22981 22982
imp 22954 22983
all 22984
all 22985
all 22986
imp 207 22987
imp 16768 22988
imp 14473 2457
imp 22990 89
imp 22991 89
all 22992
imp 22993 89
imp 2425 8083
imp 8077 22995
imp 22996 89
imp 22994 22997
imp 22998 89
imp 22999 89
imp 2455 23000
imp 23001 89
imp 23002 89
imp 14459 23003
imp 23004 89
imp 23005 89
all 23006
imp 23007 89
imp 8032 23008
imp 23009 14495
imp 23010 89
imp 14518 2479
imp 23012 89
imp 23013 89
all 23014
imp 23015 89
imp 2274 8083
imp 8077 23017
imp 23018 89
imp 23016 23019
imp 23020 89
imp 23021 89
imp 2477 23022
imp 23023 89
imp 23024 89
imp 14504 23025
imp 23026 89
imp 23027 89
all 23028
imp 23029 89
imp 8032 23030
imp 23031 14537
imp 23032 89
imp 8259 2530
imp 23033 23034
imp 23011 23035
all 23036
all 23037
all 23038
imp 207 23039
imp 2454 23040
all 23041
spec 2579 261 5748
spec 23042 876 23043
spec 22989 5 23044
mp 16739 23045 18792
imp 13265 441
spec 3466 673 5748
spec 23047 5 23048
mp 3896 23049 5748
mp 437 5757 23050
mp 5752 23051 6046
intro 23052
mp 2454 23046 23053
spec 22925 127 23054
spec 22866 17 23055
spec 22789 142 23056
imp 21161 4058
imp 23058 89
imp 23059 89
all 23060
imp 23061 89
imp 23062 13846
imp 23063 89
imp 23064 89
imp 8623 23065
imp 23066 89
imp 23067 89
imp 21146 23068
imp 23069 89
imp 23070 89
all 23071
imp 23072 89
imp 2272 23073
imp 23074 22738
imp 23075 89
s 22713
+ 23077 1
= 23078 17001
imp 23079 89
all 23080
imp 23081 89
+ 17006 22713
= 17 23083
imp 23084 89
all 23085
imp 23086 89
imp 23087 89
imp 23082 23088
imp 23089 89
imp 23090 89
imp 16998 23091
imp 23092 89
imp 23093 89
imp 393 23094
imp 23095 89
imp 23096 89
all 23097
imp 23098 89
imp 23099 89
all 23100
imp 23101 89
= 260 17083
imp 23103 89
all 23104
imp 23105 89
+ 17088 142
= 17 23107
imp 23108 89
all 23109
imp 23110 89
imp 23111 89
imp 23106 23112
imp 23113 89
imp 23114 89
imp 17080 23115
imp 23116 89
imp 23117 89
imp 393 23118
imp 23119 89
imp 23120 89
all 23121
imp 23122 89
imp 23123 89
all 23124
imp 23125 89
imp 17108 119
imp 23126 23127
= 260 17191
imp 23129 89
all 23130
imp 23131 89
+ 17196 142
= 17 23133
imp 23134 89
all 23135
imp 23136 89
imp 23137 89
imp 23132 23138
imp 23139 89
imp 23140 89
imp 17188 23141
imp 23142 89
imp 23143 89
imp 393 23144
imp 23145 89
imp 23146 89
all 23147
imp 23148 89
imp 23149 89
all 23150
imp 23151 89
imp 17216 119
imp 23152 23153
all 23154
spec 3482 876 5748
spec 23155 1 23156
spec 23128 1184 23157
mp 17026 23158 5748
* 3845 127
s 23160
+ 23161 1
= 23162 17083
imp 23163 89
all 23164
imp 23165 89
+ 17088 23160
= 17 23167
imp 23168 89
all 23169
imp 23170 89
imp 23171 89
imp 23166 23172
imp 23173 89
imp 23174 89
imp 17080 23175
imp 23176 89
imp 23177 89
imp 393 23178
imp 23179 89
imp 23180 89
all 23181
imp 23182 89
imp 23183 89
all 23184
imp 23185 89
imp 13265 23186
spec 3410 673 5748
spec 23187 5 23188
mp 3896 23189 5748
mp 23102 23159 23190
subst 23076 1 1184 23191 5748
mp 22710 23057 23192
mp 22681 23193 5748
mp 22658 23194 5748
subst 9518 15702 148 22621 23195
intro 23196
mp 4771 5748 5748
intro 23198
intro 23199
mp 22612 5748 23200
intro 23201
dne 23202
mp 4771 23197 23203
intro 23204
mp 17026 5748 5748
intro 23206
intro 23207
mp 22612 5748 23208
intro 23209
dne 23210
mp 17026 23205 23211
intro 23212
mp 22613 23213 5748
mp 22616 5748 23214
intro 23215
gen 23216
mp 22615 5748 23217
intro 23218
dne 23219
intro 23220
mp 4229 5748 5748
intro 23222
intro 23223
mp 4231 5748 23224
intro 23225
dne 23226
mp 4229 23221 23227
intro 23228
mp 4189 5748 5748
intro 23230
intro 23231
mp 4231 5748 23232
intro 23233
dne 23234
mp 4189 23229 23235
intro 23236
mp 4232 23237 5748
mp 22611 5748 23238
intro 23239
gen 23240
mp 4234 5748 23241
intro 23242
dne 23243
intro 23244
intro 23245
intro 23246
gen 23247
gen 23248
gen 23249
gen 23250
gen 23251
mp 4331 22610 23252
intro 23253
imp 4189 4290
imp 23255 89
imp 23256 89
all 23257
imp 5367 9518
imp 22658 23259
imp 13838 1782
imp 23261 89
imp 23262 89
all 23263
imp 23264 89
imp 23265 22771
imp 23266 89
imp 23267 89
imp 1351 23268
imp 23269 89
imp 23270 89
imp 13824 23271
imp 23272 89
imp 23273 89
all 23274
imp 23275 89
imp 2272 23276
imp 23277 13860
imp 23278 89
imp 22785 119
imp 23279 23280
all 23281
spec 2860 1 5748
spec 2859 142 23283
spec 23282 127 23284
spec 23260 17 23285
imp 22637 4058
imp 23287 89
imp 23288 89
all 23289
imp 23290 89
imp 23291 4413
imp 23292 89
imp 23293 89
imp 8623 23294
imp 23295 89
imp 23296 89
imp 22622 23297
imp 23298 89
imp 23299 89
all 23300
imp 23301 89
imp 2553 23302
imp 23303 22656
imp 23304 89
imp 13133 2074
imp 3650 23306
imp 13265 119
imp 5321 23308
all 23309
spec 3482 261 5748
spec 23310 5 23311
spec 23307 1 23312
mp 3685 23313 5748
mp 4189 23314 5748
subst 23305 5 1 23315 5748
mp 4229 23286 23316
mp 4289 23317 5748
intro 23318
mp 4289 5748 5748
intro 23320
intro 23321
mp 23255 5748 23322
intro 23323
dne 23324
mp 4289 23319 23325
intro 23326
mp 23255 5748 23232
intro 23328
dne 23329
mp 4189 23327 23330
intro 23331
mp 23256 23332 5748
mp 21633 5748 23333
intro 23334
gen 23335
mp 23258 5748 23336
intro 23337
dne 23338
intro 23339
mp 4128 5748 5748
intro 23341
intro 23342
mp 4130 5748 23343
intro 23344
dne 23345
mp 4128 23340 23346
intro 23347
mp 4105 5748 5748
intro 23349
intro 23350
mp 4130 5748 23351
intro 23352
dne 23353
mp 4105 23348 23354
intro 23355
mp 4131 23356 5748
mp 37 5748 23357
intro 23358
gen 23359
mp 4133 5748 23360
intro 23361
dne 23362
intro 23363
intro 23364
gen 23365
gen 23366
gen 23367
gen 23368
mp 4165 23254 23369
intro 23370
imp 3453 89
all 23372
spec 3414 5 5748
imp 4159 89
all 23375
imp 23376 89
imp 3252 89
all 23378
spec 1808 1 5748
spec 1807 5 23380
imp 4189 4899
imp 23382 89
imp 23383 89
all 23384
imp 23385 89
imp 23386 89
all 23387
imp 23388 89
spec 23387 1 5748
imp 3791 23378
imp 23391 89
spec 4157 5 5748
mp 3791 5748 5748
mp 3252 23394 5748
intro 23395
mp 23392 23393 23396
intro 23397
mp 4159 23390 23398
intro 23399
mp 23389 5748 23400
intro 23401
gen 23402
mp 23379 23381 23403
intro 23404
dne 23405
mp 23377 5748 23406
intro 23407
gen 23408
mp 23373 23374 23409
intro 23410
dne 23411
gen 23412
gen 23413
mp 4091 23371 23414
intro 23415
imp 484 476
spec 221 5 5748
spec 23417 1 23418
mp 215 23419 5748
imp 3835 552
imp 147 206
imp 23422 89
imp 23421 23423
imp 23424 89
imp 23425 89
all 23426
imp 23427 89
spec 23426 1 5748
intro 5748
mp 4046 5748 23430
mp 132 5748 5748
intro 23432
dne 23433
intro 23434
mp 4047 23431 23435
intro 23436
mp 4050 23429 23437
intro 23438
mp 23428 5748 23439
intro 23440
gen 23441
mp 218 23420 23442
intro 23443
dne 23444
mp 4053 5748 23445
intro 23446
= 16593 5
imp 219 23448
imp 123 1468
imp 23450 89
imp 23449 23451
imp 23452 89
spec 4051 0 5748
= 15129 1
mp 219 14587 5748
mp 123 23456 5748
subst 23455 1 5 23457 16602
intro 23458
mp 23449 5748 23459
intro 20902
mp 23450 23460 23461
intro 23462
mp 23453 23454 23463
intro 23464
mp 4053 5748 23465
intro 23466
mp 215 23447 23467
intro 23468
dne 23469
gen 23470
gen 23471
mp 4055 23416 23472
intro 23473
imp 1761 206
imp 3872 5479
imp 23476 89
imp 23477 89
imp 3837 23478
imp 23479 89
imp 23480 89
all 23481
imp 23482 89
imp 23483 89
all 23484
imp 23485 89
imp 23486 89
all 23487
imp 23488 89
imp 23489 89
all 23490
imp 23491 89
imp 3835 23492
imp 23493 89
imp 23475 23494
imp 23495 89
imp 23496 206
imp 1761 23497
imp 5590 206
= 3614 777
imp 5297 3711
imp 23501 89
imp 23502 89
imp 23500 23503
imp 23504 89
imp 23505 89
all 23506
imp 23507 89
imp 23508 89
all 23509
imp 23510 89
imp 23511 89
all 23512
imp 23513 89
imp 23514 89
all 23515
imp 23516 89
imp 6206 23517
imp 23518 89
imp 23499 23519
imp 23520 89
imp 23521 206
imp 5590 23522
all 23523
spec 3829 17 5748
spec 23524 5 23525
spec 23498 1 23526
mp 3703 23527 5748
mp 3732 23528 5748
intro 23529
gen 23530
intro 23531
gen 23532
gen 23533
mp 4045 23474 23534
intro 23535
= 3966 142
imp 23537 89
all 23538
imp 23539 89
= 5446 261
imp 23541 89
all 23542
imp 23543 89
imp 23544 6771
imp 770 6874
all 23546
spec 3957 127 5748
spec 23547 6880 23548
spec 23545 17 23549
mp 23540 23550 5748
spec 6617 5 23551
spec 6590 1 23552
mp 4035 23553 5748
mp 2702 23554 5748
intro 23555
intro 23556
gen 23557
gen 23558
intro 23559
gen 23560
gen 23561
mp 4041 23536 23562
intro 23563
mp 3947 5748 5748
intro 23565
intro 23566
mp 3949 5748 23567
intro 23568
dne 23569
mp 2661 23570 5748
mp 206 5748 23571
intro 23572
imp 1761 89
imp 6066 89
imp 23575 7274
spec 3040 127 5748
spec 23576 17 23577
mp 23574 23578 5748
imp 3583 89
all 23580
spec 3414 17 5748
imp 16895 2639
imp 23583 89
imp 23584 89
all 23585
imp 23586 89
imp 2645 7799
imp 7793 23588
imp 23589 89
imp 23587 23590
imp 23591 89
imp 23592 89
imp 21147 23593
imp 23594 89
imp 23595 89
imp 16881 23596
imp 23597 89
imp 23598 89
all 23599
imp 23600 89
imp 7748 23601
imp 23602 16914
imp 23603 89
imp 7960 9482
imp 23605 89
imp 23606 89
all 23607
imp 23608 89
imp 9488 7975
imp 7969 23610
imp 23611 89
imp 23609 23612
imp 23613 89
imp 23614 89
imp 9888 23615
imp 23616 89
imp 23617 89
imp 7930 23618
imp 23619 89
imp 23620 89
all 23621
imp 23622 89
imp 7924 23623
imp 23624 7993
imp 23625 89
imp 23626 206
= 6845 673
imp 23628 89
all 23629
imp 23630 89
imp 23631 89
imp 2546 89
imp 1057 5539
imp 23634 89
imp 23635 89
all 23636
imp 23637 89
imp 5545 1482
imp 1480 23639
imp 23640 89
imp 23638 23641
imp 23642 89
imp 23643 89
imp 10004 23644
imp 23645 89
imp 23646 89
imp 1467 23647
imp 23648 89
imp 23649 89
all 23650
imp 23651 89
imp 1693 23652
imp 23653 1697
imp 23654 89
imp 23655 206
all 23656
imp 23633 23657
spec 2600 261 5748
spec 23658 777 23659
= 7670 777
imp 23661 89
all 23662
imp 23663 89
spec 196 680 5748
= 6800 777
imp 23666 89
all 23667
imp 23668 89
= 7670 810
imp 23670 89
all 23671
imp 23672 89
= 7846 1249
imp 23674 89
all 23675
imp 23676 89
= 7749 5
imp 23678 89
all 23679
imp 23680 89
= 7846 5
imp 23682 89
all 23683
imp 23684 89
imp 23681 23685
imp 23677 23686
= 12103 17
imp 23688 89
all 23689
imp 23690 89
= 12103 5
imp 23692 89
all 23693
imp 23694 89
imp 123 23695
imp 23691 23696
all 23697
spec 140 1296 5748
spec 23698 777 23699
spec 23687 680 23700
mp 23673 23701 5748
imp 13434 7798
all 23703
imp 23704 23669
imp 23669 23704
imp 23706 89
imp 23705 23707
imp 17264 927
all 23709
= 8 810
imp 23711 89
all 23712
imp 23713 89
imp 23710 23714
imp 23714 23710
imp 23716 89
imp 23715 23717
imp 23718 89
imp 2591 23719
spec 3812 680 5748
spec 23720 777 23721
mp 7748 23722 5748
mp 23705 5748 5748
intro 23724
intro 23725
mp 23708 23723 23726
intro 23727
dne 23728
= 5618 5102
imp 23730 89
all 23731
imp 23732 89
+ 5107 673
= 17 23734
imp 23735 89
all 23736
imp 23737 89
imp 23738 89
imp 23733 23739
imp 23740 89
imp 23741 89
imp 5099 23742
imp 23743 89
imp 23744 89
imp 393 23745
imp 23746 89
imp 23747 89
all 23748
imp 23749 89
imp 23750 89
all 23751
imp 23752 89
imp 17264 9518
imp 10649 23754
imp 10660 119
imp 6336 23756
all 23757
spec 3482 777 5748
spec 23758 127 23759
spec 23755 1 23760
mp 23753 23761 5748
mp 13434 23762 5748
subst 7974 127 1 23763 5748
intro 23764
gen 23765
mp 23704 23729 23766
mp 23669 23702 23767
mp 23664 23665 23768
intro 23769
= 7794 680
imp 23771 89
all 23772
imp 23773 89
imp 2360 7798
imp 23774 23775
= 7970 17
imp 23777 89
all 23778
imp 23779 89
imp 927 7974
imp 23780 23781
all 23782
spec 935 777 5748
spec 23783 261 23784
spec 23776 17 23785
mp 23631 23786 5748
* 261 59
= 23788 17
spec 1556 59 5748
* 673 69
= 23791 1
imp 7674 2273
imp 7716 13196
imp 23794 89
imp 23795 89
imp 7680 23796
imp 23797 89
imp 23798 89
all 23799
imp 23800 89
imp 23801 89
all 23802
imp 23803 89
imp 23804 89
all 23805
imp 23806 89
imp 23807 89
all 23808
imp 23809 89
imp 7679 23810
imp 23811 89
imp 23793 23812
imp 23813 89
= 7846 777
imp 23815 89
all 23816
imp 23817 89
imp 23818 2636
= 6697 810
imp 23820 89
all 23821
imp 23822 89
= 13282 2282
imp 7892 13352
imp 23825 89
imp 23826 89
imp 23824 23827
imp 23828 89
imp 23829 89
all 23830
imp 23831 89
imp 23832 89
all 23833
imp 23834 89
imp 23835 89
all 23836
imp 23837 89
imp 23838 89
all 23839
imp 23840 89
imp 23823 23841
imp 23842 89
imp 23819 23843
imp 23844 89
+ 680 142
= 23846 777
* 70 673
= 23848 127
imp 4105 23849
imp 3872 23850
imp 23753 23851
imp 23847 23852
imp 23845 23853
= 12103 810
imp 23855 89
all 23856
imp 23857 89
imp 23858 8475
= 6800 1249
imp 23860 89
all 23861
imp 23862 89
= 13452 3505
imp 11851 13498
imp 23865 89
imp 23866 89
imp 23864 23867
imp 23868 89
imp 23869 89
all 23870
imp 23871 89
imp 23872 89
all 23873
imp 23874 89
imp 23875 89
all 23876
imp 23877 89
imp 23878 89
all 23879
imp 23880 89
imp 23863 23881
imp 23882 89
imp 23859 23883
imp 23884 89
= 20529 810
= 5128 142
imp 4189 23887
imp 5127 23888
imp 10649 23889
imp 23886 23890
imp 23885 23891
all 23892
= 12187 1249
imp 23894 89
all 23895
imp 23896 89
imp 23897 5536
= 7749 1511
imp 23899 89
all 23900
imp 23901 89
= 13538 3534
imp 11676 10418
imp 23904 89
imp 23905 89
imp 11978 23906
imp 23907 89
imp 23908 89
imp 23903 23909
imp 23910 89
imp 23911 89
all 23912
imp 23913 89
imp 23914 89
all 23915
imp 23916 89
imp 23917 89
all 23918
imp 23919 89
imp 23920 89
all 23921
imp 23922 89
imp 23902 23923
imp 23924 89
imp 23898 23925
imp 23926 89
+ 810 673
= 23928 1249
imp 13133 3585
imp 3569 23930
imp 3533 23931
imp 23929 23932
imp 23927 23933
all 23934
all 23935
imp 10350 2862
imp 10412 11317
imp 23938 89
imp 23939 89
imp 10388 23940
imp 23941 89
imp 23942 89
imp 10353 23943
imp 23944 89
imp 23945 89
all 23946
imp 23947 89
imp 23948 89
all 23949
imp 23950 89
imp 23951 89
all 23952
imp 23953 89
imp 23954 89
all 23955
imp 23956 89
imp 8479 23957
imp 23958 89
imp 23937 23959
imp 23960 89
imp 3583 13189
imp 6336 23962
imp 7716 23963
imp 7680 23964
imp 23961 23965
all 23966
all 23967
all 23968
imp 10450 1509
imp 10512 3589
imp 23971 89
imp 23972 89
imp 10488 23973
imp 23974 89
imp 23975 89
imp 10453 23976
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
imp 23987 89
all 23988
imp 23989 89
imp 10446 23990
imp 23991 89
imp 23970 23992
imp 23993 89
imp 13343 3688
imp 7892 23995
imp 23824 23996
imp 23994 23997
all 23998
all 23999
all 24000
all 24001
= 8876 673
imp 24003 89
all 24004
imp 24005 89
imp 24006 1509
= 1503 3534
imp 24008 89
all 24009
imp 24010 89
= 3494 7857
imp 10583 3592
imp 24013 89
imp 24014 89
imp 24012 24015
imp 24016 89
imp 24017 89
all 24018
imp 24019 89
imp 24020 89
all 24021
imp 24022 89
imp 24023 89
all 24024
imp 24025 89
imp 24026 89
all 24027
imp 24028 89
imp 24011 24029
imp 24030 89
imp 24007 24031
imp 24032 89
= 3614 3505
imp 11851 3689
imp 24034 24035
imp 24033 24036
all 24037
all 24038
all 24039
all 24040
all 24041
spec 3698 680 5748
spec 24042 673 24043
spec 24002 261 24044
spec 23969 127 24045
spec 23936 17 24046
spec 23893 5 24047
spec 23854 1 24048
mp 23814 24049 5748
mp 3837 24050 5748
mp 3872 24051 5748
mp 3896 24052 5748
mp 3583 24053 5748
* 1 398
* 69 673
= 1 24056
= 24056 1
* 64 261
spec 21100 261 21102
= 24056 20373
refl 3897
law 24062
subst 24061 59 64 21109 24063
subst 24058 24059 24055 24060 24064
subst 24057 3897 24055 24065 24063
* 261 64
* 673 13012
= 24068 1
* 1 1933
* 5 14034
= 24071 59
= 1554 20373
spec 66 261 5748
spec 24073 5 24074
refl 24070
law 24076
subst 24072 1933 398 24075 24077
* 1 261
* 24079 5
* 937 1
* 5 1554
= 24081 24082
spec 85 261 21101
spec 24083 5 24084
* 1283 5
* 14652 17
= 24087 1379
spec 24073 1 24074
refl 24086
law 24090
subst 24088 1283 24079 24089 24091
= 1 24087
* 14652 1
* 673 59
= 24094 24095
* 14078 1
* 680 59
= 24097 24098
all 24099
spec 86 261 5748
spec 24100 1 24101
spec 24096 5 24102
subst 24093 24086 24067 24103 24091
subst 24069 24086 24080 24092 24104
subst 24069 24080 24070 24085 24105
subst 24069 24070 24055 24078 24106
= 23791 1554
refl 23788
law 24109
subst 24108 59 64 21109 24110
subst 23792 24067 24055 24107 24111
subst 23792 24055 3897 24066 24112
subst 23792 3897 17 24054 24113
mp 23789 23790 24114
intro 24115
mp 1558 23787 24116
mp 20410 23770 24117
intro 24118
mp 23632 23660 24119
spec 23627 142 24120
mp 23604 24121 5748
mp 1509 5748 24122
intro 24123
gen 24124
mp 23581 23582 24125
intro 24126
dne 24127
mp 1350 5748 24128
intro 24129
gen 24130
mp 8207 8208 24131
intro 24132
dne 24133
mp 1233 5748 24134
intro 24135
gen 24136
mp 8207 8208 24137
intro 24138
dne 24139
mp 1415 5748 24140
intro 24141
gen 24142
mp 3834 23579 24143
intro 24144
dne 24145
mp 206 5748 24146
intro 24147
imp 5266 7432
imp 5622 7484
all 24150
spec 3829 127 5748
spec 24151 17 24152
spec 24149 5 24153
mp 1761 24154 5748
mp 3926 24155 5748
subst 4487 5 0 24156 5748
mp 7381 7406 24157
mp 206 5748 24158
intro 24159
mp 23574 24148 24160
intro 24161
dne 24162
mp 206 5748 24163
intro 24164
mp 2661 23573 24165
intro 24166
dne 24167
intro 24168
intro 24169
gen 24170
gen 24171
intro 24172
gen 24173
gen 24174
gen 24175
mp 3958 23564 24176
intro 24177
mp 3704 5748 5748
intro 24179
intro 24180
mp 3731 5748 24181
intro 24182
dne 24183
mp 3703 24184 5748
intro 24185
intro 24186
gen 24187
gen 24188
gen 24189
mp 3830 24178 24190
intro 24191
mp 1696 5748 5748
intro 24193
intro 24194
mp 3821 5748 24195
intro 24196
dne 24197
mp 1695 24198 5748
mp 206 5748 24199
intro 24200
imp 1224 1471
imp 24202 89
imp 24203 89
all 24204
imp 24205 89
imp 1481 1433
imp 1427 24207
imp 24208 89
imp 24206 24209
imp 24210 89
imp 24211 89
imp 1469 24212
imp 24213 89
imp 24214 89
imp 1416 24215
imp 24216 89
imp 24217 89
all 24218
imp 24219 89
imp 24220 206
spec 3818 5 5748
spec 24221 1 24222
mp 3820 5748 5748
intro 24224
intro 24225
mp 3821 5748 24226
intro 24227
dne 24228
mp 1693 24229 5748
mp 3816 24223 24230
mp 206 5748 24231
intro 24232
mp 1695 24201 24233
intro 24234
dne 24235
intro 24236
gen 24237
gen 24238
mp 3825 24192 24239
intro 24240
imp 1468 1233
imp 1727 1471
imp 24243 89
imp 24244 89
all 24245
imp 24246 89
imp 24247 24209
imp 24248 89
imp 24249 89
imp 24242 24250
imp 24251 89
imp 24252 89
imp 1715 24253
imp 24254 89
imp 24255 1233
imp 1279 1471
imp 24257 89
imp 24258 89
all 24259
imp 24260 89
imp 1481 1288
imp 1248 24262
imp 24263 89
imp 24261 24264
imp 24265 89
imp 24266 89
imp 1469 24267
imp 24268 89
imp 24269 89
imp 2677 24270
imp 24271 89
imp 24272 1415
all 24273
spec 1496 17 5748
spec 24274 5 24275
spec 24256 1 24276
mp 1493 24277 5748
mp 1415 5748 24278
intro 24279
gen 24280
mp 3815 5748 24281
intro 24282
dne 24283
intro 24284
gen 24285
gen 24286
mp 3819 24241 24287
intro 24288
imp 931 3835
imp 3583 24290
imp 1432 1329
imp 3378 24292
all 24293
spec 3742 5 5748
mp 1693 24295 5748
spec 24294 17 24296
spec 24291 1 24297
mp 3453 24298 5748
imp 3583 931
spec 24300 1 5748
mp 3453 24301 5748
mp 927 24299 24302
mp 555 5748 24303
intro 24304
gen 24305
mp 23373 23374 24306
intro 24307
dne 24308
intro 24309
mp 3806 5748 24310
imp 3378 1432
all 24312
imp 136 24313
imp 654 24314
spec 3803 5 5748
spec 24315 17 24316
spec 14177 5 14182
mp 14175 24318 16318
mp 1685 5748 5748
intro 24320
intro 24321
mp 1692 5748 24322
intro 24323
dne 24324
mp 1685 24319 24325
mp 437 24317 24326
mp 555 24327 5748
spec 24300 1 24328
mp 3453 24329 5748
intro 24330
gen 24331
intro 24332
mp 3807 24311 24333
intro 24334
intro 24335
gen 24336
gen 24337
mp 3813 24289 24338
intro 24339
imp 927 1287
imp 1391 24341
= 1554 17
imp 24343 89
all 24344
imp 24345 89
imp 927 1597
imp 24346 24347
all 24348
spec 935 127 5748
spec 24349 1 24350
spec 24342 5 24351
imp 4105 1287
imp 10624 24353
spec 3746 127 5748
spec 24354 1 24355
mp 540 24356 5748
mp 3583 24357 5748
mp 1432 24352 24358
imp 3583 927
imp 5205 24360
imp 3685 15492
all 24362
imp 3896 3792
all 24364
all 24365
imp 6635 24366
spec 3797 127 5748
spec 24367 17 24368
mp 147 24369 5748
spec 24363 1 24370
spec 24361 5 24371
mp 3583 24372 5748
mp 3478 24373 5748
mp 480 24359 24374
mp 15472 5748 24375
intro 24376
gen 24377
mp 23581 23582 24378
intro 24379
dne 24380
intro 24381
gen 24382
intro 24383
intro 24384
gen 24385
gen 24386
mp 3804 24340 24387
intro 24388
+ 810 261
= 184 24390
imp 24391 89
all 24392
imp 24393 89
imp 24394 3350
all 24395
all 24396
s 5272
* 24398 5
s 24399
= 260 24400
imp 24401 89
all 24402
imp 24403 89
* 1 24400
+ 24405 142
= 17 24406
imp 24407 89
all 24408
imp 24409 89
imp 24410 89
imp 24404 24411
imp 24412 89
imp 24413 89
imp 24397 24414
imp 24415 89
imp 24416 89
imp 393 24417
imp 24418 89
imp 24419 89
all 24420
imp 24421 89
imp 24422 89
all 24423
imp 24424 89
+ 1249 673
= 184 24426
imp 24427 89
all 24428
imp 24429 89
imp 24430 3350
all 24431
all 24432
+ 777 142
s 24434
* 24435 5
s 24436
= 752 24437
imp 24438 89
all 24439
imp 24440 89
* 1 24437
+ 24442 127
= 17 24443
imp 24444 89
all 24445
imp 24446 89
imp 24447 89
imp 24441 24448
imp 24449 89
imp 24450 89
imp 24433 24451
imp 24452 89
imp 24453 89
imp 393 24454
imp 24455 89
imp 24456 89
all 24457
imp 24458 89
imp 24459 89
all 24460
imp 24461 89
imp 24462 1432
imp 20983 3350
all 24464
all 24465
= 752 20990
imp 24467 89
all 24468
imp 24469 89
+ 20995 127
= 17 24471
imp 24472 89
all 24473
imp 24474 89
imp 24475 89
imp 24470 24476
imp 24477 89
imp 24478 89
imp 24466 24479
imp 24480 89
imp 24481 89
imp 393 24482
imp 24483 89
imp 24484 89
all 24485
imp 24486 89
imp 24487 89
all 24488
imp 24489 89
imp 24490 1287
all 24491
imp 21022 3350
all 24493
all 24494
= 752 21029
imp 24496 89
all 24497
imp 24498 89
+ 21034 127
= 17 24500
imp 24501 89
all 24502
imp 24503 89
imp 24504 89
imp 24499 24505
imp 24506 89
imp 24507 89
imp 24495 24508
imp 24509 89
imp 24510 89
imp 393 24511
imp 24512 89
imp 24513 89
all 24514
imp 24515 89
imp 24516 89
all 24517
imp 24518 89
imp 24519 931
all 24520
all 24521
imp 4189 24522
spec 3779 142 5748
spec 24523 17 24524
mp 12063 24525 5748
spec 24492 1 24526
spec 24463 5 24527
= 3504 12105
imp 24529 89
all 24530
imp 24531 89
+ 12110 261
= 17 24533
imp 24534 89
all 24535
imp 24536 89
imp 24537 89
imp 24532 24538
imp 24539 89
imp 24540 89
imp 12102 24541
imp 24542 89
imp 24543 89
imp 393 24544
imp 24545 89
imp 24546 89
all 24547
imp 24548 89
imp 24549 89
all 24550
imp 24551 89
= 1 636
refl 143
law 24554
subst 24553 143 127 5748 24555
subst 24552 127 143 24556 5748
mp 24425 24528 24557
mp 454 5748 24558
intro 24559
gen 24560
mp 146 5748 24561
intro 24562
dne 24563
intro 24564
intro 24565
gen 24566
gen 24567
intro 24568
gen 24569
gen 24570
mp 3798 24389 24571
intro 24572
+ 777 876
= 184 24574
imp 24575 89
all 24576
imp 24577 89
imp 24578 3350
all 24579
all 24580
+ 673 259
s 24582
* 24583 5
s 24584
= 752 24585
imp 24586 89
all 24587
imp 24588 89
* 1 24585
+ 24590 127
= 17 24591
imp 24592 89
all 24593
imp 24594 89
imp 24595 89
imp 24589 24596
imp 24597 89
imp 24598 89
imp 24581 24599
imp 24600 89
imp 24601 89
imp 393 24602
imp 24603 89
imp 24604 89
all 24605
imp 24606 89
imp 24607 89
all 24608
imp 24609 89
imp 24610 931
all 24611
imp 3776 24612
all 24613
= 184 19523
imp 24615 89
all 24616
imp 24617 89
imp 24618 3350
all 24619
all 24620
* 17519 5
s 24622
= 752 24623
imp 24624 89
all 24625
imp 24626 89
* 1 24623
+ 24628 127
= 17 24629
imp 24630 89
all 24631
imp 24632 89
imp 24633 89
imp 24627 24634
imp 24635 89
imp 24636 89
imp 24621 24637
imp 24638 89
imp 24639 89
imp 393 24640
imp 24641 89
imp 24642 89
all 24643
imp 24644 89
imp 24645 89
all 24646
imp 24647 89
imp 24648 927
all 24649
ind 3776
imp 2074 931
spec 2201 5 5748
spec 24652 1 24653
imp 3583 2074
imp 15519 24655
imp 4105 119
imp 5205 24657
all 24658
spec 3482 17 5748
spec 24659 5 24660
spec 24656 1 24661
mp 3478 24662 5748
= 260 12105
imp 24664 89
all 24665
imp 24666 89
+ 12110 142
= 17 24668
imp 24669 89
all 24670
imp 24671 89
imp 24672 89
imp 24667 24673
imp 24674 89
imp 24675 89
imp 12102 24676
imp 24677 89
imp 24678 89
imp 393 24679
imp 24680 89
imp 24681 89
all 24682
imp 24683 89
imp 24684 89
all 24685
imp 24686 89
subst 24687 15131 17 19550 5748
mp 3453 24663 24688
mp 119 24654 24689
intro 24690
gen 24691
mp 24650 24651 24692
imp 4525 3350
all 24694
all 24695
imp 24696 4546
imp 24697 89
imp 24698 89
imp 393 24699
imp 24700 89
imp 24701 89
all 24702
imp 24703 89
imp 24704 89
all 24705
imp 24706 89
* 4967 1
= 5 24708
imp 24709 89
imp 24707 24710
imp 24711 89
imp 24712 89
all 24713
= 184 20783
imp 24715 89
all 24716
imp 24717 89
imp 24718 3350
all 24719
all 24720
s 1142
* 24722 5
s 24723
= 752 24724
imp 24725 89
all 24726
imp 24727 89
* 1 24724
+ 24729 127
= 17 24730
imp 24731 89
all 24732
imp 24733 89
imp 24734 89
imp 24728 24735
imp 24736 89
imp 24737 89
imp 24721 24738
imp 24739 89
imp 24740 89
imp 393 24741
imp 24742 89
imp 24743 89
all 24744
imp 24745 89
imp 24746 89
all 24747
imp 24748 89
s 4521
= 184 24750
imp 24751 89
all 24752
imp 24753 89
imp 24754 3350
all 24755
all 24756
s 4530
* 24758 5
s 24759
= 752 24760
imp 24761 89
all 24762
imp 24763 89
* 1 24760
+ 24765 127
= 17 24766
imp 24767 89
all 24768
imp 24769 89
imp 24770 89
imp 24764 24771
imp 24772 89
imp 24773 89
imp 24757 24774
imp 24775 89
imp 24776 89
imp 393 24777
imp 24778 89
imp 24779 89
all 24780
imp 24781 89
imp 24782 89
all 24783
imp 24784 89
imp 20779 3350
all 24786
all 24787
imp 24788 20799
imp 24789 89
imp 24790 89
imp 393 24791
imp 24792 89
imp 24793 89
all 24794
imp 24795 89
imp 24796 89
all 24797
imp 24798 89
* 15197 1
= 5 24800
imp 24801 89
imp 24799 24802
imp 24803 89
imp 24804 89
all 24805
imp 24806 89
imp 24785 24807
spec 3463 150 5748
spec 24808 1 24809
+ 127 6
+ 142 183
= 24812 1
+ 51 9519
= 1 4967
+ 9519 51
+ 15702 51
= 24817 1
+ 5 18863
spec 17492 127 17497
+ 5 18652
+ 17 18815
= 24822 25
refl 24821
law 24824
subst 24823 18652 18863 18888 24825
+ 15702 1
+ 17 143
= 24827 24828
spec 9574 127 9575
spec 24829 51 24830
subst 24818 24821 24819 24826 24831
subst 24818 24819 24814 24820 24832
s 9519
= 1 24817
+ 9519 0
s 24836
+ 15702 0
s 24838
= 24839 208
add0 9519
law 24841
refl 24837
law 24843
subst 24840 24836 9519 24842 24844
addS 9519 0
law 24846
subst 24818 24837 24834 24845 24847
refl 24816
law 24849
subst 24835 24816 24834 24848 24850
= 4967 208
spec 18886 5 18887
refl 15228
law 24854
subst 24852 150 9519 24853 24855
subst 15233 24834 24816 24851 24856
subst 15233 24816 24814 24833 24857
subst 24815 15228 24814 24858 24855
+ 127 6008
+ 142 15087
= 24861 1
+ 51 150
+ 51 148
= 24864 246
refl 24863
law 24866
subst 24865 150 9519 24853 24867
spec 18829 5 18834
subst 24862 24863 24814 24868 24869
= 24812 143
refl 24811
law 24872
subst 24871 6 6008 15145 24873
subst 24813 24860 24814 24870 24874
subst 24813 24814 15228 24859 24875
subst 24687 24811 15228 24876 5748
mp 24749 24810 24877
subst 1687 5 24708 5748 6045
* 1 4967
* 5 15197
= 24881 1
+ 1379 4518
+ 1 24883
* 15197 5
= 1 24885
= 24885 1
+ 51 15702
* 24888 1
+ 127 261
+ 51 24890
* 24891 5
= 24892 1
* 15702 1
+ 55 24894
* 24890 5
+ 379 24896
= 24897 1
+ 1 24894
+ 5 24896
= 24900 8
= 24896 1
+ 70 1428
+ 163 1933
= 24904 1
+ 1379 1428
+ 13737 1933
+ 13737 1
= 24907 24908
= 1283 24079
spec 66 142 5748
spec 24910 1 24911
refl 24906
law 24913
subst 24909 1428 4518 24912 24914
+ 1 1933
= 24904 24916
spec 13722 1 13723
refl 24903
law 24919
subst 24917 70 1379 24918 24920
subst 24905 24906 24883 24915 24921
* 24890 1
+ 450 1283
= 24923 24924
* 7268 1
+ 1428 59
= 24926 24927
all 24928
spec 80 17 5748
spec 24929 142 24930
spec 24925 1 24931
subst 24902 24903 24883 24922 24932
refl 24899
law 24934
subst 24901 24894 24883 24933 24935
+ 1 24896
= 24897 24937
spec 56 1 5748
refl 24895
law 24940
subst 24938 55 1 24939 24941
subst 24898 24899 24884 24936 24942
* 24891 1
+ 55 24923
= 24944 24945
spec 6012 15702 6013
spec 24946 1 24947
subst 24893 24895 24884 24943 24948
= 24885 64
= 15197 1
+ 24890 51
= 24952 1
+ 17 18825
spec 19576 142 19582
+ 127 17513
= 24956 128
refl 24822
law 24958
subst 24957 18815 18825 18841 24959
+ 24890 1
+ 127 1344
= 24961 24962
spec 19630 142 19631
spec 24963 51 24964
subst 24953 24822 24954 24960 24965
subst 24953 24954 24888 24955 24966
s 15702
= 1 24952
+ 24890 0
s 24970
= 24971 208
add0 15702
law 24973
refl 24839
law 24975
subst 24972 24838 15702 24974 24976
addS 15702 0
law 24978
subst 24953 24839 24968 24977 24979
refl 24817
law 24981
subst 24969 24817 24968 24980 24982
= 15197 208
refl 4967
law 24985
subst 24984 148 15702 22618 24986
subst 24951 24968 24817 24983 24987
subst 24951 24817 24888 24967 24988
refl 24708
law 24990
subst 24950 4967 24888 24989 24991
subst 24887 24889 24884 24949 24992
subst 24886 24708 24884 24993 24991
* 1 24888
* 5 24891
= 24996 1
* 1 15702
+ 52 24998
* 5 51
* 5 24890
+ 25000 25001
= 25002 1
+ 1 24998
+ 5 25001
= 25005 8
* 5 128
+ 13737 59
= 25007 25008
spec 74 1 5748
spec 73 17 25010
spec 25009 142 25011
refl 25004
law 25013
subst 25006 24998 24883 25012 25014
+ 1 25001
= 25002 25016
spec 53 1 5748
refl 24999
law 25019
subst 25017 52 1 25018 25020
subst 25003 25004 24884 25015 25021
* 5 246
+ 25000 59
= 25023 25024
spec 73 51 25010
spec 25025 15702 25026
subst 24997 24999 24884 25022 25027
= 24881 59
refl 24880
law 25030
subst 25029 4967 24888 24989 25031
subst 24882 24995 24884 25028 25032
subst 24882 24884 24708 24994 25033
= 1283 69
imp 25035 89
all 25036
imp 25037 89
imp 1391 25038
= 1554 69
imp 25040 89
all 25041
imp 25042 89
imp 24346 25043
all 25044
spec 461 127 5748
spec 25045 1 25046
spec 25039 4967 25047
imp 24799 1287
spec 25049 1 5748
mp 24707 25050 5748
mp 1432 25048 25051
subst 1287 24880 24708 25034 25052
subst 1287 24708 5 24879 25053
intro 25054
mp 24709 5748 5748
intro 25056
intro 25057
mp 24711 5748 25058
intro 25059
dne 25060
mp 24709 25055 25061
intro 25062
mp 24707 5748 5748
intro 25064
intro 25065
mp 24711 5748 25066
intro 25067
dne 25068
mp 24707 25063 25069
intro 25070
mp 24712 25071 5748
mp 15472 5748 25072
intro 25073
gen 25074
mp 24714 24878 25075
intro 25076
dne 25077
intro 25078
gen 25079
intro 25080
gen 25081
mp 24614 24693 25082
intro 25083
gen 25084
gen 25085
mp 3780 24573 25086
intro 25087
= 17 208
imp 25089 89
all 25090
spec 518 5 5748
mp 437 25092 5748
= 17 58
imp 25094 89
imp 3378 25095
imp 25096 89
imp 25097 89
all 25098
= 184 262
imp 25100 89
all 25101
imp 25102 89
imp 25103 3350
all 25104
all 25105
* 3074 5
s 25107
= 260 25108
imp 25109 89
all 25110
imp 25111 89
* 1 25108
+ 25113 142
= 17 25114
imp 25115 89
all 25116
imp 25117 89
imp 25118 89
imp 25112 25119
imp 25120 89
imp 25121 89
imp 25106 25122
imp 25123 89
imp 25124 89
imp 393 25125
imp 25126 89
imp 25127 89
all 25128
imp 25129 89
imp 25130 89
all 25131
imp 25132 89
spec 3463 1 5748
spec 3462 5 25134
subst 24552 17 208 5748 5748
mp 25133 25135 25136
spec 1989 1 5748
= 1965 1
subst 1708 17 58 5748 12537
= 1965 64
refl 450
law 25142
subst 25141 127 6 5748 25143
subst 25139 58 17 25140 25144
mp 451 25138 25145
intro 25146
intro 25147
mp 25094 5748 5748
intro 25149
intro 25150
mp 25096 5748 25151
intro 25152
dne 25153
mp 25094 25148 25154
intro 25155
mp 3378 5748 5748
intro 25157
intro 25158
mp 25096 5748 25159
intro 25160
dne 25161
mp 3378 25156 25162
intro 25163
mp 25097 25164 5748
mp 1991 5748 25165
intro 25166
gen 25167
mp 25099 25137 25168
intro 25169
dne 25170
mp 454 5748 25171
intro 25172
gen 25173
mp 25091 25093 25174
intro 25175
dne 25176
intro 25177
intro 25178
gen 25179
gen 25180
mp 3747 25088 25181
intro 25182
= 128 183
imp 25184 89
all 25185
imp 25186 89
imp 931 25187
imp 3439 25188
all 25189
imp 3740 25190
all 25191
= 25 0
imp 25193 89
all 25194
imp 25195 89
imp 927 25196
imp 3426 25197
all 25198
ind 3740
= 70 51
imp 25201 89
all 25202
imp 25203 89
spec 2603 5 5748
mp 1693 25205 5748
spec 3427 1 5748
mp 3426 25207 5748
subst 931 1 51 25208 5748
mp 25204 25206 25209
intro 25210
dne 25211
intro 25212
intro 25213
gen 25214
mp 25199 25200 25215
imp 5535 3350
all 25217
all 25218
imp 5531 89
imp 25219 25220
imp 25221 89
imp 25222 89
imp 393 25223
imp 25224 89
imp 25225 89
all 25226
imp 25227 89
imp 25228 89
all 25229
imp 25230 89
= 5 287
imp 25232 89
imp 3583 25233
imp 25234 89
imp 25235 89
all 25236
imp 25237 89
imp 25231 25238
spec 3463 5 5748
spec 25239 1 25240
mp 3439 25241 5748
= 143 282
imp 25243 89
all 25244
imp 25245 89
= 1428 282
imp 25247 89
all 25248
imp 25249 89
imp 25250 89
= 128 282
imp 25252 89
all 25253
imp 25254 89
imp 722 6635
imp 7507 25256
imp 123 6658
imp 7518 25258
all 25259
spec 140 127 5748
spec 25260 17 25261
spec 25257 183 25262
imp 1287 7507
imp 3583 25264
spec 25265 1 5748
mp 3453 25266 5748
= 1428 12104
imp 25268 89
all 25269
imp 25270 89
imp 25271 1432
imp 1432 25271
imp 25273 89
imp 25272 25274
= 59 259
imp 25276 89
all 25277
imp 25278 89
imp 25279 980
imp 548 25280
all 25281
= 59 262
imp 25283 89
all 25284
imp 25285 89
imp 25286 980
imp 480 25287
all 25288
* 259 17
= 59 25290
imp 25291 89
all 25292
imp 25293 89
imp 25294 480
imp 480 25294
imp 25296 89
imp 25295 25297
imp 25298 89
imp 25289 25299
= 59 876
imp 25301 89
all 25302
imp 25303 89
imp 25304 980
imp 480 25305
all 25306
* 262 17
= 59 25308
imp 25309 89
all 25310
imp 25311 89
imp 25312 480
imp 480 25312
imp 25314 89
imp 25313 25315
imp 25316 89
imp 25307 25317
all 25318
spec 2248 183 5748
spec 25319 1 25320
spec 25300 127 25321
= 1283 259
imp 25323 89
all 25324
imp 25325 89
mp 2632 5748 5748
intro 25327
intro 25328
mp 2634 5748 25329
intro 25330
dne 25331
spec 2631 1 25332
mp 548 25333 5748
mp 1686 25334 5748
subst 25286 1 142 25335 5748
mp 25326 5748 25336
intro 25337
dne 25338
intro 25339
intro 25340
gen 25341
mp 25282 25322 25342
mp 25272 5748 5748
intro 25344
intro 25345
mp 25275 25343 25346
intro 25347
dne 25348
subst 1287 5 3454 5748 5748
mp 25271 25349 25350
mp 1432 25267 25351
mp 147 25263 25352
spec 117 17 5748
mp 25255 25353 25354
mp 25246 5748 25355
intro 25356
= 183 0
imp 25358 89
imp 207 6635
imp 1287 25360
spec 1630 127 5748
spec 25361 183 25362
mp 25250 25363 5748
nz 17
law 25365
mp 25359 25364 25366
mp 25246 5748 25367
intro 25368
mp 25251 25357 25369
intro 25370
dne 25371
intro 25372
mp 3455 5748 5748
intro 25374
intro 25375
mp 3457 5748 25376
intro 25377
dne 25378
mp 3455 25373 25379
intro 25380
mp 3457 5748 15440
intro 25382
dne 25383
mp 3453 25381 25384
intro 25385
mp 3458 25386 5748
mp 25246 5748 25387
intro 25388
gen 25389
mp 3460 25242 25390
intro 25391
dne 25392
intro 25393
intro 25394
gen 25395
intro 25396
gen 25397
mp 25192 25216 25398
intro 25399
gen 25400
mp 3743 25183 25401
intro 25402
imp 4105 89
all 25404
spec 3414 127 5748
imp 10620 89
= 2 261
imp 25408 89
all 25409
imp 25410 89
spec 20896 142 20897
spec 112 142 5748
mp 25411 25412 25413
= 0 17
spec 5755 17 5756
spec 23047 17 23048
mp 3650 25417 5748
mp 654 25416 25418
subst 1708 17 0 5748 12537
mp 25415 25419 25420
intro 25421
= 82 0
* 69 0
= 25424 1
* 64 0
mul0 64
law 25427
* 1 0
= 25424 25429
* 59 0
refl 25431
law 25432
subst 25430 59 64 21109 25433
subst 25425 25426 0 25428 25434
subst 25423 0 142 10668 25435
* 69 261
= 1 25437
= 1141 680
= 5618 3847
imp 25440 89
all 25441
imp 25442 89
+ 3852 673
= 17 25444
imp 25445 89
all 25446
imp 25447 89
imp 25448 89
imp 25443 25449
imp 25450 89
imp 25451 89
imp 3844 25452
imp 25453 89
imp 25454 89
imp 393 25455
imp 25456 89
imp 25457 89
all 25458
imp 25459 89
imp 25460 89
all 25461
imp 25462 89
* 70 261
= 25464 127
imp 4105 25465
imp 3650 25466
imp 25463 25467
imp 25439 25468
imp 23814 25469
= 4529 777
= 3484 5102
imp 25472 89
all 25473
imp 25474 89
+ 5107 680
= 17 25476
imp 25477 89
all 25478
imp 25479 89
imp 25480 89
imp 25475 25481
imp 25482 89
imp 25483 89
imp 5099 25484
imp 25485 89
imp 25486 89
imp 393 25487
imp 25488 89
imp 25489 89
all 25490
imp 25491 89
imp 25492 89
all 25493
imp 25494 89
= 6209 142
imp 4189 25496
imp 5321 25497
imp 25495 25498
imp 25471 25499
imp 23845 25500
all 25501
= 1130 810
imp 13133 5129
imp 5127 25504
imp 7462 25505
imp 25503 25506
imp 23885 25507
all 25508
all 25509
imp 3583 3585
imp 3569 25511
imp 3533 25512
imp 3495 25513
imp 23927 25514
all 25515
all 25516
all 25517
imp 10350 1509
imp 10412 3589
imp 25520 89
imp 25521 89
imp 10388 25522
imp 25523 89
imp 25524 89
imp 10353 25525
imp 25526 89
imp 25527 89
all 25528
imp 25529 89
imp 25530 89
all 25531
imp 25532 89
imp 25533 89
all 25534
imp 25535 89
imp 25536 89
all 25537
imp 25538 89
imp 8479 25539
imp 25540 89
imp 25519 25541
imp 25542 89
imp 6336 3688
imp 7716 25544
imp 7680 25545
imp 25543 25546
all 25547
all 25548
all 25549
all 25550
= 8735 673
imp 25552 89
all 25553
imp 25554 89
imp 25555 1509
= 1503 3505
imp 25557 89
all 25558
imp 25559 89
= 3494 7681
imp 10488 3592
imp 25562 89
imp 25563 89
imp 25561 25564
imp 25565 89
imp 25566 89
all 25567
imp 25568 89
imp 25569 89
all 25570
imp 25571 89
imp 25572 89
all 25573
imp 25574 89
imp 25575 89
all 25576
imp 25577 89
imp 25560 25578
imp 25579 89
imp 25556 25580
imp 25581 89
= 3614 2282
imp 7892 3689
imp 25583 25584
imp 25582 25585
all 25586
all 25587
all 25588
all 25589
all 25590
spec 3698 673 5748
spec 25591 261 25592
spec 25551 142 25593
spec 25518 127 25594
spec 25510 17 25595
spec 25502 5 25596
spec 25470 1 25597
mp 3613 25598 5748
mp 3615 25599 5748
mp 3650 25600 5748
mp 3685 25601 5748
mp 3583 25602 5748
refl 3686
law 25604
subst 25438 3686 17 25603 25605
subst 13874 3686 0 25436 25606
mp 1233 25422 25607
intro 25608
subst 206 0 142 5748 20902
mp 1509 25609 25610
intro 25611
mp 25407 25414 25612
mp 10624 5748 25613
intro 25614
gen 25615
mp 23581 23582 25616
intro 25617
dne 25618
mp 540 5748 25619
intro 25620
gen 25621
mp 25405 25406 25622
intro 25623
dne 25624
mp 654 5748 25625
intro 25626
gen 25627
mp 25405 25406 25628
intro 25629
dne 25630
mp 437 5748 25631
intro 25632
gen 25633
mp 554 5748 25634
intro 25635
dne 25636
intro 25637
intro 25638
gen 25639
gen 25640
gen 25641
mp 3737 25403 25642
intro 25643
mp 3610 5748 5748
intro 25645
intro 25646
mp 3612 5748 25647
intro 25648
dne 25649
spec 3491 127 5748
mp 3615 25651 5748
intro 25652
mp 3493 25650 25653
= 25437 127
* 529 673
= 25656 142
* 2059 680
= 25658 261
* 2376 777
= 25660 673
* 2417 810
= 25662 1
= 7846 3508
imp 25664 89
all 25665
imp 25666 89
+ 3513 810
= 17 25668
imp 25669 89
all 25670
imp 25671 89
imp 25672 89
imp 25667 25673
imp 25674 89
imp 25675 89
imp 3503 25676
imp 25677 89
imp 25678 89
imp 393 25679
imp 25680 89
imp 25681 89
all 25682
imp 25683 89
imp 25684 89
all 25685
imp 25686 89
= 12103 7691
imp 25688 89
all 25689
imp 25690 89
+ 7696 1249
= 17 25692
imp 25693 89
all 25694
imp 25695 89
imp 25696 89
imp 25691 25697
imp 25698 89
imp 25699 89
imp 7688 25700
imp 25701 89
imp 25702 89
imp 393 25703
imp 25704 89
imp 25705 89
all 25706
imp 25707 89
imp 25708 89
all 25709
imp 25710 89
= 680 1
imp 11136 25712
imp 25711 25713
imp 8605 119
imp 11508 25715
all 25716
spec 3482 1249 5748
spec 25717 673 25718
spec 25714 17 25719
mp 25687 25720 5748
mp 3533 25721 5748
refl 673
law 25723
subst 2266 673 17 25722 25724
* 24079 810
= 25726 127
= 7670 3544
imp 25728 89
all 25729
imp 25730 89
+ 3549 777
= 17 25732
imp 25733 89
all 25734
imp 25735 89
imp 25736 89
imp 25731 25737
imp 25738 89
imp 25739 89
imp 3541 25740
imp 25741 89
imp 25742 89
imp 393 25743
imp 25744 89
imp 25745 89
all 25746
imp 25747 89
imp 25748 89
all 25749
imp 25750 89
imp 10660 18265
imp 25687 25752
imp 11136 119
imp 13343 25754
all 25755
spec 3482 810 5748
spec 25756 261 25757
spec 25753 5 25758
mp 25751 25759 5748
mp 3569 25760 5748
subst 2547 261 5 25761 11143
* 70 810
= 25763 127
= 3484 3847
imp 25765 89
all 25766
imp 25767 89
+ 3852 680
= 17 25769
imp 25770 89
all 25771
imp 25772 89
imp 25773 89
imp 25768 25774
imp 25775 89
imp 25776 89
imp 3844 25777
imp 25778 89
imp 25779 89
imp 393 25780
imp 25781 89
imp 25782 89
all 25783
imp 25784 89
imp 25785 89
all 25786
imp 25787 89
= 7670 5102
imp 25789 89
all 25790
imp 25791 89
+ 5107 777
= 17 25793
imp 25794 89
all 25795
imp 25796 89
imp 25797 89
imp 25792 25798
imp 25799 89
imp 25800 89
imp 5099 25801
imp 25802 89
imp 25803 89
imp 393 25804
imp 25805 89
imp 25806 89
all 25807
imp 25808 89
imp 25809 89
all 25810
imp 25811 89
imp 13434 16793
imp 25812 25813
imp 17264 119
imp 3569 25815
all 25816
spec 3482 680 5748
spec 25817 142 25818
spec 25814 1 25819
mp 25788 25820 5748
= 3494 4521
= 18885 9538
= 142 777
imp 25823 25824
= 15756 13
= 261 5
imp 25826 25827
all 25828
spec 46 127 5748
spec 25829 680 25830
spec 25825 810 25831
= 21026 1
= 1 20775
refl 4521
law 25835
subst 25834 4521 1249 5748 25836
subst 25833 1249 4521 25837 5748
mp 25822 25832 25838
subst 24687 127 680 25839 5748
mp 13265 25821 25840
subst 2629 142 1 25841 10667
subst 25764 1 142 25842 5748
subst 25727 5 261 25762 25843
subst 25663 17 673 25725 25844
intro 25845
mp 3585 5748 5748
intro 25847
intro 25848
mp 3587 5748 25849
intro 25850
dne 25851
mp 3585 25846 25852
intro 25853
mp 3583 5748 5748
intro 25855
intro 25856
mp 3587 5748 25857
intro 25858
dne 25859
mp 3583 25854 25860
intro 25861
mp 3588 5748 5748
intro 25863
intro 25864
mp 3590 5748 25865
intro 25866
dne 25867
mp 3588 25862 25868
intro 25869
mp 3569 5748 5748
intro 25871
intro 25872
mp 3590 5748 25873
intro 25874
dne 25875
mp 3569 25870 25876
intro 25877
mp 3591 5748 5748
intro 25879
intro 25880
mp 3593 5748 25881
intro 25882
dne 25883
mp 3591 25878 25884
intro 25885
mp 3533 5748 5748
intro 25887
intro 25888
mp 3593 5748 25889
intro 25890
dne 25891
mp 3533 25886 25892
intro 25893
mp 3594 5748 5748
intro 25895
intro 25896
mp 3596 5748 25897
intro 25898
dne 25899
mp 3594 25894 25900
intro 25901
mp 3495 5748 5748
intro 25903
intro 25904
mp 3596 5748 25905
intro 25906
dne 25907
mp 3495 25902 25908
intro 25909
mp 3597 25910 5748
mp 25661 5748 25911
intro 25912
gen 25913
mp 3599 5748 25914
intro 25915
dne 25916
mp 25659 5748 25917
intro 25918
gen 25919
mp 3602 5748 25920
intro 25921
dne 25922
mp 25657 5748 25923
intro 25924
gen 25925
mp 3605 5748 25926
intro 25927
dne 25928
mp 25655 5748 25929
intro 25930
gen 25931
mp 3608 25654 25932
intro 25933
dne 25934
intro 25935
intro 25936
intro 25937
intro 25938
intro 25939
gen 25940
gen 25941
gen 25942
gen 25943
gen 25944
gen 25945
gen 25946
mp 3699 25644 25947
intro 25948
= 260 5518
imp 25950 89
all 25951
imp 25952 89
+ 5523 142
= 17 25954
imp 25955 89
all 25956
imp 25957 89
imp 25958 89
imp 25953 25959
imp 25960 89
imp 25961 89
imp 25219 25962
imp 25963 89
imp 25964 89
imp 393 25965
imp 25966 89
imp 25967 89
all 25968
imp 25969 89
imp 25970 89
all 25971
imp 25972 89
imp 25231 119
imp 25973 25974
all 25975
all 25976
imp 3482 25977
all 25978
= 260 380
imp 25980 89
all 25981
imp 25982 89
+ 385 142
= 17 25984
imp 25985 89
all 25986
imp 25987 89
imp 25988 89
imp 25983 25989
imp 25990 89
imp 25991 89
imp 3353 25992
imp 25993 89
imp 25994 89
imp 393 25995
imp 25996 89
imp 25997 89
all 25998
imp 25999 89
imp 26000 89
all 26001
imp 26002 89
imp 3426 119
imp 26003 26004
all 26005
all 26006
ind 3482
subst 2585 1 51 25208 6191
spec 3427 5 5748
mp 26003 26010 5748
subst 2074 51 1 26009 26011
intro 26012
intro 26013
gen 26014
gen 26015
mp 26007 26008 26016
= 17 287
imp 26018 89
imp 3583 26019
imp 26020 89
imp 26021 89
all 26022
= 5 270
imp 26024 89
imp 4105 26025
imp 26026 89
imp 26027 89
all 26028
imp 26029 89
imp 16532 26030
spec 3463 17 5748
spec 26031 5 26032
mp 25973 26033 5748
= 17 270
imp 26035 89
imp 4105 26036
imp 26037 89
imp 26038 89
all 26039
= 260 5629
imp 26041 89
all 26042
imp 26043 89
+ 5634 142
= 17 26045
imp 26046 89
all 26047
imp 26048 89
imp 26049 89
imp 26044 26050
imp 26051 89
imp 26052 89
imp 16520 26053
imp 26054 89
imp 26055 89
imp 393 26056
imp 26057 89
imp 26058 89
all 26059
imp 26060 89
imp 26061 89
all 26062
imp 26063 89
= 184 3623
imp 26065 89
all 26066
imp 26067 89
imp 26068 3350
all 26069
all 26070
s 1296
* 26072 5
s 26073
= 752 26074
imp 26075 89
all 26076
imp 26077 89
* 1 26074
+ 26079 127
= 17 26080
imp 26081 89
all 26082
imp 26083 89
imp 26084 89
imp 26078 26085
imp 26086 89
imp 26087 89
imp 26071 26088
imp 26089 89
imp 26090 89
imp 393 26091
imp 26092 89
imp 26093 89
all 26094
imp 26095 89
imp 26096 89
all 26097
imp 26098 89
* 262 1
= 5 26100
imp 26101 89
imp 4189 26102
imp 26103 89
imp 26104 89
all 26105
imp 26106 89
imp 26099 26107
spec 3463 127 5748
spec 26108 5 26109
mp 26064 26110 5748
= 25308 1
mp 26035 5748 5748
intro 26113
intro 26114
mp 26037 5748 26115
intro 26116
dne 26117
subst 1708 17 270 26118 12537
= 25308 26100
imp 4189 2074
imp 5181 26121
imp 13133 119
imp 3896 26123
all 26124
spec 26125 5 5748
spec 26122 1 26126
= 127 267
imp 26128 89
imp 5205 26129
mp 5205 5748 5748
intro 26131
intro 26132
mp 26130 5748 26133
intro 26134
dne 26135
mp 5205 26127 26136
mp 26037 5748 23351
intro 26138
dne 26139
mp 4105 26137 26140
refl 267
law 26142
subst 26120 5 1 26141 26143
subst 26112 270 17 26119 26144
mp 26128 5748 5748
intro 26146
intro 26147
mp 26130 5748 26148
intro 26149
dne 26150
subst 9518 267 17 26145 26151
mp 21633 5748 26152
intro 26153
gen 26154
mp 26040 26111 26155
intro 26156
dne 26157
mp 37 5748 26158
intro 26159
gen 26160
mp 26023 26034 26161
intro 26162
dne 26163
intro 26164
intro 26165
gen 26166
gen 26167
intro 26168
gen 26169
mp 25979 26017 26170
mp 3483 25949 26171
intro 26172
imp 3439 441
all 26174
imp 3466 26175
all 26176
imp 3426 441
all 26178
ind 3466
spec 250 0 5748
subst 441 51 1 26009 26181
intro 26182
gen 26183
mp 26179 26180 26184
subst 1687 5 3454 5748 6045
= 246 282
imp 26187 89
all 26188
imp 26189 89
= 246 259
imp 26191 89
all 26192
imp 26193 89
= 246 267
imp 26195 89
all 26196
imp 26197 89
imp 441 26198
imp 26194 26199
spec 448 183 5748
spec 26200 1 26201
spec 250 17 5748
mp 26190 26202 26203
imp 3583 441
spec 26205 1 5748
mp 3453 26206 5748
mp 441 26204 26207
subst 441 3454 5 26186 26208
intro 26209
mp 3455 26210 25379
intro 26211
mp 3453 26212 25384
intro 26213
mp 3458 26214 5748
mp 437 5748 26215
intro 26216
gen 26217
mp 3460 25242 26218
intro 26219
dne 26220
intro 26221
gen 26222
intro 26223
gen 26224
mp 26177 26185 26225
mp 3467 26173 26226
intro 26227
imp 26023 89
= 127 270
imp 26230 89
imp 4105 26231
imp 26232 89
imp 26233 89
all 26234
imp 26235 89
s 25308
= 7 26237
imp 26238 89
all 26239
imp 26240 89
* 1 26237
+ 26242 5
= 127 26243
imp 26244 89
all 26245
imp 26246 89
imp 26247 89
imp 26241 26248
imp 26249 89
imp 26250 89
all 26251
= 261 321
imp 26253 89
all 26254
imp 26255 89
imp 26256 89
imp 319 26257
imp 26258 89
imp 26259 89
all 26260
imp 26261 89
all 26262
spec 516 5 5748
spec 26263 1 26264
spec 514 127 26265
= 142 26100
imp 26267 89
imp 4189 26268
imp 26269 89
imp 26270 89
all 26271
imp 26272 89
spec 26271 1 5748
= 142 386
imp 26275 89
all 26276
imp 26277 89
imp 26278 89
imp 384 26279
imp 26280 89
= 673 321
imp 26282 89
all 26283
imp 26284 89
imp 26285 89
imp 319 26286
imp 26287 89
= 673 3342
imp 26289 89
all 26290
imp 26291 89
imp 26292 89
imp 3341 26293
imp 26294 89
imp 26288 26295
imp 1180 26296
all 26297
all 26298
= 184 1185
imp 26300 89
all 26301
imp 26302 89
+ 1190 17
= 142 26304
imp 26305 89
all 26306
imp 26307 89
imp 26308 89
imp 26303 26309
imp 26310 89
imp 26311 89
imp 26299 26312
imp 26313 89
imp 26314 89
imp 26281 26315
imp 26316 89
imp 26317 89
all 26318
imp 26319 89
spec 4103 17 5748
* 51 17
s 26322
= 378 26323
imp 26324 89
all 26325
imp 26326 89
* 1 26323
+ 26328 51
= 127 26329
imp 26330 89
all 26331
imp 26332 89
imp 26333 89
imp 26327 26334
imp 26335 89
* 401 142
s 26337
= 3337 26338
imp 26339 89
all 26340
imp 26341 89
* 1 26338
+ 26343 3335
= 261 26344
imp 26345 89
all 26346
imp 26347 89
imp 26348 89
imp 26342 26349
imp 26350 89
imp 834 26351
imp 1011 26352
all 26353
all 26354
imp 26355 26251
imp 26356 89
imp 26357 89
imp 26336 26358
imp 26359 89
spec 26318 5 5748
mp 26336 5748 5748
= 752 3658
imp 26363 89
all 26364
imp 26365 89
= 7 560
imp 26367 89
all 26368
imp 26369 89
* 1 560
+ 26371 5
= 673 26372
imp 26373 89
all 26374
imp 26375 89
imp 26376 89
imp 26370 26377
imp 26378 89
+ 12105 1
* 3074 261
s 26381
= 26380 26382
imp 26383 89
all 26384
imp 26385 89
* 1 26382
+ 26387 12104
= 673 26388
imp 26389 89
all 26390
imp 26391 89
imp 26392 89
imp 26386 26393
imp 26394 89
imp 26379 26395
imp 26366 26396
* 401 673
s 26398
= 3337 26399
imp 26400 89
all 26401
imp 26402 89
* 1 26399
+ 26404 3335
= 680 26405
imp 26406 89
all 26407
imp 26408 89
imp 26409 89
imp 26403 26410
imp 26411 89
imp 689 26412
imp 26068 26413
all 26414
spec 26415 5 5748
spec 26397 1 26416
= 2275 1296
imp 26418 89
all 26419
imp 26420 89
imp 7839 14591
imp 18415 26422
imp 123 5443
imp 5504 26424
all 26425
spec 140 6 5748
spec 26426 673 26427
spec 26423 876 26428
mp 1011 26429 5748
spec 117 673 5748
mp 26421 26430 26431
mp 5535 26417 26432
mp 834 26433 5748
intro 26434
intro 26435
gen 26436
gen 26437
mp 26355 5748 26438
mp 26250 26439 5748
intro 26440
mp 26357 26362 26441
intro 26442
mp 26360 26361 26443
intro 26444
mp 26320 26321 26445
intro 26446
mp 4105 5748 26447
+ 1032 1
* 5516 17
s 26450
= 26449 26451
imp 26452 89
all 26453
imp 26454 89
* 1 26451
+ 26456 1031
= 127 26457
imp 26458 89
all 26459
imp 26460 89
imp 26461 89
imp 26455 26462
imp 26463 89
= 260 26451
imp 26465 89
all 26466
imp 26467 89
+ 26456 142
= 127 26469
imp 26470 89
all 26471
imp 26472 89
imp 26473 89
imp 26468 26474
imp 26475 89
* 5627 127
s 26477
= 3504 26478
imp 26479 89
all 26480
imp 26481 89
* 1 26478
+ 26483 261
= 142 26484
imp 26485 89
all 26486
imp 26487 89
imp 26488 89
imp 26482 26489
imp 26490 89
= 7 26478
imp 26492 89
all 26493
imp 26494 89
+ 26483 5
= 142 26496
imp 26497 89
all 26498
imp 26499 89
imp 26500 89
imp 26495 26501
imp 26502 89
imp 26503 9518
imp 26491 26504
* 26072 142
s 26506
= 184 26507
imp 26508 89
all 26509
imp 26510 89
* 1 26507
+ 26512 17
= 261 26513
imp 26514 89
all 26515
imp 26516 89
imp 26517 89
imp 26511 26518
imp 26519 89
= 7 26507
imp 26521 89
all 26522
imp 26523 89
+ 26512 5
= 261 26525
imp 26526 89
all 26527
imp 26528 89
imp 26529 89
imp 26524 26530
imp 26531 89
imp 26532 119
imp 26520 26533
all 26534
= 184 560
imp 26536 89
all 26537
imp 26538 89
+ 26371 17
= 673 26540
imp 26541 89
all 26542
imp 26543 89
imp 26544 89
imp 26539 26545
imp 26546 89
imp 26379 119
imp 26547 26548
all 26549
all 26550
= 680 350
imp 26552 89
all 26553
imp 26554 89
imp 26555 89
imp 348 26556
imp 26557 89
= 680 362
imp 26559 89
all 26560
imp 26561 89
imp 26562 89
imp 361 26563
imp 26564 89
imp 26565 119
imp 26558 26566
all 26567
all 26568
all 26569
spec 375 17 5748
spec 26570 5 26571
spec 26551 259 26572
spec 26535 127 26573
spec 26505 270 26574
mp 26476 26575 5748
* 876 127
s 26577
= 7 26578
imp 26579 89
all 26580
imp 26581 89
* 1 26578
+ 26583 5
= 142 26584
imp 26585 89
all 26586
imp 26587 89
imp 26588 89
imp 26582 26589
imp 26590 89
+ 1185 1
= 26592 26478
imp 26593 89
all 26594
imp 26595 89
+ 26483 1184
= 142 26597
imp 26598 89
all 26599
imp 26600 89
imp 26601 89
imp 26596 26602
imp 26603 89
imp 26591 26604
imp 21739 26605
imp 5535 26352
all 26607
spec 26608 142 5748
spec 26606 1 26609
mp 21735 26610 21752
mp 26250 26611 5748
mp 26464 26576 26612
mp 26230 26448 26613
intro 26614
mp 26233 26274 26615
intro 26616
mp 26273 5748 26617
intro 26618
gen 26619
mp 26252 26266 26620
intro 26621
dne 26622
intro 26623
mp 995 5748 5748
intro 26625
intro 26626
mp 3429 5748 26627
intro 26628
dne 26629
mp 995 26624 26630
intro 26631
mp 3381 5748 5748
intro 26633
intro 26634
mp 3429 5748 26635
intro 26636
dne 26637
mp 3381 26632 26638
intro 26639
mp 3430 5748 5748
intro 26641
intro 26642
mp 3432 5748 26643
intro 26644
dne 26645
mp 3430 26640 26646
intro 26647
mp 393 5748 5748
intro 26649
intro 26650
mp 3432 5748 26651
intro 26652
dne 26653
mp 393 26648 26654
intro 26655
mp 3433 26656 5748
mp 26236 5748 26657
intro 26658
gen 26659
mp 3435 5748 26660
intro 26661
dne 26662
mp 26229 5748 26663
intro 26664
gen 26665
mp 3438 5748 26666
intro 26667
dne 26668
intro 26669
gen 26670
gen 26671
mp 3464 26228 26672
intro 26673
= 17 51
= 260 26323
imp 26676 89
all 26677
imp 26678 89
+ 26328 142
= 127 26680
imp 26681 89
all 26682
imp 26683 89
imp 26684 89
imp 26679 26685
imp 26686 89
= 7 26323
imp 26688 89
all 26689
imp 26690 89
+ 26328 5
= 127 26692
imp 26693 89
all 26694
imp 26695 89
imp 26696 89
imp 26691 26697
imp 26698 89
imp 26699 13874
imp 26687 26700
s 5987
= 184 26702
imp 26703 89
all 26704
imp 26705 89
* 1 26702
+ 26707 17
= 142 26708
imp 26709 89
all 26710
imp 26711 89
imp 26712 89
imp 26706 26713
imp 26714 89
= 7 26702
imp 26716 89
all 26717
imp 26718 89
+ 26707 5
= 142 26720
imp 26721 89
all 26722
imp 26723 89
imp 26724 89
imp 26719 26725
imp 26726 89
imp 26727 119
imp 26715 26728
all 26729
= 673 350
imp 26731 89
all 26732
imp 26733 89
imp 26734 89
imp 348 26735
imp 26736 89
= 673 362
imp 26738 89
all 26739
imp 26740 89
imp 26741 89
imp 361 26742
imp 26743 89
imp 26744 119
imp 26737 26745
all 26746
all 26747
all 26748
spec 375 5 5748
spec 26749 1 26750
spec 373 0 26751
spec 26730 17 26752
spec 26701 51 26753
mp 967 26754 5748
mp 393 26755 5748
intro 26756
mp 967 5748 5748
intro 26758
intro 26759
mp 3416 5748 26760
intro 26761
dne 26762
mp 967 26757 26763
intro 26764
mp 3353 5748 5748
intro 26766
intro 26767
mp 3416 5748 26768
intro 26769
dne 26770
mp 3353 26765 26771
intro 26772
mp 3417 5748 5748
intro 26774
intro 26775
mp 3419 5748 26776
intro 26777
dne 26778
mp 3417 26773 26779
intro 26780
mp 3419 5748 26651
intro 26782
dne 26783
mp 393 26781 26784
intro 26785
mp 3420 26786 5748
mp 26675 5748 26787
intro 26788
gen 26789
mp 3422 5748 26790
intro 26791
dne 26792
mp 3093 5748 26793
intro 26794
gen 26795
mp 3425 5748 26796
intro 26797
dne 26798
intro 26799
gen 26800
mp 3428 26674 26801
intro 26802
imp 3439 89
all 26804
imp 26805 89
imp 3414 26806
all 26807
imp 3426 89
all 26809
imp 26810 89
ind 3414
spec 26809 51 5748
mp 3364 26813 5748
intro 26814
mp 26811 26812 26815
imp 25231 89
all 26817
imp 26818 89
spec 26817 58 5748
* 262 127
s 26821
+ 26822 1
= 26823 5518
imp 26824 89
all 26825
imp 26826 89
+ 5523 26821
= 17 26828
imp 26829 89
all 26830
imp 26831 89
imp 26832 89
imp 26827 26833
imp 26834 89
imp 26835 89
imp 25219 26836
imp 26837 89
imp 26838 89
imp 393 26839
imp 26840 89
imp 26841 89
all 26842
imp 26843 89
imp 26844 89
all 26845
imp 26846 89
imp 3453 26847
spec 3410 5 5748
spec 26848 1 26849
mp 3378 26850 5748
mp 3408 26820 26851
intro 26852
mp 26819 5748 26853
intro 26854
gen 26855
mp 3413 5748 26856
intro 26857
dne 26858
intro 26859
gen 26860
mp 26808 26816 26861
mp 3415 26803 26862
intro 26863
* 262 142
s 26865
+ 26866 1
= 26867 5518
imp 26868 89
all 26869
imp 26870 89
+ 5523 26865
= 17 26872
imp 26873 89
all 26874
imp 26875 89
imp 26876 89
imp 26871 26877
imp 26878 89
imp 26879 89
imp 25219 26880
imp 26881 89
imp 26882 89
imp 393 26883
imp 26884 89
imp 26885 89
all 26886
imp 26887 89
imp 26888 89
all 26889
imp 26890 89
* 876 261
s 26892
+ 26893 1
= 26894 5629
imp 26895 89
all 26896
imp 26897 89
+ 5634 26892
= 17 26899
imp 26900 89
all 26901
imp 26902 89
imp 26903 89
imp 26898 26904
imp 26905 89
imp 26906 89
imp 16520 26907
imp 26908 89
imp 26909 89
imp 393 26910
imp 26911 89
imp 26912 89
all 26913
imp 26914 89
imp 26915 89
all 26916
imp 26917 89
= 7 557
imp 26919 89
all 26920
imp 26921 89
* 1 557
+ 26923 5
= 673 26924
imp 26925 89
all 26926
imp 26927 89
imp 26928 89
imp 26922 26929
imp 26930 89
imp 26931 328
imp 5646 26932
all 26933
all 26934
imp 26935 89
imp 26906 26936
imp 26937 89
imp 26938 89
all 26939
imp 26940 89
imp 26941 89
all 26942
imp 689 328
imp 26068 26944
all 26945
all 26946
imp 26947 89
imp 26087 26948
imp 26949 89
imp 26950 89
all 26951
imp 26952 89
imp 26953 89
all 26954
imp 26955 89
* 282 17
= 810 779
imp 26958 89
all 26959
imp 26960 89
imp 26961 89
imp 776 26962
imp 26963 89
imp 26964 328
imp 770 26965
all 26966
all 26967
imp 26968 89
imp 766 26969
imp 26970 89
imp 26971 89
all 26972
imp 26973 89
imp 26974 89
all 26975
imp 26976 89
all 26977
all 26978
spec 802 5 5748
spec 26979 1 26980
spec 800 282 26981
spec 26956 26957 26982
* 1296 673
s 26984
+ 26985 1
= 26986 26074
imp 26987 89
all 26988
imp 26989 89
+ 26079 26984
= 17 26991
imp 26992 89
all 26993
imp 26994 89
imp 26995 89
imp 26990 26996
imp 26997 89
imp 26998 89
imp 26071 26999
imp 27000 89
imp 27001 89
imp 393 27002
imp 27003 89
imp 27004 89
all 27005
imp 27006 89
imp 27007 89
all 27008
imp 27009 89
* 3658 680
s 27011
+ 27012 1
= 27013 4245
imp 27014 89
all 27015
imp 27016 89
+ 4250 27011
= 17 27018
imp 27019 89
all 27020
imp 27021 89
imp 27022 89
imp 27017 27023
imp 27024 89
imp 27025 89
imp 4242 27026
imp 27027 89
imp 27028 89
imp 393 27029
imp 27030 89
imp 27031 89
all 27032
imp 27033 89
imp 27034 89
all 27035
imp 27036 89
= 127 386
imp 27038 89
all 27039
imp 27040 89
imp 27041 89
imp 384 27042
imp 27043 89
= 261 3342
imp 27045 89
all 27046
imp 27047 89
imp 27048 89
imp 3341 27049
imp 27050 89
imp 26259 27051
imp 26068 27052
all 27053
all 27054
= 127 26991
imp 27056 89
all 27057
imp 27058 89
imp 27059 89
imp 26990 27060
imp 27061 89
imp 27062 89
imp 27055 27063
imp 27064 89
imp 27065 89
imp 27044 27066
imp 27067 89
imp 27068 89
all 27069
imp 27070 89
spec 27035 5 5748
spec 27069 1 5748
= 378 26702
imp 27074 89
all 27075
imp 27076 89
+ 26707 51
= 142 27078
imp 27079 89
all 27080
imp 27081 89
imp 27082 89
imp 27077 27083
imp 27084 89
= 246 876
imp 27086 89
all 27087
imp 27088 89
s 5989
= 7 27090
imp 27091 89
all 27092
imp 27093 89
* 1 27090
+ 27095 5
= 261 27096
imp 27097 89
all 27098
imp 27099 89
imp 27100 89
imp 27094 27101
imp 27102 89
imp 27103 26699
imp 18783 27104
spec 26934 0 5748
spec 27105 51 27106
spec 250 261 5748
mp 27089 27107 27108
mp 27085 27109 5748
mp 393 5748 27110
= 5 680
imp 27112 89
* 401 261
s 27114
= 3337 27115
imp 27116 89
all 27117
imp 27118 89
* 1 27115
+ 27120 3335
= 673 27121
imp 27122 89
all 27123
imp 27124 89
imp 27125 89
imp 27119 27126
imp 27127 89
+ 401 1
= 27129 3658
imp 27130 89
all 27131
imp 27132 89
= 3075 3623
imp 27134 89
all 27135
imp 27136 89
* 3074 673
s 27138
= 7 27139
imp 27140 89
all 27141
imp 27142 89
* 1 27139
+ 27144 5
= 680 27145
imp 27146 89
all 27147
imp 27148 89
imp 27149 89
imp 27143 27150
imp 27151 89
* 3074 142
s 27153
= 7 27154
imp 27155 89
all 27156
imp 27157 89
* 1 27154
+ 27159 5
= 261 27160
imp 27161 89
all 27162
imp 27163 89
imp 27164 89
imp 27158 27165
imp 27166 89
imp 27152 27167
imp 27137 27168
imp 786 26931
imp 4239 27170
all 27171
spec 27172 6 5748
spec 27169 58 27173
= 3075 6
imp 27175 89
all 27176
imp 27177 89
imp 14591 27178
spec 190 6 5748
spec 27179 680 27180
mp 1180 27181 5748
mp 27133 27174 27182
= 752 810
imp 27184 89
all 27185
imp 27186 89
* 282 673
s 27188
= 7 27189
imp 27190 89
all 27191
imp 27192 89
* 1 27189
+ 27194 5
= 680 27195
imp 27196 89
all 27197
imp 27198 89
imp 27199 89
imp 27193 27200
imp 27201 89
= 26380 27139
imp 27203 89
all 27204
imp 27205 89
+ 27144 12104
= 680 27207
imp 27208 89
all 27209
imp 27210 89
imp 27211 89
imp 27206 27212
imp 27213 89
imp 27202 27214
imp 27187 27215
* 401 680
s 27217
= 3337 27218
imp 27219 89
all 27220
imp 27221 89
* 1 27218
+ 27223 3335
= 777 27224
imp 27225 89
all 27226
imp 27227 89
imp 27228 89
imp 27222 27229
imp 27230 89
imp 786 27231
imp 3654 27232
all 27233
spec 27234 5 5748
spec 27216 1 27235
mp 1180 27236 5748
all 27172
imp 16995 820
all 27239
all 27240
= 752 3623
imp 27242 89
all 27243
imp 27244 89
imp 369 27202
imp 27245 27246
imp 27241 27247
* 183 810
s 27249
= 7 27250
imp 27251 89
all 27252
imp 27253 89
* 1 27250
+ 27255 5
= 1249 27256
imp 27257 89
all 27258
imp 27259 89
imp 27260 89
imp 27254 27261
imp 27262 89
imp 27263 786
imp 17077 27264
all 27265
all 27266
imp 26931 786
imp 4239 27268
imp 27267 27269
all 27270
* 183 1249
s 27272
= 7 27273
imp 27274 89
all 27275
imp 27276 89
* 1 27273
+ 27278 5
= 1511 27279
imp 27280 89
all 27281
imp 27282 89
imp 27283 89
imp 27277 27284
imp 27285 89
imp 27286 819
imp 672 27287
all 27288
all 27289
imp 689 819
imp 827 27291
imp 27290 27292
all 27293
all 27294
* 183 1511
s 27296
= 7 27297
imp 27298 89
all 27299
imp 27300 89
* 1 27297
+ 27302 5
= 2282 27303
imp 27304 89
all 27305
imp 27306 89
imp 27307 89
imp 27301 27308
imp 27309 89
= 1249 682
imp 27311 89
all 27312
imp 27313 89
imp 27314 89
imp 679 27315
imp 27316 89
imp 27310 27317
imp 672 27318
all 27319
all 27320
= 777 730
imp 27322 89
all 27323
imp 27324 89
imp 27325 89
imp 728 27326
imp 27327 89
imp 27328 27263
imp 827 27329
imp 27321 27330
all 27331
all 27332
all 27333
* 183 2282
s 27335
= 7 27336
imp 27337 89
all 27338
imp 27339 89
* 1 27336
+ 27341 5
= 3505 27342
imp 27343 89
all 27344
imp 27345 89
imp 27346 89
imp 27340 27347
imp 27348 89
imp 27349 689
imp 672 27350
all 27351
all 27352
imp 834 27286
imp 827 27354
imp 27353 27355
all 27356
all 27357
all 27358
all 27359
= 3534 812
imp 27361 89
all 27362
imp 27363 89
imp 27364 89
imp 809 27365
imp 27366 89
imp 27367 689
imp 672 27368
all 27369
all 27370
= 2282 682
imp 27372 89
all 27373
imp 27374 89
imp 27375 89
imp 679 27376
imp 27377 89
imp 834 27378
imp 827 27379
imp 27371 27380
all 27381
all 27382
all 27383
all 27384
all 27385
spec 843 261 5748
spec 27386 142 27387
spec 27360 127 27388
spec 27334 17 27389
spec 27295 1296 27390
spec 27271 5 27391
spec 27248 1 27392
mp 27238 27393 5748
mp 5646 27394 5748
mp 328 27395 5748
mp 26931 27237 27396
mp 27128 27183 27397
intro 27398
= 25 777
imp 27400 89
all 27401
imp 27402 89
imp 2075 14591
imp 136 27404
spec 225 5 5748
spec 27405 680 27406
= 752 6
imp 27408 89
all 27409
imp 27410 89
imp 27411 136
spec 464 5 5748
spec 27412 680 27413
mp 5646 27414 5748
mp 27403 27407 27415
mp 27113 27416 5748
mp 1180 27399 27417
mp 3349 5748 27418
intro 27419
* 6 17
s 27421
+ 27422 1
* 21282 142
s 27424
= 27423 27425
imp 27426 89
all 27427
imp 27428 89
* 1 27425
+ 27430 27421
= 261 27431
imp 27432 89
all 27433
imp 27434 89
imp 27435 89
imp 27429 27436
imp 27437 89
subst 1687 5 680 5748 6045
+ 3625 1
* 16999 142
s 27441
= 27440 27442
imp 27443 89
all 27444
imp 27445 89
* 1 27442
+ 27447 3624
= 261 27448
imp 27449 89
all 27450
imp 27451 89
imp 27452 89
imp 27446 27453
imp 27454 89
s 22685
= 7 27456
imp 27457 89
all 27458
imp 27459 89
* 1 27456
+ 27461 5
= 142 27462
imp 27463 89
all 27464
imp 27465 89
imp 27466 89
imp 27460 27467
imp 27468 89
= 3484 27456
imp 27470 89
all 27471
imp 27472 89
+ 27461 680
= 142 27474
imp 27475 89
all 27476
imp 27477 89
imp 27478 89
imp 27473 27479
imp 27480 89
= 7670 23077
imp 27482 89
all 27483
imp 27484 89
* 1 23077
+ 27486 777
= 261 27487
imp 27488 89
all 27489
imp 27490 89
imp 27491 89
imp 27485 27492
imp 27493 89
= 7 23077
imp 27495 89
all 27496
imp 27497 89
+ 27486 5
= 261 27499
imp 27500 89
all 27501
imp 27502 89
imp 27503 89
imp 27498 27504
imp 27505 89
imp 27506 25712
imp 27494 27507
s 22792
= 184 27509
imp 27510 89
all 27511
imp 27512 89
* 1 27509
+ 27514 17
= 673 27515
imp 27516 89
all 27517
imp 27518 89
imp 27519 89
imp 27513 27520
imp 27521 89
= 7 27509
imp 27523 89
all 27524
imp 27525 89
+ 27514 5
= 673 27527
imp 27528 89
all 27529
imp 27530 89
imp 27531 89
imp 27526 27532
imp 27533 89
imp 27534 119
imp 27522 27535
all 27536
= 184 27189
imp 27538 89
all 27539
imp 27540 89
+ 27194 17
= 680 27542
imp 27543 89
all 27544
imp 27545 89
imp 27546 89
imp 27541 27547
imp 27548 89
imp 27202 119
imp 27549 27550
all 27551
all 27552
= 777 350
imp 27554 89
all 27555
imp 27556 89
imp 27557 89
imp 348 27558
imp 27559 89
= 777 362
imp 27561 89
all 27562
imp 27563 89
imp 27564 89
imp 361 27565
imp 27566 89
imp 27567 119
imp 27560 27568
all 27569
all 27570
all 27571
spec 375 127 5748
spec 27572 17 27573
spec 27553 680 27574
spec 27537 673 27575
spec 27508 1 27576
* 3658 261
s 27578
= 3484 27579
imp 27580 89
all 27581
imp 27582 89
* 1 27579
+ 27584 680
= 673 27585
imp 27586 89
all 27587
imp 27588 89
imp 27589 89
imp 27583 27590
imp 27591 89
= 7670 3658
imp 27593 89
all 27594
imp 27595 89
= 7846 3623
imp 27597 89
all 27598
imp 27599 89
* 3623 673
s 27601
= 7 27602
imp 27603 89
all 27604
imp 27605 89
* 1 27602
+ 27607 5
= 680 27608
imp 27609 89
all 27610
imp 27611 89
imp 27612 89
imp 27606 27613
imp 27614 89
imp 27615 27506
imp 27600 27616
spec 27172 680 5748
spec 27617 673 27618
spec 107 1296 5748
mp 27596 27619 27620
mp 27592 27621 5748
mp 27481 27577 27622
= 184 601
imp 27624 89
all 27625
imp 27626 89
* 1 601
+ 27628 17
= 261 27629
imp 27630 89
all 27631
imp 27632 89
imp 27633 89
imp 27627 27634
imp 27635 89
subst 27636 5 680 5748 5748
mp 27469 27623 27637
subst 27455 673 1 27638 5748
subst 27438 680 5 27439 27639
mp 3349 5748 27640
intro 27641
mp 27113 27420 27642
intro 27643
dne 27644
intro 27645
intro 27646
gen 27647
gen 27648
mp 16520 5748 27649
mp 26906 27650 5748
intro 27651
mp 26909 27111 27652
intro 27653
mp 26912 27073 27654
intro 27655
mp 27071 27072 27656
intro 27657
intro 27658
mp 26935 5748 5748
intro 27660
intro 27661
mp 26937 5748 27662
intro 27663
dne 27664
mp 26935 27659 27665
intro 27666
mp 26906 5748 5748
intro 27668
intro 27669
mp 26937 5748 27670
intro 27671
dne 27672
mp 26906 27667 27673
intro 27674
mp 26938 27675 5748
mp 27037 5748 27676
intro 27677
gen 27678
mp 26940 5748 27679
intro 27680
dne 27681
mp 27010 5748 27682
intro 27683
gen 27684
mp 26943 26983 27685
intro 27686
dne 27687
intro 27688
mp 766 5748 5748
intro 27690
intro 27691
mp 3368 5748 27692
intro 27693
dne 27694
mp 766 27689 27695
intro 27696
mp 3367 5748 5748
intro 27698
intro 27699
mp 3368 5748 27700
intro 27701
dne 27702
mp 3367 27697 27703
intro 27704
mp 3369 5748 5748
intro 27706
intro 27707
mp 3371 5748 27708
intro 27709
dne 27710
mp 3369 27705 27711
intro 27712
mp 3371 5748 26651
intro 27714
dne 27715
mp 393 27713 27716
intro 27717
mp 3372 27718 5748
mp 26918 5748 27719
intro 27720
gen 27721
mp 3374 5748 27722
intro 27723
dne 27724
mp 26891 5748 27725
intro 27726
gen 27727
mp 3377 5748 27728
intro 27729
dne 27730
intro 27731
gen 27732
gen 27733
mp 3411 26864 27734
intro 27735
= 51 386
imp 27737 89
all 27738
imp 27739 89
imp 27740 89
imp 384 27741
imp 27742 89
= 51 321
imp 27744 89
all 27745
imp 27746 89
imp 27747 89
imp 319 27748
imp 27749 89
= 51 3342
imp 27751 89
all 27752
imp 27753 89
imp 27754 89
imp 3341 27755
imp 27756 89
imp 27750 27757
imp 397 27758
all 27759
all 27760
imp 27743 89
imp 27761 27762
imp 27763 89
imp 27764 89
imp 27743 27765
imp 27766 89
imp 27767 89
all 27768
imp 27769 89
spec 3362 51 5748
s 3030
= 378 27772
imp 27773 89
all 27774
imp 27775 89
* 1 27772
+ 27777 51
= 51 27778
imp 27779 89
all 27780
imp 27781 89
imp 27782 89
imp 27776 27783
imp 27784 89
* 183 51
s 27786
= 7 27787
imp 27788 89
all 27789
imp 27790 89
* 1 27787
+ 27792 5
= 51 27793
imp 27794 89
all 27795
imp 27796 89
imp 27797 89
imp 27791 27798
imp 27799 89
* 401 51
s 27801
= 3337 27802
imp 27803 89
all 27804
imp 27805 89
* 1 27802
+ 27807 3335
= 51 27808
imp 27809 89
all 27810
imp 27811 89
imp 27812 89
imp 27806 27813
imp 27814 89
imp 27800 27815
imp 397 27816
all 27817
all 27818
imp 27785 89
imp 27819 27820
imp 27821 89
imp 27822 89
imp 27785 27823
imp 27824 89
spec 27768 51 5748
+ 377 0
= 27827 27772
spec 27774 0 5748
= 27827 1
= 1 27772
= 27772 1
= 27772 208
refl 27772
law 27834
subst 27833 3030 51 7003 27835
subst 27832 377 5983 6033 27836
subst 27831 27772 5983 27837 27835
= 27827 16593
refl 27827
law 27840
subst 27839 377 5983 6033 27841
subst 27830 7055 5983 7059 27842
subst 27830 5983 27772 27838 27843
mp 27828 27829 27844
intro 27845
mp 27776 5748 27846
* 0 27772
+ 27848 51
= 51 27849
spec 27780 0 5748
= 1 27849
= 27849 1
+ 0 51
spec 3 51 5748
= 27849 4689
= 27848 1
* 0 5983
spec 49 5983 5748
= 27848 48
refl 27848
law 27861
subst 27860 27772 5983 27837 27862
subst 27857 27858 0 27859 27863
refl 27849
law 27865
subst 27856 27848 0 27864 27866
subst 27853 27854 51 27855 27867
subst 27852 27849 51 27868 27866
mp 27850 27851 27869
intro 27870
mp 27782 27847 27871
intro 27872
mp 27785 5748 27873
= 184 17
imp 27875 89
all 27876
imp 27877 89
spec 196 5 5748
= 2 17
imp 27880 89
all 27881
imp 27882 89
= 752 0
imp 27884 89
all 27885
imp 27886 89
imp 112 14591
imp 27887 27888
spec 26426 0 26427
spec 27889 5 27890
mp 397 27891 5748
spec 112 5 5748
mp 27883 27892 27893
mp 27878 27879 27894
intro 27895
dne 27896
intro 27897
intro 27898
gen 27899
gen 27900
mp 27819 5748 27901
mp 27785 27902 27873
intro 27903
mp 27822 27874 27904
intro 27905
mp 27825 27826 27906
intro 27907
mp 27770 27771 27908
intro 27909
mp 3364 27736 27910
intro 27911
imp 2972 2856
imp 1714 27913
all 27914
all 27915
all 27916
imp 8475 1233
imp 1727 9482
imp 27919 89
imp 27920 89
all 27921
imp 27922 89
imp 9488 1433
imp 1427 27924
imp 27925 89
imp 27923 27926
imp 27927 89
imp 27928 89
imp 27918 27929
imp 27930 89
imp 27931 89
imp 1715 27932
imp 27933 89
imp 27934 89
all 27935
imp 27936 89
imp 1714 27937
imp 27938 1750
imp 27939 89
imp 27940 2856
imp 1714 27941
all 27942
all 27943
all 27944
imp 27945 13874
imp 207 27946
imp 1387 27947
spec 3299 17 5748
spec 27948 1 27949
mp 1234 27950 5748
mp 207 27951 5748
imp 2058 89
imp 1323 9482
imp 27954 89
imp 27955 89
all 27956
imp 27957 89
imp 9488 1288
imp 1248 27959
imp 27960 89
imp 27958 27961
imp 27962 89
imp 27963 89
imp 20399 27964
imp 27965 89
imp 27966 89
imp 2762 27967
imp 27968 89
imp 27969 89
all 27970
imp 27971 89
imp 2626 27972
imp 27973 2784
imp 27974 89
imp 1279 2479
imp 27976 89
imp 27977 89
all 27978
imp 27979 89
imp 27980 2770
imp 27981 89
imp 27982 89
imp 3301 27983
imp 27984 89
imp 27985 89
imp 2677 27986
imp 27987 89
imp 27988 89
all 27989
imp 27990 89
imp 2626 27991
imp 27992 2700
imp 27993 89
imp 13884 1687
imp 7658 206
imp 27996 89
imp 27995 27997
imp 27998 89
imp 27994 27999
imp 27975 28000
imp 2626 28001
imp 4877 5539
imp 28003 89
imp 28004 89
all 28005
imp 28006 89
imp 5545 1598
imp 1552 28008
imp 28009 89
imp 28007 28010
imp 28011 89
imp 28012 89
imp 5537 28013
imp 28014 89
imp 28015 89
imp 4863 28016
imp 28017 89
imp 28018 89
all 28019
imp 28020 89
imp 2635 28021
imp 28022 4896
imp 28023 89
imp 1586 2639
imp 28025 89
imp 28026 89
all 28027
imp 28028 89
imp 28029 2648
imp 28030 89
imp 28031 89
imp 5665 28032
imp 28033 89
imp 28034 89
imp 1571 28035
imp 28036 89
imp 28037 89
all 28038
imp 28039 89
imp 2635 28040
imp 28041 3948
imp 28042 89
imp 13888 2585
imp 7664 206
imp 28045 89
imp 28044 28046
imp 28047 89
imp 28043 28048
imp 28024 28049
imp 2635 28050
all 28051
imp 1727 2865
imp 28053 89
imp 28054 89
all 28055
imp 28056 89
imp 2871 1433
imp 1427 28058
imp 28059 89
imp 28057 28060
imp 28061 89
imp 28062 89
imp 2863 28063
imp 28064 89
imp 28065 89
imp 1715 28066
imp 28067 89
imp 28068 89
all 28069
imp 28070 89
imp 1714 28071
imp 28072 1750
imp 28073 89
imp 1224 9482
imp 28075 89
imp 28076 89
all 28077
imp 28078 89
imp 28079 27926
imp 28080 89
imp 28081 89
imp 9888 28082
imp 28083 89
imp 28084 89
imp 1416 28085
imp 28086 89
imp 28087 89
all 28088
imp 28089 89
imp 1714 28090
imp 28091 2853
imp 28092 89
imp 18415 2585
= 6697 127
imp 28095 89
all 28096
imp 28097 89
imp 28098 206
imp 28099 89
imp 28094 28100
imp 28101 89
imp 28093 28102
imp 28074 28103
imp 1714 28104
all 28105
all 28106
spec 28107 17 5748
spec 28052 5 28108
spec 28002 1 28109
mp 1714 28110 5748
mp 2972 28111 5748
mp 2855 28112 5748
mp 2978 5748 5748
intro 28114
intro 28115
mp 2980 28113 28116
intro 28117
dne 28118
imp 5443 89
imp 28120 544
spec 3040 17 5748
spec 28121 142 28122
mp 27953 28123 5748
mp 2977 28119 28124
subst 2585 1 0 28125 6191
imp 1279 9482
imp 28127 89
imp 28128 89
all 28129
imp 28130 89
imp 28131 27961
imp 28132 89
imp 28133 89
imp 9888 28134
imp 28135 89
imp 28136 89
imp 2677 28137
imp 28138 89
imp 28139 89
all 28140
imp 28141 89
imp 2626 28142
imp 28143 2700
imp 28144 89
imp 28145 206
imp 7658 28146
imp 2626 28147
imp 8145 23656
imp 1693 28149
all 28150
spec 28151 17 5748
spec 28148 5 28152
mp 1714 28153 5748
mp 2977 28154 28124
mp 2972 28155 5748
subst 2074 0 1 28126 28156
mp 119 5748 28157
intro 28158
mp 2973 5748 5748
intro 28160
intro 28161
mp 2980 28113 28162
intro 28163
dne 28164
mp 2058 28165 5748
subst 2585 1 5 28166 6191
mp 119 5748 28167
intro 28168
mp 27953 28159 28169
intro 28170
dne 28171
intro 28172
intro 28173
intro 28174
gen 28175
gen 28176
gen 28177
mp 27917 27952 28178
intro 28179
mp 2987 5748 5748
intro 28181
intro 28182
mp 2989 5748 28183
intro 28184
dne 28185
mp 2987 28180 28186
intro 28187
mp 207 5748 5748
intro 28189
intro 28190
mp 2989 5748 28191
intro 28192
dne 28193
mp 207 28188 28194
intro 28195
imp 1011 5728
all 28197
all 28198
imp 28199 89
imp 1045 28200
imp 28201 89
imp 28202 89
imp 393 28203
imp 28204 89
imp 28205 89
all 28206
imp 28207 89
imp 28208 89
all 28209
imp 28210 89
= 752 673
imp 28212 89
all 28213
imp 28214 89
imp 28215 2585
imp 14797 206
imp 28217 89
imp 28216 28218
imp 28219 89
imp 2855 28220
imp 27940 28221
imp 1714 28222
all 28223
all 28224
all 28225
imp 28226 89
imp 207 28227
imp 28228 89
imp 28211 28229
imp 1378 9863
imp 28231 89
imp 28232 89
all 28233
imp 28234 89
imp 9869 1288
imp 1248 28236
imp 28237 89
imp 28235 28238
imp 28239 89
imp 28240 89
imp 9861 28241
imp 28242 89
imp 28243 89
imp 1349 28244
imp 28245 89
imp 28246 89
all 28247
imp 28248 89
imp 2626 28249
imp 28250 2888
imp 28251 89
imp 28252 2925
imp 28253 89
imp 28254 89
all 28255
imp 28256 89
imp 28257 89
all 28258
imp 28259 89
imp 328 28260
imp 770 28261
all 28262
all 28263
imp 28264 89
imp 766 28265
imp 28266 89
imp 28267 89
imp 393 28268
imp 28269 89
imp 28270 89
all 28271
imp 28272 89
imp 28273 89
all 28274
imp 28275 89
imp 1727 5539
imp 28277 89
imp 28278 89
all 28279
imp 28280 89
imp 5545 1433
imp 1427 28282
imp 28283 89
imp 28281 28284
imp 28285 89
imp 28286 89
imp 5537 28287
imp 28288 89
imp 28289 89
imp 1715 28290
imp 28291 89
imp 28292 89
all 28293
imp 28294 89
imp 1714 28295
imp 28296 1750
imp 28297 89
imp 28298 2982
imp 1714 28299
all 28300
all 28301
all 28302
imp 28303 89
imp 207 28304
imp 28305 89
imp 28276 28306
all 28307
spec 2993 17 5748
spec 28308 5 28309
spec 28230 1 28310
mp 2949 28311 5748
mp 2990 28196 28312
subst 1708 17 1 28313 12537
intro 28314
intro 28315
intro 28316
gen 28317
gen 28318
gen 28319
mp 3334 27912 28320
intro 28321
imp 255 3299
all 28323
all 28324
= 7 6
imp 28326 89
all 28327
imp 28328 89
= 7 183
imp 28330 89
all 28331
imp 28332 89
imp 28333 3299
spec 28324 208 5748
spec 28334 1 28335
spec 107 208 5748
mp 28329 28336 28337
gen 28338
intro 28339
all 28334
imp 28324 28341
all 28342
= 7 0
imp 28344 89
all 28345
imp 28346 89
imp 28347 3299
all 28348
ind 28324
imp 112 201
imp 397 28351
spec 22551 0 22552
spec 28352 1 28353
mp 28347 28354 5748
spec 112 1 5748
mp 112 28355 28356
mp 195 22546 28357
intro 28358
dne 28359
intro 28360
gen 28361
mp 28349 28350 28362
imp 2591 3153
imp 28364 89
imp 28365 89
all 28366
spec 3182 5 5748
mp 3094 28368 5748
= 70 127
imp 28370 89
all 28371
= 142 127
= 529 1
= 529 450
imp 27917 2074
imp 207 28376
imp 1234 28377
imp 13793 3299
spec 28379 5 5748
+ 26323 1
= 28381 261
imp 28382 89
all 28383
imp 28384 89
= 184 26323
imp 28386 89
all 28387
imp 28388 89
= 752 26702
imp 28390 89
all 28391
imp 28392 89
+ 26702 1
= 28394 5
imp 28395 89
all 28396
imp 28397 89
imp 28398 14591
imp 28393 28399
spec 26426 380 26427
spec 28400 142 28401
= 6 380
imp 15121 14591
spec 125 6 5748
spec 28404 380 28405
= 1 26323
= 26323 1
= 26323 208
spec 56 5 5748
refl 380
law 28411
subst 28409 379 5 28410 28412
subst 28408 6 15122 15144 28413
subst 28408 15122 6008 15125 28414
subst 28407 380 6008 28415 28412
subst 15121 6008 380 28416 15145
mp 28403 28406 28417
mp 28389 28402 28418
= 2028 261
imp 28420 89
all 28421
imp 28422 89
= 28381 529
imp 28424 89
all 28425
imp 28426 89
= 28394 2059
imp 28428 89
all 28429
imp 28430 89
imp 14747 28398
imp 28431 28432
+ 27090 1
= 28434 17
imp 28435 89
all 28436
imp 28437 89
= 28434 5
imp 28439 89
all 28440
imp 28441 89
imp 123 28442
imp 28438 28443
all 28444
spec 140 380 5748
spec 28445 69 28446
spec 28433 142 28447
= 25 17
imp 28449 89
all 28450
imp 28451 89
= 28394 1965
imp 28453 89
all 28454
imp 28455 89
imp 136 28456
imp 654 28457
imp 1427 28458
= 28381 1933
imp 28460 89
all 28461
imp 28462 89
imp 123 28463
imp 437 28464
imp 1248 28465
all 28466
= 28381 163
imp 28468 89
all 28469
imp 28470 89
imp 123 28471
imp 437 28472
imp 1480 28473
all 28474
all 28475
spec 1773 51 5748
spec 28476 17 28477
spec 28467 5 28478
spec 28459 5 28479
mp 1480 5748 5748
intro 28481
intro 28482
mp 1713 5748 28483
intro 28484
dne 28485
mp 1480 28480 28486
imp 5752 89
spec 20896 5 20897
mp 27883 28489 27893
= 450 0
subst 28491 0 5 6046 16651
= 1 529
subst 28493 69 142 5748 22588
subst 16793 69 0 28492 28494
mp 1509 5748 28495
intro 28496
subst 206 0 5 5748 20902
mp 1415 28497 28498
intro 28499
mp 28488 28490 28500
mp 437 28487 28501
spec 107 5 5748
mp 28452 28502 28503
mp 28427 28448 28504
= 69 142
imp 28374 14747
spec 125 69 5748
spec 28507 142 28508
mp 28506 28509 5748
mp 28423 28505 28510
mp 28385 28419 28511
mp 672 28380 28512
spec 28378 1 28513
mp 2454 28514 28497
subst 28491 0 1 22596 16651
= 1 163
refl 70
law 28518
subst 28517 70 127 5748 28519
subst 9518 70 0 28516 28520
mp 1350 5748 28521
intro 28522
mp 207 28515 28523
imp 28145 89
all 28525
imp 23655 89
all 28527
imp 28528 89
spec 1808 261 5748
spec 28529 17 28530
imp 5693 1415
imp 1586 5696
imp 28533 89
imp 28534 89
all 28535
imp 28536 89
imp 5702 1598
imp 1552 28538
imp 28539 89
imp 28537 28540
imp 28541 89
imp 28542 89
imp 28532 28543
imp 28544 89
imp 28545 89
imp 1571 28546
imp 28547 89
imp 28548 89
all 28549
imp 28550 89
imp 2635 28551
imp 28552 3948
imp 28553 89
imp 28554 89
all 28555
imp 9860 1415
imp 1057 9863
imp 28558 89
imp 28559 89
all 28560
imp 28561 89
imp 9869 1482
imp 1480 28563
imp 28564 89
imp 28562 28565
imp 28566 89
imp 28567 89
imp 28557 28568
imp 28569 89
imp 28570 89
imp 1467 28571
imp 28572 89
imp 28573 89
all 28574
imp 28575 89
imp 1693 28576
imp 28577 1697
imp 28578 89
imp 28579 89
all 28580
imp 28581 89
spec 1808 777 5748
spec 28582 127 28583
imp 2513 5696
imp 28585 89
imp 28586 89
all 28587
imp 28588 89
imp 5702 2361
imp 2261 28590
imp 28591 89
imp 28589 28592
imp 28593 89
imp 28594 89
imp 28532 28595
imp 28596 89
imp 28597 89
imp 2499 28598
imp 28599 89
imp 28600 89
all 28601
imp 28602 89
imp 2553 28603
imp 28604 2567
imp 28605 89
imp 28606 89
all 28607
spec 28582 142 28583
= 15702 9531
= 15756 18885
= 261 142
imp 28611 28612
= 13694 13
= 673 5
imp 28614 28615
all 28616
spec 46 142 5748
spec 28617 127 28618
spec 28613 17 28619
= 24890 1
imp 4750 9482
imp 28622 89
imp 28623 89
all 28624
imp 28625 89
imp 9488 2361
imp 2261 28627
imp 28628 89
imp 28626 28629
imp 28630 89
imp 28631 89
imp 9466 28632
imp 28633 89
imp 28634 89
imp 4736 28635
imp 28636 89
imp 28637 89
all 28638
imp 28639 89
imp 2553 28640
imp 28641 4769
imp 28642 89
imp 2312 2865
imp 28644 89
imp 28645 89
all 28646
imp 28647 89
imp 2871 2361
imp 2261 28649
imp 28650 89
imp 28648 28651
imp 28652 89
imp 28653 89
imp 20583 28654
imp 28655 89
imp 28656 89
imp 2280 28657
imp 28658 89
imp 28659 89
all 28660
imp 28661 89
imp 2553 28662
imp 28663 2557
imp 28664 89
* 810 680
= 28666 0
imp 28667 1415
= 64 15619
imp 28669 89
imp 2513 28670
imp 28671 89
imp 28672 89
all 28673
imp 28674 89
imp 28667 89
imp 28676 2361
imp 2261 28677
imp 28678 89
imp 28675 28679
imp 28680 89
imp 28681 89
imp 28668 28682
imp 28683 89
imp 28684 89
imp 2499 28685
imp 28686 89
imp 28687 89
all 28688
imp 28689 89
imp 2553 28690
imp 28691 2567
imp 28692 89
= 15619 0
imp 28694 1233
= 64 15663
imp 28696 89
imp 13838 28697
imp 28698 89
imp 28699 89
all 28700
imp 28701 89
imp 28694 89
imp 28703 6747
imp 6741 28704
imp 28705 89
imp 28702 28706
imp 28707 89
imp 28708 89
imp 28695 28709
imp 28710 89
imp 28711 89
imp 13824 28712
imp 28713 89
imp 28714 89
all 28715
imp 28716 89
imp 2272 28717
imp 28718 13860
imp 28719 89
imp 5693 1509
imp 14227 5696
imp 28722 89
imp 28723 89
all 28724
imp 28725 89
imp 5702 6747
imp 6741 28727
imp 28728 89
imp 28726 28729
imp 28730 89
imp 28731 89
imp 28721 28732
imp 28733 89
imp 28734 89
imp 14213 28735
imp 28736 89
imp 28737 89
all 28738
imp 28739 89
imp 2272 28740
imp 28741 14246
imp 28742 89
imp 6732 5539
imp 28744 89
imp 28745 89
all 28746
imp 28747 89
imp 5545 6747
imp 6741 28749
imp 28750 89
imp 28748 28751
imp 28752 89
imp 28753 89
imp 10004 28754
imp 28755 89
imp 28756 89
imp 6702 28757
imp 28758 89
imp 28759 89
all 28760
imp 28761 89
imp 2272 28762
imp 28763 6765
imp 28764 89
imp 28765 17249
imp 28743 28766
imp 28720 28767
= 15663 0
imp 28769 1350
= 64 15611
imp 28771 89
imp 14002 28772
imp 28773 89
imp 28774 89
all 28775
imp 28776 89
imp 28769 89
imp 28778 6850
imp 6844 28779
imp 28780 89
imp 28777 28781
imp 28782 89
imp 28783 89
imp 28770 28784
imp 28785 89
imp 28786 89
imp 13988 28787
imp 28788 89
imp 28789 89
all 28790
imp 28791 89
imp 6799 28792
imp 28793 14021
imp 28794 89
imp 13903 9863
imp 28796 89
imp 28797 89
all 28798
imp 28799 89
imp 9869 6850
imp 6844 28801
imp 28802 89
imp 28800 28803
imp 28804 89
imp 28805 89
imp 9861 28806
imp 28807 89
imp 28808 89
imp 13889 28809
imp 28810 89
imp 28811 89
all 28812
imp 28813 89
imp 6799 28814
imp 28815 13925
imp 28816 89
imp 6835 2865
imp 28818 89
imp 28819 89
all 28820
imp 28821 89
imp 2871 6850
imp 6844 28823
imp 28824 89
imp 28822 28825
imp 28826 89
imp 28827 89
imp 10957 28828
imp 28829 89
imp 28830 89
imp 6805 28831
imp 28832 89
imp 28833 89
all 28834
imp 28835 89
imp 6799 28836
imp 28837 6868
imp 28838 89
imp 28839 2530
imp 28817 28840
imp 28795 28841
all 28842
= 15611 0
imp 28844 1350
= 64 15655
imp 28846 89
imp 14319 28847
imp 28848 89
imp 28849 89
all 28850
imp 28851 89
imp 28844 89
imp 28853 7799
imp 7793 28854
imp 28855 89
imp 28852 28856
imp 28857 89
imp 28858 89
imp 28845 28859
imp 28860 89
imp 28861 89
imp 14305 28862
imp 28863 89
imp 28864 89
all 28865
imp 28866 89
imp 7748 28867
imp 28868 14338
imp 28869 89
imp 13950 9979
imp 28871 89
imp 28872 89
all 28873
imp 28874 89
imp 9985 7799
imp 7793 28876
imp 28877 89
imp 28875 28878
imp 28879 89
imp 28880 89
imp 9977 28881
imp 28882 89
imp 28883 89
imp 13936 28884
imp 28885 89
imp 28886 89
all 28887
imp 28888 89
imp 7748 28889
imp 28890 13972
imp 28891 89
imp 7784 5696
imp 28893 89
imp 28894 89
all 28895
imp 28896 89
imp 5702 7799
imp 7793 28898
imp 28899 89
imp 28897 28900
imp 28901 89
imp 28902 89
imp 28532 28903
imp 28904 89
imp 28905 89
imp 7754 28906
imp 28907 89
imp 28908 89
all 28909
imp 28910 89
imp 7748 28911
imp 28912 7817
imp 28913 89
imp 28914 2530
imp 28892 28915
imp 28870 28916
all 28917
all 28918
imp 14369 10068
imp 28920 89
imp 28921 89
all 28922
imp 28923 89
imp 10074 7975
imp 7969 28925
imp 28926 89
imp 28924 28927
imp 28928 89
imp 28929 89
imp 10051 28930
imp 28931 89
imp 28932 89
imp 14355 28933
imp 28934 89
imp 28935 89
all 28936
imp 28937 89
imp 7924 28938
imp 28939 14391
imp 28940 89
imp 14414 10097
imp 28942 89
imp 28943 89
all 28944
imp 28945 89
imp 10103 7975
imp 7969 28947
imp 28948 89
imp 28946 28949
imp 28950 89
imp 28951 89
imp 10095 28952
imp 28953 89
imp 28954 89
imp 14400 28955
imp 28956 89
imp 28957 89
all 28958
imp 28959 89
imp 7924 28960
imp 28961 14433
imp 28962 89
imp 28963 22982
imp 28941 28964
all 28965
all 28966
all 28967
imp 207 28968
imp 2871 28969
spec 23042 777 23043
spec 28970 673 28971
spec 14177 777 14182
mp 14175 28973 16318
mp 6844 5748 5748
intro 28975
intro 28976
mp 7747 5748 28977
intro 28978
dne 28979
mp 6844 28974 28980
mp 10345 10346 28981
mp 10341 28982 10616
intro 28983
mp 5545 28972 28984
= 6845 0
subst 2266 673 0 5748 25724
mul0 777
law 28988
subst 28986 0 673 28987 28989
= 1 28666
refl 16357
law 28992
subst 28991 16357 810 5748 28993
subst 12653 16357 0 28990 28994
mp 2862 5748 28995
intro 28996
mp 2645 28985 28997
spec 28919 1 28998
spec 28843 17 28999
spec 28768 127 29000
subst 13862 810 16357 28994 5748
mp 28693 29001 29002
mp 28665 29003 5748
mp 28643 29004 5748
imp 2351 9863
imp 29006 89
imp 29007 89
all 29008
imp 29009 89
imp 9869 2361
imp 2261 29011
imp 29012 89
imp 29010 29013
imp 29014 89
imp 29015 89
imp 9861 29016
imp 29017 89
imp 29018 89
imp 2337 29019
imp 29020 89
imp 29021 89
all 29022
imp 29023 89
imp 2553 29024
imp 29025 2562
imp 29026 89
imp 9976 1350
imp 20113 9979
imp 29029 89
imp 29030 89
all 29031
imp 29032 89
imp 9985 6747
imp 6741 29034
imp 29035 89
imp 29033 29036
imp 29037 89
imp 29038 89
imp 29028 29039
imp 29040 89
imp 29041 89
imp 20097 29042
imp 29043 89
imp 29044 89
all 29045
imp 29046 89
imp 2272 29047
imp 29048 21414
imp 29049 89
imp 6732 9863
imp 29051 89
imp 29052 89
all 29053
imp 29054 89
imp 9869 6747
imp 6741 29056
imp 29057 89
imp 29055 29058
imp 29059 89
imp 29060 89
imp 28557 29061
imp 29062 89
imp 29063 89
imp 6702 29064
imp 29065 89
imp 29066 89
all 29067
imp 29068 89
imp 2272 29069
imp 29070 6765
imp 29071 89
imp 29072 2074
imp 29050 29073
imp 2272 29074
imp 13903 10097
imp 29076 89
imp 29077 89
all 29078
imp 29079 89
imp 10103 6850
imp 6844 29081
imp 29082 89
imp 29080 29083
imp 29084 89
imp 29085 89
imp 10095 29086
imp 29087 89
imp 29088 89
imp 13889 29089
imp 29090 89
imp 29091 89
all 29092
imp 29093 89
imp 6799 29094
imp 29095 13925
imp 29096 89
imp 9976 1415
imp 6835 9979
imp 29099 89
imp 29100 89
all 29101
imp 29102 89
imp 9985 6850
imp 6844 29104
imp 29105 89
imp 29103 29106
imp 29107 89
imp 29108 89
imp 29098 29109
imp 29110 89
imp 29111 89
imp 6805 29112
imp 29113 89
imp 29114 89
all 29115
imp 29116 89
imp 6799 29117
imp 29118 6868
imp 29119 89
imp 29120 119
imp 29097 29121
imp 6799 29122
all 29123
= 3534 0
imp 29125 1233
= 64 3496
imp 29127 89
imp 1727 29128
imp 29129 89
imp 29130 89
all 29131
imp 29132 89
imp 29125 89
imp 29134 1433
imp 1427 29135
imp 29136 89
imp 29133 29137
imp 29138 89
imp 29139 89
imp 29126 29140
imp 29141 89
imp 29142 89
imp 1715 29143
imp 29144 89
imp 29145 89
all 29146
imp 29147 89
imp 1714 29148
imp 29149 1750
imp 29150 89
imp 10094 1415
imp 1224 10097
imp 29153 89
imp 29154 89
all 29155
imp 29156 89
imp 10103 1433
imp 1427 29158
imp 29159 89
imp 29157 29160
imp 29161 89
imp 29162 89
imp 29152 29163
imp 29164 89
imp 29165 89
imp 1416 29166
imp 29167 89
imp 29168 89
all 29169
imp 29170 89
imp 1714 29171
imp 29172 2853
imp 29173 89
imp 29174 119
imp 29151 29175
imp 1714 29176
all 29177
all 29178
spec 29179 261 5748
spec 29124 5 29180
spec 29075 1 29181
mp 2553 29182 5748
mp 29027 29183 5748
mp 28606 29184 5748
subst 2074 1 9531 29005 29185
imp 5536 2273
imp 22637 5539
imp 29188 89
imp 29189 89
all 29190
imp 29191 89
imp 5545 2361
imp 2261 29193
imp 29194 89
imp 29192 29195
imp 29196 89
imp 29197 89
imp 29187 29198
imp 29199 89
imp 29200 89
imp 22622 29201
imp 29202 89
imp 29203 89
all 29204
imp 29205 89
imp 2553 29206
imp 29207 22656
imp 29208 89
= 4821 0
imp 29210 1233
= 64 4367
imp 29212 89
imp 2351 29213
imp 29214 89
imp 29215 89
all 29216
imp 29217 89
imp 29210 89
imp 29219 2361
imp 2261 29220
imp 29221 89
imp 29218 29222
imp 29223 89
imp 29224 89
imp 29211 29225
imp 29226 89
imp 29227 89
imp 2337 29228
imp 29229 89
imp 29230 89
all 29231
imp 29232 89
imp 2553 29233
imp 29234 2562
imp 29235 89
= 4367 0
imp 29237 1350
= 64 16663
imp 29239 89
imp 20113 29240
imp 29241 89
imp 29242 89
all 29243
imp 29244 89
imp 29237 89
imp 29246 6747
imp 6741 29247
imp 29248 89
imp 29245 29249
imp 29250 89
imp 29251 89
imp 29238 29252
imp 29253 89
imp 29254 89
imp 20097 29255
imp 29256 89
imp 29257 89
all 29258
imp 29259 89
imp 2272 29260
imp 29261 21414
imp 29262 89
imp 6732 2865
imp 29264 89
imp 29265 89
all 29266
imp 29267 89
imp 2871 6747
imp 6741 29269
imp 29270 89
imp 29268 29271
imp 29272 89
imp 29273 89
imp 10957 29274
imp 29275 89
imp 29276 89
imp 6702 29277
imp 29278 89
imp 29279 89
all 29280
imp 29281 89
imp 2272 29282
imp 29283 6765
imp 29284 89
= 17 128
imp 29285 29286
imp 28743 29287
imp 29263 29288
= 16663 0
imp 29290 1509
= 64 16804
imp 29292 89
imp 15718 29293
imp 29294 89
imp 29295 89
all 29296
imp 29297 89
imp 29290 89
imp 29299 6850
imp 6844 29300
imp 29301 89
imp 29298 29302
imp 29303 89
imp 29304 89
imp 29291 29305
imp 29306 89
imp 29307 89
imp 15704 29308
imp 29309 89
imp 29310 89
all 29311
imp 29312 89
imp 6799 29313
imp 29314 15737
imp 29315 89
imp 6835 5696
imp 29317 89
imp 29318 89
all 29319
imp 29320 89
imp 5702 6850
imp 6844 29322
imp 29323 89
imp 29321 29324
imp 29325 89
imp 29326 89
imp 28532 29327
imp 29328 89
imp 29329 89
imp 6805 29330
imp 29331 89
imp 29332 89
all 29333
imp 29334 89
imp 6799 29335
imp 29336 6868
imp 29337 89
= 127 8
imp 29338 29339
imp 28817 29340
imp 29316 29341
all 29342
= 16804 0
imp 29344 1350
= 64 16845
imp 29346 89
imp 14319 29347
imp 29348 89
imp 29349 89
all 29350
imp 29351 89
imp 29344 89
imp 29353 7799
imp 7793 29354
imp 29355 89
imp 29352 29356
imp 29357 89
imp 29358 89
imp 29345 29359
imp 29360 89
imp 29361 89
imp 14305 29362
imp 29363 89
imp 29364 89
all 29365
imp 29366 89
imp 7748 29367
imp 29368 14338
imp 29369 89
imp 7784 9863
imp 29371 89
imp 29372 89
all 29373
imp 29374 89
imp 9869 7799
imp 7793 29376
imp 29377 89
imp 29375 29378
imp 29379 89
imp 29380 89
imp 28557 29381
imp 29382 89
imp 29383 89
imp 7754 29384
imp 29385 89
imp 29386 89
all 29387
imp 29388 89
imp 7748 29389
imp 29390 7817
imp 29391 89
imp 29392 2530
imp 28892 29393
imp 29370 29394
all 29395
all 29396
spec 28970 680 28971
mp 5545 29398 28984
subst 6793 680 0 5748 18641
subst 28986 0 680 29400 28989
= 1 4821
refl 4376
law 29403
subst 29402 4376 1249 5748 29404
subst 12300 4376 0 29401 29405
mp 5693 5748 29406
intro 29407
mp 9488 29399 29408
spec 29397 5 29409
spec 29343 17 29410
spec 29289 142 29411
subst 21416 1249 4376 29405 5748
mp 29236 29412 29413
mp 28665 29414 5748
mp 29209 29415 5748
subst 1687 5 15702 29416 6045
subst 28621 5 9531 29186 29417
mp 28610 28620 29418
mp 28373 5748 29419
intro 29420
gen 29421
mp 28608 28609 29422
intro 29423
dne 29424
mp 21633 5748 29425
intro 29426
gen 29427
mp 28556 28584 29428
intro 29429
dne 29430
mp 37 5748 29431
intro 29432
gen 29433
mp 28526 28531 29434
intro 29435
dne 29436
intro 29437
intro 29438
intro 29439
gen 29440
gen 29441
gen 29442
mp 3295 28524 29443
subst 28375 5 1 29444 22588
subst 28374 70 127 5748 29445
subst 16793 69 127 29446 28494
mp 28373 5748 29447
intro 29448
gen 29449
mp 28372 5748 29450
intro 29451
dne 29452
mp 21633 5748 29453
intro 29454
gen 29455
mp 591 5748 29456
intro 29457
dne 29458
intro 29459
imp 5612 89
all 29461
spec 8235 1 8236
imp 28372 89
imp 2855 89
all 29465
spec 8235 5 8236
imp 27994 441
all 29468
imp 5687 441
all 29470
imp 29471 548
spec 3187 127 5748
spec 29472 17 29473
imp 1378 2479
imp 29475 89
imp 29476 89
all 29477
imp 29478 89
imp 29479 2770
imp 29480 89
imp 29481 89
imp 2477 29482
imp 29483 89
imp 29484 89
imp 1349 29485
imp 29486 89
imp 29487 89
all 29488
imp 29489 89
imp 2626 29490
imp 29491 2888
imp 29492 89
imp 28043 2074
imp 2665 29494
imp 2351 9482
imp 29496 89
imp 29497 89
all 29498
imp 29499 89
imp 29500 28629
imp 29501 89
imp 29502 89
imp 27918 29503
imp 29504 89
imp 29505 89
imp 2337 29506
imp 29507 89
imp 29508 89
all 29509
imp 29510 89
imp 2553 29511
imp 29512 2562
imp 29513 89
imp 2513 9482
imp 29515 89
imp 29516 89
all 29517
imp 29518 89
imp 29519 28629
imp 29520 89
imp 29521 89
imp 9888 29522
imp 29523 89
imp 29524 89
imp 2499 29525
imp 29526 89
imp 29527 89
all 29528
imp 29529 89
imp 2553 29530
imp 29531 2567
imp 29532 89
imp 29533 119
imp 29514 29534
all 29535
imp 1224 5539
imp 29537 89
imp 29538 89
all 29539
imp 29540 89
imp 29541 28284
imp 29542 89
imp 29543 89
imp 10004 29544
imp 29545 89
imp 29546 89
imp 1416 29547
imp 29548 89
imp 29549 89
all 29550
imp 29551 89
imp 1714 29552
imp 29553 2853
imp 29554 89
imp 29555 119
imp 28298 29556
all 29557
all 29558
spec 2860 142 5748
spec 29559 127 29560
spec 29536 5 29561
spec 29495 1 29562
mp 29493 29563 5748
mp 27994 29564 5748
imp 1323 2639
imp 29566 89
imp 29567 89
all 29568
imp 29569 89
imp 2645 1288
imp 1248 29571
imp 29572 89
imp 29570 29573
imp 29574 89
imp 29575 89
imp 2637 29576
imp 29577 89
imp 29578 89
imp 2762 29579
imp 29580 89
imp 29581 89
all 29582
imp 29583 89
imp 2626 29584
imp 29585 2784
imp 29586 89
imp 4205 9482
imp 29588 89
imp 29589 89
all 29590
imp 29591 89
imp 9488 1598
imp 1552 29593
imp 29594 89
imp 29592 29595
imp 29596 89
imp 29597 89
imp 9466 29598
imp 29599 89
imp 29600 89
imp 4190 29601
imp 29602 89
imp 29603 89
all 29604
imp 29605 89
imp 2635 29606
imp 29607 4227
imp 29608 89
imp 28043 13874
imp 29609 29610
imp 2635 29611
imp 2351 5539
imp 29613 89
imp 29614 89
all 29615
imp 29616 89
imp 29617 29195
imp 29618 89
imp 29619 89
imp 5537 29620
imp 29621 89
imp 29622 89
imp 2337 29623
imp 29624 89
imp 29625 89
all 29626
imp 29627 89
imp 2553 29628
imp 29629 2562
imp 29630 89
imp 29631 29534
imp 2553 29632
all 29633
imp 28074 29556
imp 1714 29635
all 29636
all 29637
spec 29638 127 5748
spec 29634 17 29639
spec 29612 5 29640
mp 2626 29641 5748
mp 29587 29642 5748
mp 29493 29643 5748
imp 1586 9482
imp 29645 89
imp 29646 89
all 29647
imp 29648 89
imp 29649 29595
imp 29650 89
imp 29651 89
imp 9888 29652
imp 29653 89
imp 29654 89
imp 1571 29655
imp 29656 89
imp 29657 89
all 29658
imp 29659 89
imp 2635 29660
imp 29661 3948
imp 29662 89
imp 29663 441
= 1428 673
imp 29665 89
all 29666
imp 29667 89
imp 23655 441
all 29669
imp 2546 29670
imp 2645 29671
imp 2591 29672
spec 3267 261 5748
spec 29673 127 29674
mp 2626 29675 5748
mp 2274 29676 5748
mp 29668 29677 5748
spec 29664 17 29678
mp 29587 29679 5748
subst 441 17 5 29644 29680
subst 441 5 1 29565 29681
intro 29682
gen 29683
mp 29469 29474 29684
mp 2163 5748 29685
intro 29686
gen 29687
mp 29466 29467 29688
intro 29689
dne 29690
mp 29464 5748 29691
intro 29692
gen 29693
mp 29462 29463 29694
intro 29695
dne 29696
mp 480 29460 29697
intro 29698
mp 592 5748 5748
intro 29700
intro 29701
mp 28364 5748 29702
intro 29703
dne 29704
mp 592 29699 29705
intro 29706
mp 2591 5748 5748
intro 29708
intro 29709
mp 28364 5748 29710
intro 29711
dne 29712
mp 2591 29707 29713
intro 29714
mp 28365 29715 5748
mp 37 5748 29716
intro 29717
gen 29718
mp 28367 28369 29719
intro 29720
dne 29721
mp 119 5748 29722
intro 29723
spec 3182 1 5748
mp 1686 29725 5748
imp 548 29471
imp 1553 29727
imp 2591 29728
spec 3267 127 5748
spec 29729 17 29730
mp 1714 29731 5748
mp 1387 29732 5748
mp 2163 29733 5748
spec 29468 1 29734
mp 2855 29735 5748
mp 441 22594 29736
imp 27994 2074
imp 29587 29738
imp 2626 29739
imp 4877 9482
imp 29741 89
imp 29742 89
all 29743
imp 29744 89
imp 29745 29595
imp 29746 89
imp 29747 89
imp 27918 29748
imp 29749 89
imp 29750 89
imp 4863 29751
imp 29752 89
imp 29753 89
all 29754
imp 29755 89
imp 2635 29756
imp 29757 4896
imp 29758 89
imp 28043 119
imp 29759 29760
imp 2635 29761
all 29762
imp 28093 119
imp 28298 29764
imp 1714 29765
all 29766
all 29767
spec 29768 17 5748
spec 29763 5 29769
spec 29740 1 29770
mp 1714 29771 5748
mp 3290 29772 5748
mp 2855 29773 5748
imp 1655 1233
imp 1727 1658
imp 29776 89
imp 29777 89
all 29778
imp 29779 89
imp 1664 1433
imp 1427 29781
imp 29782 89
imp 29780 29783
imp 29784 89
imp 29785 89
imp 29775 29786
imp 29787 89
imp 29788 89
imp 1715 29789
imp 29790 89
imp 29791 89
all 29792
imp 29793 89
imp 1714 29794
imp 29795 1750
imp 29796 89
imp 1279 1658
imp 29798 89
imp 29799 89
all 29800
imp 29801 89
imp 1664 1288
imp 1248 29803
imp 29804 89
imp 29802 29805
imp 29806 89
imp 29807 89
imp 1656 29808
imp 29809 89
imp 29810 89
imp 2677 29811
imp 29812 89
imp 29813 89
all 29814
imp 29815 89
imp 2626 29816
imp 29817 2700
imp 29818 89
imp 29819 206
spec 1701 17 5748
spec 29820 5 29821
subst 4128 142 51 5748 5748
mp 29797 29822 29823
subst 1687 5 0 29824 6045
subst 5753 5 1 29774 29825
mp 5753 29737 29826
mp 89 5748 29827
intro 29828
gen 29829
mp 29466 29467 29830
intro 29831
dne 29832
mp 89 5748 29833
intro 29834
gen 29835
mp 29462 29463 29836
intro 29837
dne 29838
intro 29839
mp 480 5748 5748
intro 29841
intro 29842
mp 3177 5748 29843
intro 29844
dne 29845
mp 480 29840 29846
intro 29847
mp 3177 5748 29710
intro 29849
dne 29850
mp 2591 29848 29851
intro 29852
mp 3178 29853 5748
mp 89 5748 29854
intro 29855
gen 29856
mp 3180 29726 29857
intro 29858
dne 29859
intro 29860
dne 29861
subst 2585 1 51 29862 6191
subst 2074 51 1 29863 5748
mp 119 5748 29864
intro 29865
mp 3094 29724 29866
intro 29867
dne 29868
intro 29869
intro 29870
intro 29871
gen 29872
intro 29873
imp 2027 3299
spec 29875 1 5748
imp 136 201
imp 827 29877
spec 22551 5 22552
spec 29878 17 29879
mp 255 29880 5748
spec 27412 17 27413
mp 286 29882 5748
mp 555 29881 29883
mp 599 29876 29884
intro 29885
gen 29886
mp 28324 29874 29887
intro 29888
gen 29889
intro 29890
gen 29891
mp 28343 28363 29892
mp 28325 28340 29893
mp 3300 28322 29894
intro 29895
imp 3186 89
imp 3264 29897
spec 3262 1 5748
spec 3261 5 29899
mp 2591 29900 5748
mp 2454 29901 5748
mp 3264 5748 5748
intro 29903
intro 29904
mp 29898 29902 29905
intro 29906
dne 29907
mp 480 29908 5748
intro 29909
intro 29910
intro 29911
gen 29912
gen 29913
mp 3268 29896 29914
intro 29915
imp 3218 860
all 29917
all 29918
imp 29919 3237
imp 29920 89
imp 29921 89
imp 393 29922
imp 29923 89
imp 29924 89
all 29925
imp 29926 89
imp 29927 89
all 29928
imp 29929 89
imp 29930 480
all 29931
imp 29932 3254
imp 3254 29932
imp 29934 89
imp 29933 29935
imp 19746 3237
imp 29937 89
imp 29938 89
imp 393 29939
imp 29940 89
imp 29941 89
all 29942
imp 29943 89
imp 29944 89
all 29945
imp 29946 89
imp 29947 480
all 29948
imp 2702 441
all 29950
imp 29949 29951
imp 29951 29949
imp 29953 89
imp 29952 29954
imp 29955 89
imp 207 29956
imp 1714 29957
imp 1224 480
all 29959
imp 3950 136
all 29961
imp 29960 29962
imp 29962 29960
imp 29964 89
imp 29963 29965
imp 29966 89
imp 207 29967
imp 2626 29968
all 29969
spec 3213 5 5748
spec 29970 51 29971
spec 29958 1 29972
mp 1693 29973 5748
mp 207 29974 5748
mp 29933 5748 5748
intro 29976
intro 29977
mp 29936 29975 29978
intro 29979
dne 29980
imp 29919 19891
imp 29982 89
imp 29983 89
imp 393 29984
imp 29985 89
imp 29986 89
all 29987
imp 29988 89
imp 29989 89
all 29990
imp 29991 89
= 260 3223
imp 29993 89
all 29994
imp 29995 89
+ 3228 142
= 17 29997
imp 29998 89
all 29999
imp 30000 89
imp 30001 89
imp 29996 30002
imp 30003 89
imp 30004 89
imp 19746 30005
imp 30006 89
imp 30007 89
imp 393 30008
imp 30009 89
imp 30010 89
all 30011
imp 30012 89
imp 30013 89
all 30014
imp 30015 89
imp 29947 119
imp 30016 30017
imp 19773 30005
imp 30019 89
imp 30020 89
imp 393 30021
imp 30022 89
imp 30023 89
all 30024
imp 30025 89
imp 30026 89
all 30027
imp 30028 89
imp 19773 3237
imp 30030 89
imp 30031 89
imp 393 30032
imp 30033 89
imp 30034 89
all 30035
imp 30036 89
imp 30037 89
all 30038
imp 30039 89
imp 30040 119
imp 30029 30041
all 30042
imp 1268 1082
imp 30044 89
imp 30045 89
imp 393 30046
imp 30047 89
imp 30048 89
all 30049
imp 30050 89
imp 30051 89
all 30052
imp 30053 89
imp 1279 119
imp 30054 30055
all 30056
all 30057
spec 1098 17 5748
spec 30058 51 30059
spec 30043 1 30060
spec 30018 17 30061
mp 29930 30062 5748
spec 3248 17 5748
mp 29992 30063 30064
subst 2585 1 17 30065 6191
subst 592 17 1 30066 5748
intro 30067
gen 30068
mp 29932 29981 30069
intro 30070
mp 3255 5748 30071
imp 3218 952
all 30073
all 30074
imp 30075 30005
imp 30076 89
imp 30077 89
imp 393 30078
imp 30079 89
imp 30080 89
all 30081
imp 30082 89
imp 30083 89
all 30084
imp 30085 89
mp 29934 5748 5748
intro 30087
intro 30088
mp 29936 29975 30089
intro 30090
dne 30091
mp 3254 30092 5748
spec 29931 5 30093
spec 3248 5 5748
mp 30086 30094 30095
intro 30096
mp 3256 30072 30097
intro 30098
intro 30099
intro 30100
gen 30101
gen 30102
mp 3263 29916 30103
intro 30104
imp 30075 3237
imp 30106 89
imp 30107 89
imp 393 30108
imp 30109 89
imp 30110 89
all 30111
imp 30112 89
imp 30113 89
all 30114
imp 30115 89
= 20921 3223
imp 30117 89
all 30118
imp 30119 89
+ 3228 13734
= 17 30121
imp 30122 89
all 30123
imp 30124 89
imp 30125 89
imp 30120 30126
imp 30127 89
imp 30128 89
imp 30075 30129
imp 30130 89
imp 30131 89
imp 393 30132
imp 30133 89
imp 30134 89
all 30135
imp 30136 89
imp 30137 89
all 30138
imp 30139 89
imp 979 30140
spec 917 1 5748
spec 916 0 30142
spec 30141 51 30143
spec 432 1 5748
mp 432 30144 30145
subst 30116 55 1 24939 30146
gen 30147
mp 3249 30105 30148
intro 30149
imp 6585 722
spec 30151 1 5748
mp 2697 5748 5748
intro 30153
intro 30154
mp 2701 5748 30155
intro 30156
dne 30157
mp 2626 30158 5748
mp 2696 30152 30159
intro 30160
gen 30161
intro 30162
imp 1727 480
all 30164
imp 3945 722
all 30166
imp 30165 30167
imp 30167 30165
imp 30169 89
imp 30168 30170
imp 30171 89
imp 207 30172
imp 1427 30173
imp 1279 480
all 30175
imp 5364 136
all 30177
imp 30176 30178
imp 30178 30176
imp 30180 89
imp 30179 30181
imp 30182 89
imp 207 30183
imp 1248 30184
all 30185
spec 3201 17 5748
spec 30186 5 30187
spec 30174 1 30188
mp 1480 30189 28486
mp 207 30190 5748
mp 3193 5748 5748
intro 30192
intro 30193
mp 3196 30191 30194
intro 30195
dne 30196
mp 3190 30197 5748
mp 3192 30163 30198
intro 30199
mp 3205 5748 30200
mp 3194 5748 5748
intro 30202
intro 30203
mp 3196 30191 30204
intro 30205
dne 30206
imp 6588 89
all 30208
imp 29462 89
spec 1808 5 5748
spec 30210 127 30211
imp 4877 1782
imp 30213 89
imp 30214 89
all 30215
imp 30216 89
imp 30217 6574
imp 30218 89
imp 30219 89
imp 1351 30220
imp 30221 89
imp 30222 89
imp 4863 30223
imp 30224 89
imp 30225 89
all 30226
imp 30227 89
imp 2372 89
all 30229
imp 30230 89
imp 2529 119
imp 30231 30232
imp 13838 2479
imp 30234 89
imp 30235 89
all 30236
imp 30237 89
imp 2274 6747
imp 6741 30239
imp 30240 89
imp 30238 30241
imp 30242 89
imp 30243 89
imp 2477 30244
imp 30245 89
imp 30246 89
imp 13824 30247
imp 30248 89
imp 30249 89
all 30250
imp 30251 89
imp 6732 2479
imp 30253 89
imp 30254 89
all 30255
imp 30256 89
imp 30257 30241
imp 30258 89
imp 30259 89
imp 3301 30260
imp 30261 89
imp 30262 89
imp 6702 30263
imp 30264 89
imp 30265 89
all 30266
imp 30267 89
imp 30268 119
imp 30252 30269
all 30270
imp 13903 1782
imp 30272 89
imp 30273 89
all 30274
imp 30275 89
imp 1387 6850
imp 6844 30277
imp 30278 89
imp 30276 30279
imp 30280 89
imp 30281 89
imp 1351 30282
imp 30283 89
imp 30284 89
imp 13889 30285
imp 30286 89
imp 30287 89
all 30288
imp 30289 89
imp 6835 1782
imp 30291 89
imp 30292 89
all 30293
imp 30294 89
imp 30295 30279
imp 30296 89
imp 30297 89
imp 1780 30298
imp 30299 89
imp 30300 89
imp 6805 30301
imp 30302 89
imp 30303 89
all 30304
imp 30305 89
imp 30306 119
imp 30290 30307
all 30308
all 30309
spec 2833 142 5748
spec 30310 17 30311
spec 30271 1 30312
spec 30233 5 30313
mp 6586 5748 5748
intro 30315
intro 30316
mp 6587 5748 30317
intro 30318
dne 30319
mp 2635 30320 5748
mp 6585 30314 30321
mp 30228 30322 5748
imp 2569 6635
spec 30324 1 5748
mp 6588 30325 5748
subst 6635 1 5 30323 30326
mp 1329 5748 30327
intro 30328
gen 30329
mp 30209 30212 30330
intro 30331
dne 30332
intro 30333
gen 30334
mp 3192 30207 30335
intro 30336
mp 3206 30201 30337
intro 30338
intro 30339
intro 30340
gen 30341
gen 30342
gen 30343
mp 3214 30150 30344
intro 30345
imp 4877 1781
all 30347
imp 4205 548
all 30349
imp 30350 2977
imp 2977 30350
imp 30352 89
imp 30351 30353
imp 30354 89
imp 1598 30355
imp 30348 30356
imp 1387 30357
imp 1552 30358
imp 2513 1587
all 30360
imp 22637 2167
all 30362
imp 30363 7518
imp 7518 30363
imp 30365 89
imp 30364 30366
imp 30367 89
imp 2361 30368
imp 30361 30369
imp 1553 30370
imp 2261 30371
all 30372
imp 6732 1280
all 30374
imp 3841 6718
all 30376
all 30377
imp 30378 10822
imp 30379 89
imp 30380 89
imp 393 30381
imp 30382 89
imp 30383 89
all 30384
imp 30385 89
imp 30386 89
all 30387
imp 30388 89
imp 30389 658
all 30390
imp 30391 8145
imp 8145 30391
imp 30393 89
imp 30392 30394
imp 30395 89
imp 6747 30396
imp 30375 30397
imp 1234 30398
imp 6741 30399
all 30400
all 30401
imp 6835 1280
all 30403
imp 14002 658
all 30405
imp 30406 1329
imp 1329 30406
imp 30408 89
imp 30407 30409
imp 30410 89
imp 6850 30411
imp 30404 30412
imp 1234 30413
imp 6844 30414
all 30415
all 30416
all 30417
spec 1342 142 5748
spec 30418 127 30419
spec 30402 17 30420
spec 30373 5 30421
spec 30359 1 30422
mp 1248 30423 5748
mp 1234 30424 5748
imp 30225 30348
imp 2526 30361
all 30427
imp 6758 30375
all 30429
all 30430
spec 1449 142 5748
spec 30431 17 30432
spec 30428 5 30433
spec 30426 1 30434
mp 2693 30435 5748
mp 1282 30425 30436
imp 30225 6573
imp 2526 2363
all 30439
imp 6758 6749
all 30441
all 30442
spec 1454 142 5748
spec 30443 17 30444
spec 30440 5 30445
spec 30438 1 30446
mp 2693 30447 5748
mp 1248 30448 5748
mp 1234 30449 5748
mp 1288 30437 30450
mp 1330 5748 5748
intro 30452
intro 30453
mp 1333 30451 30454
intro 30455
dne 30456
mp 1325 30457 5748
mp 1329 5748 30458
intro 30459
gen 30460
mp 2695 5748 30461
intro 30462
dne 30463
intro 30464
gen 30465
intro 30466
mp 3193 5748 30467
imp 2696 89
all 30469
imp 3945 89
all 30471
imp 30472 89
spec 1778 17 5748
spec 30473 1 30474
imp 1727 592
all 30476
mp 1331 5748 5748
intro 30478
intro 30479
mp 1333 30451 30480
intro 30481
dne 30482
imp 2529 6635
spec 30484 5 5748
spec 30226 1 5748
mp 2693 30486 5748
intro 30487
mp 30228 30485 30488
mp 1329 30483 30489
mp 1325 5748 30490
intro 30491
gen 30492
mp 2695 5748 30493
intro 30494
dne 30495
mp 30477 5748 30496
intro 30497
gen 30498
mp 30470 30475 30499
intro 30500
dne 30501
intro 30502
mp 3194 30468 30503
intro 30504
intro 30505
intro 30506
gen 30507
gen 30508
gen 30509
mp 3202 30346 30510
intro 30511
spec 30210 1 30211
imp 2855 441
spec 30514 1 5748
mp 1804 30515 5748
mp 441 22594 30516
imp 29464 89
imp 658 89
all 3324
imp 30519 30520
spec 2600 17 5748
spec 30521 5 30522
mp 30518 30523 5748
spec 6264 1 30524
mp 1804 30525 5748
subst 2585 1 0 30526 6191
mp 5753 30517 30527
mp 89 5748 30528
intro 30529
gen 30530
mp 1806 30513 30531
intro 30532
dne 30533
intro 30534
dne 30535
intro 30536
gen 30537
gen 30538
mp 3188 30512 30539
intro 30540
imp 255 3182
all 30542
all 30543
imp 28333 3182
spec 30543 208 5748
spec 30545 1 30546
mp 28329 30547 28337
gen 30548
intro 30549
all 30545
imp 30543 30551
all 30552
imp 28347 3182
all 30554
ind 30543
mp 30555 30556 28362
spec 3022 1 5748
= 51 1
imp 30559 89
imp 30560 2584
imp 441 30561
spec 225 51 5748
spec 30562 1 30563
spec 20896 1 20897
mp 112 30565 28356
subst 206 0 1 5748 20902
mp 206 5748 30567
intro 30568
mp 5754 30566 30569
mp 441 30564 30570
refl 51
law 30572
subst 980 51 1 5748 30573
mp 980 5748 30574
intro 30575
mp 30560 30571 30576
mp 2584 30558 30577
mp 2592 30578 5748
imp 28367 89
imp 599 3182
spec 30581 1 5748
mp 255 30582 5748
imp 2584 30560
spec 204 51 5748
spec 30584 1 30585
mp 2584 30586 5748
subst 2585 1 51 5748 6191
mp 30559 30587 30588
intro 30589
mp 1686 30583 30590
imp 2591 30519
imp 30592 89
imp 30593 89
all 30594
imp 30595 89
spec 30594 1 5748
imp 931 927
imp 29464 30598
spec 935 1 5748
spec 934 5 30600
spec 30599 17 30601
mp 480 30602 5748
mp 29464 30603 5748
mp 592 29708 30604
intro 30605
mp 28365 30597 30606
intro 30607
intro 30608
mp 480 30609 29846
intro 30610
mp 2591 30611 29851
intro 30612
mp 3178 30613 5748
mp 30596 5748 30614
intro 30615
gen 30616
mp 3180 30591 30617
intro 30618
dne 30619
intro 30620
mp 255 5748 5748
intro 30622
intro 30623
mp 3013 5748 30624
intro 30625
dne 30626
mp 255 30621 30627
intro 30628
mp 2584 5748 5748
intro 30630
intro 30631
mp 3013 5748 30632
intro 30633
dne 30634
mp 2584 30629 30635
intro 30636
mp 3014 5748 5748
intro 30638
intro 30639
mp 3016 5748 30640
intro 30641
dne 30642
mp 3014 30637 30643
intro 30644
mp 3016 5748 29843
intro 30646
dne 30647
mp 480 30645 30648
intro 30649
mp 3017 30650 5748
mp 30580 5748 30651
intro 30652
gen 30653
mp 3019 30579 30654
intro 30655
dne 30656
mp 3181 5748 30657
intro 30658
imp 92 89
imp 2591 30660
imp 30661 89
spec 3179 1 5748
spec 92 1 5748
mp 92 29708 30664
intro 30665
mp 30662 30663 30666
intro 30667
mp 3181 5748 30668
intro 30669
mp 2592 30659 30670
intro 30671
dne 30672
mp 3181 5748 30673
intro 30674
* 377 1
= 30676 5
imp 30677 89
all 30678
imp 30679 89
imp 30680 89
imp 3176 30681
imp 30682 89
spec 3179 377 5748
mp 3176 5748 5748
spec 102 377 5748
subst 30680 0 1 22596 30686
mp 30680 30685 30687
intro 30688
mp 30683 30684 30689
intro 30690
mp 3181 5748 30691
intro 30692
mp 207 30675 30693
intro 30694
dne 30695
intro 30696
intro 30697
imp 2027 3182
spec 30699 1 5748
mp 599 30700 29884
intro 30701
gen 30702
mp 30543 30698 30703
intro 30704
gen 30705
intro 30706
gen 30707
mp 30553 30557 30708
mp 30544 30550 30709
mp 3183 30541 30710
intro 30711
= 8 51
imp 30713 89
all 30714
imp 30715 89
imp 3169 89
imp 30716 30717
imp 2584 30718
all 30719
* 377 377
= 5421 30721
imp 30722 89
all 30723
imp 30724 89
= 5421 3044
imp 30726 89
all 30727
imp 30728 89
imp 219 30717
imp 2584 30730
all 30731
imp 30732 3176
imp 30729 30733
imp 3165 30734
spec 3160 377 5748
spec 30735 51 30736
= 27827 377
spec 3163 0 5748
refl 377
law 30740
subst 3170 377 5983 6033 30741
subst 27830 5983 377 30742 27843
mp 30738 30739 30743
intro 30744
mp 3165 30737 30745
+ 5257 51
= 30747 30721
spec 30723 51 5748
= 30747 1
= 1 30721
= 30721 1
* 5983 377
= 30753 6005
refl 30753
law 30755
subst 30754 377 5983 6033 30756
= 30721 7134
refl 30721
law 30759
subst 30758 377 5983 6033 30760
subst 30752 30753 7090 30757 30761
subst 30752 7090 6956 7112 30762
subst 30751 30721 6956 30763 30760
+ 6955 51
= 30765 1
+ 51 7050
= 30767 246
refl 30767
law 30769
subst 30768 7050 6955 7051 30770
spec 6983 51 6984
subst 30766 30767 6956 30771 30772
= 30747 4689
refl 30747
law 30775
subst 30774 5257 6955 7074 30776
subst 30750 30765 6956 30773 30777
subst 30750 6956 30721 30764 30778
mp 30748 30749 30779
intro 30780
mp 30725 30746 30781
spec 20844 1 20845
spec 20843 51 30783
mp 2584 30784 5748
mp 30716 30785 5748
mp 20838 20839 30786
intro 30787
intro 30788
intro 30789
gen 30790
mp 30720 30782 30791
mp 3176 30712 30792
intro 30793
= 3050 142
imp 30795 89
all 30796
imp 30797 89
= 260 3044
imp 30799 89
all 30800
imp 30801 89
imp 30802 89
imp 30798 30803
imp 30804 89
imp 30805 123
all 30806
imp 30807 3153
imp 2584 30808
all 30809
imp 30810 89
imp 1685 30811
imp 30812 89
imp 1693 30813
imp 30813 1693
imp 30815 89
imp 30814 30816
spec 3151 5 5748
mp 30815 5748 5748
intro 30819
intro 30820
mp 30817 30818 30821
intro 30822
dne 30823
imp 476 30519
imp 2584 30825
spec 30826 1 5748
mp 2584 30827 5748
imp 30805 89
all 30829
spec 3091 17 5748
* 282 282
+ 30832 1
= 30833 142
imp 30834 89
all 30835
imp 30836 89
= 260 30832
imp 30838 89
all 30839
imp 30840 89
* 259 259
= 3504 30842
imp 30843 89
all 30844
imp 30845 89
+ 30842 1
= 30847 5
imp 30848 89
all 30849
imp 30850 89
imp 30851 6066
imp 30846 30852
* 183 183
spec 14863 30854 14864
spec 30853 127 30855
mp 30841 30856 5748
= 30833 520
imp 30858 89
all 30859
imp 30860 89
= 30847 3118
imp 30862 89
all 30863
imp 30864 89
= 3119 5
imp 30866 89
all 30867
imp 30868 89
imp 30869 30851
imp 30865 30870
* 262 262
+ 30872 1
= 30873 17
imp 30874 89
all 30875
imp 30876 89
= 30873 5
imp 30878 89
all 30879
imp 30880 89
imp 123 30881
imp 30877 30882
all 30883
* 1 1
spec 140 30854 5748
spec 30884 30885 30886
spec 30871 127 30887
= 30847 69
imp 30889 89
all 30890
imp 30891 89
imp 5443 30892
imp 5504 30893
= 3504 127
imp 30895 89
all 30896
imp 30897 89
+ 25308 1
= 30899 163
imp 30900 89
all 30901
imp 30902 89
imp 123 30903
imp 30898 30904
all 30905
= 5618 127
imp 30907 89
all 30908
imp 30909 89
* 876 17
+ 30911 1
= 30912 163
imp 30913 89
all 30914
imp 30915 89
imp 123 30916
imp 30910 30917
all 30918
all 30919
spec 172 183 5748
spec 30920 1 30921
spec 30906 183 30922
spec 30894 1 30923
imp 136 5443
imp 1761 30925
spec 14620 5 14622
spec 30926 1 30927
mp 3703 30928 5748
= 3050 261
imp 30930 89
all 30931
imp 30932 89
= 3504 3044
imp 30934 89
all 30935
imp 30936 89
imp 30937 89
imp 30933 30938
imp 30939 89
imp 30940 136
spec 30941 1 5748
mp 30805 30942 5748
mp 123 30929 30943
mp 14591 30924 30944
mp 14591 30945 30944
mp 30861 30888 30946
mp 30798 5748 5748
intro 30948
intro 30949
mp 30804 5748 30950
intro 30951
dne 30952
mp 30798 30947 30953
mp 30837 30857 30954
mp 14849 14850 30955
mp 89 5748 30956
intro 30957
gen 30958
mp 30830 30831 30959
intro 30960
dne 30961
intro 30962
mp 3038 14595 30963
mp 219 30828 30964
mp 592 30965 5748
intro 30966
intro 30967
intro 30968
gen 30969
mp 30810 24320 30970
intro 30971
mp 30813 30824 30972
intro 30973
intro 30974
intro 30975
gen 30976
gen 30977
mp 3161 30794 30978
intro 30979
mp 2590 5748 30632
intro 30981
dne 30982
mp 2584 5748 30983
imp 3134 89
all 30985
spec 3091 5 5748
imp 14591 2592
imp 1480 30988
imp 931 30989
spec 3103 5 5748
spec 30990 17 30991
mp 29464 30992 5748
mp 1685 30993 5748
= 752 183
imp 30995 89
all 30996
imp 30997 89
imp 201 14591
imp 30998 30999
spec 26426 208 26427
spec 31000 17 31001
imp 136 27411
spec 190 5 5748
spec 31003 1 31004
imp 30805 136
spec 31006 1 5748
mp 3134 31007 5748
mp 123 31005 31008
mp 188 31002 31009
imp 30805 2027
spec 3116 17 5748
mp 1480 31012 28486
spec 31011 1 31013
mp 3134 31014 5748
mp 599 31010 31015
mp 827 30994 31016
mp 1714 31017 5748
mp 89 5748 31018
intro 31019
gen 31020
mp 30986 30987 31021
intro 31022
dne 31023
intro 31024
intro 31025
intro 31026
gen 31027
mp 3143 30984 31028
intro 31029
intro 31030
mp 3147 5748 31031
mp 2584 30558 5748
mp 2592 31033 5748
imp 30940 123
all 31035
imp 31036 30519
imp 2584 31037
spec 31038 1 5748
spec 3010 1 5748
spec 3009 17 31040
spec 590 5 5748
= 13012 1
= 1 69
refl 59
law 31045
subst 31044 59 64 21109 31046
subst 31043 59 17 5748 31047
mp 4057 31042 31048
intro 31049
mp 592 31041 31050
spec 14177 17 14182
mp 14175 31052 16318
mp 1480 31053 5748
mp 654 25416 31054
mp 25415 31055 25420
intro 31056
mp 1234 31051 31057
mp 206 31058 30567
intro 31059
mp 5754 30566 31060
mp 441 30564 31061
imp 14591 2075
spec 204 5 5748
spec 31063 17 31064
mp 827 31065 5748
= 70 17
spec 53 5 5748
subst 31067 51 1 30588 31068
subst 31044 59 5 31069 31046
subst 2074 59 17 5748 31070
mp 2111 31066 31071
intro 31072
mp 980 31073 30574
intro 31074
mp 30560 31062 31075
mp 2584 31039 31076
= 3119 142
imp 31078 89
all 31079
imp 31080 89
* 127 127
+ 31082 1
= 31083 261
imp 31084 89
all 31085
imp 31086 89
imp 31087 30941
= 3119 673
imp 31089 89
all 31090
imp 31091 89
= 3050 673
imp 31093 89
all 31094
imp 31095 89
= 5618 3044
imp 31097 89
all 31098
imp 31099 89
imp 31100 89
imp 31096 31101
imp 31102 89
imp 31103 123
imp 31092 31104
all 31105
spec 3138 127 5748
spec 31106 5 31107
spec 31088 1 31108
= 3119 529
imp 31110 89
all 31111
imp 31112 89
= 31083 2059
imp 31114 89
all 31115
imp 31116 89
= 31083 5
imp 31118 89
all 31119
imp 31120 89
imp 14747 31121
imp 31117 31122
* 142 142
+ 31124 1
= 31125 17
imp 31126 89
all 31127
imp 31128 89
= 31125 5
imp 31130 89
all 31131
imp 31132 89
imp 123 31133
imp 31129 31134
all 31135
spec 140 520 5748
spec 31136 69 31137
spec 31123 127 31138
= 31083 1965
imp 31140 89
all 31141
imp 31142 89
imp 136 31143
imp 3835 31144
= 162 1933
imp 31146 89
all 31147
imp 31148 89
imp 123 31149
imp 5271 31150
all 31151
= 14631 163
imp 31153 89
all 31154
imp 31155 89
imp 123 31156
imp 2977 31157
all 31158
all 31159
spec 172 5 5748
spec 31160 17 31161
spec 31152 5 31162
spec 31145 5 31163
imp 132 89
imp 7495 544
spec 221 17 5748
spec 31166 5 31167
mp 31165 31168 5748
mp 555 31164 31169
mp 28452 31170 28503
mp 31113 31139 31171
= 69 127
spec 28507 127 28508
mp 31173 31174 5748
mp 14734 31172 31175
mp 31081 31109 31176
mp 30805 31177 5748
intro 31178
gen 31179
mp 30807 31077 31180
mp 592 31181 31050
mp 89 5748 31182
intro 31183
all 31006
spec 31038 5 5748
mp 1685 31186 5748
= 31083 142
imp 31188 89
all 31189
imp 31190 89
= 31125 261
imp 31192 89
all 31193
imp 31194 89
imp 30940 722
imp 31195 31196
spec 31106 17 31107
spec 31197 1 31198
= 31083 529
imp 31200 89
all 31201
imp 31202 89
= 31125 2059
imp 31204 89
all 31205
imp 31206 89
imp 14747 31133
imp 31207 31208
* 261 261
+ 31210 1
= 31211 17
imp 31212 89
all 31213
imp 31214 89
= 31211 5
imp 31216 89
all 31217
imp 31218 89
imp 123 31219
imp 31215 31220
all 31221
spec 140 3118 5748
spec 31222 69 31223
spec 31209 127 31224
= 31125 1965
imp 31226 89
all 31227
imp 31228 89
imp 722 31229
imp 14776 31230
spec 14793 17 14807
spec 31231 5 31232
mp 14772 31233 14810
mp 132 31234 5748
mp 31203 31225 31235
mp 14734 31236 31175
mp 31191 31199 31237
mp 30805 31238 5748
intro 31239
gen 31240
mp 31185 31187 31241
mp 29464 31242 5748
mp 89 5748 31243
intro 31244
mp 215 31184 31245
intro 31246
dne 31247
mp 89 5748 31248
intro 31249
gen 31250
mp 479 5748 31251
intro 31252
dne 31253
intro 31254
mp 255 31255 30627
intro 31256
mp 2584 31257 30635
intro 31258
mp 3014 31259 30643
intro 31260
mp 480 31261 30648
intro 31262
mp 3017 31263 5748
mp 89 5748 31264
intro 31265
gen 31266
mp 3019 31034 31267
intro 31268
dne 31269
intro 31270
dne 31271
intro 31272
mp 3143 5748 5748
intro 31274
intro 31275
mp 3145 5748 31276
intro 31277
dne 31278
mp 3143 31273 31279
intro 31280
mp 3145 5748 30632
intro 31282
dne 31283
mp 2584 31281 31284
intro 31285
mp 3146 31286 5748
intro 31287
mp 3148 31032 31288
intro 31289
gen 31290
mp 3152 30980 31291
intro 31292
spec 3040 1 5748
spec 3039 5 31294
+ 3044 1
= 31296 127
imp 31297 89
all 31298
imp 31299 89
= 260 30854
imp 31301 89
all 31302
imp 31303 89
+ 30854 1
= 31305 5
imp 31306 89
all 31307
imp 31308 89
imp 31309 5443
imp 31304 31310
* 208 208
spec 14620 31312 14622
spec 31311 17 31313
mp 3131 5748 5748
intro 31315
intro 31316
mp 3133 5748 31317
intro 31318
dne 31319
mp 3131 31314 31320
= 31296 3118
imp 31322 89
all 31323
imp 31324 89
= 31305 31082
imp 31326 89
all 31327
imp 31328 89
imp 31121 31309
imp 31329 31330
= 30833 17
imp 31332 89
all 31333
imp 31334 89
= 30833 5
imp 31336 89
all 31337
imp 31338 89
imp 123 31339
imp 31335 31340
all 31341
spec 140 31312 5748
spec 31342 520 31343
spec 31331 17 31344
= 31305 163
imp 31346 89
all 31347
imp 31348 89
imp 201 31349
imp 827 31350
+ 26957 1
= 31352 1965
imp 31353 89
all 31354
imp 31355 89
imp 123 31356
imp 15417 31357
all 31358
+ 25290 1
= 31360 163
imp 31361 89
all 31362
imp 31363 89
imp 123 31364
imp 1761 31365
all 31366
all 31367
spec 172 208 5748
spec 31368 5 31369
spec 31359 208 31370
spec 31351 5 31371
mp 255 31372 5748
mp 255 31373 5748
mp 31325 31345 31374
mp 3123 31375 5748
mp 31300 31321 31376
mp 14599 14600 31377
intro 31378
mp 3012 31295 31379
intro 31380
intro 31381
gen 31382
gen 31383
gen 31384
mp 3139 31293 31385
intro 31386
imp 3134 599
imp 1480 31388
spec 3113 5 5748
spec 31389 1 31390
mp 1685 31391 5748
mp 3069 31392 5748
intro 31393
gen 31394
intro 31395
gen 31396
mp 3117 31387 31397
intro 31398
spec 6379 1 6380
= 3119 17
imp 31401 89
all 31402
imp 31403 89
= 184 3118
imp 31405 89
all 31406
imp 31407 89
= 752 31082
imp 31409 89
all 31410
imp 31411 89
imp 31121 14591
imp 31412 31413
spec 26426 520 26427
spec 31414 5 31415
spec 3109 5 5748
mp 1685 31417 5748
mp 31408 31416 31418
= 3119 520
imp 31420 89
all 31421
imp 31422 89
= 31083 3118
imp 31424 89
all 31425
imp 31426 89
imp 30869 31121
imp 31427 31428
spec 31136 30885 31137
spec 31429 5 31430
= 31083 69
imp 31432 89
all 31433
imp 31434 89
imp 136 31435
imp 132 31436
spec 31160 1 31161
spec 170 5 31438
spec 31437 1 31439
mp 123 31440 5748
mp 123 31441 5748
mp 31423 31431 31442
mp 3062 5748 5748
intro 31444
intro 31445
mp 3068 5748 31446
intro 31447
dne 31448
mp 3062 31443 31449
mp 31404 31419 31450
mp 27878 27879 31451
intro 31452
mp 215 31400 31453
intro 31454
intro 31455
gen 31456
gen 31457
mp 3114 31399 31458
intro 31459
+ 380 1
= 31461 520
imp 31462 89
all 31463
imp 31464 89
= 7 380
imp 31466 89
all 31467
imp 31468 89
= 28381 5
imp 31470 89
all 31471
imp 31472 89
imp 31473 201
imp 28389 31474
s 55
spec 22551 31476 22552
spec 31475 30885 31477
= 208 31476
= 6 1
imp 31480 201
spec 125 208 5748
spec 31481 31476 31482
= 1 380
= 380 1
spec 15 1 5748
spec 14 51 31486
= 1 15122
= 15122 1
s 16593
= 15130 208
refl 31490
law 31492
subst 31491 16593 1 16602 31493
addS 1 0
law 31495
subst 31489 31490 208 31494 31496
refl 4689
law 31498
subst 31488 4689 208 31497 31499
= 380 208
refl 31476
law 31502
subst 31501 55 1 24939 31503
subst 31485 208 4689 31500 31504
subst 31485 4689 246 31487 31505
subst 31484 31476 246 31506 31503
subst 31480 4689 246 31487 31500
subst 31480 246 31476 31507 31508
mp 31479 31483 31509
mp 31469 31478 31510
= 28381 3118
imp 31512 89
all 31513
imp 31514 89
imp 30869 31473
imp 31515 31516
= 28394 17
imp 31518 89
all 31519
imp 31520 89
imp 123 28398
imp 31521 31522
all 31523
spec 140 31476 5748
spec 31524 30885 31525
spec 31517 30885 31526
= 28381 69
imp 31528 89
all 31529
imp 31530 89
imp 123 31531
imp 437 31532
imp 1685 31533
spec 28476 1 28477
spec 28475 1 31535
spec 31534 1 31536
mp 2584 31537 5748
spec 14177 1 14182
mp 14175 31539 16318
mp 2584 31540 5748
mp 441 31538 31541
spec 107 1 5748
mp 107 31542 31543
mp 31465 31527 31544
= 30885 30885
= 520 1
imp 31547 30869
spec 125 30885 5748
spec 31548 30885 31549
refl 30885
law 31551
mp 31546 31550 31552
mp 3054 31545 31553
mp 31465 31511 31554
intro 31555
gen 31556
mp 3110 31460 31557
intro 31558
imp 26675 89
imp 2075 2592
imp 31560 31561
imp 931 31562
spec 3098 5 5748
spec 31563 1 31564
mp 927 31565 5748
= 51 5
spec 30584 5 30585
mp 1685 31568 5748
subst 1687 5 51 5748 6045
mp 31567 31569 31570
intro 31571
mp 3094 31566 31572
spec 31063 1 31064
mp 201 31574 5748
mp 202 31573 31575
intro 31576
intro 31577
intro 31578
gen 31579
gen 31580
mp 3104 31559 31581
intro 31582
mp 2588 5748 5748
intro 31584
intro 31585
mp 2590 5748 31586
intro 31587
dne 31588
spec 2587 5 31589
mp 927 31590 5748
mp 3094 31591 5748
mp 119 5748 31592
intro 31593
intro 31594
intro 31595
intro 31596
gen 31597
gen 31598
mp 3099 31583 31599
intro 31600
= 3050 183
imp 31602 89
all 31603
imp 31604 89
= 27129 3044
imp 31606 89
all 31607
imp 31608 89
imp 31609 89
imp 31605 31610
imp 31611 89
imp 31612 89
all 31613
imp 31614 89
imp 3091 31615
all 31616
= 3050 0
imp 31618 89
all 31619
imp 31620 89
= 246 3044
imp 31622 89
all 31623
imp 31624 89
imp 31625 89
imp 31621 31626
imp 31627 89
imp 31628 89
all 31629
imp 31630 89
ind 3091
spec 31629 0 5748
mp 3037 31633 5748
intro 31634
mp 31631 31632 31635
= 3050 259
imp 31637 89
all 31638
imp 31639 89
+ 887 1
= 31641 3044
imp 31642 89
all 31643
imp 31644 89
imp 31645 89
imp 31640 31646
imp 31647 89
imp 31648 89
all 31649
imp 31650 89
imp 3134 31651
spec 3087 5 5748
spec 31652 1 31653
mp 3069 31654 5748
mp 3085 5748 31655
intro 31656
gen 31657
mp 3090 5748 31658
intro 31659
dne 31660
intro 31661
gen 31662
mp 31617 31636 31663
mp 3092 31601 31664
intro 31665
= 31296 183
imp 31667 89
all 31668
imp 31669 89
* 21282 21282
= 27129 31671
imp 31672 89
all 31673
imp 31674 89
imp 31675 89
imp 31670 31676
imp 31677 89
spec 3083 208 5748
* 401 401
= 7 31680
imp 31681 89
all 31682
imp 31683 89
imp 31684 89
imp 31309 31685
imp 31686 89
= 8 30854
imp 31688 89
all 31689
imp 31690 89
= 3044 1
imp 31691 31692
imp 31309 31693
spec 229 31312 5748
spec 31694 6 31695
= 3075 5
imp 31697 89
all 31698
imp 31699 89
imp 31700 89
= 8 282
imp 31702 89
all 31703
imp 31704 89
imp 31701 31705
spec 3040 6 5748
spec 31706 31312 31707
mp 31610 31708 5748
mp 31670 31696 31709
mp 3066 5748 5748
intro 31711
intro 31712
mp 3068 5748 31713
intro 31714
dne 31715
mp 3066 31710 31716
spec 3057 208 5748
subst 31687 31312 6 31717 31718
mp 31678 31679 31719
intro 31720
mp 3085 5748 31721
intro 31722
spec 3083 1 5748
= 25 183
imp 31725 89
all 31726
imp 31727 89
imp 136 30869
imp 3123 31729
= 31083 17
imp 31731 89
all 31732
imp 31733 89
imp 123 31121
imp 31734 31735
all 31736
spec 140 30885 5748
spec 31737 5 31738
spec 31730 6 31739
mp 3062 31740 31449
spec 117 5 5748
mp 31728 31741 31742
mp 31605 5748 31743
mp 31609 31744 5748
intro 31745
mp 31612 31724 31746
intro 31747
mp 3085 5748 31748
intro 31749
mp 31610 31723 31750
intro 31751
dne 31752
intro 31753
gen 31754
gen 31755
mp 3088 31666 31756
intro 31757
spec 107 30885 5748
mp 3054 5748 31759
spec 3048 1 5748
mp 3048 31760 31761
intro 31762
gen 31763
mp 3058 31758 31764
intro 31765
s 30885
+ 1 1
+ 31767 31768
= 31769 31312
spec 3046 31768 5748
+ 5 5
+ 3042 31772
= 31773 1
+ 1 30885
+ 1 31775
+ 51 31776
= 1 3044
* 246 246
* 6008 6008
= 31780 1
+ 246 31775
spec 6974 1 6975
spec 6973 31775 31783
* 1 246
+ 7013 31785
* 51 6008
* 5 6008
+ 31787 31788
= 31789 1
+ 246 31785
+ 6008 31788
= 31792 6971
= 31788 1
+ 52 30885
+ 25000 520
+ 1 520
= 31796 31797
refl 31795
law 31799
subst 31798 52 1 25018 31800
spec 25025 1 25026
subst 31794 31795 31775 31801 31802
refl 31791
law 31804
subst 31793 31785 31775 31803 31805
+ 1 31788
= 31789 31807
= 31787 1
+ 3030 379
= 31810 1
+ 51 55
+ 51 379
= 31813 246
refl 31812
law 31815
subst 31814 55 1 24939 31816
+ 1 379
= 31810 31818
refl 7014
law 31820
subst 31819 3030 51 7003 31821
subst 31811 31812 246 31817 31822
spec 7015 1 7021
subst 31809 7014 246 31823 31824
refl 31786
law 31826
subst 31808 7013 246 31825 31827
subst 31790 31791 31782 31806 31828
spec 6012 1 6013
spec 6011 246 31830
subst 31781 31786 31782 31829 31831
subst 31781 31782 31777 31784 31832
* 246 208
* 6008 6
= 31835 6009
refl 31834
law 31837
subst 31836 208 246 31508 31838
* 1 6
= 3044 31840
refl 31312
law 31842
subst 31841 208 246 31508 31843
subst 31692 31834 31779 31839 31844
subst 31692 31779 31777 31833 31845
subst 31778 31312 31777 31846 31843
+ 51 30885
+ 31848 31768
+ 51 520
+ 31850 31772
= 31851 1
+ 30885 31768
+ 51 31853
+ 520 31772
+ 51 31855
= 31856 246
= 31855 1
+ 30885 1
+ 1 31859
+ 520 5
+ 5 31861
= 31862 8
= 3050 31797
spec 15 30885 5748
spec 31864 1 31865
refl 31860
law 31867
subst 31863 31859 31775 31866 31868
+ 520 8
+ 5 3050
= 31870 31871
+ 3118 8
+ 5 3119
= 31873 31874
all 31875
spec 34 30885 5748
spec 31876 1 31877
spec 31872 1 31878
subst 31858 31860 31776 31869 31879
refl 31854
law 31881
subst 31857 31853 31776 31880 31882
+ 31850 1
+ 51 3050
= 31884 31885
spec 6974 30885 6975
spec 31886 31768 31887
subst 31852 31854 31777 31883 31888
+ 1 31772
= 31773 31890
= 3042 1
+ 30885 51
spec 31864 51 31865
+ 520 51
= 1 31895
= 31895 1
+ 30885 0
s 31898
+ 520 0
s 31900
= 31901 208
add0 30885
law 31903
refl 31899
law 31905
subst 31902 31898 30885 31904 31906
addS 30885 0
law 31908
subst 31897 31899 31767 31907 31909
refl 31893
law 31911
subst 31896 31893 31767 31910 31912
subst 31892 31893 31848 31894 31913
refl 31769
law 31915
subst 31891 31767 31848 31914 31916
subst 31774 31849 31777 31889 31917
subst 31774 31777 31312 31847 31918
mp 31770 31771 31919
intro 31920
gen 31921
mp 3049 31766 31922
intro 31923
mp 201 5748 14923
intro 31925
dne 31926
intro 31927
gen 31928
gen 31929
mp 3041 31924 31930
intro 31931
+ 3024 0
= 31933 0
spec 3027 0 5748
= 31933 1
+ 0 0
add0 0
law 31938
= 31933 16593
mul0 0
law 31941
refl 31933
law 31943
subst 31940 3024 0 31942 31944
subst 31936 31937 0 31939 31945
mp 31934 31935 31946
intro 31947
mp 3029 5748 31948
= 6020 3030
spec 3032 0 5748
= 6020 1
= 1 3030
refl 3030
law 31954
subst 31953 3030 51 7003 31955
subst 31952 51 3030 31956 6024
mp 31950 31951 31957
intro 31958
mp 3034 31949 31959
intro 31960
mp 3037 31932 31961
intro 31962
spec 3006 1 5748
mp 2584 31964 5748
mp 2592 31965 5748
imp 599 89
imp 2584 31967
imp 31968 89
imp 31969 89
imp 592 31970
imp 31971 89
imp 31972 89
all 31973
imp 31974 89
spec 31973 1 5748
spec 3009 5 31040
mp 480 31977 5748
mp 1685 24319 5748
mp 437 5757 31979
mp 5752 31980 6046
intro 31981
mp 2454 31978 31982
mp 206 31983 30567
intro 31984
mp 5754 30566 31985
mp 441 30564 31986
mp 30560 31987 30576
mp 2584 5748 31988
spec 225 1 5748
spec 224 5 31990
spec 1630 1 5748
spec 1629 5 31992
mp 480 31993 5748
mp 2454 31994 31982
mp 219 31991 31995
mp 2995 31996 5748
mp 255 31989 31997
intro 31998
mp 3014 29841 31999
intro 32000
mp 3017 31976 32001
intro 32002
intro 32003
mp 2995 5748 5748
intro 32005
intro 32006
mp 2997 5748 32007
intro 32008
dne 32009
mp 2995 32004 32010
intro 32011
mp 1686 5748 5748
intro 32013
intro 32014
mp 2997 5748 32015
intro 32016
dne 32017
mp 1686 32012 32018
intro 32019
mp 2998 5748 5748
intro 32021
intro 32022
mp 3000 5748 32023
intro 32024
dne 32025
mp 2998 32020 32026
intro 32027
mp 3000 5748 29843
intro 32029
dne 32030
mp 480 32028 32031
intro 32032
mp 3001 32033 5748
mp 31975 5748 32034
intro 32035
gen 32036
mp 3003 31966 32037
intro 32038
dne 32039
intro 32040
intro 32041
gen 32042
mp 3023 31963 32043
intro 32044
spec 1636 1 5748
subst 480 5 0 5748 5748
mp 1635 32046 32047
mp 206 5748 32048
intro 32049
intro 32050
intro 32051
gen 32052
gen 32053
mp 3011 32045 32054
intro 32055
imp 1687 89
imp 32057 89
imp 1686 32058
imp 32059 89
imp 32060 89
imp 592 32061
imp 32062 89
imp 32063 89
all 32064
imp 32065 89
spec 32064 1 5748
mp 2995 32013 5748
intro 32068
mp 2998 29841 32069
intro 32070
mp 3001 32067 32071
intro 32072
mp 32066 5748 32073
intro 32074
dne 32075
intro 32076
intro 32077
gen 32078
mp 2588 30630 32079
intro 32080
mp 2591 5748 32081
intro 32082
dne 32083
intro 32084
intro 32085
gen 32086
mp 3007 32056 32087
intro 32088
imp 1224 2479
imp 32090 89
imp 32091 89
all 32092
imp 32093 89
imp 32094 3276
imp 32095 89
imp 32096 89
imp 3301 32097
imp 32098 89
imp 32099 89
imp 1416 32100
imp 32101 89
imp 32102 89
all 32103
imp 32104 89
imp 1714 32105
imp 32106 2853
imp 32107 89
imp 32108 28220
imp 27940 32109
imp 1714 32110
all 32111
all 32112
all 32113
imp 32114 89
imp 2454 32115
imp 32116 89
imp 1224 2639
imp 32118 89
imp 32119 89
all 32120
imp 32121 89
imp 32122 2958
imp 32123 89
imp 32124 89
imp 5665 32125
imp 32126 89
imp 32127 89
imp 1416 32128
imp 32129 89
imp 32130 89
all 32131
imp 32132 89
imp 1714 32133
imp 32134 2853
imp 32135 89
= 752 680
imp 32137 89
all 32138
imp 32139 89
imp 32140 2585
= 2275 127
imp 32142 89
all 32143
imp 32144 89
imp 32145 206
imp 32146 89
imp 32141 32147
imp 32148 89
imp 32136 32149
imp 28298 32150
imp 1714 32151
all 32152
all 32153
all 32154
imp 32155 89
imp 1234 32156
imp 32157 89
imp 1727 5696
imp 32159 89
imp 32160 89
all 32161
imp 32162 89
imp 5702 1433
imp 1427 32164
imp 32165 89
imp 32163 32166
imp 32167 89
imp 32168 89
imp 5694 32169
imp 32170 89
imp 32171 89
imp 1715 32172
imp 32173 89
imp 32174 89
all 32175
imp 32176 89
imp 1714 32177
imp 32178 1750
imp 32179 89
imp 32180 2982
imp 1714 32181
all 32182
all 32183
all 32184
imp 32185 89
imp 207 32186
imp 32187 89
imp 328 32188
all 32189
imp 7274 32190
all 32191
imp 2855 28102
imp 28074 32193
imp 1714 32194
all 32195
all 32196
all 32197
imp 32198 89
imp 207 32199
imp 32200 89
imp 26250 32201
spec 32191 127 5748
spec 107 127 5748
mp 14776 32203 32204
spec 32202 17 32205
mp 766 32206 5748
intro 32207
= 7 403
imp 32209 89
all 32210
imp 32211 89
+ 408 5
= 142 32213
imp 32214 89
all 32215
imp 32216 89
imp 32217 89
imp 32212 32218
imp 32219 89
= 752 262
imp 32221 89
all 32222
imp 32223 89
imp 32224 2585
imp 30898 206
imp 32226 89
imp 32225 32227
imp 32228 89
imp 2855 32229
imp 32180 32230
imp 1714 32231
all 32232
all 32233
all 32234
imp 32235 89
imp 207 32236
imp 32237 89
imp 32220 32238
all 32239
imp 2068 32240
imp 32191 32241
all 32242
imp 14208 89
all 32244
imp 32245 89
imp 27887 2585
= 2 127
imp 32248 89
all 32249
imp 32250 89
imp 32251 206
imp 32252 89
imp 32247 32253
imp 32254 89
imp 2855 32255
imp 28074 32256
imp 1714 32257
all 32258
all 32259
all 32260
imp 32261 89
imp 207 32262
imp 32263 89
imp 26699 32264
all 32265
imp 32246 32266
ind 32191
= 0 51
= 246 51
imp 32270 89
all 32271
imp 32272 89
spec 5755 51 5756
mp 32273 32274 26181
subst 980 51 0 5748 30573
mp 32269 32275 32276
intro 32277
= 184 27090
imp 32279 89
all 32280
imp 32281 89
+ 27095 17
= 261 32283
imp 32284 89
all 32285
imp 32286 89
imp 32287 89
imp 32282 32288
imp 32289 89
imp 27103 119
imp 32290 32291
all 32292
spec 26551 0 26572
spec 32293 1 32294
spec 26729 51 32295
mp 26699 32296 5748
mp 26336 32297 5748
subst 2585 1 51 32298 6191
subst 30559 1 0 5748 32299
mp 1655 32278 32300
intro 32301
mp 207 5748 32302
= 260 0
imp 32304 89
all 32305
imp 32306 89
imp 112 5443
imp 32307 32308
spec 14620 0 14622
spec 32309 17 32310
mp 27887 32311 5748
spec 112 17 5748
mp 32251 32312 32313
mp 14599 14600 32314
intro 32315
dne 32316
intro 32317
mp 32247 5748 32318
imp 1224 1658
imp 32320 89
imp 32321 89
all 32322
imp 32323 89
imp 32324 29783
imp 32325 89
imp 32326 89
imp 1656 32327
imp 32328 89
imp 32329 89
imp 1416 32330
imp 32331 89
imp 32332 89
all 32333
imp 32334 89
imp 1714 32335
imp 32336 2853
imp 32337 89
spec 29820 1 29821
* 51 261
s 32340
= 378 32341
imp 32342 89
all 32343
imp 32344 89
* 1 32341
+ 32346 51
= 673 32347
imp 32348 89
all 32349
imp 32350 89
imp 32351 89
imp 32345 32352
imp 32353 89
= 260 32341
imp 32355 89
all 32356
imp 32357 89
+ 32346 142
= 673 32359
imp 32360 89
all 32361
imp 32362 89
imp 32363 89
imp 32358 32364
imp 32365 89
s 19485
= 3504 32367
imp 32368 89
all 32369
imp 32370 89
* 1 32367
+ 32372 261
= 680 32373
imp 32374 89
all 32375
imp 32376 89
imp 32377 89
imp 32371 32378
imp 32379 89
= 7 32367
imp 32381 89
all 32382
imp 32383 89
+ 32372 5
= 680 32385
imp 32386 89
all 32387
imp 32388 89
imp 32389 89
imp 32384 32390
imp 32391 89
imp 32392 9518
imp 32380 32393
s 19487
= 184 32395
imp 32396 89
all 32397
imp 32398 89
* 1 32395
+ 32400 17
= 777 32401
imp 32402 89
all 32403
imp 32404 89
imp 32405 89
imp 32399 32406
imp 32407 89
= 7 32395
imp 32409 89
all 32410
imp 32411 89
+ 32400 5
= 777 32413
imp 32414 89
all 32415
imp 32416 89
imp 32417 89
imp 32412 32418
imp 32419 89
imp 32420 119
imp 32408 32421
all 32422
* 282 777
s 32424
= 184 32425
imp 32426 89
all 32427
imp 32428 89
* 1 32425
+ 32430 17
= 810 32431
imp 32432 89
all 32433
imp 32434 89
imp 32435 89
imp 32429 32436
imp 32437 89
= 7 32425
imp 32439 89
all 32440
imp 32441 89
+ 32430 5
= 810 32443
imp 32444 89
all 32445
imp 32446 89
imp 32447 89
imp 32442 32448
imp 32449 89
imp 32450 119
imp 32438 32451
all 32452
all 32453
= 1249 350
imp 32455 89
all 32456
imp 32457 89
imp 32458 89
imp 348 32459
imp 32460 89
= 1249 362
imp 32462 89
all 32463
imp 32464 89
imp 32465 89
imp 361 32466
imp 32467 89
imp 32468 119
imp 32461 32469
all 32470
all 32471
all 32472
spec 375 261 5748
spec 32473 142 32474
spec 32454 0 32475
spec 32423 127 32476
spec 32394 51 32477
mp 32366 32478 5748
mp 32354 32479 5748
subst 4153 127 51 32480 5748
mp 32338 32339 32481
intro 32482
mp 32252 32319 32483
intro 32484
intro 32485
intro 32486
intro 32487
gen 32488
gen 32489
gen 32490
mp 32261 32303 32491
intro 32492
intro 32493
gen 32494
intro 32495
mp 32267 32268 32496
imp 369 89
all 32498
imp 26931 89
all 32500
imp 32501 89
= 680 321
imp 32503 89
all 32504
imp 32505 89
imp 32506 89
imp 319 32507
imp 32508 89
imp 32509 89
all 32510
imp 32511 89
all 32512
spec 516 127 5748
spec 32513 17 32514
spec 32502 5 32515
imp 1727 9863
imp 32517 89
imp 32518 89
all 32519
imp 32520 89
imp 9869 1433
imp 1427 32522
imp 32523 89
imp 32521 32524
imp 32525 89
imp 32526 89
imp 9861 32527
imp 32528 89
imp 32529 89
imp 1715 32530
imp 32531 89
imp 32532 89
all 32533
imp 32534 89
imp 1714 32535
imp 32536 1750
imp 32537 89
= 752 876
imp 32539 89
all 32540
imp 32541 89
imp 32542 2585
imp 30910 206
imp 32544 89
imp 32543 32545
imp 32546 89
imp 32108 32547
imp 32538 32548
imp 1714 32549
all 32550
all 32551
all 32552
imp 32553 89
imp 2454 32554
imp 32555 89
imp 4877 5696
imp 32557 89
imp 32558 89
all 32559
imp 32560 89
imp 32561 28540
imp 32562 89
imp 32563 89
imp 5694 32564
imp 32565 89
imp 32566 89
imp 4863 32567
imp 32568 89
imp 32569 89
all 32570
imp 32571 89
imp 2635 32572
imp 32573 4896
imp 32574 89
* 5516 673
s 32576
= 2906 32577
imp 32578 89
all 32579
imp 32580 89
* 1 32577
+ 32582 163
= 680 32583
imp 32584 89
all 32585
imp 32586 89
imp 32587 89
imp 32581 32588
imp 32589 89
imp 32590 89
imp 1129 32591
imp 32592 89
imp 32593 89
imp 32575 32594
imp 32595 89
imp 32596 89
all 32597
imp 32598 89
imp 32599 89
all 32600
= 260 777
imp 32602 89
all 32603
imp 32604 89
* 259 261
s 32606
= 7 32607
imp 32608 89
all 32609
imp 32610 89
* 1 32607
+ 32612 5
= 673 32613
imp 32614 89
all 32615
imp 32616 89
imp 32617 89
imp 32611 32618
imp 32619 89
* 5627 680
s 32621
= 2906 32622
imp 32623 89
all 32624
imp 32625 89
* 1 32622
+ 32627 163
= 777 32628
imp 32629 89
all 32630
imp 32631 89
imp 32632 89
imp 32626 32633
imp 32634 89
imp 32635 89
imp 4515 32636
imp 32637 89
imp 32638 89
imp 29027 32639
imp 32640 89
imp 32641 89
all 32642
imp 32643 89
imp 32644 89
all 32645
imp 32646 89
imp 32620 32647
imp 32605 32648
imp 1378 9979
imp 32650 89
imp 32651 89
all 32652
imp 32653 89
imp 9985 1288
imp 1248 32655
imp 32656 89
imp 32654 32657
imp 32658 89
imp 32659 89
imp 9977 32660
imp 32661 89
imp 32662 89
imp 1349 32663
imp 32664 89
imp 32665 89
all 32666
imp 32667 89
imp 2626 32668
imp 32669 2888
imp 32670 89
* 887 777
s 32672
= 2906 32673
imp 32674 89
all 32675
imp 32676 89
* 1 32673
+ 32678 163
= 810 32679
imp 32680 89
all 32681
imp 32682 89
imp 32683 89
imp 32677 32684
imp 32685 89
imp 32686 89
imp 2904 32687
imp 32688 89
imp 32689 89
imp 32671 32690
imp 32691 89
imp 32692 89
all 32693
imp 32694 89
imp 32695 89
all 32696
imp 32697 89
imp 689 32698
imp 1292 32699
all 32700
spec 32701 17 5748
spec 32649 1 32702
mp 32140 32703 5748
mp 369 32704 5748
imp 1727 9979
imp 32706 89
imp 32707 89
all 32708
imp 32709 89
imp 9985 1433
imp 1427 32711
imp 32712 89
imp 32710 32713
imp 32714 89
imp 32715 89
imp 9977 32716
imp 32717 89
imp 32718 89
imp 1715 32719
imp 32720 89
imp 32721 89
all 32722
imp 32723 89
imp 1714 32724
imp 32725 1750
imp 32726 89
= 752 1296
imp 32728 89
all 32729
imp 32730 89
imp 32731 2585
imp 15265 206
imp 32733 89
imp 32732 32734
imp 32735 89
imp 32136 32736
imp 32727 32737
imp 1714 32738
all 32739
all 32740
all 32741
imp 32742 89
imp 1234 32743
imp 32744 89
imp 1727 10097
imp 32746 89
imp 32747 89
all 32748
imp 32749 89
imp 32750 29160
imp 32751 89
imp 32752 89
imp 10095 32753
imp 32754 89
imp 32755 89
imp 1715 32756
imp 32757 89
imp 32758 89
all 32759
imp 32760 89
imp 1714 32761
imp 32762 1750
imp 32763 89
imp 26366 2585
= 7670 127
imp 32766 89
all 32767
imp 32768 89
imp 32769 206
imp 32770 89
imp 32765 32771
imp 32772 89
imp 28093 32773
imp 32764 32774
imp 1714 32775
all 32776
all 32777
all 32778
imp 32779 89
imp 1387 32780
imp 32781 89
imp 32136 28102
imp 32764 32783
imp 1714 32784
all 32785
all 32786
all 32787
imp 32788 89
imp 1234 32789
imp 32790 89
= 0 127
spec 5755 127 5756
= 260 32577
imp 32794 89
all 32795
imp 32796 89
+ 32582 142
= 680 32798
imp 32799 89
all 32800
imp 32801 89
imp 32802 89
imp 32797 32803
imp 32804 89
= 3504 32622
imp 32806 89
all 32807
imp 32808 89
+ 32627 261
= 777 32810
imp 32811 89
all 32812
imp 32813 89
imp 32814 89
imp 32809 32815
imp 32816 89
= 7 32622
imp 32818 89
all 32819
imp 32820 89
+ 32627 5
= 777 32822
imp 32823 89
all 32824
imp 32825 89
imp 32826 89
imp 32821 32827
imp 32828 89
imp 32829 9518
imp 32817 32830
* 26072 777
s 32832
= 184 32833
imp 32834 89
all 32835
imp 32836 89
* 1 32833
+ 32838 17
= 810 32839
imp 32840 89
all 32841
imp 32842 89
imp 32843 89
imp 32837 32844
imp 32845 89
= 7 32833
imp 32847 89
all 32848
imp 32849 89
+ 32838 5
= 810 32851
imp 32852 89
all 32853
imp 32854 89
imp 32855 89
imp 32850 32856
imp 32857 89
imp 32858 119
imp 32846 32859
all 32860
* 282 810
s 32862
= 184 32863
imp 32864 89
all 32865
imp 32866 89
* 1 32863
+ 32868 17
= 1249 32869
imp 32870 89
all 32871
imp 32872 89
imp 32873 89
imp 32867 32874
imp 32875 89
= 7 32863
imp 32877 89
all 32878
imp 32879 89
+ 32868 5
= 1249 32881
imp 32882 89
all 32883
imp 32884 89
imp 32885 89
imp 32880 32886
imp 32887 89
imp 32888 119
imp 32876 32889
all 32890
all 32891
= 1511 350
imp 32893 89
all 32894
imp 32895 89
imp 32896 89
imp 348 32897
imp 32898 89
= 1511 362
imp 32900 89
all 32901
imp 32902 89
imp 32903 89
imp 361 32904
imp 32905 89
imp 32906 119
imp 32899 32907
all 32908
all 32909
all 32910
spec 375 673 5748
spec 32911 261 32912
spec 32892 259 32913
spec 32861 127 32914
spec 32831 70 32915
mp 32805 32916 5748
mp 32590 32917 5748
subst 2620 127 70 32918 6951
= 246 1965
imp 32920 89
all 32921
imp 32922 89
imp 441 32923
imp 540 32924
spec 448 17 5748
spec 32925 1 32926
imp 25415 89
spec 20896 17 20897
mp 32251 32929 32313
mp 1234 5748 5748
intro 32931
intro 32932
mp 32790 5748 32933
intro 32934
dne 32935
subst 206 0 17 5748 20902
mp 1233 32936 32937
intro 32938
mp 32928 32930 32939
mp 654 32927 32940
imp 9860 1350
imp 2312 9863
imp 32943 89
imp 32944 89
all 32945
imp 32946 89
imp 32947 29013
imp 32948 89
imp 32949 89
imp 32942 32950
imp 32951 89
imp 32952 89
imp 2280 32953
imp 32954 89
imp 32955 89
all 32956
imp 32957 89
imp 2553 32958
imp 32959 2557
imp 32960 89
imp 1279 441
imp 32961 32962
imp 13838 9979
imp 32964 89
imp 32965 89
all 32966
imp 32967 89
imp 32968 29036
imp 32969 89
imp 32970 89
imp 9977 32971
imp 32972 89
imp 32973 89
imp 13824 32974
imp 32975 89
imp 32976 89
all 32977
imp 32978 89
imp 2272 32979
imp 32980 13860
imp 32981 89
imp 770 1527
all 32983
all 32984
imp 32985 864
imp 32986 89
imp 32987 89
imp 393 32988
imp 32989 89
imp 32990 89
all 32991
imp 32992 89
imp 32993 89
all 32994
imp 32995 89
imp 32996 441
imp 32982 32997
all 32998
imp 32764 1703
all 33000
all 33001
spec 1756 810 5748
spec 33002 142 33003
spec 32999 5 33004
spec 32963 1 33005
mp 32575 33006 5748
mp 1129 33007 5748
mp 441 32941 33008
subst 441 70 127 32919 33009
mp 540 32793 33010
subst 2620 127 0 5748 6951
mp 32792 33011 33012
intro 33013
mp 1387 5748 33014
= 260 3623
imp 33016 89
all 33017
imp 33018 89
imp 33019 2111
imp 7851 89
imp 33020 33021
imp 33022 89
imp 28043 89
all 33024
imp 1057 9482
imp 33026 89
imp 33027 89
all 33028
imp 33029 89
imp 9488 1482
imp 1480 33031
imp 33032 89
imp 33030 33033
imp 33034 89
imp 33035 89
imp 9888 33036
imp 33037 89
imp 33038 89
imp 1467 33039
imp 33040 89
imp 33041 89
all 33042
imp 33043 89
imp 1693 33044
imp 33045 1697
imp 33046 89
imp 33047 89
all 33048
imp 33049 89
spec 1808 142 5748
spec 33050 127 33051
= 3504 3845
imp 33053 89
all 33054
imp 33055 89
imp 33056 13873
= 12103 261
imp 33058 89
all 33059
imp 33060 89
imp 33061 1233
imp 33062 89
imp 33057 33063
imp 33064 89
= 142 810
imp 33066 89
= 13 142
= 3504 1249
imp 33069 89
all 33070
imp 33071 89
= 5 127
imp 33072 33073
= 7749 261
imp 33075 89
all 33076
imp 33077 89
imp 33078 1415
imp 33079 89
imp 33074 33080
= 3496 0
imp 33082 1509
= 64 7681
imp 33084 89
imp 4205 33085
imp 33086 89
imp 33087 89
all 33088
imp 33089 89
imp 33082 89
imp 33091 1598
imp 1552 33092
imp 33093 89
imp 33090 33094
imp 33095 89
imp 33096 89
imp 33083 33097
imp 33098 89
imp 33099 89
imp 4190 33100
imp 33101 89
imp 33102 89
all 33103
imp 33104 89
imp 2635 33105
imp 33106 4227
imp 33107 89
= 7681 0
imp 33109 2273
= 64 7857
imp 33111 89
imp 22637 33112
imp 33113 89
imp 33114 89
all 33115
imp 33116 89
imp 33109 89
imp 33118 2361
imp 2261 33119
imp 33120 89
imp 33117 33121
imp 33122 89
imp 33123 89
imp 33110 33124
imp 33125 89
imp 33126 89
imp 22622 33127
imp 33128 89
imp 33129 89
all 33130
imp 33131 89
imp 2553 33132
imp 33133 22656
imp 33134 89
imp 2513 2865
imp 33136 89
imp 33137 89
all 33138
imp 33139 89
imp 33140 28651
imp 33141 89
imp 33142 89
imp 10957 33143
imp 33144 89
imp 33145 89
imp 2499 33146
imp 33147 89
imp 33148 89
all 33149
imp 33150 89
imp 2553 33151
imp 33152 2567
imp 33153 89
= 5618 1511
imp 33155 89
all 33156
imp 33157 89
imp 33158 2620
= 7925 673
imp 33160 89
all 33161
imp 33162 89
imp 33163 206
imp 33164 89
imp 33159 33165
imp 33166 89
imp 33154 33167
imp 33135 33168
imp 2553 33169
= 7857 0
imp 33171 1233
= 64 8280
imp 33173 89
imp 13838 33174
imp 33175 89
imp 33176 89
all 33177
imp 33178 89
imp 33171 89
imp 33180 6747
imp 6741 33181
imp 33182 89
imp 33179 33183
imp 33184 89
imp 33185 89
imp 33172 33186
imp 33187 89
imp 33188 89
imp 13824 33189
imp 33190 89
imp 33191 89
all 33192
imp 33193 89
imp 2272 33194
imp 33195 13860
imp 33196 89
imp 6732 5696
imp 33198 89
imp 33199 89
all 33200
imp 33201 89
imp 33202 28729
imp 33203 89
imp 33204 89
imp 28532 33205
imp 33206 89
imp 33207 89
imp 6702 33208
imp 33209 89
imp 33210 89
all 33211
imp 33212 89
imp 2272 33213
imp 33214 6765
imp 33215 89
= 3484 2282
imp 33217 89
all 33218
imp 33219 89
imp 33220 2585
= 8033 680
imp 33222 89
all 33223
imp 33224 89
imp 33225 206
imp 33226 89
imp 33221 33227
imp 33228 89
imp 33216 33229
imp 33197 33230
imp 2272 33231
all 33232
= 8280 0
imp 33234 1233
= 64 8369
imp 33236 89
imp 1727 33237
imp 33238 89
imp 33239 89
all 33240
imp 33241 89
imp 33234 89
imp 33243 1433
imp 1427 33244
imp 33245 89
imp 33242 33246
imp 33247 89
imp 33248 89
imp 33235 33249
imp 33250 89
imp 33251 89
imp 1715 33252
imp 33253 89
imp 33254 89
all 33255
imp 33256 89
imp 1714 33257
imp 33258 1750
imp 33259 89
imp 1224 9863
imp 33261 89
imp 33262 89
all 33263
imp 33264 89
imp 33265 32524
imp 33266 89
imp 33267 89
imp 28557 33268
imp 33269 89
imp 33270 89
imp 1416 33271
imp 33272 89
imp 33273 89
all 33274
imp 33275 89
imp 1714 33276
imp 33277 2853
imp 33278 89
= 752 3505
imp 33280 89
all 33281
imp 33282 89
imp 33283 2585
= 8274 127
imp 33285 89
all 33286
imp 33287 89
imp 33288 206
imp 33289 89
imp 33284 33290
imp 33291 89
imp 33279 33292
imp 33260 33293
imp 1714 33294
all 33295
all 33296
all 33297
imp 33298 89
imp 9488 33299
mp 33298 5748 5748
intro 33301
intro 33302
mp 33300 5748 33303
intro 33304
dne 33305
spec 33297 142 33306
spec 33233 127 33307
spec 33170 5 33308
mp 2635 33309 5748
mp 33108 33310 5748
mp 28024 33311 5748
mp 33074 5748 5748
intro 33313
intro 33314
mp 33081 33312 33315
intro 33316
dne 33317
= 1344 1249
imp 33319 89
all 33320
imp 33321 89
imp 16793 89
imp 33323 6085
imp 6658 33324
spec 225 142 5748
spec 33325 810 33326
= 5618 6
imp 33328 89
all 33329
imp 33330 89
imp 33331 6658
spec 464 142 5748
spec 33332 810 33333
mp 33056 33334 5748
mp 33322 33327 33335
mp 33067 33336 5748
mp 33072 33318 33337
subst 1687 5 127 33338 6045
= 7670 3625
imp 33340 89
all 33341
imp 33342 89
+ 3630 777
= 17 33344
imp 33345 89
all 33346
imp 33347 89
imp 33348 89
imp 33343 33349
imp 33350 89
imp 33351 89
imp 14258 33352
imp 33353 89
imp 33354 89
imp 393 33355
imp 33356 89
imp 33357 89
all 33358
imp 33359 89
imp 33360 89
all 33361
imp 33362 89
imp 7929 8475
imp 33082 8475
imp 5096 7946
all 33366
all 33367
imp 33368 13423
imp 33369 89
imp 33370 89
imp 393 33371
imp 33372 89
imp 33373 89
all 33374
imp 33375 89
imp 33376 89
all 33377
imp 33378 89
imp 33379 33085
imp 33380 89
imp 33381 89
all 33382
imp 33383 89
imp 33091 7975
imp 7969 33385
imp 33386 89
imp 33384 33387
imp 33388 89
imp 33389 89
imp 33365 33390
imp 33391 89
imp 33392 89
imp 33364 33393
imp 33394 89
imp 33395 89
all 33396
imp 33397 89
imp 7924 33398
imp 7991 2636
imp 33400 89
imp 33399 33401
imp 33402 89
= 261 1249
imp 33404 89
imp 8037 5536
imp 33109 5536
imp 3538 8054
all 33408
all 33409
imp 33410 9643
imp 33411 89
imp 33412 89
imp 393 33413
imp 33414 89
imp 33415 89
all 33416
imp 33417 89
imp 33418 89
all 33419
imp 33420 89
imp 33421 33112
imp 33422 89
imp 33423 89
all 33424
imp 33425 89
imp 33118 8083
imp 8077 33427
imp 33428 89
imp 33426 33429
imp 33430 89
imp 33431 89
imp 33407 33432
imp 33433 89
imp 33434 89
imp 33406 33435
imp 33436 89
imp 33437 89
all 33438
imp 33439 89
imp 8032 33440
imp 8099 8475
imp 33442 89
imp 33441 33443
imp 33444 89
= 7846 3847
imp 33446 89
all 33447
imp 33448 89
+ 3852 810
= 17 33450
imp 33451 89
all 33452
imp 33453 89
imp 33454 89
imp 33449 33455
imp 33456 89
imp 33457 89
imp 15945 33458
imp 33459 89
imp 33460 89
imp 393 33461
imp 33462 89
imp 33463 89
all 33464
imp 33465 89
imp 33466 89
all 33467
imp 33468 89
imp 29533 206
imp 33469 33470
imp 33445 33471
imp 33405 33472
imp 2553 33473
= 673 1511
imp 33475 89
imp 8278 2862
imp 33171 2862
imp 3500 8296
all 33479
all 33480
imp 33481 9736
imp 33482 89
imp 33483 89
imp 393 33484
imp 33485 89
imp 33486 89
all 33487
imp 33488 89
imp 33489 89
all 33490
imp 33491 89
imp 33492 33174
imp 33493 89
imp 33494 89
all 33495
imp 33496 89
imp 33180 8325
imp 8319 33498
imp 33499 89
imp 33497 33500
imp 33501 89
imp 33502 89
imp 33478 33503
imp 33504 89
imp 33505 89
imp 33477 33506
imp 33507 89
imp 33508 89
all 33509
imp 33510 89
imp 8273 33511
imp 8341 5536
imp 33513 89
imp 33512 33514
imp 33515 89
imp 33368 5116
imp 33517 89
imp 33518 89
imp 393 33519
imp 33520 89
imp 33521 89
all 33522
imp 33523 89
imp 33524 89
all 33525
imp 33526 89
imp 33527 6768
imp 33516 33528
imp 33476 33529
imp 2272 33530
all 33531
= 680 2282
imp 33533 89
imp 33234 1350
imp 10696 33237
imp 33536 89
imp 33537 89
all 33538
imp 33539 89
imp 33243 8418
imp 8411 33541
imp 33542 89
imp 33540 33543
imp 33544 89
imp 33545 89
imp 33535 33546
imp 33547 89
imp 33548 89
imp 10682 33549
imp 33550 89
imp 33551 89
all 33552
imp 33553 89
imp 8359 33554
imp 33555 10718
imp 33556 89
imp 8057 1082
imp 33558 89
imp 33559 89
imp 393 33560
imp 33561 89
imp 33562 89
all 33563
imp 33564 89
imp 33565 89
all 33566
imp 33567 89
imp 33568 6871
imp 33557 33569
imp 33534 33570
imp 6799 33571
all 33572
all 33573
= 127 3505
imp 33575 89
= 8369 0
imp 33577 1350
= 64 8624
imp 33579 89
imp 12555 33580
imp 33581 89
imp 33582 89
all 33583
imp 33584 89
imp 33577 89
imp 33586 8682
imp 8676 33587
imp 33588 89
imp 33585 33589
imp 33590 89
imp 33591 89
imp 33578 33592
imp 33593 89
imp 33594 89
imp 12541 33595
imp 33596 89
imp 33597 89
all 33598
imp 33599 89
imp 8616 33600
imp 33601 12574
imp 33602 89
imp 8299 1082
imp 33604 89
imp 33605 89
imp 393 33606
imp 33607 89
imp 33608 89
all 33609
imp 33610 89
imp 33611 89
all 33612
imp 33613 89
imp 33614 2703
imp 33603 33615
imp 33576 33616
imp 2626 33617
all 33618
all 33619
all 33620
= 8624 0
imp 33622 1350
= 64 8793
imp 33624 89
imp 1541 33625
imp 33626 89
imp 33627 89
all 33628
imp 33629 89
imp 33622 89
imp 33631 1598
imp 1552 33632
imp 33633 89
imp 33630 33634
imp 33635 89
imp 33636 89
imp 33623 33637
imp 33638 89
imp 33639 89
imp 1508 33640
imp 33641 89
imp 33642 89
all 33643
imp 33644 89
imp 2635 33645
imp 33646 2663
imp 33647 89
imp 33648 2704
imp 2628 33649
imp 2626 33650
all 33651
all 33652
all 33653
all 33654
spec 2712 3534 5748
spec 33655 810 33656
spec 33621 142 33657
spec 33574 673 33658
spec 33532 261 33659
spec 33474 1 33660
mp 2635 33661 5748
mp 33067 33662 5748
mp 33403 33663 5748
mp 33363 33664 5748
mp 28043 33665 5748
subst 2585 1 0 33666 6191
add0 127
law 33668
subst 14773 0 1 33667 33669
subst 33068 127 5 33339 33670
= 16357 0
imp 33672 1350
= 64 28666
imp 33674 89
imp 1541 33675
imp 33676 89
imp 33677 89
all 33678
imp 33679 89
imp 33672 89
imp 33681 1598
imp 1552 33682
imp 33683 89
imp 33680 33684
imp 33685 89
imp 33686 89
imp 33673 33687
imp 33688 89
imp 33689 89
imp 1508 33690
imp 33691 89
imp 33692 89
all 33693
imp 33694 89
imp 2635 33695
imp 33696 2663
imp 33697 89
imp 28667 1509
imp 4750 28670
imp 33700 89
imp 33701 89
all 33702
imp 33703 89
imp 33704 28679
imp 33705 89
imp 33706 89
imp 33699 33707
imp 33708 89
imp 33709 89
imp 4736 33710
imp 33711 89
imp 33712 89
all 33713
imp 33714 89
imp 2553 33715
imp 33716 4769
imp 33717 89
= 127 25
imp 29533 33719
imp 28665 33720
imp 33718 33721
imp 28694 2273
imp 21161 28697
imp 33724 89
imp 33725 89
all 33726
imp 33727 89
imp 33728 28706
imp 33729 89
imp 33730 89
imp 33723 33731
imp 33732 89
imp 33733 89
imp 21146 33734
imp 33735 89
imp 33736 89
all 33737
imp 33738 89
imp 2272 33739
imp 33740 22738
imp 33741 89
imp 13838 5696
imp 33743 89
imp 33744 89
all 33745
imp 33746 89
imp 33747 28729
imp 33748 89
imp 33749 89
imp 5694 33750
imp 33751 89
imp 33752 89
imp 13824 33753
imp 33754 89
imp 33755 89
all 33756
imp 33757 89
imp 2272 33758
imp 33759 13860
imp 33760 89
imp 28765 10800
imp 33761 33762
imp 33742 33763
all 33764
all 28843
= 18722 0
imp 33767 1350
* 3505 261
= 64 33769
imp 33770 89
imp 14319 33771
imp 33772 89
imp 33773 89
all 33774
imp 33775 89
imp 33767 89
imp 33777 7799
imp 7793 33778
imp 33779 89
imp 33776 33780
imp 33781 89
imp 33782 89
imp 33768 33783
imp 33784 89
imp 33785 89
imp 14305 33786
imp 33787 89
imp 33788 89
all 33789
imp 33790 89
imp 7748 33791
imp 33792 14338
imp 33793 89
imp 7784 1588
imp 33795 89
imp 33796 89
all 33797
imp 33798 89
imp 1553 7799
imp 7793 33800
imp 33801 89
imp 33799 33802
imp 33803 89
imp 33804 89
imp 1572 33805
imp 33806 89
imp 33807 89
imp 7754 33808
imp 33809 89
imp 33810 89
all 33811
imp 33812 89
imp 7748 33813
imp 33814 7817
imp 33815 89
imp 33816 2530
imp 28892 33817
imp 33794 33818
all 33819
all 33820
all 33821
imp 207 33822
imp 5545 33823
imp 14369 2457
imp 33825 89
imp 33826 89
all 33827
imp 33828 89
imp 2425 7975
imp 7969 33830
imp 33831 89
imp 33829 33832
imp 33833 89
imp 33834 89
imp 2455 33835
imp 33836 89
imp 33837 89
imp 14355 33838
imp 33839 89
imp 33840 89
all 33841
imp 33842 89
imp 7924 33843
imp 33844 14391
imp 33845 89
imp 14414 2479
imp 33847 89
imp 33848 89
all 33849
imp 33850 89
imp 2274 7975
imp 7969 33852
imp 33853 89
imp 33851 33854
imp 33855 89
imp 33856 89
imp 2477 33857
imp 33858 89
imp 33859 89
imp 14400 33860
imp 33861 89
imp 33862 89
all 33863
imp 33864 89
imp 7924 33865
imp 33866 14433
imp 33867 89
imp 33868 22982
imp 33846 33869
all 33870
all 33871
all 33872
imp 207 33873
imp 2454 33874
all 33875
spec 2579 142 5748
spec 33876 680 33877
spec 33824 261 33878
mp 9488 5748 5748
intro 33880
intro 33881
mp 33300 5748 33882
intro 33883
dne 33884
mp 9488 33879 33885
imp 15956 441
imp 33445 33887
imp 16261 33174
imp 33889 89
imp 33890 89
all 33891
imp 33892 89
imp 33893 33500
imp 33894 89
imp 33895 89
imp 33172 33896
imp 33897 89
imp 33898 89
imp 16247 33899
imp 33900 89
imp 33901 89
all 33902
imp 33903 89
imp 8273 33904
imp 33905 16280
imp 33906 89
imp 20699 441
imp 33907 33908
all 33909
imp 33260 1703
all 33911
all 33912
spec 1756 3534 5748
spec 33913 810 33914
spec 33910 673 33915
spec 33888 261 33916
mp 33403 33917 5748
mp 33363 33918 5748
mp 11087 11088 33919
mp 11083 33920 11144
intro 33921
mp 2274 33886 33922
spec 33766 17 33923
spec 33765 5 33924
spec 33722 1 33925
s 16357
+ 33927 1
* 17081 1511
s 33929
= 33928 33930
imp 33931 89
all 33932
imp 33933 89
* 1 33930
+ 33935 16357
= 2282 33936
imp 33937 89
all 33938
imp 33939 89
imp 33940 89
imp 33934 33941
imp 33942 89
= 7846 33930
imp 33944 89
all 33945
imp 33946 89
+ 33935 810
= 2282 33948
imp 33949 89
all 33950
imp 33951 89
imp 33952 89
imp 33947 33953
imp 33954 89
* 17189 2282
s 33956
= 12103 33957
imp 33958 89
all 33959
imp 33960 89
* 1 33957
+ 33962 1249
= 3505 33963
imp 33964 89
all 33965
imp 33966 89
imp 33967 89
imp 33961 33968
imp 33969 89
= 7 33957
imp 33971 89
all 33972
imp 33973 89
+ 33962 5
= 3505 33975
imp 33976 89
all 33977
imp 33978 89
imp 33979 89
imp 33974 33980
imp 33981 89
= 810 1
imp 33982 33983
imp 33970 33984
* 17314 3505
s 33986
= 184 33987
imp 33988 89
all 33989
imp 33990 89
* 1 33987
+ 33992 17
= 3534 33993
imp 33994 89
all 33995
imp 33996 89
imp 33997 89
imp 33991 33998
imp 33999 89
= 7 33987
imp 34001 89
all 34002
imp 34003 89
+ 33992 5
= 3534 34005
imp 34006 89
all 34007
imp 34008 89
imp 34009 89
imp 34004 34010
imp 34011 89
imp 34012 119
imp 34000 34013
all 34014
* 282 3534
s 34016
= 184 34017
imp 34018 89
all 34019
imp 34020 89
* 1 34017
+ 34022 17
= 3496 34023
imp 34024 89
all 34025
imp 34026 89
imp 34027 89
imp 34021 34028
imp 34029 89
= 7 34017
imp 34031 89
all 34032
imp 34033 89
+ 34022 5
= 3496 34035
imp 34036 89
all 34037
imp 34038 89
imp 34039 89
imp 34034 34040
imp 34041 89
imp 34042 119
imp 34030 34043
all 34044
all 34045
= 7681 350
imp 34047 89
all 34048
imp 34049 89
imp 34050 89
imp 348 34051
imp 34052 89
= 7681 362
imp 34054 89
all 34055
imp 34056 89
imp 34057 89
imp 361 34058
imp 34059 89
imp 34060 119
imp 34053 34061
all 34062
all 34063
all 34064
spec 375 1511 5748
spec 34065 1249 34066
spec 34046 3623 34067
spec 34015 777 34068
spec 33985 14062 34069
mp 33955 34070 5748
mp 33943 34071 5748
subst 4771 777 14062 34072 5748
mp 33698 33926 34073
mp 28024 34074 5748
mp 28043 34075 5748
subst 13874 8 127 33671 34076
mp 13873 5748 34077
intro 34078
mp 33079 5748 5748
intro 34080
intro 34081
mp 33081 33312 34082
intro 34083
dne 34084
= 810 142
spec 12654 142 12655
subst 2629 142 810 5748 10667
mp 34086 34087 34088
mp 33078 34085 34089
subst 1687 5 0 34090 6045
imp 7960 2639
imp 34092 89
imp 34093 89
all 34094
imp 34095 89
imp 2645 7975
imp 7969 34097
imp 34098 89
imp 34096 34099
imp 34100 89
imp 34101 89
imp 5665 34102
imp 34103 89
imp 34104 89
imp 7930 34105
imp 34106 89
imp 34107 89
all 34108
imp 34109 89
imp 7924 34110
imp 34111 7993
imp 34112 89
imp 8068 9482
imp 34114 89
imp 34115 89
all 34116
imp 34117 89
imp 9488 8083
imp 8077 34119
imp 34120 89
imp 34118 34121
imp 34122 89
imp 34123 89
imp 9888 34124
imp 34125 89
imp 34126 89
imp 8038 34127
imp 34128 89
imp 34129 89
all 34130
imp 34131 89
imp 8032 34132
imp 34133 8101
imp 34134 89
imp 34135 2266
imp 33469 34136
imp 33445 34137
imp 8032 34138
imp 8310 1418
imp 34140 89
imp 34141 89
all 34142
imp 34143 89
imp 1234 8325
imp 8319 34145
imp 34146 89
imp 34144 34147
imp 34148 89
imp 34149 89
imp 1417 34150
imp 34151 89
imp 34152 89
imp 8279 34153
imp 34154 89
imp 34155 89
all 34156
imp 34157 89
imp 8273 34158
imp 34159 8343
imp 34160 89
imp 34161 6793
imp 33527 34162
imp 33516 34163
imp 8273 34164
all 34165
imp 8399 1418
imp 34167 89
imp 34168 89
all 34169
imp 34170 89
imp 1234 8418
imp 8411 34172
imp 34173 89
imp 34171 34174
imp 34175 89
imp 34176 89
imp 1417 34177
imp 34178 89
imp 34179 89
imp 8365 34180
imp 34181 89
imp 34182 89
all 34183
imp 34184 89
imp 8359 34185
imp 34186 8436
imp 34187 89
imp 34188 1687
imp 33568 34189
imp 33557 34190
imp 8359 34191
all 34192
all 34193
imp 1323 33580
imp 34195 89
imp 34196 89
all 34197
imp 34198 89
imp 33586 1288
imp 1248 34200
imp 34201 89
imp 34199 34202
imp 34203 89
imp 34204 89
imp 33578 34205
imp 34206 89
imp 34207 89
imp 2762 34208
imp 34209 89
imp 34210 89
all 34211
imp 34212 89
imp 2626 34213
imp 34214 2784
imp 34215 89
imp 34216 2756
imp 2626 34217
all 34218
all 34219
all 34220
spec 2792 3534 5748
spec 34221 810 34222
spec 34194 673 34223
spec 34166 261 34224
spec 34139 1 34225
subst 2591 142 810 5748 5748
mp 7924 34226 34227
mp 33403 34228 5748
mp 33363 34229 5748
imp 1651 1233
imp 1180 860
all 34232
all 34233
imp 34234 1367
imp 34235 89
imp 34236 89
imp 393 34237
imp 34238 89
imp 34239 89
all 34240
imp 34241 89
imp 34242 89
all 34243
imp 34244 89
imp 34245 9482
imp 34246 89
imp 34247 89
all 34248
imp 34249 89
imp 9488 1619
imp 1685 34251
imp 34252 89
imp 34250 34253
imp 34254 89
imp 34255 89
imp 27918 34256
imp 34257 89
imp 34258 89
imp 34231 34259
imp 34260 89
imp 34261 89
all 34262
imp 34263 89
imp 2591 34264
imp 2592 1415
imp 34266 89
imp 34265 34267
imp 34268 89
subst 34269 142 810 5748 5748
mp 34113 34230 34270
subst 2585 1 673 34271 6191
imp 18328 33085
imp 34273 89
imp 34274 89
all 34275
imp 34276 89
imp 34277 33387
imp 34278 89
imp 34279 89
imp 33083 34280
imp 34281 89
imp 34282 89
imp 18314 34283
imp 34284 89
imp 34285 89
all 34286
imp 34287 89
imp 7924 34288
imp 34289 18347
imp 34290 89
imp 33109 1415
imp 8068 33112
imp 34293 89
imp 34294 89
all 34295
imp 34296 89
imp 34297 33429
imp 34298 89
imp 34299 89
imp 34292 34300
imp 34301 89
imp 34302 89
imp 8038 34303
imp 34304 89
imp 34305 89
all 34306
imp 34307 89
imp 8032 34308
imp 34309 8101
imp 34310 89
imp 34311 25712
imp 33445 34312
imp 33171 1415
imp 8310 33174
imp 34315 89
imp 34316 89
all 34317
imp 34318 89
imp 34319 33500
imp 34320 89
imp 34321 89
imp 34314 34322
imp 34323 89
imp 34324 89
imp 8279 34325
imp 34326 89
imp 34327 89
all 34328
imp 34329 89
imp 8273 34330
imp 34331 8343
imp 34332 89
imp 34333 119
imp 33907 34334
all 34335
imp 33234 1415
imp 1224 33237
imp 34338 89
imp 34339 89
all 34340
imp 34341 89
imp 34342 33246
imp 34343 89
imp 34344 89
imp 34337 34345
imp 34346 89
imp 34347 89
imp 1416 34348
imp 34349 89
imp 34350 89
all 34351
imp 34352 89
imp 1714 34353
imp 34354 2853
imp 34355 89
imp 34356 119
imp 33260 34357
all 34358
all 34359
spec 2860 3534 5748
spec 34360 810 34361
spec 34336 673 34362
spec 34313 127 34363
mp 33403 34364 5748
imp 1651 2273
imp 3619 860
all 34367
all 34368
imp 34369 8656
imp 34370 89
imp 34371 89
imp 393 34372
imp 34373 89
imp 34374 89
all 34375
imp 34376 89
imp 34377 89
all 34378
imp 34379 89
imp 34380 33112
imp 34381 89
imp 34382 89
all 34383
imp 34384 89
imp 33118 1619
imp 1685 34386
imp 34387 89
imp 34385 34388
imp 34389 89
imp 34390 89
imp 33110 34391
imp 34392 89
imp 34393 89
imp 34366 34394
imp 34395 89
imp 34396 89
all 34397
imp 34398 89
imp 2591 34399
imp 2592 1509
imp 34401 89
imp 34400 34402
imp 34403 89
subst 34404 142 810 5748 5748
mp 34291 34365 34405
subst 2266 673 127 34406 25724
subst 14208 127 673 34407 14210
subst 14208 673 1 34272 34408
subst 33068 0 5 34091 34409
subst 13874 8 127 34410 34076
mp 13873 5748 34411
intro 34412
mp 33067 34079 34413
intro 34414
dne 34415
intro 34416
mp 33057 5748 34417
= 13 0
= 7749 3845
imp 34420 89
all 34421
imp 34422 89
= 7925 5100
imp 34424 89
all 34425
imp 34426 89
imp 12666 12646
imp 34427 34428
= 8033 17
imp 34430 89
all 34431
imp 34432 89
imp 123 12038
imp 34433 34434
all 34435
spec 140 810 5748
spec 34436 3623 34437
spec 34429 142 34438
spec 117 810 5748
mp 34423 34439 34440
mp 33061 34441 5748
mp 33078 34085 34442
subst 1687 5 0 34443 6045
= 2 0
= 12103 1249
imp 34446 89
all 34447
imp 34448 89
spec 196 810 5748
= 12187 673
imp 34451 89
all 34452
imp 34453 89
imp 6658 12666
imp 34454 34455
= 8709 17
imp 34457 89
all 34458
imp 34459 89
imp 123 12313
imp 34460 34461
all 34462
spec 140 3623 5748
spec 34463 142 34464
spec 34456 810 34465
mp 33061 34466 5748
imp 16793 6658
spec 125 142 5748
spec 34468 810 34469
mp 33066 34470 5748
mp 33322 34467 34471
mp 34449 34450 34472
intro 34473
mp 33067 33662 34474
mp 33403 34475 5748
mp 33363 34476 5748
mp 28043 34477 5748
subst 2585 1 0 34478 6191
subst 34445 0 1 34479 31939
subst 34419 0 5 34444 34480
subst 13874 8 0 34481 34076
intro 34482
mp 33062 34418 34483
intro 34484
mp 33065 5748 34485
intro 34486
gen 34487
mp 33025 33052 34488
intro 34489
dne 34490
mp 33023 5748 34491
intro 34492
gen 34493
mp 28526 28531 34494
intro 34495
dne 34496
intro 34497
intro 34498
intro 34499
gen 34500
gen 34501
gen 34502
mp 32779 33015 34503
intro 34504
intro 34505
* 262 673
s 34507
= 752 34508
imp 34509 89
all 34510
imp 34511 89
* 1 34508
+ 34513 127
= 680 34514
imp 34515 89
all 34516
imp 34517 89
imp 34518 89
imp 34512 34519
imp 34520 89
* 876 680
s 34522
= 7 34523
imp 34524 89
all 34525
imp 34526 89
* 1 34523
+ 34528 5
= 777 34529
imp 34530 89
all 34531
imp 34532 89
imp 34533 89
imp 34527 34534
imp 34535 89
imp 27187 2585
= 6800 127
imp 34538 89
all 34539
imp 34540 89
imp 34541 206
imp 34542 89
imp 34537 34543
imp 34544 89
imp 2855 34545
imp 29151 34546
imp 1714 34547
all 34548
all 34549
all 34550
imp 34551 89
imp 207 34552
imp 34553 89
imp 34536 34554
= 1344 810
imp 34556 89
all 34557
imp 34558 89
= 3504 810
imp 34560 89
all 34561
imp 34562 89
= 1344 262
imp 34564 89
all 34565
imp 34566 89
= 1503 876
imp 34568 89
all 34569
imp 34570 89
imp 6085 6658
imp 34571 34572
imp 123 6781
imp 8145 34574
all 34575
spec 140 142 5748
spec 34576 259 34577
spec 34573 777 34578
spec 117 142 5748
mp 34567 34579 34580
mp 34563 34581 5748
mp 34559 5748 34582
spec 34555 17 34583
mp 34521 34584 5748
mp 32791 34506 34585
intro 34586
mp 32590 5748 5748
intro 34588
intro 34589
mp 32592 5748 34590
intro 34591
dne 34592
mp 32590 34587 34593
intro 34594
mp 1129 5748 5748
intro 34596
intro 34597
mp 32592 5748 34598
intro 34599
dne 34600
mp 1129 34595 34601
intro 34602
mp 32593 5748 5748
intro 34604
intro 34605
mp 32595 5748 34606
intro 34607
dne 34608
mp 32593 34603 34609
intro 34610
mp 32575 5748 5748
intro 34612
intro 34613
mp 32595 5748 34614
intro 34615
dne 34616
mp 32575 34611 34617
intro 34618
mp 32596 34619 5748
mp 32782 5748 34620
intro 34621
gen 34622
mp 32598 5748 34623
intro 34624
dne 34625
mp 32745 5748 34626
intro 34627
gen 34628
mp 32601 32705 34629
intro 34630
dne 34631
mp 32556 5748 34632
intro 34633
gen 34634
mp 32499 32516 34635
intro 34636
dne 34637
intro 34638
gen 34639
intro 34640
intro 34641
gen 34642
mp 32243 32497 34643
mp 32192 32208 34644
intro 34645
mp 2937 5748 5748
intro 34647
intro 34648
mp 2939 5748 34649
intro 34650
dne 34651
mp 2937 34646 34652
intro 34653
mp 2939 5748 27692
intro 34655
dne 34656
mp 766 34654 34657
intro 34658
mp 2940 5748 5748
intro 34660
intro 34661
mp 2942 5748 34662
intro 34663
dne 34664
mp 2940 34659 34665
intro 34666
mp 2942 5748 26651
intro 34668
dne 34669
mp 393 34667 34670
intro 34671
mp 2943 34672 5748
mp 32158 5748 34673
intro 34674
gen 34675
mp 2945 5748 34676
intro 34677
dne 34678
mp 32117 5748 34679
intro 34680
gen 34681
mp 2948 5748 34682
intro 34683
dne 34684
intro 34685
gen 34686
gen 34687
gen 34688
mp 2994 32089 34689
intro 34690
mp 2852 5748 5748
intro 34692
intro 34693
mp 2854 5748 34694
intro 34695
dne 34696
mp 1748 34697 5748
subst 2585 1 0 34698 6191
mp 1749 5748 5748
intro 34700
intro 34701
mp 1751 5748 34702
intro 34703
dne 34704
mp 1748 34705 5748
subst 2074 0 1 34699 34706
mp 119 5748 34707
intro 34708
imp 27991 2074
imp 2781 34710
imp 4877 2639
imp 34712 89
imp 34713 89
all 34714
imp 34715 89
imp 34716 2648
imp 34717 89
imp 34718 89
imp 2950 34719
imp 34720 89
imp 34721 89
imp 4863 34722
imp 34723 89
imp 34724 89
all 34725
imp 34726 89
imp 28040 119
imp 34727 34728
all 34729
imp 7345 119
imp 7543 34731
all 34732
all 34733
spec 2833 17 5748
spec 34734 127 34735
spec 34730 5 34736
spec 34711 1 34737
mp 1747 5748 5748
intro 34739
intro 34740
mp 1751 5748 34741
intro 34742
dne 34743
mp 1714 34744 5748
mp 1746 34738 34745
mp 2851 5748 5748
intro 34747
intro 34748
mp 2854 5748 34749
intro 34750
dne 34751
mp 1714 34752 5748
mp 2850 34746 34753
mp 119 5748 34754
intro 34755
mp 1748 34709 34756
intro 34757
dne 34758
intro 34759
intro 34760
gen 34761
gen 34762
gen 34763
gen 34764
mp 2861 34691 34765
intro 34766
imp 4877 1588
imp 34768 89
imp 34769 89
all 34770
imp 34771 89
imp 34772 1601
imp 34773 89
imp 34774 89
imp 1716 34775
imp 34776 89
imp 34777 89
imp 4863 34778
imp 34779 89
imp 34780 89
all 34781
= 1379 261
imp 34783 89
imp 1541 34784
imp 34785 89
imp 34786 89
all 34787
imp 34788 89
imp 24346 89
imp 1553 34790
imp 1552 34791
imp 34792 89
imp 34789 34793
imp 34794 89
imp 34795 89
imp 1510 34796
imp 34797 89
imp 34798 89
imp 1508 34799
imp 34800 89
= 1058 673
imp 34802 89
imp 4750 34803
imp 34804 89
imp 34805 89
all 34806
imp 34807 89
= 2320 127
imp 34809 89
all 34810
imp 34811 89
imp 34812 89
imp 2274 34813
imp 2261 34814
imp 34815 89
imp 34808 34816
imp 34817 89
imp 34818 89
imp 21127 34819
imp 34820 89
imp 34821 89
imp 4736 34822
imp 34823 89
imp 2312 2479
imp 34825 89
imp 34826 89
all 34827
imp 34828 89
imp 34829 2487
imp 34830 89
imp 34831 89
imp 2281 34832
imp 34833 89
imp 34834 89
imp 2280 34835
imp 34836 89
imp 34837 28373
imp 34824 34838
= 4518 680
imp 34840 89
imp 21161 34841
imp 34842 89
imp 34843 89
all 34844
imp 34845 89
= 6742 142
imp 34847 89
all 34848
imp 34849 89
imp 34850 89
imp 2645 34851
imp 6741 34852
imp 34853 89
imp 34846 34854
imp 34855 89
imp 34856 89
imp 21147 34857
imp 34858 89
imp 34859 89
imp 21146 34860
imp 34861 89
imp 19944 25827
imp 34862 34863
all 34864
imp 8475 2636
imp 17654 20401
imp 34867 89
imp 34868 89
all 34869
imp 34870 89
imp 34871 20414
imp 34872 89
imp 34873 89
imp 34866 34874
imp 34875 89
imp 34876 89
imp 17640 34877
imp 34878 89
imp 20003 28615
imp 34879 34880
all 34881
all 34882
imp 5536 1350
imp 14319 20480
imp 34885 89
imp 34886 89
all 34887
imp 34888 89
imp 34889 20493
imp 34890 89
imp 34891 89
imp 34884 34892
imp 34893 89
imp 34894 89
imp 14305 34895
imp 34896 89
imp 7784 5539
imp 34898 89
imp 34899 89
all 34900
imp 34901 89
imp 5545 7799
imp 7793 34903
imp 34904 89
imp 34902 34905
imp 34906 89
imp 34907 89
imp 10004 34908
imp 34909 89
imp 34910 89
imp 7754 34911
imp 34912 89
imp 34913 1610
imp 34897 34914
all 34915
all 34916
all 34917
imp 14369 1543
imp 34919 89
imp 34920 89
all 34921
imp 34922 89
imp 1553 20595
imp 7969 34924
imp 34925 89
imp 34923 34926
imp 34927 89
imp 34928 89
imp 1510 34929
imp 34930 89
imp 34931 89
imp 14355 34932
imp 34933 89
imp 8224 1610
imp 34934 34935
all 34936
all 34937
all 34938
all 34939
spec 1617 261 5748
spec 34940 142 34941
spec 34918 127 34942
spec 34883 5 34943
spec 34865 17 34944
spec 34839 1 34945
mp 34801 34946 5748
mp 34780 34947 5748
mp 21633 5748 34948
intro 34949
gen 34950
mp 34782 5748 34951
intro 34952
dne 34953
mp 37 5748 34954
intro 34955
gen 34956
mp 2811 5748 34957
intro 34958
dne 34959
intro 34960
intro 34961
gen 34962
gen 34963
gen 34964
gen 34965
mp 2834 34767 34966
intro 34967
imp 1183 4599
imp 34969 89
imp 34970 89
imp 393 34971
imp 34972 89
imp 34973 89
all 34974
imp 34975 89
imp 34976 89
all 34977
imp 34978 89
imp 6588 1708
imp 34979 34980
imp 1295 5194
imp 34982 89
imp 34983 89
imp 393 34984
imp 34985 89
imp 34986 89
all 34987
imp 34988 89
imp 34989 89
all 34990
imp 34991 89
imp 5367 2620
imp 34992 34993
all 34994
imp 6767 1687
imp 20879 34996
all 34997
all 34998
imp 2635 34999
spec 2760 127 5748
spec 35000 17 35001
mp 2626 35002 5748
spec 34995 5 35003
spec 34981 1 35004
mp 1093 35005 5748
mp 2702 35006 5748
intro 35007
intro 35008
intro 35009
intro 35010
gen 35011
gen 35012
gen 35013
gen 35014
gen 35015
mp 2793 34968 35016
intro 35017
imp 6585 1708
imp 34979 35019
imp 5364 2620
imp 34992 35021
all 35022
imp 6761 1687
imp 20879 35024
all 35025
all 35026
imp 1248 35027
spec 2748 127 5748
spec 35028 17 35029
mp 1427 5748 5748
intro 35031
intro 35032
mp 2625 5748 35033
intro 35034
dne 35035
mp 1427 35030 35036
spec 35023 5 35037
spec 35020 1 35038
mp 1093 35039 5748
imp 6588 6585
imp 2635 35041
imp 5612 5609
imp 1693 35043
all 35044
spec 2753 5 5748
spec 35045 127 35046
spec 35042 1 35047
mp 2626 35048 5748
mp 2702 35049 5748
mp 2696 35040 35050
intro 35051
intro 35052
gen 35053
gen 35054
intro 35055
gen 35056
gen 35057
mp 2761 35018 35058
intro 35059
mp 1802 5748 5748
intro 35061
intro 35062
mp 1803 5748 35063
intro 35064
dne 35065
mp 1693 35066 5748
intro 35067
intro 35068
gen 35069
gen 35070
gen 35071
mp 2754 35060 35072
intro 35073
= 52 17
imp 35075 89
imp 1727 35076
imp 35077 89
imp 35078 89
all 35079
imp 35080 89
= 1428 51
imp 35082 89
all 35083
imp 35084 89
imp 35085 89
imp 2454 35086
imp 1427 35087
imp 35088 89
imp 35081 35089
imp 35090 89
imp 35091 89
imp 4056 35092
imp 35093 89
imp 35094 89
imp 1715 35095
imp 35096 89
imp 1233 1350
imp 1323 1418
imp 35099 89
imp 35100 89
all 35101
imp 35102 89
imp 35103 2685
imp 35104 89
imp 35105 89
imp 35098 35106
imp 35107 89
imp 35108 89
imp 2762 35109
imp 35110 89
imp 2529 2620
all 35112
imp 35111 35113
imp 30268 1687
all 35115
imp 6582 35116
all 35117
imp 22859 1687
all 35119
imp 5361 35120
all 35121
all 35122
spec 1818 127 5748
spec 35123 5 35124
spec 35118 17 35125
spec 35114 51 35126
imp 206 1350
imp 1323 2716
imp 35129 89
imp 35130 89
all 35131
imp 35132 89
= 1283 51
imp 35134 89
all 35135
imp 35136 89
imp 35137 89
imp 207 35138
imp 1248 35139
imp 35140 89
imp 35133 35141
imp 35142 89
imp 35143 89
imp 35128 35144
imp 35145 89
imp 35146 89
imp 2762 35147
imp 35148 89
imp 1727 35149
imp 1248 35150
imp 1586 2716
imp 35152 89
imp 35153 89
all 35154
imp 35155 89
= 1554 51
imp 35157 89
all 35158
imp 35159 89
imp 35160 89
imp 207 35161
imp 1552 35162
imp 35163 89
imp 35156 35164
imp 35165 89
imp 35166 89
imp 2714 35167
imp 35168 89
imp 35169 89
imp 1571 35170
imp 35171 89
imp 4515 35172
imp 1552 35173
all 35174
spec 2741 127 5748
spec 35175 17 35176
spec 35151 5 35177
mp 1427 35178 5748
mp 1093 35179 5748
mp 35097 35127 35180
spec 35019 1 35181
mp 2696 35182 5748
intro 35183
intro 35184
gen 35185
gen 35186
intro 35187
gen 35188
gen 35189
mp 2749 35074 35190
intro 35191
imp 722 2584
imp 1427 35193
spec 20844 17 20845
spec 35194 51 35195
mp 1480 35196 5748
mp 1466 35197 5748
mp 20838 20839 35198
intro 35199
dne 35200
intro 35201
mp 1467 5748 35202
imp 1057 441
imp 1129 441
all 35205
spec 1706 17 5748
mp 654 35207 31054
spec 35206 5 35208
spec 35204 1 35209
mp 875 35210 5748
mp 441 22594 35211
mp 5753 35212 22596
intro 35213
mp 206 35214 5748
intro 35215
dne 35216
intro 35217
mp 2714 5748 35218
imp 53 89
imp 875 35220
imp 35221 89
spec 2719 1 5748
mp 875 5748 5748
mp 53 35224 25018
intro 35225
mp 35222 35223 35226
intro 35227
mp 2721 5748 35228
= 51 17
spec 30584 17 30585
mp 1480 35231 5748
subst 1708 17 51 5748 12537
mp 35230 35232 35233
intro 35234
spec 1646 17 5748
mp 2725 35236 5748
mp 26675 35235 35237
intro 35238
intro 35239
intro 35240
mp 2728 35229 35241
intro 35242
mp 2731 35219 35243
intro 35244
mp 2734 35203 35245
intro 35246
intro 35247
intro 35248
gen 35249
gen 35250
gen 35251
mp 2742 35192 35252
intro 35253
imp 1586 1658
imp 35255 89
imp 35256 89
all 35257
imp 35258 89
imp 1664 1598
imp 1552 35260
imp 35261 89
imp 35259 35262
imp 35263 89
imp 35264 89
imp 1656 35265
imp 35266 89
imp 35267 89
imp 1571 35268
imp 35269 89
imp 35270 89
all 35271
imp 35272 89
imp 2635 35273
imp 35274 3948
imp 35275 89
imp 35276 206
spec 1701 127 5748
spec 35277 1 35278
imp 397 1115
all 35280
all 35281
imp 35282 25992
imp 35283 89
imp 35284 89
imp 393 35285
imp 35286 89
imp 35287 89
all 35288
imp 35289 89
imp 35290 89
all 35291
imp 35292 89
imp 397 1265
all 35294
all 35295
imp 35296 968
imp 35297 89
imp 35298 89
imp 393 35299
imp 35300 89
imp 35301 89
all 35302
imp 35303 89
imp 35304 89
all 35305
imp 35306 89
imp 35307 980
spec 982 142 5748
spec 35308 5 35309
imp 672 1265
all 35311
all 35312
imp 35313 24541
imp 35314 89
imp 35315 89
imp 393 35316
imp 35317 89
imp 35318 89
all 35319
imp 35320 89
imp 35321 89
all 35322
imp 35323 89
imp 2592 23657
spec 2596 261 5748
spec 35325 142 35326
mp 2661 35327 5748
spec 33470 17 35328
mp 2665 35329 5748
subst 35324 17 0 35330 5748
mp 35293 35310 35331
subst 4898 5 51 35332 5748
mp 29819 35279 35333
mp 206 5748 35334
intro 35335
imp 1378 1288
imp 32996 1598
all 35338
= 1428 261
imp 35340 89
all 35341
imp 35342 89
imp 35343 89
imp 875 2361
all 35345
all 35346
imp 1288 35347
imp 2635 35348
spec 2610 127 5748
spec 35349 142 35350
mp 2626 35351 5748
imp 35343 2627
imp 2627 35343
imp 35354 89
imp 35353 35355
imp 1287 9518
imp 9518 1287
imp 35358 89
imp 35357 35359
imp 35360 89
imp 2591 35361
imp 2635 35362
spec 2618 127 5748
spec 35363 142 35364
mp 2626 35365 5748
mp 2635 35366 5748
mp 35353 5748 5748
intro 35368
intro 35369
mp 35356 35367 35370
intro 35371
dne 35372
mp 35343 35373 5748
mp 2627 5748 35374
intro 35375
mp 35344 35352 35376
spec 35339 17 35377
spec 35337 5 35378
mp 2676 35379 5748
mp 15473 15476 35380
spec 6589 1 35381
mp 2702 35382 5748
mp 206 5748 35383
intro 35384
mp 2661 35336 35385
intro 35386
dne 35387
intro 35388
intro 35389
intro 35390
intro 35391
intro 35392
gen 35393
gen 35394
gen 35395
gen 35396
gen 35397
gen 35398
mp 2713 35254 35399
intro 35400
mp 1685 31568 24325
mp 31567 35402 31570
intro 35403
mp 3094 31591 35404
intro 35405
mp 2612 5748 35406
spec 92 5 5748
subst 931 5 1 5748 35408
intro 35409
mp 2200 35407 35410
intro 35411
intro 35412
intro 35413
gen 35414
gen 35415
mp 2619 35401 35416
intro 35417
imp 1007 1433
all 35419
imp 2606 35420
all 35421
imp 979 1482
all 35423
ind 2606
spec 2603 17 5748
mp 1714 35426 5748
imp 397 860
all 35428
all 35429
imp 35430 968
imp 35431 89
imp 35432 89
imp 393 35433
imp 35434 89
imp 35435 89
all 35436
imp 35437 89
imp 35438 89
all 35439
imp 35440 89
imp 35441 980
spec 982 5 5748
spec 35442 1 35443
mp 979 35444 5748
subst 1432 1 51 35445 5748
mp 2725 35427 35446
intro 35447
intro 35448
gen 35449
mp 35424 35425 35450
imp 5535 1027
all 35452
all 35453
imp 35454 25220
imp 35455 89
imp 35456 89
imp 393 35457
imp 35458 89
imp 35459 89
all 35460
imp 35461 89
imp 35462 89
all 35463
imp 35464 89
= 5 4518
imp 35466 89
imp 1727 35467
imp 35468 89
imp 35469 89
all 35470
imp 35471 89
imp 35465 35472
imp 880 1115
all 35474
all 35475
imp 35476 996
imp 35477 89
imp 35478 89
imp 393 35479
imp 35480 89
imp 35481 89
all 35482
imp 35483 89
imp 35484 89
all 35485
imp 35486 89
= 5 24079
imp 35488 89
imp 1279 35489
imp 35490 89
imp 35491 89
all 35492
imp 35493 89
imp 35487 35494
all 35495
spec 1068 17 5748
spec 35496 5 35497
spec 35473 1 35498
mp 1007 35499 5748
= 1283 21089
imp 35501 89
all 35502
imp 35503 89
= 1283 142
imp 35505 89
all 35506
imp 35507 89
imp 35508 89
imp 25043 89
imp 1598 35510
imp 34790 35511
imp 2553 35512
imp 2361 2430
imp 2325 35514
imp 2272 35515
all 35516
spec 2256 142 5748
spec 35517 1 35518
spec 35513 127 35519
mp 2635 35520 5748
imp 1727 1598
spec 35522 1 5748
mp 1057 35523 5748
mp 1288 35521 35524
mp 35509 35525 5748
subst 1597 5 1058 5748 5748
mp 35504 35526 35527
intro 35528
intro 35529
mp 1059 5748 5748
intro 35531
intro 35532
mp 1061 5748 35533
intro 35534
dne 35535
mp 1059 35530 35536
intro 35537
mp 1057 5748 5748
intro 35539
intro 35540
mp 1061 5748 35541
intro 35542
dne 35543
mp 1057 35538 35544
intro 35545
mp 1062 35546 5748
mp 1392 5748 35547
intro 35548
gen 35549
mp 1064 35500 35550
intro 35551
dne 35552
intro 35553
gen 35554
intro 35555
gen 35556
mp 35422 35451 35557
intro 35558
intro 35559
gen 35560
gen 35561
mp 2611 35418 35562
intro 35563
mp 2584 30586 30983
mp 30559 35565 30588
intro 35566
spec 1646 1 5748
mp 1645 35568 5748
mp 980 35567 35569
intro 35570
intro 35571
gen 35572
mp 2604 35564 35573
intro 35574
mp 1803 5748 24195
intro 35576
dne 35577
mp 1695 35578 5748
mp 206 5748 35579
intro 35580
imp 2850 206
imp 2696 206
all 35583
imp 1482 35584
spec 1626 5 5748
spec 35585 17 35586
mp 30518 35587 5748
spec 35582 1 35588
mp 1801 35589 35067
mp 206 5748 35590
intro 35591
mp 1695 35581 35592
intro 35593
dne 35594
intro 35595
gen 35596
intro 35597
gen 35598
gen 35599
mp 2601 35575 35600
intro 35601
intro 35579
gen 35603
intro 35604
gen 35605
gen 35606
mp 2597 35602 35607
intro 35608
= 1 18
mp 2561 5748 5748
intro 35611
intro 35612
mp 2563 5748 35613
intro 35614
dne 35615
mp 2555 35616 5748
subst 1687 5 0 35617 6045
mp 2566 5748 5748
intro 35619
intro 35620
mp 2568 5748 35621
intro 35622
dne 35623
mp 2555 35624 5748
subst 2585 1 0 35625 6191
subst 34445 0 1 35626 31939
subst 34419 0 5 35618 35627
refl 8
law 35629
subst 35610 8 0 35628 35630
mp 2556 5748 5748
intro 35632
intro 35633
mp 2558 5748 35634
intro 35635
dne 35636
mp 2555 35637 5748
subst 13874 0 8 35631 35638
mp 2530 5748 35639
intro 35640
imp 19848 1509
imp 14227 19851
imp 35643 89
imp 35644 89
all 35645
imp 35646 89
imp 19857 6747
imp 6741 35648
imp 35649 89
imp 35647 35650
imp 35651 89
imp 35652 89
imp 35642 35653
imp 35654 89
imp 35655 89
imp 14213 35656
imp 35657 89
imp 35658 89
all 35659
imp 35660 89
imp 20113 2639
imp 35662 89
imp 35663 89
all 35664
imp 35665 89
imp 35666 19936
imp 35667 89
imp 35668 89
imp 2637 35669
imp 35670 89
imp 35671 89
imp 20097 35672
imp 35673 89
imp 35674 89
all 35675
imp 35676 89
imp 30268 33719
imp 35677 35678
imp 35661 35679
= 4829 0
imp 35681 2273
= 64 4376
imp 35683 89
imp 14269 35684
imp 35685 89
imp 35686 89
all 35687
imp 35688 89
imp 35681 89
imp 35690 6850
imp 6844 35691
imp 35692 89
imp 35689 35693
imp 35694 89
imp 35695 89
imp 35682 35696
imp 35697 89
imp 35698 89
imp 14255 35699
imp 35700 89
imp 35701 89
all 35702
imp 35703 89
imp 13903 9482
imp 35705 89
imp 35706 89
all 35707
imp 35708 89
imp 35709 19995
imp 35710 89
imp 35711 89
imp 27918 35712
imp 35713 89
imp 35714 89
imp 13889 35715
imp 35716 89
imp 35717 89
all 35718
imp 35719 89
imp 6835 2639
imp 35721 89
imp 35722 89
all 35723
imp 35724 89
imp 2645 6850
imp 6844 35726
imp 35727 89
imp 35725 35728
imp 35729 89
imp 35730 89
imp 5665 35731
imp 35732 89
imp 35733 89
imp 6805 35734
imp 35735 89
imp 35736 89
all 35737
imp 35738 89
imp 35739 10800
imp 35720 35740
imp 35704 35741
all 35742
= 4376 0
imp 35744 1350
= 64 4821
imp 35746 89
imp 14319 35747
imp 35748 89
imp 35749 89
all 35750
imp 35751 89
imp 35744 89
imp 35753 7799
imp 7793 35754
imp 35755 89
imp 35752 35756
imp 35757 89
imp 35758 89
imp 35745 35759
imp 35760 89
imp 35761 89
imp 14305 35762
imp 35763 89
imp 35764 89
all 35765
imp 35766 89
imp 13950 5539
imp 35768 89
imp 35769 89
all 35770
imp 35771 89
imp 35772 34905
imp 35773 89
imp 35774 89
imp 5537 35775
imp 35776 89
imp 35777 89
imp 13936 35778
imp 35779 89
imp 35780 89
all 35781
imp 35782 89
imp 7784 9482
imp 35784 89
imp 35785 89
all 35786
imp 35787 89
imp 9488 7799
imp 7793 35789
imp 35790 89
imp 35788 35791
imp 35792 89
imp 35793 89
imp 9888 35794
imp 35795 89
imp 35796 89
imp 7754 35797
imp 35798 89
imp 35799 89
all 35800
imp 35801 89
imp 35802 2530
imp 35783 35803
imp 35767 35804
all 35805
all 35806
* 810 142
= 35808 0
imp 35809 1350
* 1249 261
= 64 35811
imp 35812 89
imp 14369 35813
imp 35814 89
imp 35815 89
all 35816
imp 35817 89
imp 35809 89
imp 35819 7975
imp 7969 35820
imp 35821 89
imp 35818 35822
imp 35823 89
imp 35824 89
imp 35810 35825
imp 35826 89
imp 35827 89
imp 14355 35828
imp 35829 89
imp 35830 89
all 35831
imp 35832 89
imp 14414 2865
imp 35834 89
imp 35835 89
all 35836
imp 35837 89
imp 2871 7975
imp 7969 35839
imp 35840 89
imp 35838 35841
imp 35842 89
imp 35843 89
imp 2863 35844
imp 35845 89
imp 35846 89
imp 14400 35847
imp 35848 89
imp 35849 89
all 35850
imp 35851 89
imp 8227 2530
imp 35852 35853
imp 35833 35854
all 35855
all 35856
all 35857
imp 207 35858
imp 2274 35859
imp 2272 35860
imp 8256 2530
imp 23030 35862
imp 23008 35863
all 35864
all 35865
all 35866
imp 207 35867
imp 2454 35868
imp 6799 35869
all 35870
spec 2541 261 5748
spec 35871 142 35872
spec 35861 127 35873
mp 2553 35874 5748
mp 1553 35875 5748
mp 1387 35876 5748
spec 35807 17 35877
spec 35743 5 35878
spec 35680 1 35879
mp 2554 5748 5748
intro 35881
intro 35882
mp 2558 5748 35883
intro 35884
dne 35885
mp 2553 35886 5748
mp 2476 35880 35887
mp 2560 5748 5748
intro 35889
intro 35890
mp 2563 5748 35891
intro 35892
dne 35893
mp 2553 35894 5748
mp 2498 35888 35895
mp 2565 5748 5748
intro 35897
intro 35898
mp 2568 5748 35899
intro 35900
dne 35901
mp 2553 35902 5748
mp 2529 35896 35903
mp 2530 5748 35904
intro 35905
mp 2555 35641 35906
intro 35907
dne 35908
intro 35909
intro 35910
intro 35911
gen 35912
gen 35913
gen 35914
intro 35915
intro 35916
gen 35917
gen 35918
gen 35919
mp 2580 35609 35920
intro 35921
= 127 18
= 142 2373
imp 35744 1415
imp 7784 35747
imp 35926 89
imp 35927 89
all 35928
imp 35929 89
imp 35930 35756
imp 35931 89
imp 35932 89
imp 35925 35933
imp 35934 89
imp 35935 89
imp 7754 35936
imp 35937 89
imp 35938 89
all 35939
imp 35940 89
= 1 18262
imp 35941 35942
imp 6701 2374
imp 19848 2374
imp 2383 6718
all 35946
all 35947
imp 35948 2404
imp 35949 89
imp 35950 89
imp 393 35951
imp 35952 89
imp 35953 89
all 35954
imp 35955 89
imp 35956 89
all 35957
imp 35958 89
= 2416 4829
imp 35960 89
imp 35959 35961
imp 35962 89
imp 35963 89
all 35964
imp 35965 89
= 6742 69
imp 35967 89
all 35968
imp 35969 89
imp 35970 89
imp 19857 35971
imp 6741 35972
imp 35973 89
imp 35966 35974
imp 35975 89
imp 35976 89
imp 35945 35977
imp 35978 89
imp 35979 89
imp 35944 35980
imp 35981 89
= 18262 0
imp 6804 35983
imp 35681 35983
imp 5210 6821
all 35986
all 35987
imp 35988 5231
imp 35989 89
imp 35990 89
imp 393 35991
imp 35992 89
imp 35993 89
all 35994
imp 35995 89
imp 35996 89
all 35997
imp 35998 89
imp 35999 35684
imp 36000 89
imp 36001 89
all 36002
imp 36003 89
imp 36004 35693
imp 36005 89
imp 36006 89
imp 35985 36007
imp 36008 89
imp 36009 89
imp 35984 36010
imp 36011 89
imp 29210 1415
imp 7960 29213
imp 36014 89
imp 36015 89
all 36016
imp 36017 89
imp 29219 7975
imp 7969 36019
imp 36020 89
imp 36018 36021
imp 36022 89
imp 36023 89
imp 36013 36024
imp 36025 89
imp 36026 89
imp 7930 36027
imp 36028 89
imp 36029 89
all 36030
imp 36031 89
= 1 13015
imp 36032 36033
all 36034
imp 36012 36035
imp 29237 1415
imp 8068 29240
imp 36038 89
imp 36039 89
all 36040
imp 36041 89
imp 29246 8083
imp 8077 36043
imp 36044 89
imp 36042 36045
imp 36046 89
imp 36047 89
imp 36037 36048
imp 36049 89
imp 36050 89
imp 8038 36051
imp 36052 89
imp 36053 89
all 36054
imp 36055 89
imp 36056 1687
all 36057
imp 35938 36058
all 36059
imp 8339 1687
all 36061
imp 7986 36062
all 36063
all 36064
spec 1818 680 5748
spec 36065 2417 36066
spec 36060 2373 36067
spec 36036 59 36068
imp 20113 20351
imp 36070 89
imp 36071 89
all 36072
imp 36073 89
imp 36074 20364
imp 36075 89
imp 36076 89
imp 2637 36077
imp 36078 89
imp 36079 89
imp 20097 36080
imp 36081 89
imp 15718 20401
imp 36083 89
imp 36084 89
all 36085
imp 36086 89
imp 36087 20414
imp 36088 89
imp 36089 89
imp 9466 36090
imp 36091 89
imp 36092 89
imp 15704 36093
imp 36094 89
imp 14002 2639
imp 36096 89
imp 36097 89
all 36098
imp 36099 89
imp 36100 35728
imp 36101 89
imp 36102 89
imp 2637 36103
imp 36104 89
imp 36105 89
imp 13988 36106
imp 36107 89
* 1 163
= 36109 4376
imp 36110 89
imp 35999 36111
imp 36112 89
imp 36113 89
all 36114
imp 36115 89
= 6845 163
imp 36117 89
all 36118
imp 36119 89
imp 36120 89
imp 35690 36121
imp 6844 36122
imp 36123 89
imp 36116 36124
imp 36125 89
imp 36126 89
imp 35985 36127
imp 36128 89
imp 36129 89
imp 35984 36130
imp 36131 89
imp 36108 36132
imp 36095 36133
imp 2645 36134
imp 9488 36135
imp 7748 36136
= 1379 810
imp 36138 89
imp 16895 36139
imp 36140 89
imp 36141 89
all 36142
imp 36143 89
= 7794 17
imp 36145 89
all 36146
imp 36147 89
imp 36148 89
imp 5545 36149
imp 7793 36150
imp 36151 89
imp 36144 36152
imp 36153 89
imp 36154 89
imp 29187 36155
imp 36156 89
imp 36157 89
imp 16881 36158
imp 36159 89
imp 17046 9482
imp 36161 89
imp 36162 89
all 36163
imp 36164 89
imp 36165 35791
imp 36166 89
imp 36167 89
imp 9466 36168
imp 36169 89
imp 36170 89
imp 17032 36171
imp 36172 89
= 13015 0
imp 7753 36174
imp 35744 36174
imp 13091 7770
all 36177
all 36178
= 752 13097
imp 36180 89
all 36181
imp 36182 89
+ 13102 127
= 17 36184
imp 36185 89
all 36186
imp 36187 89
imp 36188 89
imp 36183 36189
imp 36190 89
imp 36191 89
imp 36179 36192
imp 36193 89
imp 36194 89
imp 393 36195
imp 36196 89
imp 36197 89
all 36198
imp 36199 89
imp 36200 89
all 36201
imp 36202 89
= 2416 4821
imp 36204 89
imp 36203 36205
imp 36206 89
imp 36207 89
all 36208
imp 36209 89
= 7794 69
imp 36211 89
all 36212
imp 36213 89
imp 36214 89
imp 35753 36215
imp 7793 36216
imp 36217 89
imp 36210 36218
imp 36219 89
imp 36220 89
imp 36176 36221
imp 36222 89
imp 36223 89
imp 36175 36224
imp 36225 89
imp 36173 36226
imp 36160 36227
imp 9488 36228
imp 5545 36229
imp 7924 36230
all 36231
imp 7929 2636
imp 2862 2636
imp 3841 7946
all 36235
all 36236
imp 36237 10822
imp 36238 89
imp 36239 89
imp 393 36240
imp 36241 89
imp 36242 89
all 36243
imp 36244 89
imp 36245 89
all 36246
imp 36247 89
= 1379 1249
imp 36249 89
imp 36248 36250
imp 36251 89
imp 36252 89
all 36253
imp 36254 89
imp 23780 89
imp 2871 36256
imp 7969 36257
imp 36258 89
imp 36255 36259
imp 36260 89
imp 36261 89
imp 36234 36262
imp 36263 89
imp 36264 89
imp 36233 36265
imp 36266 89
imp 14414 5539
imp 36268 89
imp 36269 89
all 36270
imp 36271 89
imp 5545 7975
imp 7969 36273
imp 36274 89
imp 36272 36275
imp 36276 89
imp 36277 89
imp 5537 36278
imp 36279 89
imp 36280 89
imp 14400 36281
imp 36282 89
= 7247 0
imp 7929 36284
imp 29210 36284
+ 2282 777
= 184 36287
imp 36288 89
all 36289
imp 36290 89
imp 36291 7946
all 36292
all 36293
s 24426
* 36295 5
s 36296
= 752 36297
imp 36298 89
all 36299
imp 36300 89
* 1 36297
+ 36302 127
= 17 36303
imp 36304 89
all 36305
imp 36306 89
imp 36307 89
imp 36301 36308
imp 36309 89
imp 36310 89
imp 36294 36311
imp 36312 89
imp 36313 89
imp 393 36314
imp 36315 89
imp 36316 89
all 36317
imp 36318 89
imp 36319 89
all 36320
imp 36321 89
= 2416 4367
imp 36323 89
imp 36322 36324
imp 36325 89
imp 36326 89
all 36327
imp 36328 89
= 7970 69
imp 36330 89
all 36331
imp 36332 89
imp 36333 89
imp 29219 36334
imp 7969 36335
imp 36336 89
imp 36329 36337
imp 36338 89
imp 36339 89
imp 36286 36340
imp 36341 89
imp 36342 89
imp 36285 36343
imp 36344 89
imp 36283 36345
imp 36267 36346
imp 5545 36347
imp 2871 36348
imp 8032 36349
all 36350
all 36351
imp 5693 1350
= 1379 1511
imp 36354 89
imp 14473 36355
imp 36356 89
imp 36357 89
all 36358
imp 36359 89
= 8078 17
imp 36361 89
all 36362
imp 36363 89
imp 36364 89
imp 5702 36365
imp 8077 36366
imp 36367 89
imp 36360 36368
imp 36369 89
imp 36370 89
imp 36353 36371
imp 36372 89
imp 36373 89
imp 14459 36374
imp 36375 89
imp 14518 2865
imp 36377 89
imp 36378 89
all 36379
imp 36380 89
imp 2871 8083
imp 8077 36382
imp 36383 89
imp 36381 36384
imp 36385 89
imp 36386 89
imp 2863 36387
imp 36388 89
imp 36389 89
imp 14504 36390
imp 36391 89
imp 8037 2374
imp 29237 2374
imp 2383 8054
all 36395
all 36396
imp 36397 2404
imp 36398 89
imp 36399 89
imp 393 36400
imp 36401 89
imp 36402 89
all 36403
imp 36404 89
imp 36405 89
all 36406
imp 36407 89
= 2416 16663
imp 36409 89
imp 36408 36410
imp 36411 89
imp 36412 89
all 36413
imp 36414 89
= 8078 69
imp 36416 89
all 36417
imp 36418 89
imp 36419 89
imp 29246 36420
imp 8077 36421
imp 36422 89
imp 36415 36423
imp 36424 89
imp 36425 89
imp 36394 36426
imp 36427 89
imp 36428 89
imp 36393 36429
imp 36430 89
imp 36392 36431
imp 36376 36432
imp 2871 36433
imp 5702 36434
imp 8273 36435
all 36436
all 36437
all 36438
= 1379 2282
imp 36440 89
imp 16181 36441
imp 36442 89
imp 36443 89
all 36444
imp 36445 89
= 8320 17
imp 36447 89
all 36448
imp 36449 89
imp 36450 89
imp 9869 36451
imp 8319 36452
imp 36453 89
imp 36446 36454
imp 36455 89
imp 36456 89
imp 32942 36457
imp 36458 89
imp 36459 89
imp 16167 36460
imp 36461 89
imp 16261 1588
imp 36463 89
imp 36464 89
all 36465
imp 36466 89
imp 36467 8328
imp 36468 89
imp 36469 89
imp 1716 36470
imp 36471 89
imp 36472 89
imp 16247 36473
imp 36474 89
imp 8278 2374
= 21850 0
imp 36477 2374
imp 2383 8296
all 36479
all 36480
imp 36481 2404
imp 36482 89
imp 36483 89
imp 393 36484
imp 36485 89
imp 36486 89
all 36487
imp 36488 89
imp 36489 89
all 36490
imp 36491 89
* 2282 261
= 2416 36493
imp 36494 89
imp 36492 36495
imp 36496 89
imp 36497 89
all 36498
imp 36499 89
imp 36477 89
= 8320 69
imp 36502 89
all 36503
imp 36504 89
imp 36505 89
imp 36501 36506
imp 8319 36507
imp 36508 89
imp 36500 36509
imp 36510 89
imp 36511 89
imp 36478 36512
imp 36513 89
imp 36514 89
imp 36476 36515
imp 36516 89
imp 36475 36517
imp 36462 36518
imp 1553 36519
imp 9869 36520
imp 8359 36521
all 36522
all 36523
all 36524
all 36525
imp 10696 2314
imp 36527 89
imp 36528 89
all 36529
imp 36530 89
= 8413 17
imp 36532 89
all 36533
imp 36534 89
imp 36535 89
imp 2274 36536
imp 8411 36537
imp 36538 89
imp 36531 36539
imp 36540 89
imp 36541 89
imp 2281 36542
imp 36543 89
imp 36544 89
imp 10682 36545
imp 36546 89
imp 9601 1588
imp 36548 89
imp 36549 89
all 36550
imp 36551 89
imp 1553 8418
imp 8411 36553
imp 36554 89
imp 36552 36555
imp 36556 89
imp 36557 89
imp 1716 36558
imp 36559 89
imp 36560 89
imp 9587 36561
imp 36562 89
imp 8364 2374
imp 2383 8385
all 36565
all 36566
imp 36567 2404
imp 36568 89
imp 36569 89
imp 393 36570
imp 36571 89
imp 36572 89
all 36573
imp 36574 89
imp 36575 89
all 36576
imp 36577 89
imp 36578 2419
imp 36579 89
imp 36580 89
all 36581
imp 36582 89
= 8413 69
imp 36584 89
all 36585
imp 36586 89
imp 36587 89
imp 2425 36588
imp 8411 36589
imp 36590 89
imp 36583 36591
imp 36592 89
imp 36593 89
imp 2378 36594
imp 36595 89
imp 36596 89
imp 36564 36597
imp 36598 89
imp 36563 36599
imp 36547 36600
imp 1553 36601
imp 2274 36602
imp 8616 36603
all 36604
all 36605
all 36606
all 36607
all 36608
spec 2452 680 5748
spec 36609 673 36610
spec 36526 261 36611
spec 36439 127 36612
spec 36352 17 36613
spec 36232 5 36614
spec 36137 1 36615
mp 6799 36616 5748
mp 2645 36617 5748
mp 2274 36618 5748
mp 36082 36619 5748
mp 30249 36620 5748
mp 35982 36069 36621
spec 35943 142 36622
mp 35704 36623 5748
mp 35924 5748 36624
intro 36625
gen 36626
mp 30251 5748 36627
intro 36628
dne 36629
mp 35923 5748 36630
intro 36631
gen 36632
mp 2497 5748 36633
intro 36634
dne 36635
intro 36636
intro 36637
intro 36638
gen 36639
gen 36640
gen 36641
intro 36642
intro 36643
intro 36644
gen 36645
gen 36646
gen 36647
mp 2542 35922 36648
intro 36649
imp 6701 35983
imp 19848 35983
imp 5210 6718
all 36653
all 36654
imp 36655 5231
imp 36656 89
imp 36657 89
imp 393 36658
imp 36659 89
imp 36660 89
all 36661
imp 36662 89
imp 36663 89
all 36664
imp 36665 89
* 1 529
= 36667 4829
imp 36668 89
imp 36666 36669
imp 36670 89
imp 36671 89
all 36672
imp 36673 89
= 6742 529
imp 36675 89
all 36676
imp 36677 89
imp 36678 89
imp 19857 36679
imp 6741 36680
imp 36681 89
imp 36674 36682
imp 36683 89
imp 36684 89
imp 36652 36685
imp 36686 89
imp 36687 89
imp 36651 36688
imp 36689 89
imp 20113 2314
imp 36691 89
imp 36692 89
all 36693
imp 36694 89
imp 2274 20361
imp 6741 36696
imp 36697 89
imp 36695 36698
imp 36699 89
imp 36700 89
imp 2281 36701
imp 36702 89
imp 36703 89
imp 20097 36704
imp 36705 89
imp 6804 36174
imp 35681 36174
imp 13091 6821
all 36709
all 36710
imp 36711 36192
imp 36712 89
imp 36713 89
imp 393 36714
imp 36715 89
imp 36716 89
all 36717
imp 36718 89
imp 36719 89
all 36720
imp 36721 89
* 1 2059
= 36723 4376
imp 36724 89
imp 36722 36725
imp 36726 89
imp 36727 89
all 36728
imp 36729 89
= 6845 2059
imp 36731 89
all 36732
imp 36733 89
imp 36734 89
imp 35690 36735
imp 6844 36736
imp 36737 89
imp 36730 36738
imp 36739 89
imp 36740 89
imp 36708 36741
imp 36742 89
imp 36743 89
imp 36707 36744
imp 36745 89
imp 23681 2584
imp 7793 36747
spec 20844 777 20845
spec 36748 51 36749
mp 6844 36750 28980
mp 6804 36751 5748
mp 20838 20839 36752
intro 36753
dne 36754
intro 36755
mp 36707 5748 36756
= 0 4829
= 246 4376
imp 36759 89
all 36760
imp 36761 89
spec 5755 4829 5756
= 246 14149
imp 36764 89
all 36765
imp 36766 89
imp 441 36767
imp 10345 36768
spec 448 680 5748
spec 36769 673 36770
= 0 680
imp 36772 89
= 2 777
imp 36774 89
all 36775
imp 36776 89
spec 20896 680 20897
spec 112 680 5748
mp 36777 36778 36779
subst 206 0 680 5748 20902
mp 8475 5748 36781
intro 36782
mp 36773 36780 36783
mp 14098 36771 36784
= 0 673
imp 36786 89
= 2 680
imp 36788 89
all 36789
imp 36790 89
spec 20896 673 20897
spec 112 673 5748
mp 36791 36792 36793
subst 206 0 673 5748 20902
mp 2636 5748 36795
intro 36796
mp 36787 36794 36797
mp 14061 36785 36798
mp 36762 36763 36799
= 1 4376
refl 4829
law 36802
subst 36801 4829 0 5748 36803
mp 36758 36800 36804
intro 36805
mp 35681 36806 5748
intro 36807
dne 36808
intro 36809
mp 36708 5748 36810
= 20953 5217
imp 36812 89
all 36813
imp 36814 89
+ 5222 2059
= 17 36816
imp 36817 89
all 36818
imp 36819 89
imp 36820 89
imp 36815 36821
imp 36822 89
imp 36823 89
imp 36655 36824
imp 36825 89
imp 36826 89
imp 393 36827
imp 36828 89
imp 36829 89
all 36830
imp 36831 89
imp 36832 89
all 36833
imp 36834 89
* 59 529
= 36836 4829
imp 36837 89
imp 36835 36838
imp 36839 89
spec 36728 59 5748
= 1140 13097
imp 36842 89
all 36843
imp 36844 89
+ 13102 1138
= 17 36846
imp 36847 89
all 36848
imp 36849 89
imp 36850 89
imp 36845 36851
imp 36852 89
imp 36853 89
imp 36711 36854
imp 36855 89
imp 36856 89
imp 393 36857
imp 36858 89
imp 36859 89
all 36860
imp 36861 89
imp 36862 89
all 36863
imp 36864 89
imp 15718 36865
imp 21022 7770
all 36867
all 36868
* 673 127
s 36870
+ 36871 1
= 36872 21029
imp 36873 89
all 36874
imp 36875 89
+ 21034 36870
= 17 36877
imp 36878 89
all 36879
imp 36880 89
imp 36881 89
imp 36876 36882
imp 36883 89
imp 36884 89
imp 36869 36885
imp 36886 89
imp 36887 89
imp 393 36888
imp 36889 89
imp 36890 89
all 36891
imp 36892 89
imp 36893 89
all 36894
imp 36895 89
imp 20620 36896
all 36897
imp 14216 3674
imp 36899 89
imp 36900 89
imp 393 36901
imp 36902 89
imp 36903 89
all 36904
imp 36905 89
imp 36906 89
all 36907
imp 36908 89
+ 3505 673
= 184 36910
imp 36911 89
all 36912
imp 36913 89
imp 36914 7946
all 36915
all 36916
+ 1511 142
s 36918
* 36919 5
s 36920
= 1140 36921
imp 36922 89
all 36923
imp 36924 89
* 1 36921
+ 36926 1138
= 17 36927
imp 36928 89
all 36929
imp 36930 89
imp 36931 89
imp 36925 36932
imp 36933 89
imp 36934 89
imp 36917 36935
imp 36936 89
imp 36937 89
imp 393 36938
imp 36939 89
imp 36940 89
all 36941
imp 36942 89
imp 36943 89
all 36944
imp 36945 89
imp 20699 36946
all 36947
all 36948
imp 14269 36949
imp 770 8054
all 36951
all 36952
imp 36953 864
imp 36954 89
imp 36955 89
imp 393 36956
imp 36957 89
imp 36958 89
all 36959
imp 36960 89
imp 36961 89
all 36962
imp 36963 89
imp 1134 8054
all 36965
all 36966
imp 36967 1158
imp 36968 89
imp 36969 89
imp 393 36970
imp 36971 89
imp 36972 89
all 36973
imp 36974 89
imp 36975 89
all 36976
imp 36977 89
imp 36964 36978
all 36979
all 36980
imp 20620 36981
all 36982
spec 1175 777 5748
spec 36983 261 36984
spec 36950 5 36985
mp 36909 36986 5748
spec 36898 142 36987
spec 36866 1 36988
mp 20113 36989 5748
mp 36835 5748 36990
* 69 2059
= 36992 1
* 13737 1379
* 2182 13737
= 36995 1
* 680 1379
* 777 13737
= 36998 6742
refl 36997
law 37000
subst 36999 1379 673 5748 37001
= 36995 21095
refl 36994
law 37004
subst 37003 13737 680 5748 37005
subst 36996 36997 4829 37002 37006
* 1 13705
= 1 36995
* 1 2187
* 5 37010
* 5 13734
* 17 37012
= 37013 1
* 64 2187
spec 21100 2187 21102
* 59 2187
* 69 13734
* 1 13734
= 37018 37019
refl 37017
law 37021
subst 37020 59 64 21109 37022
= 1 37018
spec 84 2187 21114
subst 37024 37017 37011 37025 37022
subst 37014 37017 37015 37023 37026
subst 37014 37015 37008 37016 37027
* 127 1379
* 5 37029
* 142 13737
* 17 37031
= 37032 70
= 37031 1
* 5 2059
= 37035 59
refl 36667
law 37037
subst 37036 529 2187 13770 37038
* 1058 17
* 21089 1
* 5 1428
= 37041 37042
spec 85 127 21101
spec 37043 17 37044
* 450 17
* 1965 127
= 37047 1058
spec 13756 1 13757
refl 37046
law 37050
subst 37048 450 1058 37049 37051
= 1 37047
* 1933 1
= 37054 23788
all 37055
spec 86 127 5748
spec 37056 1 37057
spec 13745 17 37058
subst 37053 37046 37029 37059 37051
subst 37034 37046 37040 37052 37060
subst 37034 37040 36667 37045 37061
subst 37034 36667 37010 37039 37062
refl 37030
law 37064
subst 37033 37029 37010 37063 37065
* 2182 1
* 17 1428
= 37067 37068
spec 13714 127 13715
spec 37069 1379 37070
subst 36996 37030 37011 37066 37071
subst 36996 37011 37008 37028 37072
subst 37009 36994 37008 37073 37005
* 64 529
* 13012 2059
= 37076 21098
refl 37075
law 37078
subst 37077 529 2187 13770 37079
= 36992 36723
refl 36836
law 37082
subst 37081 59 64 21109 37083
subst 36993 37075 37015 37080 37084
subst 36993 37015 37008 37016 37085
subst 36993 37008 36994 37074 37086
subst 36993 36994 4829 37007 37087
mp 36837 36991 37088
intro 37089
mp 36840 36841 37090
intro 37091
mp 36730 5748 37092
= 6845 142
imp 37094 89
all 37095
imp 37096 89
imp 37097 89
= 7794 261
imp 37099 89
all 37100
imp 37101 89
imp 37102 89
= 7794 1933
imp 37104 89
all 37105
imp 37106 89
imp 37107 89
imp 7799 37108
imp 37103 37109
imp 7924 37110
imp 7975 36334
imp 36256 37112
imp 8032 37113
all 37114
spec 2256 777 5748
spec 37115 127 37116
spec 37111 17 37117
mp 7748 37118 5748
= 4518 777
imp 37120 89
imp 14269 37121
imp 37122 89
imp 37123 89
all 37124
imp 37125 89
imp 9488 37098
imp 6844 37127
imp 37128 89
imp 37126 37129
imp 37130 89
imp 37131 89
imp 16356 37132
imp 37133 89
imp 37134 89
imp 14255 37135
imp 37136 89
imp 5536 2636
imp 15956 5539
imp 37139 89
imp 37140 89
all 37141
imp 37142 89
imp 37143 34905
imp 37144 89
imp 37145 89
imp 37138 37146
imp 37147 89
imp 37148 89
imp 15941 37149
imp 37150 89
imp 37151 34904
imp 7960 2865
imp 37153 89
imp 37154 89
all 37155
imp 37156 89
imp 37157 35841
imp 37158 89
imp 37159 89
imp 10957 37160
imp 37161 89
imp 37162 89
imp 7930 37163
imp 37164 89
imp 37165 35840
all 37166
imp 8094 8085
all 37168
all 37169
spec 1454 777 5748
spec 37170 680 37171
spec 37167 261 37172
spec 37152 127 37173
mp 37137 37174 5748
mp 6844 37175 28980
mp 9488 37176 5748
mp 37098 37119 37177
= 1058 680
imp 37179 89
imp 15718 37180
imp 37181 89
imp 37182 89
all 37183
imp 37184 89
imp 2645 20411
imp 6844 37186
imp 37187 89
imp 37185 37188
imp 37189 89
imp 37190 89
imp 16346 37191
imp 37192 89
imp 37193 89
imp 15704 37194
imp 37195 89
imp 16895 9482
imp 37197 89
imp 37198 89
all 37199
imp 37200 89
imp 37201 35791
imp 37202 89
imp 37203 89
imp 16356 37204
imp 37205 89
imp 37206 89
imp 16881 37207
imp 37208 89
imp 37209 35790
imp 7960 5539
imp 37211 89
imp 37212 89
all 37213
imp 37214 89
imp 37215 36275
imp 37216 89
imp 37217 89
imp 10004 37218
imp 37219 89
imp 37220 89
imp 7930 37221
imp 37222 89
imp 37223 36274
all 37224
spec 37170 673 37171
spec 37225 142 37226
spec 37210 17 37227
mp 37196 37228 5748
mp 6844 37229 28980
mp 2645 37230 5748
mp 20411 37178 37231
intro 37232
intro 37233
mp 36737 37093 37234
intro 37235
mp 36740 36811 37236
intro 37237
mp 36743 36757 37238
intro 37239
intro 37240
mp 2313 5748 5748
intro 37242
intro 37243
mp 36691 5748 37244
intro 37245
dne 37246
mp 2313 37241 37247
intro 37248
mp 20113 5748 5748
intro 37250
intro 37251
mp 36691 5748 37252
intro 37253
dne 37254
mp 20113 37249 37255
intro 37256
mp 36692 37257 5748
mp 36746 5748 37258
intro 37259
gen 37260
mp 36694 5748 37261
intro 37262
dne 37263
intro 37264
mp 36697 5748 5748
intro 37266
intro 37267
mp 36699 5748 37268
intro 37269
dne 37270
mp 36697 37265 37271
intro 37272
mp 36695 5748 5748
intro 37274
intro 37275
mp 36699 5748 37276
intro 37277
dne 37278
mp 36695 37273 37279
intro 37280
mp 36700 5748 5748
intro 37282
intro 37283
mp 36702 5748 37284
intro 37285
dne 37286
mp 36700 37281 37287
intro 37288
mp 2281 5748 5748
intro 37290
intro 37291
mp 36702 5748 37292
intro 37293
dne 37294
mp 2281 37289 37295
intro 37296
mp 36703 5748 5748
intro 37298
intro 37299
mp 36705 5748 37300
intro 37301
dne 37302
mp 36703 37297 37303
intro 37304
mp 20097 5748 5748
intro 37306
intro 37307
mp 36705 5748 37308
intro 37309
dne 37310
mp 20097 37305 37311
intro 37312
mp 36706 37313 5748
intro 37314
mp 2315 5748 37244
intro 37316
dne 37317
mp 2313 37315 37318
intro 37319
mp 2312 5748 5748
intro 37321
intro 37322
mp 2315 5748 37323
intro 37324
dne 37325
mp 2312 37320 37326
intro 37327
mp 2316 37328 5748
mp 36690 5748 37329
intro 37330
gen 37331
mp 2318 5748 37332
intro 37333
dne 37334
intro 37335
mp 2327 5748 5748
intro 37337
intro 37338
mp 2329 5748 37339
intro 37340
dne 37341
mp 2327 37336 37342
intro 37343
mp 2319 5748 5748
intro 37345
intro 37346
mp 2329 5748 37347
intro 37348
dne 37349
mp 2319 37344 37350
intro 37351
mp 2330 5748 5748
intro 37353
intro 37354
mp 2332 5748 37355
intro 37356
dne 37357
mp 2330 37352 37358
intro 37359
mp 2332 5748 37292
intro 37361
dne 37362
mp 2281 37360 37363
intro 37364
mp 2333 5748 5748
intro 37366
intro 37367
mp 2335 5748 37368
intro 37369
dne 37370
mp 2333 37365 37371
intro 37372
mp 2280 5748 5748
intro 37374
intro 37375
mp 2335 5748 37376
intro 37377
dne 37378
mp 2280 37373 37379
intro 37380
mp 2336 37381 5748
intro 37382
intro 37383
intro 37384
intro 37385
intro 37386
gen 37387
gen 37388
gen 37389
gen 37390
gen 37391
gen 37392
gen 37393
mp 2453 36650 37394
intro 37395
imp 458 931
imp 931 458
imp 37398 89
imp 37397 37399
imp 658 2222
all 37401
imp 548 980
imp 480 37403
all 37404
= 59 161
imp 37406 89
all 37407
imp 37408 89
imp 37409 480
imp 480 37409
imp 37411 89
imp 37410 37412
imp 37413 89
imp 37405 37414
all 37415
spec 2248 5 5748
spec 37416 1 37417
spec 2246 17 37418
mp 2623 5748 5748
intro 37420
intro 37421
mp 2625 5748 37422
intro 37423
dne 37424
spec 2622 1 37425
mp 658 37426 5748
mp 1686 37427 5748
subst 658 1 127 37428 5748
mp 1991 5748 37429
intro 37430
dne 37431
intro 37432
intro 37433
gen 37434
mp 37402 37419 37435
mp 37397 5748 5748
intro 37437
intro 37438
mp 37400 37436 37439
intro 37440
dne 37441
mp 458 37442 5748
mp 931 5748 37443
intro 37444
intro 37445
intro 37446
intro 37447
gen 37448
gen 37449
gen 37450
mp 2257 37396 37451
intro 37452
imp 2191 480
imp 480 2191
imp 37455 89
imp 37454 37456
= 59 13734
imp 37458 89
all 37459
imp 37460 89
imp 37461 592
imp 592 37461
imp 37463 89
imp 37462 37464
imp 37465 89
imp 37405 37466
imp 37409 658
imp 658 37409
imp 37469 89
imp 37468 37470
imp 37471 89
imp 2224 37472
all 37473
spec 2236 5 5748
spec 37474 17 37475
spec 37467 1 37476
mp 2240 37477 5748
mp 37454 5748 5748
intro 37479
intro 37480
mp 37457 37478 37481
intro 37482
dne 37483
subst 927 69 13012 13724 5748
mp 2191 37484 37485
intro 37486
mp 2241 5748 37487
subst 28493 69 13012 13724 22588
= 70 163
imp 37490 89
all 37491
imp 37492 89
imp 29464 37493
spec 461 1 5748
spec 460 5 37495
spec 37494 17 37496
mp 480 37497 5748
subst 927 13012 69 37489 37498
intro 37499
mp 2242 37488 37500
intro 37501
intro 37502
gen 37503
gen 37504
gen 37505
mp 2249 37453 37506
intro 37507
= 59 163
imp 37509 89
all 37510
imp 37511 89
imp 592 1645
imp 480 37513
all 37514
imp 37515 89
imp 2209 37516
imp 37517 89
imp 37518 89
imp 97 37519
imp 37520 89
= 55 127
imp 37522 89
all 37523
imp 37524 89
imp 658 1645
imp 592 37526
all 37527
imp 37528 89
imp 37525 37529
imp 37530 89
imp 37531 89
imp 2209 37532
imp 37533 89
= 59 2059
imp 37535 89
all 37536
imp 37537 89
* 142 51
= 59 37539
imp 37540 89
all 37541
imp 37542 89
imp 37538 37543
imp 37409 37544
imp 37534 37545
= 55 142
imp 37547 89
all 37548
imp 37549 89
imp 548 1645
imp 658 37551
all 37552
imp 37553 89
imp 37550 37554
imp 37555 89
imp 37556 89
imp 37525 37557
imp 37558 89
= 59 15092
imp 37560 89
all 37561
imp 37562 89
imp 2186 37563
imp 2191 37564
imp 37559 37565
all 37566
imp 2167 658
imp 548 37568
all 37569
imp 37570 89
imp 2159 37571
imp 37572 89
imp 37573 89
imp 2163 37574
imp 37575 89
imp 2181 2191
imp 2186 37577
imp 37576 37578
all 37579
all 37580
spec 2198 1 5748
spec 2197 5 37582
spec 37581 51 37583
spec 37567 17 37584
spec 37546 1 37585
spec 2220 1 5748
spec 2219 5 37587
mp 2224 37588 5748
mp 37521 37586 37589
= 1379 70
spec 37510 17 5748
subst 28517 70 1379 24918 28519
mp 37591 37592 37593
intro 37594
mp 37512 37590 37595
mp 2228 37596 5748
subst 927 15092 17 15103 37597
intro 37598
mp 2229 5748 37599
= 70 142
imp 37601 89
all 37602
imp 37603 89
= 70 1965
imp 37605 89
all 37606
imp 37607 89
imp 37604 37608
spec 460 17 37495
spec 37609 5 37610
mp 592 37611 5748
intro 37612
mp 2230 37600 37613
intro 37614
intro 37615
gen 37616
gen 37617
gen 37618
mp 2237 37508 37619
intro 37620
spec 97 5 5748
mp 2209 5748 37622
spec 97 1 5748
mp 97 5748 37624
spec 2201 1 5748
spec 2200 51 37626
spec 37401 1 5748
mp 592 37628 5748
mp 480 37629 5748
mp 980 37627 37630
intro 37631
intro 37632
gen 37633
mp 2212 37625 37634
intro 37635
mp 2215 37623 37636
intro 37637
intro 37638
gen 37639
gen 37640
mp 2221 37621 37641
intro 37642
gen 35410
gen 37644
mp 2202 37643 37645
intro 37646
= 59 19903
imp 37648 89
all 37649
imp 37650 89
= 59 884
imp 37652 89
all 37653
imp 37654 89
= 59 19906
imp 37656 89
all 37657
imp 37658 89
= 59 4613
imp 37660 89
all 37661
imp 37662 89
imp 37663 480
imp 37659 37664
all 37665
imp 37666 89
imp 37655 37667
imp 37668 89
imp 37669 89
imp 37651 37670
imp 37671 89
imp 37672 89
all 37673
* 261 777
= 59 37675
imp 37676 89
all 37677
imp 37678 89
imp 37679 1885
all 37680
imp 37681 89
imp 480 37682
imp 37683 89
imp 37684 89
imp 37659 37685
imp 37686 89
imp 37687 89
all 37688
imp 37689 89
spec 2150 21089 5748
spec 37690 13737 37691
= 70 13734
imp 37693 89
all 37694
imp 37695 89
= 450 884
imp 37697 89
all 37698
imp 37699 89
= 450 19903
imp 37701 89
all 37702
imp 37703 89
mp 37669 5748 5748
intro 37705
intro 37706
mp 37671 5748 37707
intro 37708
dne 37709
mp 37666 5748 5748
intro 37711
intro 37712
mp 37668 37710 37713
intro 37714
dne 37715
spec 37665 17 37716
= 2177 2177
spec 37702 261 5748
refl 2177
law 37720
mp 37718 37719 37721
intro 37722
mp 37704 37717 37723
= 2182 2182
spec 37698 142 5748
refl 2182
law 37727
mp 37725 37726 37728
intro 37729
mp 37700 37724 37730
* 142 261
= 450 37732
imp 37733 89
all 37734
imp 37735 89
= 70 37732
imp 37737 89
all 37738
imp 37739 89
imp 931 1432
imp 1991 37741
all 24342
spec 935 17 5748
spec 37743 5 37744
spec 37742 13734 37745
= 450 4613
imp 37747 89
all 37748
imp 37749 89
= 450 19906
imp 37751 89
all 37752
imp 37753 89
= 59 20114
imp 37755 89
all 37756
imp 37757 89
imp 37758 592
imp 37679 37759
= 70 4613
imp 37761 89
all 37762
imp 37763 89
all 37760
imp 37765 89
imp 37764 37766
= 70 19906
imp 37768 89
all 37769
imp 37770 89
imp 37767 89
imp 37772 89
imp 37771 37773
mp 37772 5748 5748
intro 37775
intro 37776
mp 37774 5748 37777
intro 37778
dne 37779
mp 37765 5748 5748
intro 37781
intro 37782
mp 37767 37780 37783
intro 37784
dne 37785
spec 37760 17 37786
mp 37754 37787 5748
mp 37750 37788 5748
mp 454 37746 37789
= 59 22347
imp 37791 89
all 37792
imp 37793 89
* 14630 1
= 37795 1933
imp 37796 89
all 37797
imp 37798 89
imp 927 37799
* 14034 1
= 37801 14652
imp 37802 89
all 37803
imp 37804 89
imp 927 37805
all 37806
spec 2154 127 5748
spec 37807 1 37808
spec 37800 142 37809
imp 2546 2167
imp 2265 37811
= 1283 673
imp 37813 89
all 37814
imp 37815 89
all 37812
imp 37817 89
imp 37816 37818
= 1283 680
imp 37820 89
all 37821
imp 37822 89
imp 37819 89
imp 37824 89
imp 37823 37825
mp 37824 5748 5748
intro 37827
intro 37828
mp 37826 5748 37829
intro 37830
dne 37831
mp 37817 5748 5748
intro 37833
intro 37834
mp 37819 37832 37835
intro 37836
dne 37837
spec 37812 1 37838
= 13743 19906
imp 37840 89
all 37841
imp 37842 89
imp 37799 927
imp 1553 37844
imp 37805 927
imp 2274 37846
all 37847
spec 1243 127 5748
spec 37848 1 37849
spec 37845 673 37850
mp 1387 37851 5748
= 1 1965
subst 37853 450 5 5748 25143
mp 37771 5748 5748
intro 37855
intro 37856
mp 37774 5748 37857
intro 37858
dne 37859
subst 37679 5 450 37854 37860
mp 37843 37852 37861
mp 2546 37839 37862
= 13743 4613
imp 37864 89
all 37865
imp 37866 89
spec 37845 261 37850
mp 1387 37868 5748
mp 37764 5748 5748
intro 37870
intro 37871
mp 37767 37780 37872
intro 37873
dne 37874
subst 37758 5 450 37854 37875
mp 37867 37869 37876
mp 2167 37863 37877
mp 548 37810 37878
subst 37794 450 5 5748 37879
mp 37740 37790 37880
mp 37736 5748 37881
intro 37882
gen 37883
mp 930 37731 37884
intro 37885
dne 37886
mp 37696 5748 37887
intro 37888
gen 37889
mp 37674 37692 37890
intro 37891
dne 37892
mp 2191 5748 37893
intro 37894
= 1 2187
= 1058 0
spec 49 17 5748
subst 37897 0 5 6046 37898
refl 13012
law 37900
subst 37896 13012 0 37899 37901
spec 102 1 5748
subst 927 0 13012 37902 37903
mp 2191 5748 37904
intro 37905
mp 2454 37895 37906
intro 37907
dne 37908
intro 37909
intro 37910
intro 37911
gen 37912
gen 37913
gen 37914
gen 37915
gen 37916
mp 2199 37647 37917
intro 37918
* 2059 1
= 37920 161
imp 37921 89
all 37922
imp 37923 89
spec 37922 1 5748
* 2059 5
= 37926 1
* 142 163
= 37928 1428
refl 13741
law 37930
subst 37929 70 5 5748 37931
= 1 37928
= 37928 1
subst 37929 70 1379 24918 37931
subst 37934 37029 37010 37063 37935
subst 37933 13741 37010 37936 37931
* 13734 5
= 37938 1
* 17 1058
* 127 21089
= 37941 1
* 1379 127
* 13737 1
* 5 450
= 37944 37945
spec 85 17 21101
spec 37946 127 37947
* 70 127
* 163 142
= 37950 4518
refl 37949
law 37952
subst 37951 70 1379 24918 37953
= 1 37950
spec 13746 1 13747
spec 13713 127 37956
subst 37955 37949 37940 37957 37953
subst 37942 37949 37943 37954 37958
subst 37942 37943 37010 37948 37959
* 127 1965
= 37961 450
refl 13709
law 37963
subst 37962 450 1058 37049 37964
spec 13764 1 13765
subst 37939 13709 37940 37965 37966
subst 37939 37940 37010 37960 37967
= 37926 64
refl 1235
law 37970
subst 37969 529 2187 13770 37971
subst 37927 13708 37010 37968 37972
subst 37927 37010 13741 37937 37973
subst 37927 13741 163 37932 37974
mp 1236 37925 37975
intro 37976
mp 37924 5748 37977
intro 37978
gen 37979
mp 926 5748 37980
intro 37981
dne 37982
intro 37983
gen 37984
gen 37985
gen 37986
mp 2155 37919 37987
intro 37988
imp 548 1885
all 37990
imp 37991 89
imp 480 37992
imp 37993 89
imp 37994 89
imp 658 37995
imp 37996 89
imp 37997 89
all 37998
imp 37999 89
imp 14772 38000
= 25 142
imp 38002 89
all 38003
imp 38004 89
imp 38005 2145
all 38006
spec 2148 5 5748
spec 38007 5 38008
spec 38001 1 38009
mp 28452 38010 28503
gen 38011
gen 38012
mp 2151 37989 38013
intro 38014
= 25 282
imp 38016 89
all 38017
imp 38018 89
imp 38019 2145
all 38020
all 38021
imp 2148 38022
all 38023
imp 25196 2145
all 38025
all 38026
ind 2148
imp 592 1825
all 38029
imp 38030 89
imp 92 38031
imp 38032 89
imp 38033 89
imp 480 38034
imp 38035 89
spec 2143 1 5748
imp 31067 89
all 38038
imp 38039 89
imp 592 592
imp 480 38041
all 38042
imp 38043 89
imp 38040 38044
imp 38045 89
imp 38046 89
imp 927 38047
imp 38048 89
spec 1823 5 5748
mp 25196 38050 5748
subst 1687 5 0 38051 6045
spec 1833 1 5748
subst 38049 0 5 38052 38053
mp 38036 38037 38054
intro 38055
intro 38056
gen 38057
gen 38058
mp 38027 38028 38059
imp 1233 2585
= 1850 17
imp 38062 89
all 38063
imp 38064 89
imp 38065 89
imp 599 38066
imp 38067 89
imp 654 38068
imp 38069 89
imp 38061 38070
imp 38071 89
imp 38072 89
all 38073
spec 1883 1 5748
spec 1882 5 38075
imp 2136 89
all 38077
imp 38078 89
imp 2017 89
all 38080
imp 6206 2145
imp 7437 2145
all 38083
spec 38084 1 5748
spec 38082 17 38085
= 7 259
imp 38087 89
all 38088
imp 38089 89
spec 464 1 5748
spec 463 127 38091
= 128 259
imp 38093 89
all 38094
imp 38095 89
spec 22548 282 22553
mp 38069 5748 5748
intro 38098
intro 38099
mp 38071 5748 38100
intro 38101
dne 38102
mp 1233 5748 32937
intro 38104
mp 32928 32930 38105
mp 654 38103 38106
mp 38067 38107 15167
intro 38108
dne 38109
mp 599 38097 38110
mp 38096 38111 5748
mp 38090 38092 38112
mp 544 38086 38113
imp 2167 2001
all 38115
imp 38116 89
imp 658 38117
imp 38118 89
imp 38119 89
imp 548 38120
imp 38121 89
imp 38122 89
all 38123
imp 38124 89
spec 38123 1 5748
imp 1509 13873
+ 1283 127
= 38128 142
imp 38129 89
all 38130
imp 38131 89
imp 38132 89
imp 2058 38133
imp 38134 89
imp 10624 38135
imp 38136 89
imp 38127 38137
imp 38138 89
imp 2167 480
imp 658 38140
all 38141
imp 38142 89
imp 548 38143
imp 38144 89
imp 38145 89
imp 592 38146
imp 38147 89
imp 38148 38122
imp 38139 38149
= 5 142
imp 2273 38151
+ 1554 17
= 38153 261
imp 38154 89
all 38155
imp 38156 89
imp 38157 89
imp 770 38158
imp 38159 89
imp 11087 38160
imp 38161 89
imp 38152 38162
imp 38163 89
imp 2546 480
imp 592 38165
all 38166
imp 38167 89
imp 2167 38168
imp 38169 89
imp 38170 89
imp 480 38171
imp 38172 89
imp 2546 38140
all 38174
imp 38175 89
imp 548 38176
imp 38177 89
imp 38178 89
imp 2167 38179
imp 38180 89
imp 38173 38181
imp 38164 38182
all 38183
imp 2636 2111
= 16298 127
imp 38186 89
all 38187
imp 38188 89
imp 38189 89
imp 1011 38190
imp 38191 89
imp 14061 38192
imp 38193 89
imp 38185 38194
imp 38195 89
imp 2265 480
imp 592 38197
all 38198
imp 38199 89
imp 2546 38200
imp 38201 89
imp 38202 89
imp 480 38203
imp 38204 89
imp 2265 1894
all 38206
imp 38207 89
imp 592 38208
imp 38209 89
imp 38210 89
imp 2546 38211
imp 38212 89
imp 38205 38213
imp 38196 38214
all 38215
all 38216
spec 2141 127 5748
spec 38217 17 38218
spec 38184 5 38219
spec 38150 1 38220
mp 2128 38221 5748
mp 2017 38222 5748
mp 2136 38126 38223
intro 38224
mp 38125 5748 38225
intro 38226
gen 38227
mp 38081 38114 38228
intro 38229
dne 38230
mp 38079 5748 38231
intro 38232
gen 38233
mp 38074 38076 38234
intro 38235
dne 38236
mp 2145 5748 38237
intro 38238
subst 38049 0 5 6046 38053
mp 38036 38037 38240
intro 38241
mp 2145 5748 38242
intro 38243
mp 2454 38239 38244
intro 38245
dne 38246
intro 38247
gen 38248
gen 38249
intro 38250
gen 38251
mp 38024 38060 38252
mp 2149 38015 38253
intro 38254
imp 548 38140
all 38256
imp 38257 89
imp 548 38258
imp 38259 89
imp 38260 89
imp 658 38261
imp 38262 89
imp 38263 38122
imp 2167 1885
all 38265
imp 38266 89
imp 480 38267
imp 38268 89
imp 38269 89
imp 548 38270
imp 38271 89
imp 592 38140
all 38273
imp 38274 89
imp 548 38275
imp 38276 89
imp 38277 89
imp 480 38278
imp 38279 89
imp 38272 38280
all 38281
spec 1905 17 5748
spec 38282 127 38283
spec 38264 1 38284
+ 142 1283
= 1943 38286
imp 38287 89
all 38288
imp 38289 89
imp 38290 89
all 38291
imp 38292 89
+ 142 14652
+ 261 1554
= 38294 38295
imp 38296 89
all 38297
imp 38298 89
imp 38299 89
all 38300
imp 38301 89
imp 38148 38263
imp 38302 38303
+ 261 14078
+ 127 2320
= 38305 38306
imp 38307 89
all 38308
imp 38309 89
imp 38310 89
all 38311
imp 38312 89
imp 548 38165
all 38314
imp 38315 89
imp 2167 38316
imp 38317 89
imp 38318 89
imp 658 38319
imp 38320 89
imp 38321 38173
imp 38313 38322
all 38323
+ 142 14115
+ 127 6742
= 38325 38326
imp 38327 89
all 38328
imp 38329 89
imp 38330 89
all 38331
imp 38332 89
imp 658 38197
all 38334
imp 38335 89
imp 2546 38336
imp 38337 89
imp 38338 89
imp 592 38339
imp 38340 89
imp 38341 38205
imp 38333 38342
all 38343
all 38344
spec 2022 127 5748
spec 38345 5 38346
spec 38324 17 38347
spec 38304 1 38348
imp 1509 1708
= 15349 142
imp 38351 89
all 38352
imp 38353 89
imp 38354 89
imp 2068 38355
imp 38356 89
imp 10624 38357
imp 38358 89
imp 38350 38359
imp 38360 89
+ 17 14652
= 38362 38295
imp 38363 89
all 38364
imp 38365 89
imp 38366 89
all 38367
imp 38368 89
imp 38361 38369
+ 673 450
= 1921 38371
imp 38372 89
all 38373
imp 38374 89
imp 38375 89
all 38376
imp 38377 89
imp 15304 38378
all 38379
spec 2109 17 5748
spec 38380 127 38381
spec 38370 5 38382
mp 2128 38383 5748
mp 38293 38349 38384
mp 2017 38385 5748
mp 2009 38285 38386
intro 38387
intro 38388
gen 38389
gen 38390
gen 38391
gen 38392
mp 2142 38255 38393
intro 38394
imp 2027 4990
imp 38396 89
imp 38397 89
all 38398
imp 38399 89
imp 654 38400
imp 38401 89
imp 4913 38402
imp 38403 89
imp 38404 89
all 38405
spec 13821 5 13822
+ 261 1428
= 1966 38408
imp 38409 89
all 38410
imp 38411 89
imp 38412 89
all 38413
imp 38414 89
spec 38413 1 5748
+ 5 70
+ 127 16649
= 38417 38418
spec 2101 0 5748
= 1921 1
+ 163 17
= 38422 1
* 127 0
+ 142 38424
= 1 38425
= 38425 1
= 38425 143
refl 38418
law 38429
subst 38428 16649 0 16651 38430
subst 38427 19546 127 33669 38431
subst 38426 38418 127 38432 38430
imp 1233 33073
+ 450 17
= 38435 142
imp 38436 89
all 38437
imp 38438 89
imp 38439 89
imp 827 38440
imp 38441 89
imp 654 38442
imp 38443 89
imp 38434 38444
imp 38445 89
= 162 261
imp 38447 89
imp 2068 38448
imp 38449 89
imp 38450 89
all 38451
imp 38452 89
imp 540 38453
imp 38454 89
imp 1780 38455
imp 38456 89
imp 15334 4989
imp 38457 38458
spec 15363 1 15392
spec 38459 5 38460
mp 38404 38461 5748
mp 38446 38462 5748
subst 38423 127 38418 38433 38463
+ 1379 5
= 1 38422
= 38422 42
refl 1868
law 38468
subst 38467 70 1379 24918 38469
subst 38466 1868 38465 38470 38469
+ 5 1379
spec 15123 1379 15124
= 1921 25
refl 38417
law 38475
subst 38474 70 1379 24918 38476
subst 38421 38472 38465 38473 38477
subst 38421 38465 1868 38471 38478
subst 38421 1868 38418 38464 38479
mp 38419 38420 38480
intro 38481
mp 2103 38416 38482
intro 38483
mp 38415 5748 38484
intro 38485
gen 38486
mp 38406 38407 38487
intro 38488
dne 38489
intro 38490
gen 38491
gen 38492
gen 38493
mp 2110 38395 38494
intro 38495
imp 15334 2032
imp 15321 38497
imp 540 38498
imp 15360 2073
imp 15347 38500
imp 10624 38501
all 38502
imp 15386 14827
imp 15374 38504
imp 654 38505
all 38506
all 38507
spec 2091 127 5748
spec 38508 17 38509
spec 38503 5 38510
spec 38499 1 38511
mp 654 38512 38106
mp 2039 38513 5748
mp 1861 38514 5748
mp 1838 38515 15159
intro 38516
dne 38517
mp 1836 5748 38518
intro 38519
mp 1849 5748 5748
intro 38521
intro 38522
mp 1860 5748 38523
intro 38524
dne 38525
mp 1233 38526 5748
spec 3 1 5748
* 0 5
spec 49 5 5748
= 529 1379
subst 38531 17 0 5748 22588
subst 28374 38529 0 38530 38532
subst 14997 69 0 38533 14999
subst 14983 2 1 38528 38534
subst 14983 1 127 38527 38535
mp 1836 5748 38536
intro 38537
mp 1234 38520 38538
intro 38539
dne 38540
intro 38541
intro 38542
gen 38543
gen 38544
gen 38545
gen 38546
mp 2098 38496 38547
intro 38548
mp 2036 5748 5748
intro 38550
intro 38551
mp 2038 5748 38552
intro 38553
dne 38554
mp 654 38555 5748
= 619 142
imp 38557 89
imp 2116 38558
imp 38559 89
= 2117 261
imp 38561 89
all 38562
imp 38563 89
imp 38564 89
imp 2116 38565
imp 38566 89
imp 2058 38562
imp 38568 89
= 18195 673
imp 38570 89
imp 13793 38571
imp 38572 89
imp 2111 89
imp 13874 38574
= 22568 261
imp 38576 89
imp 672 38577
imp 38578 89
+ 2376 17
= 38580 673
imp 38581 89
imp 28215 38582
imp 38583 89
= 13794 673
imp 38585 89
imp 13793 38586
imp 38587 89
= 142 5
imp 38589 2075
imp 38590 89
imp 38588 38591
imp 38584 38592
= 260 680
imp 38594 89
all 38595
imp 38596 89
+ 2417 127
= 38598 680
imp 38599 89
imp 38597 38600
imp 38601 89
= 14653 680
imp 38603 89
imp 14033 38604
imp 38605 89
imp 13874 89
imp 25827 38607
imp 38608 89
imp 38606 38609
imp 38602 38610
all 38611
= 19382 777
imp 38613 89
imp 18415 38614
imp 38615 89
= 14079 777
imp 38617 89
imp 14077 38618
imp 38619 89
imp 28615 2075
imp 38621 89
imp 38620 38622
imp 38616 38623
all 38624
all 38625
* 777 127
+ 38627 17
= 38628 810
imp 38629 89
imp 27187 38630
imp 38631 89
= 14116 810
imp 38633 89
imp 14114 38634
imp 38635 89
imp 38636 2077
imp 38632 38637
all 38638
all 38639
all 38640
= 2060 1249
imp 38642 89
imp 2058 38643
imp 38644 89
= 2069 1249
imp 38646 89
imp 2068 38647
imp 38648 89
imp 38649 2077
imp 38645 38650
all 38651
all 38652
all 38653
all 38654
spec 2084 261 5748
spec 38655 142 38656
spec 38641 127 38657
spec 38626 5 38658
spec 38612 1 38659
spec 38593 17 38660
mp 38579 38661 5748
mp 38569 38662 5748
mp 2111 5748 5748
intro 38664
intro 38665
mp 38575 38663 38666
intro 38667
dne 38668
subst 38573 5 17 38669 5748
intro 38670
mp 2058 5748 5748
mp 38561 38672 5748
intro 38673
mp 38569 38671 38674
mp 2064 5748 38675
intro 38676
gen 38677
mp 38563 5748 38678
intro 38679
dne 38680
intro 38681
mp 38564 5748 5748
intro 38683
intro 38684
mp 38566 5748 38685
intro 38686
dne 38687
mp 38564 38682 38688
intro 38689
mp 2116 5748 5748
intro 38691
intro 38692
mp 38566 5748 38693
intro 38694
dne 38695
mp 2116 38690 38696
intro 38697
imp 1350 38151
imp 540 38567
imp 38700 89
imp 38699 38701
mp 38700 5748 5748
intro 38703
intro 38704
mp 38702 5748 38705
intro 38706
dne 38707
mp 540 38708 5748
mp 38567 38698 38709
intro 38710
mp 2029 5748 5748
intro 38712
intro 38713
mp 2031 5748 38714
intro 38715
dne 38716
mp 2029 38711 38717
intro 38718
mp 2027 5748 5748
intro 38720
intro 38721
mp 2031 5748 38722
intro 38723
dne 38724
mp 2027 38719 38725
intro 38726
mp 2032 38727 5748
mp 38560 5748 38728
intro 38729
gen 38730
mp 2034 38556 38731
intro 38732
dne 38733
intro 38734
intro 38735
intro 38736
gen 38737
gen 38738
gen 38739
gen 38740
mp 2092 38549 38741
intro 38742
imp 5443 441
imp 26194 38744
spec 14180 183 14181
spec 38745 142 38746
spec 14188 17 14189
mp 32251 38748 32313
mp 26190 38747 38749
intro 38672
intro 38751
mp 2063 5748 38752
intro 38753
dne 38754
mp 2058 38750 38755
mp 10624 18093 38756
= 142 17
imp 1610 89
imp 38758 38759
imp 38760 89
= 260 6
imp 38762 89
all 38763
imp 38764 89
* 208 142
+ 38766 127
= 38767 673
imp 38768 89
imp 38765 38769
imp 38770 89
* 208 17
+ 38772 5
= 38773 673
imp 38774 89
imp 188 38775
imp 38776 89
= 128 261
imp 38778 89
all 38779
imp 38780 89
imp 7840 89
all 38782
imp 38783 89
imp 38784 16793
imp 6658 38785
spec 229 142 5748
spec 38786 17 38787
* 6 127
+ 38789 17
= 38790 680
+ 58 142
= 38792 680
imp 38793 544
imp 38791 38794
imp 30998 38795
= 260 282
imp 38797 89
all 38798
imp 38799 89
+ 3335 127
= 38801 777
+ 3454 261
= 38803 777
imp 38804 219
imp 38802 38805
imp 38800 38806
all 38807
= 3504 259
imp 38809 89
all 38810
imp 38811 89
+ 12104 142
= 38813 810
= 288 810
imp 38815 219
imp 38814 38816
imp 38812 38817
all 38818
all 38819
= 268 1249
= 271 1249
imp 38822 219
imp 38821 38823
imp 266 38824
all 38825
all 38826
all 38827
= 268 1511
= 271 1511
imp 38830 219
imp 38829 38831
imp 266 38832
all 38833
all 38834
all 38835
all 38836
spec 280 673 5748
spec 38837 1 38838
spec 38828 5 38839
spec 38820 127 38840
spec 38808 17 38841
spec 38796 142 38842
mp 188 38843 5748
mp 38774 38844 5748
mp 38768 38845 5748
mp 2977 38788 38846
= 3504 183
imp 38848 89
all 38849
imp 38850 89
* 6 261
+ 38852 142
= 38853 680
+ 58 17
= 38855 680
imp 38856 38784
imp 38854 38857
imp 38851 38858
= 5618 282
imp 38860 89
all 38861
imp 38862 89
+ 3335 261
= 38864 777
+ 3454 127
= 38866 777
imp 38867 219
imp 38865 38868
imp 38863 38869
all 38870
= 3484 259
imp 38872 89
all 38873
imp 38874 89
+ 12104 673
= 38876 810
imp 38877 38816
imp 38875 38878
all 38879
all 38880
spec 38828 127 38839
spec 38881 5 38882
spec 38871 142 38883
spec 38859 17 38884
mp 38765 38885 5748
mp 38768 38886 5748
mp 38774 38887 5748
mp 38781 38847 38888
mp 38758 5748 38889
+ 38766 5
= 38767 38891
= 18885 42
imp 38893 38758
spec 25829 5 25830
spec 38894 38766 38895
= 38853 1
= 38790 38855
subst 2629 142 17 38889 10667
refl 38773
law 38900
subst 38898 17 142 38899 38901
= 1 38790
subst 38903 38773 673 5748 38901
subst 25712 38773 38891 38902 38904
subst 38897 673 38891 38905 5748
mp 38892 38896 38906
mp 1610 38890 38907
intro 38908
intro 38909
mp 38774 5748 5748
intro 38911
intro 38912
mp 38776 5748 38913
intro 38914
dne 38915
mp 38774 38910 38916
intro 38917
mp 188 5748 5748
intro 38919
intro 38920
mp 38776 5748 38921
intro 38922
dne 38923
mp 188 38918 38924
intro 38925
+ 1058 17
= 38927 680
imp 38928 89
imp 14591 38929
imp 38930 89
subst 38931 261 208 5748 5748
mp 38777 38926 38932
intro 38933
mp 38768 5748 5748
intro 38935
intro 38936
mp 38770 5748 38937
intro 38938
dne 38939
mp 38768 38934 38940
intro 38941
mp 38765 5748 5748
intro 38943
intro 38944
mp 38770 5748 38945
intro 38946
dne 38947
mp 38765 38942 38948
intro 38949
+ 24079 142
= 38951 680
imp 38952 89
imp 6066 38953
imp 38954 89
subst 38955 261 208 5748 5748
mp 38771 38950 38956
mp 38761 5748 38957
intro 38958
gen 38959
mp 18092 38757 38960
intro 38961
dne 38962
intro 38963
intro 38964
gen 38965
gen 38966
gen 38967
gen 38968
gen 38969
gen 38970
mp 2085 38743 38971
intro 38972
= 1835 142
imp 38974 89
imp 599 38975
imp 38976 89
imp 38977 89
all 38978
imp 38979 89
imp 38980 89
all 38981
imp 38982 89
imp 441 38983
spec 1847 5 5748
spec 38984 1 38985
mp 441 38986 30570
imp 38406 89
imp 14820 89
all 38989
imp 38990 89
spec 38989 5 5748
imp 2032 15321
imp 2073 15347
all 38994
imp 14827 15374
all 38996
all 38997
spec 2043 127 5748
spec 38998 17 38999
spec 38995 5 39000
spec 38993 1 39001
mp 1839 39002 5748
mp 2039 38992 39003
intro 39004
mp 38991 5748 39005
intro 39006
gen 39007
mp 1841 5748 39008
intro 39009
dne 39010
mp 38988 5748 39011
intro 39012
gen 39013
mp 1844 38987 39014
intro 39015
dne 39016
mp 2052 5748 39017
intro 39018
imp 206 1468
* 5 0
+ 39021 1
= 39022 17
imp 39023 89
imp 255 39024
imp 39025 89
imp 39026 89
all 39027
imp 39028 89
imp 441 39029
imp 39030 89
imp 39020 39031
imp 39032 89
spec 2050 0 5748
mp 39020 5748 23461
dne 22598
intro 39036
mp 39030 39035 39037
intro 39038
mp 39033 39034 39039
intro 39040
mp 2052 5748 39041
intro 39042
mp 207 39019 39043
intro 39044
dne 39045
gen 39046
gen 39047
mp 2054 38973 39048
intro 39049
= 246 183
imp 39051 89
all 39052
imp 39053 89
imp 201 441
imp 39054 39055
spec 14180 208 14181
spec 39056 17 39057
spec 14188 1 14189
mp 112 39059 28356
mp 250 39058 39060
mp 599 39061 15170
mp 654 25416 39062
mp 25415 39063 25420
intro 39064
dne 39065
intro 39066
mp 1417 5748 39067
spec 2033 1 5748
mp 1839 39069 5748
intro 39070
intro 39071
mp 2036 39068 39072
intro 39073
intro 39074
gen 39075
gen 39076
gen 39077
gen 39078
mp 2044 39050 39079
intro 39080
+ 127 69
+ 0 70
= 39082 39083
imp 39084 89
all 39085
imp 39086 89
imp 39087 89
all 39088
imp 39089 89
spec 1931 1 5748
spec 1930 5 39091
+ 142 69
= 39093 39083
imp 39094 89
all 39095
imp 39096 89
imp 39097 89
all 39098
imp 39099 89
+ 142 70
= 39082 39101
imp 39102 89
all 39103
imp 39104 89
imp 39105 89
all 39106
imp 39107 89
+ 142 163
+ 261 450
= 39109 39110
imp 39111 89
all 39112
imp 39113 89
imp 39114 89
all 39115
imp 39116 89
+ 261 163
+ 17 450
= 39118 39119
imp 39120 89
all 39121
imp 39122 89
imp 39123 89
all 39124
imp 39125 89
= 39109 39119
imp 39127 89
all 39128
imp 39129 89
imp 39130 89
all 39131
imp 39132 89
imp 39126 39133
imp 39117 39134
+ 261 1965
= 39136 1976
imp 39137 89
all 39138
imp 39139 89
imp 39140 89
all 39141
imp 39142 89
= 39136 1967
imp 39144 89
all 39145
imp 39146 89
imp 39147 89
all 39148
imp 39149 89
imp 1974 39150
imp 39143 39151
all 39152
spec 1963 1 5748
spec 1962 5 39154
spec 39153 17 39155
spec 39135 0 39156
+ 127 70
= 39093 39158
imp 39159 89
all 39160
imp 39161 89
imp 39162 89
all 39163
imp 39164 89
= 1921 39110
imp 39166 89
all 39167
imp 39168 89
imp 39169 89
all 39170
imp 39171 89
imp 39126 39172
spec 1986 1 5748
spec 1985 17 39174
spec 39173 5 39175
= 70 261
imp 39177 89
all 39178
imp 39179 89
+ 261 14652
+ 17 1554
= 39181 39182
imp 39183 89
all 39184
imp 39185 89
imp 39186 89
all 39187
imp 39188 89
imp 39189 39126
imp 39180 39190
= 450 673
imp 39192 89
all 39193
imp 39194 89
+ 127 14078
+ 17 2320
= 39196 39197
imp 39198 89
all 39199
imp 39200 89
imp 39201 89
all 39202
imp 39203 89
imp 39204 1974
imp 39195 39205
all 39206
spec 1996 1 5748
spec 1995 127 39208
spec 39207 17 39209
spec 39191 5 39210
mp 2006 5748 5748
intro 39212
intro 39213
mp 2008 5748 39214
intro 39215
dne 39216
mp 658 5748 5748
intro 39218
intro 39219
mp 2005 39217 39220
intro 39221
dne 39222
mp 658 39211 39223
mp 1942 39224 5748
mp 39165 39176 39225
mp 39108 39157 39226
spec 1999 1 5748
spec 1998 17 39228
mp 2008 5748 29702
intro 39230
dne 39231
mp 592 39229 39232
mp 39100 39227 39233
mp 39090 39092 39234
mp 480 5748 39235
mp 658 5748 39223
imp 2167 592
imp 548 39238
all 39239
imp 39240 89
imp 39180 39241
imp 39242 89
imp 39243 89
imp 37604 39244
mp 39243 5748 5748
intro 39246
intro 39247
mp 39245 5748 39248
intro 39249
dne 39250
mp 39240 5748 5748
intro 39252
intro 39253
mp 39242 39251 39254
intro 39255
dne 39256
spec 39239 1 39257
+ 261 69
= 39259 39083
imp 39260 89
all 39261
imp 39262 89
imp 39263 89
all 39264
imp 39265 89
spec 1930 127 39091
= 39259 39101
imp 39268 89
all 39269
imp 39270 89
imp 39271 89
all 39272
imp 39273 89
+ 673 163
= 39275 39110
imp 39276 89
all 39277
imp 39278 89
imp 39279 89
all 39280
imp 39281 89
= 39275 39119
imp 39283 89
all 39284
imp 39285 89
imp 39286 89
all 39287
imp 39288 89
imp 39126 39289
imp 39282 39290
+ 680 1965
= 39292 1976
imp 39293 89
all 39294
imp 39295 89
imp 39296 89
all 39297
imp 39298 89
= 39292 1967
imp 39300 89
all 39301
imp 39302 89
imp 39303 89
all 39304
imp 39305 89
imp 1974 39306
imp 39299 39307
all 39308
spec 1962 127 39154
spec 39309 17 39310
spec 39291 0 39311
+ 261 70
= 39093 39313
imp 39314 89
all 39315
imp 39316 89
imp 39317 89
all 39318
imp 39319 89
spec 39173 127 39175
= 70 673
imp 39322 89
all 39323
imp 39324 89
= 38305 39197
imp 39326 89
all 39327
imp 39328 89
imp 39329 89
all 39330
imp 39331 89
imp 39332 39126
imp 39325 39333
= 450 680
imp 39335 89
all 39336
imp 39337 89
+ 127 14115
+ 17 6742
= 39339 39340
imp 39341 89
all 39342
imp 39343 89
imp 39344 89
all 39345
imp 39346 89
imp 39347 1974
imp 39338 39348
all 39349
spec 1995 142 39208
spec 39350 17 39351
spec 39334 127 39352
mp 548 39353 5748
+ 142 1554
= 39181 39355
imp 39356 89
all 39357
imp 39358 89
imp 39359 89
all 39360
imp 39361 89
+ 673 14078
= 39363 39197
imp 39364 89
all 39365
imp 39366 89
imp 39367 89
all 39368
imp 39369 89
+ 17 14078
+ 673 2320
= 39371 39372
imp 39373 89
all 39374
imp 39375 89
imp 39376 89
all 39377
imp 39378 89
imp 39370 39379
+ 17 14115
= 39381 38326
imp 39382 89
all 39383
imp 39384 89
imp 39385 89
all 39386
imp 39387 89
imp 39347 39388
all 39389
spec 1986 142 5748
spec 39390 127 39391
spec 39380 17 39392
mp 39362 39393 5748
mp 38302 39354 39394
mp 39320 39321 39395
mp 39274 39312 39396
mp 592 39229 5748
mp 39100 39397 39398
mp 39266 39267 39399
mp 658 39258 39400
mp 548 39401 5748
intro 39402
intro 39403
gen 39404
mp 2011 39237 39405
intro 39406
mp 2014 39236 39407
intro 39408
intro 39409
intro 39410
gen 39411
gen 39412
gen 39413
gen 39414
mp 2023 39081 39415
intro 39416
+ 0 1428
= 1966 39418
imp 39419 89
all 39420
imp 39421 89
imp 39422 89
all 39423
imp 39424 89
+ 17 38424
= 39426 1922
imp 39427 89
all 39428
imp 39429 89
spec 39423 0 5748
+ 5 16649
= 39432 39083
spec 39428 1 5748
= 39426 1
= 163 1
+ 0 163
= 1 39437
= 39437 1
+ 0 1379
spec 3 1379 5748
= 39437 2
refl 39083
law 39443
subst 39442 70 1379 24918 39444
subst 39439 39440 1379 39441 39445
subst 39438 39083 1379 39446 39444
subst 39436 1379 39083 39447 24918
subst 28517 70 5 5748 28519
subst 2074 70 39083 39448 39449
= 39426 25
refl 39432
law 39452
subst 39451 16649 0 16651 39453
subst 39435 15129 5 15135 39454
subst 39435 5 39083 39450 39455
mp 39433 39434 39456
intro 39457
mp 39430 39431 39458
intro 39459
mp 39425 5748 39460
intro 39461
gen 39462
mp 926 5748 39463
intro 39464
dne 39465
intro 39466
gen 39467
gen 39468
mp 2000 39417 39469
intro 39470
+ 127 1554
= 38294 39472
imp 39473 89
all 39474
imp 39475 89
imp 39476 89
all 39477
imp 39478 89
+ 142 2320
= 38305 39480
imp 39481 89
all 39482
imp 39483 89
imp 39484 89
all 39485
imp 39486 89
+ 673 14115
+ 261 6742
= 39488 39489
imp 39490 89
all 39491
imp 39492 89
imp 39493 89
all 39494
imp 39495 89
* 680 529
+ 261 39497
= 39498 39480
imp 39499 89
all 39500
imp 39501 89
spec 39494 69 5748
+ 142 23791
* 673 70
+ 127 39505
= 39504 39506
spec 39500 70 5748
= 39498 1
* 14034 5
+ 142 39510
* 8472 17
+ 261 39512
= 39513 1
+ 261 14034
= 39515 1
= 38294 1
+ 127 37801
* 8472 5
+ 142 39519
= 39520 1
* 1 19405
+ 39522 127
* 680 163
+ 142 39524
= 1 39525
= 39525 1
+ 127 39522
spec 18886 39522 18887
= 39525 143
= 39524 1
* 673 1379
* 680 13737
= 39533 1
* 1 14034
* 5 8472
= 39536 59
spec 22407 17 22408
refl 39535
law 39539
subst 39537 14034 19405 39538 39540
* 20373 17
* 845 1
* 5 2320
= 39543 39544
spec 85 673 21101
spec 39545 17 39546
* 1554 17
* 14078 127
= 39549 1058
spec 22407 1 22408
refl 39548
law 39552
subst 39550 1554 20373 39551 39553
= 1 39549
* 14115 1
* 777 59
= 39556 39557
all 39558
spec 86 673 5748
spec 39559 1 39560
spec 24099 17 39561
subst 39555 39548 39532 39562 39553
subst 39534 39548 39542 39554 39563
subst 39534 39542 39535 39547 39564
subst 39534 39535 39522 39541 39565
= 39524 2320
refl 39505
law 39568
subst 39567 70 1379 24918 39569
subst 39531 39532 39522 39566 39570
refl 39506
law 39572
subst 39530 39505 39522 39571 39573
subst 39527 39528 39523 39529 39574
subst 39526 39506 39523 39575 39573
= 39520 143
= 39519 1
* 19405 1
* 19418 5
= 39580 1
* 17 20373
* 127 845
= 39583 1
* 1379 673
spec 37946 673 37947
* 163 680
= 39587 19396
refl 23848
law 39589
subst 39588 70 1379 24918 39590
= 1 39587
spec 13713 673 37956
subst 39592 23848 39582 39593 39590
subst 39584 23848 39585 39591 39594
subst 39584 39585 39522 39586 39595
* 17 1554
* 127 14078
= 39598 450
refl 39597
law 39600
subst 39599 1554 20373 39551 39601
* 19418 1
* 127 2320
= 39603 39604
spec 13746 673 13747
spec 39605 1 39606
subst 39581 39597 39582 39602 39607
subst 39581 39582 39522 39596 39608
= 39519 64
refl 37801
law 39611
subst 39610 14034 19405 39538 39612
subst 39578 39579 39522 39609 39613
refl 39518
law 39615
subst 39577 37801 39522 39614 39616
subst 39521 39528 39523 39529 39617
subst 39521 39523 39506 39576 39618
+ 142 64
= 38294 39620
= 1 8472
refl 14034
law 39623
subst 39622 14034 261 5748 39624
refl 1935
law 39626
subst 39621 261 14034 39625 39627
subst 39517 39518 39506 39619 39628
subst 39516 1935 39506 39629 5748
+ 261 1379
= 39513 39631
refl 39511
law 39633
subst 39632 14034 261 5748 39634
subst 39514 1934 39506 39630 39635
* 5 19405
+ 39637 142
= 1 39513
+ 142 39637
spec 18839 39637 18840
= 39513 1344
= 39512 1
* 19405 5
* 19418 17
= 39645 1
* 17 937
* 17 680
* 127 39648
= 39649 1
* 13012 673
spec 13710 673 13716
* 529 680
= 39653 19396
refl 24056
law 39655
subst 39654 69 13012 13724 39656
= 1 39653
spec 13742 673 13748
subst 39658 24056 39647 39659 39656
subst 39650 24056 39651 39657 39660
subst 39650 39651 39637 39652 39661
* 17 14652
* 680 17
* 127 39664
= 39665 450
spec 22407 5 22408
refl 39663
law 39668
subst 39666 14652 937 39667 39669
spec 39605 5 39606
subst 39646 39663 39647 39670 39671
subst 39646 39647 39637 39662 39672
= 39512 1379
refl 39510
law 39675
subst 39674 14034 19405 39538 39676
subst 39643 39644 39637 39673 39677
subst 39642 39510 39637 39678 39634
subst 39514 39640 39638 39641 39679
subst 39639 39511 39638 39680 39634
= 39498 1344
= 39497 1
* 680 2187
= 39684 1
* 17 8472
= 39686 70
refl 24071
law 39688
subst 39687 14034 19405 39538 39689
* 937 17
* 39648 1
* 17 2320
= 39692 39693
spec 13714 673 13715
spec 39694 17 39695
* 39664 127
= 39697 1058
refl 24087
law 39699
subst 39698 14652 937 39667 39700
= 1 39697
* 39664 1
* 680 70
= 39703 39704
spec 39559 5 39560
spec 39705 17 39706
subst 39702 24087 24068 39707 39700
subst 39685 24087 39691 39701 39708
subst 39685 39691 24071 39696 39709
subst 39685 24071 39637 39690 39710
= 39497 2320
refl 23791
law 39713
subst 39712 69 13012 13724 39714
subst 39683 24068 39637 39711 39715
refl 39504
law 39717
subst 39682 23791 39637 39716 39718
subst 39509 39640 39638 39641 39719
subst 39509 39638 39511 39681 39720
subst 39509 39511 39506 39636 39721
mp 39507 39508 39722
intro 39723
mp 39502 39503 39724
intro 39725
mp 39496 5748 39726
intro 39727
gen 39728
mp 1938 5748 39729
intro 39730
dne 39731
mp 39487 5748 39732
intro 39733
gen 39734
mp 1941 5748 39735
intro 39736
dne 39737
mp 39479 5748 39738
intro 39739
gen 39740
mp 1990 5748 39741
intro 39742
dne 39743
intro 39744
intro 39745
gen 39746
gen 39747
gen 39748
gen 39749
mp 1997 39471 39750
intro 39751
spec 38300 1 5748
= 1967 1966
spec 38288 5 5748
+ 142 14630
= 1 39756
refl 1966
law 39758
subst 39757 1966 1967 5748 39759
mp 39754 39755 39760
intro 39761
mp 38290 39753 39762
intro 39763
mp 38302 5748 39764
intro 39765
gen 39766
mp 1970 5748 39767
intro 39768
dne 39769
mp 38293 5748 39770
intro 39771
gen 39772
mp 1973 5748 39773
intro 39774
dne 39775
intro 39776
gen 39777
gen 39778
gen 39779
mp 1987 39752 39780
intro 39781
= 39181 39472
imp 39783 89
all 39784
imp 39785 89
imp 39786 89
all 39787
imp 39788 89
= 39363 39480
imp 39790 89
all 39791
imp 39792 89
imp 39793 89
all 39794
imp 39795 89
+ 680 14115
= 39797 39489
imp 39798 89
all 39799
imp 39800 89
imp 39801 89
all 39802
imp 39803 89
+ 777 14149
+ 673 6845
= 39805 39806
imp 39807 89
all 39808
imp 39809 89
imp 39810 89
all 39811
imp 39812 89
* 777 148
+ 680 39814
= 39815 39489
imp 39816 89
all 39817
imp 39818 89
spec 39811 150 5748
* 680 150
+ 673 39821
* 680 25
+ 142 39823
= 39822 39824
spec 39817 25 5748
= 39815 1
+ 673 8472
+ 39828 14078
+ 680 10985
+ 39830 14099
= 39831 1
+ 261 39664
+ 39833 14078
+ 673 38627
+ 39835 14099
= 39836 1
+ 38305 39664
+ 673 14099
+ 39839 38627
= 39840 1
+ 39480 39664
+ 261 14115
+ 39843 38627
= 39844 1
+ 39648 142
+ 19396 39846
* 777 150
+ 261 39848
= 1 39849
= 39849 1
+ 19396 39648
+ 142 39852
* 127 777
+ 1012 39854
+ 261 39855
= 39856 1
+ 142 39648
+ 19396 39858
+ 261 39854
+ 1012 39860
+ 1012 1
= 39861 39862
spec 18839 39648 18840
refl 39859
law 39865
subst 39863 39858 39846 39864 39866
+ 261 39862
+ 1012 1344
= 39868 39869
spec 18879 19396 18880
spec 39870 39648 39871
subst 39857 39859 39847 39867 39872
= 39849 1344
= 39848 1
* 680 42
* 777 9519
= 39877 1
+ 2320 39664
+ 14115 38627
= 39880 1
+ 19396 39664
+ 1012 38627
= 39883 39862
= 6742 20518
spec 66 680 5748
spec 39885 17 39886
refl 39882
law 39888
subst 39884 39664 39648 39887 39889
+ 1 38627
= 39880 39891
spec 39885 1 39886
refl 39879
law 39894
subst 39892 2320 19396 39893 39895
subst 39881 39882 39852 39890 39896
* 777 8
+ 14115 6742
= 39898 39899
* 810 8
+ 14149 6845
= 39901 39902
all 39903
spec 74 680 5748
spec 39904 1 39905
spec 39900 17 39906
subst 39878 39879 39852 39897 39907
= 39848 6742
spec 9557 1 9558
refl 39823
law 39911
subst 39909 25 42 39910 39912
subst 39875 39876 39852 39908 39913
refl 39824
law 39915
subst 39874 39823 39852 39914 39916
subst 39851 39853 39847 39873 39917
subst 39850 39824 39847 39918 39916
+ 19396 142
+ 39920 39648
+ 1012 261
+ 39922 39854
= 39923 1
+ 39922 1
= 39925 39869
* 17 810
+ 39927 5
+ 39928 1
+ 39927 8
= 39929 39930
all 39931
spec 23 19396 5748
spec 39932 142 39933
spec 39926 39648 39934
subst 39924 39859 39847 39867 39935
+ 39920 39664
+ 39922 38627
= 39938 39925
refl 39937
law 39940
subst 39939 39664 39648 39887 39941
= 39844 39891
= 39843 1
+ 142 19396
spec 18839 19396 18840
= 39843 1344
refl 39480
law 39948
subst 39947 2320 19396 39893 39949
subst 39944 39945 39920 39946 39950
refl 39842
law 39952
subst 39943 39480 39920 39951 39953
subst 39845 39937 39921 39942 39954
subst 39845 39921 39847 39936 39955
subst 39845 39847 39824 39919 39956
= 39840 39891
refl 39838
law 39959
subst 39958 38305 39480 5748 39960
subst 39841 39842 39824 39957 39961
+ 39648 261
+ 845 39963
= 1 39840
+ 845 261
+ 39966 39648
* 17 777
+ 39968 673
+ 39969 39854
= 39970 1
+ 261 39648
+ 845 39972
+ 673 39854
+ 39968 39974
+ 39968 1
= 39975 39976
spec 13695 39648 13696
refl 39973
law 39979
subst 39977 39972 39963 39978 39980
+ 39969 1
+ 39968 1503
= 39982 39983
* 127 810
+ 39985 5
+ 39986 1
+ 39985 8
= 39987 39988
all 39989
spec 23 845 5748
spec 39990 261 39991
spec 39984 39648 39992
subst 39971 39973 39964 39981 39993
+ 39966 39664
+ 39969 38627
= 39996 39982
refl 39995
law 39998
subst 39997 39664 39648 39887 39999
= 39839 1
+ 261 845
spec 13695 845 13696
= 39839 1503
spec 39885 5 39886
refl 38305
law 40006
subst 40004 14078 845 40005 40007
subst 40001 40002 39966 40003 40008
subst 39958 38305 39966 40009 39960
subst 39841 39995 39967 40000 40010
subst 39841 39967 39964 39994 40011
subst 39965 39838 39964 40012 39960
+ 39963 845
+ 39854 673
+ 40015 39968
= 40016 1
+ 39648 39966
+ 39854 39976
+ 39854 1
+ 39968 40020
= 40019 40021
* 142 810
+ 40023 8
+ 40023 1
+ 5 40025
= 40024 40026
all 40027
spec 34 39648 5748
spec 40028 845 40029
spec 40022 261 40030
+ 39648 40002
+ 673 39968
+ 39854 40033
= 40034 40020
refl 40032
law 40036
subst 40035 40002 39966 40003 40037
+ 40015 1
+ 39854 1503
= 40039 40040
+ 40023 5
+ 40042 1
= 40043 40024
all 40044
spec 23 39648 5748
spec 40045 261 40046
spec 40041 845 40047
subst 40017 40032 40018 40038 40048
subst 40017 40018 39964 40031 40049
+ 39963 14078
+ 40015 14099
= 40052 40039
refl 40051
law 40054
subst 40053 14078 845 40005 40055
+ 1 14099
= 39836 40057
= 39835 1
= 39835 1503
refl 39833
law 40061
subst 40060 39664 39648 39887 40062
subst 40059 39972 39963 39978 40063
refl 39834
law 40065
subst 40058 39833 39963 40064 40066
subst 39837 40051 40014 40056 40067
subst 39837 40014 39964 40050 40068
subst 39837 39964 39838 40013 40069
subst 39837 39838 39824 39962 40070
= 39831 40057
refl 39829
law 40073
subst 40072 39828 39833 5748 40074
subst 39832 39834 39824 40071 40075
+ 19418 673
+ 845 40077
= 1 39831
+ 40077 845
+ 19595 680
+ 40081 39968
= 40082 1
+ 845 673
+ 19418 40084
+ 19595 39976
+ 39968 19597
= 40086 40087
* 261 810
+ 40089 8
+ 40089 1
+ 5 40091
= 40090 40092
all 40093
spec 34 19418 5748
spec 40094 845 40095
spec 40088 673 40096
+ 673 845
+ 19418 40098
+ 680 39968
+ 19595 40100
= 40101 19597
spec 19433 845 19434
refl 40099
law 40104
subst 40102 40098 40084 40103 40105
+ 40081 1
+ 19595 2275
= 40107 40108
+ 40089 5
+ 40110 1
= 40111 40090
all 40112
spec 23 19418 5748
spec 40113 673 40114
spec 40109 845 40115
subst 40083 40099 40085 40106 40116
subst 40083 40085 40078 40097 40117
+ 40077 14078
+ 40081 14099
= 40120 40107
refl 40119
law 40122
subst 40121 14078 845 40005 40123
= 39830 1
+ 673 19418
spec 19433 19418 19434
= 39830 2275
spec 39885 127 39886
refl 39828
law 40130
subst 40128 8472 19418 40129 40131
subst 40125 40126 40077 40127 40132
subst 40072 39828 40077 40133 40074
subst 39832 40119 40080 40124 40134
subst 39832 40080 40078 40118 40135
subst 40079 39829 40078 40136 40074
+ 845 19418
+ 673 40138
+ 39968 19595
+ 680 40140
= 40141 1
+ 845 40126
+ 680 19595
+ 39968 40144
= 40145 39976
refl 40143
law 40147
subst 40146 40126 40077 40127 40148
+ 680 39976
+ 39968 2275
= 40150 40151
spec 19445 845 19446
spec 40152 19418 40153
subst 40142 40143 40078 40149 40154
= 39815 2275
= 39814 1
* 680 9519
* 777 15702
= 40159 1
+ 14078 8472
+ 14099 10985
= 40162 1
+ 845 8472
+ 39968 10985
= 40165 39976
refl 40164
law 40167
subst 40166 8472 19418 40129 40168
+ 1 10985
= 40162 40170
refl 40161
law 40172
subst 40171 14078 845 40005 40173
subst 40163 40164 40138 40169 40174
* 777 25
+ 14099 6742
= 40176 40177
spec 39904 5 39905
spec 40178 127 40179
subst 40160 40161 40138 40175 40180
= 39814 6742
refl 39821
law 40183
subst 40182 150 9519 24853 40184
subst 40157 40158 40138 40181 40185
refl 39822
law 40187
subst 40156 39821 40138 40186 40188
subst 39827 40139 40078 40155 40189
subst 39827 40078 39829 40137 40190
subst 39827 39829 39824 40076 40191
mp 39825 39826 40192
intro 40193
mp 39819 39820 40194
intro 40195
mp 39813 5748 40196
intro 40197
gen 40198
mp 39483 5748 40199
intro 40200
dne 40201
mp 39804 5748 40202
intro 40203
gen 40204
mp 39486 5748 40205
intro 40206
dne 40207
mp 39796 5748 40208
intro 40209
gen 40210
mp 1938 5748 40211
intro 40212
dne 40213
mp 39789 5748 40214
intro 40215
gen 40216
mp 1941 5748 40217
intro 40218
dne 40219
intro 40220
intro 40221
gen 40222
gen 40223
gen 40224
gen 40225
mp 1964 39782 40226
intro 40227
+ 127 161
= 1428 40229
imp 40230 89
all 40231
imp 40232 89
= 1428 161
imp 40234 89
all 40235
imp 40236 89
= 1283 7268
imp 40238 89
all 40239
imp 40240 89
imp 40241 35508
imp 1287 40242
= 1554 18
imp 40244 89
all 40245
imp 40246 89
imp 40247 24346
imp 1597 40248
all 40249
spec 1919 127 5748
spec 40250 17 40251
spec 40243 163 40252
= 163 163
spec 40235 5 5748
refl 163
law 40256
mp 40254 40255 40257
intro 40258
mp 40237 40253 40259
= 450 1921
spec 40231 1 5748
= 1 40229
refl 1921
law 40264
subst 40263 1921 1922 5748 40265
+ 0 1965
= 1 40267
= 40267 1
+ 0 1058
spec 3 1058 5748
= 40267 2
refl 1922
law 40273
subst 40272 450 1058 37049 40274
subst 40269 40270 1058 40271 40275
subst 40268 1922 1058 40276 40274
subst 25139 1058 1922 40277 37049
subst 25139 1922 1921 40266 40278
mp 40261 40262 40279
intro 40280
mp 40233 40260 40281
mp 1991 5748 40282
intro 40283
gen 40284
mp 1925 5748 40285
intro 40286
dne 40287
mp 454 5748 40288
intro 40289
gen 40290
mp 1928 5748 40291
intro 40292
dne 40293
intro 40294
gen 40295
gen 40296
mp 1932 40228 40297
intro 40298
= 450 9529
imp 40300 89
all 40301
imp 40302 89
= 1428 18
imp 40304 89
all 40305
imp 40306 89
imp 40307 1432
imp 15472 40308
spec 22581 1 22582
spec 40309 5 40310
mp 931 40311 5748
subst 1432 8 13 17539 5748
mp 40303 40312 40313
intro 40314
intro 40315
gen 40316
gen 40317
gen 40318
mp 1920 40299 40319
intro 40320
= 1428 2373
imp 40322 89
all 40323
= 1283 127
imp 40325 89
all 40326
imp 40327 89
+ 18262 1
= 40329 142
imp 40330 89
all 40331
imp 40332 89
spec 102 142 5748
subst 1597 0 17 25420 40334
intro 40335
= 128 0
imp 40337 89
all 40338
imp 40339 89
spec 1823 17 5748
+ 18818 1
+ 0 142
= 40342 40343
imp 40344 89
all 40345
imp 40346 89
= 19628 8494
imp 40348 89
all 40349
imp 40350 89
= 143 0
imp 40352 89
all 40353
imp 40354 89
imp 40351 40355
= 18848 18
imp 40357 89
all 40358
imp 40359 89
= 1344 17
imp 40361 89
all 40362
imp 40363 89
imp 40360 40364
all 40365
spec 181 17 5748
spec 40366 0 40367
spec 40356 127 40368
= 40329 40343
imp 40370 89
all 40371
imp 40372 89
= 40342 18262
imp 40374 89
all 40375
imp 40376 89
= 18845 13015
imp 40378 89
all 40379
imp 40380 89
+ 13015 1
= 40382 5
imp 40383 89
all 40384
imp 40385 89
= 18845 5
imp 40387 89
all 40388
imp 40389 89
imp 40386 40390
imp 40381 40391
+ 0 127
+ 13086 1
= 40394 17
imp 40395 89
all 40396
imp 40397 89
= 40394 5
imp 40399 89
all 40400
imp 40401 89
imp 123 40402
imp 40398 40403
all 40404
spec 140 9531 5748
spec 40405 2373 40406
spec 40392 40393 40407
= 9531 2373
= 18818 1
imp 40410 40390
spec 125 9531 5748
spec 40411 2373 40412
spec 18886 17 18887
refl 2373
law 40415
subst 35942 2373 9531 40414 40416
mp 40409 40413 40417
mp 40377 40408 40418
= 143 40343
imp 40420 89
all 40421
imp 40422 89
= 40382 261
imp 40424 89
all 40425
imp 40426 89
imp 6635 40386
imp 40427 40428
+ 5042 1
= 40430 17
imp 40431 89
all 40432
imp 40433 89
= 40430 5
imp 40435 89
all 40436
imp 40437 89
imp 123 40438
imp 40434 40439
all 40440
spec 140 2373 5748
spec 40441 127 40442
spec 40429 40393 40443
mp 40333 40444 5748
= 127 40393
imp 9518 6635
spec 125 127 5748
spec 40447 40393 40448
= 1 40343
refl 40393
law 40451
subst 40450 40393 127 14210 40452
mp 40446 40449 40453
mp 40423 40445 40454
mp 40373 40419 40455
mp 40347 40369 40456
mp 40340 40341 40457
mp 1233 40336 40458
intro 40459
= 40329 1933
imp 40461 89
all 40462
imp 40463 89
= 40382 14034
imp 40465 89
all 40466
imp 40467 89
= 14035 5
imp 40469 89
all 40470
imp 40471 89
imp 40472 40386
imp 40468 40473
spec 40441 1428 40442
spec 40474 127 40475
= 2373 1428
= 18262 1
imp 40478 40386
spec 125 2373 5748
spec 40479 1428 40480
= 1 1933
refl 1428
law 40483
subst 40482 1428 2373 5748 40484
mp 40477 40481 40485
mp 40464 40476 40486
all 14633
imp 40488 89
= 13794 14630
imp 40490 89
all 40491
imp 40492 89
= 14035 36870
imp 40494 89
all 40495
imp 40496 89
+ 36870 1
= 40498 5
imp 40499 89
all 40500
imp 40501 89
imp 40502 40472
imp 40497 40503
+ 8472 1
= 40505 17
imp 40506 89
all 40507
imp 40508 89
= 40505 5
imp 40510 89
all 40511
imp 40512 89
imp 123 40513
imp 40509 40514
all 40515
spec 140 1428 5748
spec 40516 1965 40517
spec 40504 127 40518
= 1503 673
imp 40520 89
all 40521
imp 40522 89
= 14035 14652
imp 40524 89
all 40525
imp 40526 89
imp 123 40527
imp 40523 40528
= 2275 680
imp 40530 89
all 40531
imp 40532 89
+ 39664 1
= 40534 14078
imp 40535 89
all 40536
imp 40537 89
imp 123 40538
imp 40533 40539
all 40540
= 14100 163
imp 40542 89
all 40543
imp 40544 89
imp 123 40545
imp 28098 40546
all 40547
all 40548
spec 172 142 5748
spec 40549 142 40550
spec 40541 1 40551
spec 40529 5 40552
spec 107 142 5748
mp 14786 40553 40554
mp 219 40555 23420
mp 40493 40519 40556
= 1965 127
= 14630 1
imp 40559 40502
spec 125 1965 5748
spec 40560 127 40561
mp 40558 40562 5748
mp 40489 40557 40563
mp 14644 40487 40564
mp 40333 40460 40565
mp 40328 5748 40566
intro 40567
= 1554 142
imp 40569 89
all 40570
imp 40571 89
spec 40570 1 5748
= 38286 18262
+ 1 14652
= 40575 18885
= 14652 142
imp 40576 40577
+ 1 39664
= 40579 13
= 39664 5
imp 40580 40581
all 40582
spec 46 1283 5748
spec 40583 127 40584
spec 40578 142 40585
= 39181 1
+ 14630 1283
+ 36870 14652
= 40589 1
* 261 25
* 673 150
= 40592 1
= 40592 1554
refl 40591
law 40595
subst 40594 25 5 5748 40596
subst 40593 1933 18262 5748 40597
= 1 40592
* 673 128
+ 36870 1554
= 40600 40601
* 680 8
+ 14078 2320
= 40603 40604
all 40605
spec 74 261 5748
spec 40606 17 40607
spec 40602 1 40608
subst 40599 40591 40588 40609 40596
subst 40590 40591 18262 40598 40610
= 39181 40575
= 1 36870
refl 14630
law 40614
subst 40613 14630 142 5748 40615
refl 38286
law 40617
subst 40612 142 14630 40616 40618
subst 40587 40588 18262 40611 40619
mp 40574 40586 40620
mp 40325 40573 40621
intro 40622
mp 40572 5748 40623
intro 40624
gen 40625
mp 122 5748 40626
intro 40627
dne 40628
mp 40328 5748 40629
intro 40630
mp 215 40568 40631
intro 40632
dne 40633
mp 40328 5748 40634
intro 40635
gen 40636
mp 40324 5748 40637
intro 40638
dne 40639
mp 15472 5748 40640
intro 40641
gen 40642
mp 453 5748 40643
intro 40644
dne 40645
intro 40646
intro 40647
gen 40648
gen 40649
gen 40650
mp 1915 40321 40651
intro 40652
mp 1890 5748 5748
intro 40654
intro 40655
mp 1892 5748 40656
intro 40657
dne 40658
mp 1889 40659 29843
intro 40660
dne 40661
mp 480 5748 40662
mp 1892 5748 29702
intro 40664
dne 40665
mp 592 5748 40666
imp 658 592
imp 548 40668
all 40669
imp 40670 89
imp 29464 40671
imp 40672 89
imp 40673 89
imp 37604 40674
mp 40673 5748 5748
intro 40676
intro 40677
mp 40675 5748 40678
intro 40679
dne 40680
mp 40670 5748 5748
intro 40682
intro 40683
mp 40672 40681 40684
intro 40685
dne 40686
spec 40669 1 40687
mp 658 40688 5748
mp 592 40689 5748
intro 40690
intro 40691
gen 40692
mp 1896 40667 40693
intro 40694
mp 1899 40663 40695
intro 40696
intro 40697
gen 40698
gen 40699
gen 40700
mp 1906 40653 40701
intro 40702
imp 15292 89
imp 15334 89
all 40705
imp 40706 89
spec 40705 1 5748
imp 2032 15334
imp 2073 15360
all 40710
imp 14827 15386
all 40712
all 40713
spec 1865 127 5748
spec 40714 17 40715
spec 40711 5 40716
spec 40709 1 40717
mp 1839 40718 5748
mp 1861 40708 40719
intro 40720
mp 40707 5748 40721
intro 40722
gen 40723
mp 1841 5748 40724
intro 40725
dne 40726
mp 40704 5748 40727
intro 40728
gen 40729
mp 1844 38987 40730
intro 40731
dne 40732
mp 1882 5748 40733
intro 40734
= 5 5
imp 206 40736
+ 59 17
= 40738 17
imp 40739 89
all 40740
imp 40741 89
imp 40742 89
imp 201 40743
imp 40744 89
imp 441 40745
imp 40746 89
imp 40737 40747
imp 40748 89
spec 1880 5 5748
intro 6045
mp 40737 5748 40751
mp 40746 40752 39037
intro 40753
mp 40749 40750 40754
intro 40755
mp 1882 5748 40756
intro 40757
mp 207 40735 40758
intro 40759
dne 40760
gen 40761
gen 40762
mp 1884 40703 40763
intro 40764
mp 1849 5748 39067
mp 599 5748 15170
spec 1852 5 5748
mp 1836 40768 15162
intro 40769
mp 1854 40767 40770
intro 40771
intro 40772
mp 1858 40766 40773
intro 40774
intro 40775
gen 40776
gen 40777
gen 40778
gen 40779
mp 1866 40765 40780
intro 40781
spec 518 1 5748
mp 441 40783 5748
imp 38400 89
all 40785
imp 40786 89
imp 13814 89
all 40788
imp 40789 89
subst 1687 5 208 5748 6045
+ 3454 5
= 40792 142
imp 40793 89
all 40794
imp 40795 89
imp 40796 89
imp 28333 40797
imp 40798 89
imp 40799 89
all 40800
spec 505 1 5748
spec 504 17 40802
+ 12104 1
= 40804 261
imp 40805 89
imp 38090 40806
imp 40807 89
imp 40808 89
all 40809
imp 40810 89
imp 40811 89
all 40812
imp 40813 89
= 7 262
imp 40815 89
all 40816
imp 40817 89
+ 267 1
= 40819 673
imp 40820 89
imp 40818 40821
imp 40822 89
imp 40823 89
all 40824
imp 40825 89
imp 40826 89
all 40827
imp 40828 89
spec 40827 1 5748
imp 286 40794
imp 40831 89
spec 40809 5 5748
mp 286 5748 5748
mp 40793 40834 5748
intro 40835
mp 40832 40833 40836
intro 40837
mp 40811 40830 40838
intro 40839
mp 40829 5748 40840
intro 40841
gen 40842
mp 40795 5748 40843
intro 40844
dne 40845
intro 40846
mp 40796 5748 5748
intro 40848
intro 40849
mp 40798 5748 40850
intro 40851
dne 40852
mp 40796 40847 40853
intro 40854
mp 28333 5748 5748
intro 40856
intro 40857
mp 40798 5748 40858
intro 40859
dne 40860
mp 28333 40855 40861
intro 40862
mp 40799 40863 5748
mp 40814 5748 40864
intro 40865
gen 40866
mp 40801 40803 40867
intro 40868
dne 40869
subst 40790 208 5 40791 40870
mp 40787 5748 40871
intro 40872
gen 40873
mp 211 40784 40874
intro 40875
dne 40876
intro 40877
gen 40878
gen 40879
mp 1848 40782 40880
intro 40881
mp 102 5748 37903
mp 92 5748 30664
intro 23430
gen 40885
mp 1827 40884 40886
intro 40887
mp 1830 40883 40888
intro 40889
gen 40890
mp 1834 40882 40891
intro 40892
spec 228 0 14586
mp 1822 40894 5748
mp 112 40895 28356
intro 40896
gen 40897
mp 1824 40893 40898
intro 40899
imp 2351 2314
imp 40901 89
imp 40902 89
all 40903
imp 40904 89
imp 40905 2328
imp 40906 89
imp 40907 89
imp 2477 40908
imp 40909 89
imp 40910 89
imp 2337 40911
imp 40912 89
imp 4750 2479
imp 40914 89
imp 40915 89
all 40916
imp 40917 89
imp 40918 2487
imp 40919 89
imp 40920 89
imp 21127 40921
imp 40922 89
imp 40923 89
imp 4736 40924
imp 40925 89
= 17 142
imp 40926 40927
imp 40913 40928
imp 20113 37180
imp 40930 89
imp 40931 89
all 40932
imp 40933 89
= 6742 127
imp 40935 89
all 40936
imp 40937 89
imp 40938 89
imp 2645 40939
imp 6741 40940
imp 40941 89
imp 40934 40942
imp 40943 89
imp 40944 89
imp 2637 40945
imp 40946 89
imp 40947 89
imp 20097 40948
imp 40949 89
imp 19944 1610
imp 40950 40951
all 40952
imp 20003 38589
imp 36095 40954
all 40955
all 40956
spec 34918 5 34942
spec 40957 1 40958
spec 40953 127 40959
spec 40929 17 40960
mp 1609 40961 5748
mp 1570 40962 5748
mp 33073 5748 40963
intro 40964
gen 40965
mp 1811 5748 40966
intro 40967
dne 40968
intro 40969
gen 40970
intro 40971
gen 40972
gen 40973
gen 40974
gen 40975
mp 1819 40900 40976
intro 40977
imp 1651 1468
imp 1233 1468
imp 35441 1418
imp 40981 89
imp 40982 89
all 40983
imp 40984 89
imp 1234 1619
imp 1685 40986
imp 40987 89
imp 40985 40988
imp 40989 89
imp 40990 89
imp 40980 40991
imp 40992 89
imp 40993 89
imp 40979 40994
imp 40995 89
imp 40996 89
all 40997
imp 40998 89
imp 2591 40999
imp 2592 1468
imp 41001 89
imp 41000 41002
imp 41003 89
spec 1805 0 5748
dne 29709
intro 41006
mp 41000 5748 41007
mp 41001 41008 23461
intro 41009
mp 41004 41005 41010
intro 41011
mp 1807 5748 41012
intro 41013
imp 1801 89
all 41015
spec 1778 1 5748
spec 1777 5 41017
imp 29466 89
spec 29465 1 5748
mp 1802 5748 23430
mp 1693 5748 5748
intro 41022
dne 41023
intro 41024
mp 1696 41021 41025
intro 41026
mp 1804 41020 41027
intro 41028
mp 41019 5748 41029
intro 41030
gen 41031
mp 41016 41018 41032
intro 41033
dne 41034
mp 1807 5748 41035
intro 41036
mp 2592 41014 41037
intro 41038
dne 41039
gen 41040
gen 41041
mp 1809 40978 41042
intro 41043
imp 30470 89
spec 1778 5 5748
spec 41045 1 41046
imp 2828 89
all 41048
imp 41049 89
imp 1812 89
all 41051
imp 41052 89
spec 41051 5 5748
spec 2810 1 5748
mp 1444 41055 5748
intro 41056
mp 2812 41054 41057
intro 41058
mp 41053 5748 41059
intro 41060
gen 41061
mp 1621 5748 41062
intro 41063
dne 41064
mp 41050 5748 41065
intro 41066
gen 41067
mp 1776 41047 41068
intro 41069
dne 41070
gen 41071
gen 41072
mp 1779 41044 41073
intro 41074
imp 255 41045
all 41076
all 41077
imp 28333 41045
imp 255 30473
all 41080
spec 41081 208 5748
spec 41079 1 41082
mp 28329 41083 28337
gen 41084
intro 41085
all 41079
imp 41077 41087
all 41088
imp 28347 1777
all 41090
ind 41077
mp 41091 41092 28362
imp 1466 89
imp 1414 1468
imp 1415 1468
imp 35282 968
imp 41097 89
imp 41098 89
imp 393 41099
imp 41100 89
imp 41101 89
all 41102
imp 41103 89
imp 41104 89
all 41105
imp 41106 89
imp 41107 4058
imp 41108 89
imp 41109 89
all 41110
imp 41111 89
imp 41112 4066
imp 41113 89
imp 41114 89
imp 41096 41115
imp 41116 89
imp 41117 89
imp 41095 41118
imp 41119 89
imp 41120 89
all 41121
imp 41122 89
spec 30469 0 5748
imp 1466 1468
imp 397 1027
all 41126
all 41127
imp 41128 968
imp 41129 89
imp 41130 89
imp 393 41131
imp 41132 89
imp 41133 89
all 41134
imp 41135 89
imp 41136 89
all 41137
imp 41138 89
= 64 5
imp 41140 89
imp 41139 41141
imp 41142 89
imp 41143 89
all 41144
imp 41145 89
imp 207 1482
imp 1480 41147
imp 41148 89
imp 41146 41149
imp 41150 89
imp 41151 89
imp 39020 41152
imp 41153 89
imp 41154 89
imp 41125 41155
imp 41156 89
spec 41121 1 5748
mp 41125 5748 23461
imp 35430 421
imp 41160 89
imp 41161 89
imp 393 41162
imp 41163 89
imp 41164 89
all 41165
imp 41166 89
imp 41167 89
all 41168
imp 41169 89
imp 56 89
imp 41170 41171
imp 41172 89
spec 41144 51 5748
spec 432 17 5748
mp 41170 5748 41175
mp 56 41176 24939
intro 41177
mp 41173 41174 41178
intro 41179
mp 41146 5748 41180
mp 41148 41181 40885
intro 41182
mp 41151 39035 41183
intro 41184
mp 41154 41159 41185
intro 41186
mp 41157 41158 41187
intro 41188
mp 41123 41124 41189
intro 41190
mp 41045 5748 41191
intro 41192
imp 6585 89
all 41194
imp 41195 89
imp 5364 89
all 41197
imp 41198 89
imp 599 41199
spec 41200 1 5748
= 31461 17
imp 41202 89
all 41203
imp 41204 89
spec 31475 5 31477
mp 31469 41206 31510
= 2069 17
imp 41208 89
all 41209
imp 41210 89
= 31461 1965
imp 41212 89
all 41213
imp 41214 89
= 28381 14630
imp 41216 89
all 41217
imp 41218 89
= 14631 5
imp 41220 89
all 41221
imp 41222 89
imp 41223 31473
imp 41219 41224
spec 31524 450 31525
spec 41225 5 41226
= 28381 14652
imp 41228 89
all 41229
imp 41230 89
imp 123 41231
imp 437 41232
imp 1552 41233
all 41234
spec 28476 127 28477
spec 41235 1 41236
spec 28466 1 41237
imp 1414 89
imp 6635 89
imp 41240 2068
spec 257 127 5748
spec 41241 51 41242
mp 41239 41243 5748
mp 1427 41238 41244
= 1428 0
mul0 127
law 41247
subst 41246 0 1 22596 41248
subst 2074 450 0 41249 37854
mp 1415 5748 41250
intro 41251
mp 206 41252 30567
intro 41253
mp 5754 30566 41254
mp 441 41245 41255
mp 107 41256 31543
mp 41215 41227 41257
imp 25139 41223
spec 125 450 5748
spec 41259 5 41260
mp 928 41261 5748
mp 41211 41258 41262
mp 41205 41207 41263
mp 255 41201 41264
imp 2529 89
all 41266
imp 41267 89
imp 30268 89
all 41269
imp 41270 89
imp 35739 89
all 41272
imp 41273 89
= 282 0
imp 6701 41275
imp 2273 41275
imp 26068 6718
all 41278
all 41279
imp 41280 26088
imp 41281 89
imp 41282 89
imp 393 41283
imp 41284 89
imp 41285 89
all 41286
imp 41287 89
imp 41288 89
all 41289
imp 41290 89
imp 41291 2479
imp 41292 89
imp 41293 89
all 41294
imp 41295 89
imp 41296 30241
imp 41297 89
imp 41298 89
imp 41277 41299
imp 41300 89
imp 41301 89
imp 41276 41302
imp 41303 89
imp 41304 89
all 41305
imp 41306 89
spec 41272 183 5748
imp 2279 25358
imp 1509 25358
imp 5646 2298
all 41311
all 41312
imp 41313 16521
imp 41314 89
imp 41315 89
imp 393 41316
imp 41317 89
imp 41318 89
all 41319
imp 41320 89
imp 41321 89
all 41322
imp 41323 89
imp 41324 34784
imp 41325 89
imp 41326 89
all 41327
imp 41328 89
imp 1553 2325
imp 2261 41330
imp 41331 89
imp 41329 41332
imp 41333 89
imp 41334 89
imp 41310 41335
imp 41336 89
imp 41337 89
imp 41309 41338
imp 41339 89
spec 41305 5 5748
mp 2279 5748 5748
intro 41342
dne 41343
intro 41344
mp 41309 5748 41345
mp 1509 5748 5748
intro 41347
dne 41348
intro 41349
mp 41310 5748 41350
imp 5535 1527
all 41352
all 41353
s 39985
+ 41355 1
= 41356 5518
imp 41357 89
all 41358
imp 41359 89
+ 5523 39985
= 17 41361
imp 41362 89
all 41363
imp 41364 89
imp 41365 89
imp 41360 41366
imp 41367 89
imp 41368 89
imp 41354 41369
imp 41370 89
imp 41371 89
imp 393 41372
imp 41373 89
imp 41374 89
all 41375
imp 41376 89
imp 41377 89
all 41378
imp 41379 89
* 20373 5
= 41381 142
imp 41382 89
imp 41380 41383
imp 41384 89
spec 41327 20373 5748
* 127 1249
s 41387
+ 41388 1
= 41389 5629
imp 41390 89
all 41391
imp 41392 89
+ 5634 41387
= 17 41394
imp 41395 89
all 41396
imp 41397 89
imp 41398 89
imp 41393 41399
imp 41400 89
imp 41401 89
imp 41313 41402
imp 41403 89
imp 41404 89
imp 393 41405
imp 41406 89
imp 41407 89
all 41408
imp 41409 89
imp 41410 89
all 41411
imp 41412 89
imp 2351 41413
imp 880 6718
all 41415
all 41416
* 127 1511
s 41418
+ 41419 1
= 41420 889
imp 41421 89
all 41422
imp 41423 89
+ 894 41418
= 17 41425
imp 41426 89
all 41427
imp 41428 89
imp 41429 89
imp 41424 41430
imp 41431 89
imp 41432 89
imp 41417 41433
imp 41434 89
imp 41435 89
imp 393 41436
imp 41437 89
imp 41438 89
all 41439
imp 41440 89
imp 41441 89
all 41442
imp 41443 89
imp 20436 41444
all 41445
spec 917 673 5748
spec 41446 17 41447
spec 41414 1 41448
mp 1586 41449 5748
mp 41380 5748 41450
* 845 17
= 41452 1
* 673 64
* 680 13012
= 41455 1
= 41455 2320
refl 41454
law 41458
subst 41457 64 127 5748 41459
subst 41456 36870 142 5748 41460
* 1 937
= 1 41455
* 1 14652
* 5 39664
= 41465 59
refl 41464
law 41467
subst 41466 14652 937 39667 41468
spec 39545 5 39546
* 1554 5
* 14078 17
= 41472 1379
refl 41471
law 41474
subst 41473 1554 20373 39551 41475
= 1 41472
spec 24099 5 39561
subst 41477 41471 41454 41478 41475
subst 41456 41471 41381 41476 41479
subst 41456 41381 41464 41470 41480
subst 41456 41464 41462 41469 41481
subst 41463 41454 41462 41482 41459
subst 41453 41464 41462 41469 41470
subst 41453 41462 41454 41483 41484
subst 41453 41454 142 41461 41485
mp 41382 41451 41486
intro 41487
mp 41385 41386 41488
intro 41489
mp 41329 5748 41490
= 2320 0
mul0 673
law 41493
subst 41492 0 127 33012 41494
* 680 142
= 1 41496
refl 36870
law 41498
subst 41497 36870 142 5748 41499
subst 16793 36870 0 41495 41500
mp 1509 5748 41501
intro 41502
mp 1387 16320 41503
intro 41504
intro 41505
mp 41331 41491 41506
intro 41507
mp 41334 41351 41508
intro 41509
mp 41337 41346 41510
intro 41511
mp 41340 41341 41512
intro 41513
mp 41307 41308 41514
intro 41515
intro 41516
mp 1280 5748 5748
intro 41518
intro 41519
mp 3927 5748 41520
intro 41521
dne 41522
mp 1280 41517 41523
intro 41524
mp 1586 5748 5748
intro 41526
intro 41527
mp 3927 5748 41528
intro 41529
dne 41530
mp 1586 41525 41531
intro 41532
mp 3928 41533 5748
mp 41274 5748 41534
intro 41535
gen 41536
mp 3930 5748 41537
intro 41538
dne 41539
intro 41540
mp 3933 5748 5748
intro 41542
intro 41543
mp 3935 5748 41544
intro 41545
dne 41546
mp 3933 41541 41547
intro 41548
mp 3931 5748 5748
intro 41550
intro 41551
mp 3935 5748 41552
intro 41553
dne 41554
mp 3931 41549 41555
intro 41556
mp 3936 5748 5748
intro 41558
intro 41559
mp 3938 5748 41560
intro 41561
dne 41562
mp 3936 41557 41563
intro 41564
mp 1417 5748 5748
intro 41566
intro 41567
mp 3938 5748 41568
intro 41569
dne 41570
mp 1417 41565 41571
intro 41572
mp 3939 5748 5748
intro 41574
intro 41575
mp 3941 5748 41576
intro 41577
dne 41578
mp 3939 41573 41579
intro 41580
mp 1571 5748 5748
intro 41582
intro 41583
mp 3941 5748 41584
intro 41585
dne 41586
mp 1571 41581 41587
intro 41588
mp 3942 41589 5748
mp 41271 5748 41590
intro 41591
gen 41592
mp 3944 5748 41593
intro 41594
dne 41595
mp 41268 5748 41596
intro 41597
gen 41598
mp 30472 41265 41599
intro 41600
dne 41601
mp 41196 5748 41602
intro 41603
gen 41604
mp 930 5748 41605
intro 41606
dne 41607
mp 41045 5748 41608
intro 41609
mp 1482 41193 41610
intro 41611
dne 41612
mp 41045 5748 41613
intro 41614
mp 206 5748 5748
intro 41616
dne 41617
intro 41618
intro 41619
mp 41148 41181 41620
intro 41621
mp 41151 39035 41622
intro 41623
mp 41154 41159 41624
intro 41625
mp 41157 41158 41626
intro 41627
mp 41123 41124 41628
intro 41629
mp 41045 5748 41630
intro 41631
mp 207 41615 41632
intro 41633
dne 41634
mp 41045 5748 41635
intro 41636
intro 35202
mp 41148 41181 41638
intro 41639
mp 41151 39035 41640
intro 41641
mp 41154 41159 41642
intro 41643
mp 41157 41158 41644
intro 41645
mp 41123 41124 41646
intro 41647
mp 41045 5748 41648
intro 41649
mp 41094 41637 41650
intro 41651
dne 41652
intro 41653
imp 2027 41199
spec 41655 1 5748
mp 599 41656 29884
intro 41657
gen 41658
mp 41081 41654 41659
intro 41660
gen 41661
intro 41662
gen 41663
mp 41089 41093 41664
mp 41078 41086 41665
gen 41666
mp 1779 41075 41667
intro 41668
= 1763 25290
imp 41670 89
all 41671
imp 41672 89
= 1140 26821
imp 41674 89
all 41675
imp 41676 89
+ 26821 1
= 41678 5
imp 41679 89
all 41680
imp 41681 89
= 1140 5
imp 41683 89
all 41684
imp 41685 89
imp 41682 41686
imp 41677 41687
s 14052
+ 41689 1
= 41690 17
imp 41691 89
all 41692
imp 41693 89
= 41690 5
imp 41695 89
all 41696
imp 41697 89
imp 123 41698
imp 41694 41699
all 41700
spec 140 2905 5748
spec 41701 12104 41702
spec 41688 70 41703
+ 161 51
+ 41705 1
= 41706 25290
imp 41707 89
all 41708
imp 41709 89
= 1763 41705
imp 41711 89
all 41712
imp 41713 89
+ 1138 51
= 1140 41715
imp 41716 89
all 41717
imp 41718 89
+ 41715 1
= 41720 5
imp 41721 89
all 41722
imp 41723 89
imp 41724 41686
imp 41719 41725
+ 163 51
spec 41701 41727 41702
spec 41726 12104 41728
= 2905 41727
= 1762 1
imp 41731 41686
spec 125 2905 5748
spec 41732 41727 41733
+ 51 13737
= 1 41705
= 41705 1
+ 13737 51
+ 2182 1
+ 1 2182
= 41739 41740
spec 15 13737 5748
spec 41741 51 41742
= 41705 4689
refl 41727
law 41745
subst 41744 163 13737 13758 41746
subst 41737 41738 41735 41743 41747
subst 41736 41727 41735 41748 41746
s 13737
+ 2182 51
= 1 41751
= 41751 1
+ 13737 0
s 41754
+ 2182 0
s 41756
= 41757 208
add0 13737
law 41759
refl 41755
law 41761
subst 41758 41754 13737 41760 41762
addS 13737 0
law 41764
subst 41753 41755 41750 41763 41765
refl 41738
law 41767
subst 41752 41738 41750 41766 41768
= 1762 208
refl 2905
law 41771
subst 41770 163 13737 13758 41772
subst 41731 41750 41738 41769 41773
subst 41731 41738 41735 41743 41774
subst 41731 41735 41727 41749 41775
mp 41730 41734 41776
mp 41714 41729 41777
+ 161 17
+ 41779 1
= 41780 25290
imp 41781 89
all 41782
imp 41783 89
= 41706 41779
imp 41785 89
all 41786
imp 41787 89
+ 1138 127
= 41720 41789
imp 41790 89
all 41791
imp 41792 89
+ 41789 1
= 41794 5
imp 41795 89
all 41796
imp 41797 89
imp 41798 41724
imp 41793 41799
+ 14052 51
+ 41801 1
= 41802 17
imp 41803 89
all 41804
imp 41805 89
= 41802 5
imp 41807 89
all 41808
imp 41809 89
imp 123 41810
imp 41806 41811
all 41812
+ 163 5
spec 140 41727 5748
spec 41813 41814 41815
spec 41800 12104 41816
= 162 161
imp 41818 89
all 41819
imp 41820 89
= 14754 1138
imp 41822 89
all 41823
imp 41824 89
+ 1138 5
= 41720 41826
imp 41827 89
all 41828
imp 41829 89
imp 441 41830
imp 41825 41831
= 14053 14052
imp 41833 89
all 41834
imp 41835 89
+ 14052 17
+ 41837 1
= 41838 16342
imp 41839 89
all 41840
imp 41841 89
imp 123 41842
imp 41836 41843
all 41844
= 14063 127
imp 41846 89
all 41847
imp 41848 89
+ 16343 1
= 41850 150
imp 41851 89
all 41852
imp 41853 89
imp 123 41854
imp 41849 41855
all 41856
all 41857
spec 159 163 5748
spec 41858 163 41859
spec 41845 51 41860
spec 41832 5 41861
spec 107 163 5748
mp 41821 41862 41863
mp 437 41864 5748
mp 41788 41817 41865
= 41814 12104
= 41779 1
imp 41868 41798
spec 125 41814 5748
spec 41869 12104 41870
+ 5 13737
= 1 25290
= 25290 1
* 18863 5
* 18825 17
= 41876 1
+ 379 163
+ 26322 161
= 41879 1
+ 5 163
+ 17 161
= 41882 25
refl 41881
law 41884
subst 41883 163 13737 13758 41885
+ 1 161
= 41879 41887
refl 41878
law 41889
subst 41888 379 5 28410 41890
subst 41880 41881 41872 41886 41891
* 18825 1
+ 55 1428
= 41893 41894
spec 6012 127 6013
spec 41895 5 41896
subst 41877 41878 41872 41892 41897
= 25290 1379
= 1 18815
= 18815 1
= 22450 208
refl 19547
law 41903
subst 41902 19546 127 33669 41904
addS 127 0
law 41906
subst 41901 19547 282 41905 41907
refl 18652
law 41909
subst 41900 18652 282 41908 41910
subst 14978 18652 18863 18888 41911
refl 12104
law 41913
subst 41899 282 18863 41912 41914
subst 41874 41875 41872 41898 41915
subst 41873 12104 41872 41916 41914
+ 13737 5
spec 41741 5 41742
= 41779 42
refl 41814
law 41921
subst 41920 163 13737 13758 41922
subst 41868 41918 41872 41919 41923
subst 41868 41872 12104 41917 41924
mp 41867 41871 41925
mp 41784 41866 41926
mp 41710 41778 41927
mp 41673 41704 41928
= 41678 1965
imp 41930 89
all 41931
imp 41932 89
imp 136 41933
imp 5266 41934
= 30912 1933
imp 41936 89
all 41937
imp 41938 89
imp 123 41939
imp 7572 41940
all 41941
+ 22682 1
= 41943 163
imp 41944 89
all 41945
imp 41946 89
imp 123 41947
imp 15265 41948
all 41949
all 41950
spec 172 282 5748
spec 41951 17 41952
spec 41942 5 41953
spec 41935 1 41954
mp 1761 41955 5748
mp 123 41956 5748
mp 31364 41929 41957
intro 41958
intro 41959
intro 41960
gen 41961
gen 41962
gen 41963
gen 41964
mp 1774 41669 41965
intro 41966
imp 41139 980
spec 982 17 5748
spec 41968 1 41969
imp 672 1027
all 41971
all 41972
imp 41973 24676
imp 41974 89
imp 41975 89
imp 393 41976
imp 41977 89
imp 41978 89
all 41979
imp 41980 89
imp 41981 89
all 41982
imp 41983 89
subst 41984 5 0 34706 5748
mp 35441 41970 41985
subst 2585 1 51 41986 6191
subst 441 51 1 41987 26181
mp 441 5748 41988
intro 41989
mp 1480 31053 28486
mp 654 35207 41991
spec 35206 5 41992
spec 35204 1 41993
mp 875 41994 5748
mp 441 5748 41995
intro 41996
mp 1748 41990 41997
intro 41998
dne 41999
intro 42000
intro 42001
gen 42002
gen 42003
gen 42004
gen 42005
mp 1757 41967 42006
intro 42007
imp 1007 441
all 42009
imp 1704 42010
all 42011
imp 979 441
all 42013
ind 1704
subst 2585 1 51 35445 6191
spec 107 51 5748
subst 441 51 1 42016 42017
intro 42018
gen 42019
mp 42014 42015 42020
subst 1687 5 1058 35536 6045
spec 448 1 5748
spec 447 127 42023
imp 1727 441
spec 42025 1 5748
mp 1057 42026 35544
mp 441 42024 42027
mp 540 42028 5748
subst 441 1058 5 42022 42029
mp 437 5748 42030
intro 42031
gen 42032
mp 1064 35500 42033
intro 42034
dne 42035
intro 42036
gen 42037
intro 42038
gen 42039
mp 42012 42021 42040
intro 42041
gen 42042
mp 1707 42008 42043
intro 42044
mp 1698 5748 24195
intro 42046
dne 42047
mp 1695 42048 5748
mp 206 5748 42049
intro 42050
imp 32335 206
spec 1680 5 5748
spec 42052 1 42053
mp 1694 5748 5748
intro 42055
intro 42056
mp 1698 5748 42057
intro 42058
dne 42059
mp 1693 42060 5748
mp 1678 42054 42061
mp 206 5748 42062
intro 42063
mp 1695 42051 42064
intro 42065
dne 42066
intro 42067
gen 42068
gen 42069
mp 1702 42045 42070
intro 42071
imp 30716 89
spec 1626 1 5748
spec 1625 51 42074
spec 125 1 5748
spec 124 51 42076
mp 980 42077 35569
mp 30716 5748 42078
intro 42079
mp 2602 42075 42080
mp 1680 5748 42081
intro 42082
spec 1653 1 5748
spec 1652 51 42084
mp 30716 42085 5748
mp 1680 5748 42086
intro 42087
mp 42073 42083 42088
intro 42089
dne 42090
gen 42091
mp 1681 42072 42092
intro 42093
imp 2809 1349
imp 1609 1571
all 42096
imp 5361 2499
all 42098
all 42099
spec 1501 127 5748
spec 42100 17 42101
spec 42097 5 42102
spec 42095 1 42103
mp 1444 42104 5748
mp 1414 42105 5748
mp 1415 5748 42106
intro 42107
gen 42108
mp 1621 5748 42109
intro 42110
dne 42111
intro 42112
gen 42113
intro 42114
gen 42115
gen 42116
mp 1654 42094 42117
intro 42118
spec 1640 1 5748
spec 1639 51 42120
mp 1645 42121 5748
mp 97 42122 37624
intro 42123
gen 42124
mp 1647 42119 42125
intro 42126
imp 476 2074
imp 136 42128
spec 229 5 5748
spec 42129 1 42130
imp 207 136
imp 931 42132
spec 1630 5 5748
spec 42133 1 42134
mp 927 42135 5748
mp 207 42136 5748
mp 123 42131 42137
mp 2454 31994 5748
mp 219 42138 42139
mp 119 5748 42140
intro 42141
subst 119 0 5 6046 5748
intro 42143
= 48 17
imp 42145 89
all 42146
imp 42147 89
spec 1636 5 5748
subst 592 1 0 5748 5748
mp 42148 42149 42150
mp 1415 42144 42151
subst 2585 1 5 42152 6191
mp 119 5748 42153
intro 42154
mp 207 42142 42155
intro 42156
dne 42157
mp 119 5748 42158
intro 42159
subst 2074 0 1 22596 5748
intro 42161
mp 206 42162 32048
mp 119 5748 42163
intro 42164
mp 2454 42160 42165
intro 42166
dne 42167
intro 42168
intro 42169
gen 42170
gen 42171
mp 1641 42127 42172
intro 42173
spec 49 1 5748
= 1 38529
refl 48
law 42177
subst 42176 48 5 5748 42178
subst 2074 48 0 42175 42179
mp 1415 5748 42180
intro 42181
gen 42182
mp 1634 5748 42183
intro 42184
dne 42185
intro 42186
gen 42187
mp 1637 42174 42188
intro 42189
all 4916
imp 42191 89
= 128 163
imp 42193 89
all 42194
imp 42195 89
= 143 161
imp 42197 89
all 42198
imp 42199 89
imp 14751 722
imp 42200 42201
imp 123 6635
imp 40364 42203
all 42204
spec 140 17 5748
spec 42205 70 42206
spec 42202 5 42207
= 143 1965
imp 42209 89
all 42210
imp 42211 89
imp 441 42212
spec 471 17 5748
spec 42213 1 42214
mp 441 42215 30570
mp 42196 42208 42216
imp 39436 14751
spec 125 70 5748
spec 42218 5 42219
mp 924 42220 5748
mp 42192 42217 42221
intro 42222
= 163 450
subst 42224 1 0 5748 28519
subst 39436 16649 0 16651 42225
subst 2074 70 0 42226 39449
mp 1415 5748 42227
intro 42228
mp 207 42223 42229
mp 132 5748 42230
intro 42231
gen 42232
mp 926 5748 42233
intro 42234
dne 42235
intro 42236
intro 42237
gen 42238
gen 42239
mp 1631 42190 42240
intro 42241
= 1058 127
imp 42243 89
imp 41107 42244
imp 42245 89
imp 42246 89
all 42247
imp 42248 89
imp 1991 89
imp 1234 42250
imp 1427 42251
imp 42252 89
imp 42249 42253
imp 42254 89
imp 42255 89
imp 40980 42256
imp 42257 89
imp 42258 89
imp 41095 42259
imp 42260 89
imp 1348 1468
imp 1350 1468
imp 35307 1782
imp 42264 89
imp 42265 89
all 42266
imp 42267 89
imp 42268 2801
imp 42269 89
imp 42270 89
imp 42263 42271
imp 42272 89
imp 42273 89
imp 42262 42274
imp 42275 89
imp 42276 1233
imp 1403 42277
imp 4648 38589
imp 34824 42279
all 42280
all 42281
all 40953
all 42283
imp 14002 1543
imp 42285 89
imp 42286 89
all 42287
imp 42288 89
imp 1553 20411
imp 6844 42290
imp 42291 89
imp 42289 42292
imp 42293 89
imp 42294 89
imp 1510 42295
imp 42296 89
imp 42297 89
imp 13988 42298
imp 42299 89
imp 22856 1610
imp 42300 42301
all 42302
all 42303
all 42304
all 42305
spec 1617 127 5748
spec 42306 17 42307
spec 42284 5 42308
spec 42282 1 42309
spec 1613 0 42310
spec 42278 17 42311
mp 1444 42312 5748
mp 41095 5748 23461
mp 40980 5748 23461
imp 41128 421
imp 42316 89
imp 42317 89
imp 393 42318
imp 42319 89
imp 42320 89
all 42321
imp 42322 89
imp 42323 89
all 42324
imp 42325 89
= 26322 17
imp 42327 89
imp 42326 42328
imp 42329 89
spec 42247 51 5748
spec 432 127 5748
mp 42326 5748 42332
spec 56 17 5748
mp 42327 42333 42334
intro 42335
mp 42330 42331 42336
intro 42337
mp 42249 5748 42338
mp 42252 42339 40885
intro 42340
mp 42255 42315 42341
intro 42342
mp 42258 42314 42343
intro 42344
mp 42261 42313 42345
mp 1415 5748 42346
intro 42347
gen 42348
mp 1621 5748 42349
intro 42350
dne 42351
intro 42352
gen 42353
intro 42354
gen 42355
gen 42356
mp 1627 42242 42357
intro 42358
imp 1507 89
imp 7274 9518
imp 6635 42361
spec 229 127 5748
spec 42362 5 42363
imp 1541 2167
all 42365
imp 42366 1329
imp 1329 42366
imp 42368 89
imp 42367 42369
imp 1586 1587
all 42371
imp 2351 2478
all 42373
imp 4750 2546
all 42375
imp 42376 2977
imp 2977 42376
imp 42378 89
imp 42377 42379
imp 42380 89
imp 2361 42381
imp 42374 42382
imp 2274 42383
imp 2261 42384
imp 6732 2638
all 42386
imp 21161 2265
all 42388
imp 42389 7518
imp 7518 42389
imp 42391 89
imp 42390 42392
imp 42393 89
imp 6747 42394
imp 42387 42395
imp 2645 42396
imp 6741 42397
all 42398
imp 17654 658
all 42400
imp 42401 8145
imp 8145 42401
imp 42403 89
imp 42402 42404
imp 42405 89
imp 6850 42406
imp 30404 42407
imp 1234 42408
imp 6844 42409
all 42410
all 42411
imp 7784 1280
all 42413
imp 14319 658
all 42415
imp 42416 1329
imp 1329 42416
imp 42418 89
imp 42417 42419
imp 42420 89
imp 7799 42421
imp 42414 42422
imp 1234 42423
imp 7793 42424
all 42425
all 42426
all 42427
spec 1342 261 5748
spec 42428 127 42429
spec 42412 142 42430
spec 42399 5 42431
spec 42385 1 42432
imp 6781 89
imp 42434 14033
spec 257 261 5748
spec 42435 51 42436
mp 42360 42437 5748
mp 1552 42433 42438
mp 1553 42439 5748
imp 2495 42374
imp 19944 42387
all 42442
imp 6861 30404
all 42444
all 42445
spec 1449 261 5748
spec 42446 142 42447
spec 42443 5 42448
spec 42441 1 42449
mp 1609 42450 5748
mp 42372 42440 42451
imp 2495 2486
imp 19944 19935
all 42454
imp 6861 6852
all 42456
all 42457
spec 1454 261 5748
spec 42458 142 42459
spec 42455 5 42460
spec 42453 1 42461
mp 1609 42462 5748
mp 1552 42463 42438
mp 1553 42464 5748
mp 1598 42452 42465
mp 42367 5748 5748
intro 42467
intro 42468
mp 42370 42466 42469
intro 42470
dne 42471
imp 40926 42376
imp 6732 2265
all 42474
imp 19944 42475
all 42476
imp 6835 658
all 42478
imp 6861 42479
all 42480
all 42481
spec 1461 261 5748
spec 42482 142 42483
spec 42477 127 42484
spec 42473 17 42485
mp 1570 42486 5748
mp 42366 42472 42487
mp 1329 42364 42488
imp 1586 2167
all 42490
imp 42491 38005
imp 38005 42491
imp 42493 89
imp 42492 42494
imp 1541 1542
all 42496
imp 4750 2478
all 42498
imp 2351 2546
all 42500
imp 42501 38781
imp 38781 42501
imp 42503 89
imp 42502 42504
imp 42505 89
imp 2361 42506
imp 42499 42507
imp 2274 42508
imp 2261 42509
imp 20113 2265
all 42511
imp 42512 1329
imp 1329 42512
imp 42514 89
imp 42513 42515
imp 42516 89
imp 6747 42517
imp 42387 42518
imp 2645 42519
imp 6741 42520
all 42521
imp 15718 658
all 42523
imp 42524 40364
imp 40364 42524
imp 42526 89
imp 42525 42527
imp 42528 89
imp 6850 42529
imp 30404 42530
imp 1234 42531
imp 6844 42532
all 42533
all 42534
spec 42428 5 42429
spec 42535 142 42536
spec 42522 127 42537
spec 42510 17 42538
mp 1552 42539 42438
mp 1553 42540 5748
imp 40926 42499
spec 42443 127 42448
spec 42542 17 42543
mp 1570 42544 5748
mp 42497 42541 42545
imp 40926 2486
spec 42455 127 42460
spec 42547 17 42548
mp 1570 42549 5748
mp 1552 42550 42438
mp 1553 42551 5748
mp 1559 42546 42552
mp 42492 5748 5748
intro 42554
intro 42555
mp 42495 42553 42556
intro 42557
dne 42558
imp 2495 42501
spec 42477 5 42484
spec 42560 1 42561
mp 1609 42562 5748
mp 42491 42559 42563
mp 38005 42489 42564
mp 1610 5748 42565
intro 42566
imp 2351 1471
imp 42568 89
imp 42569 89
all 42570
imp 42571 89
imp 42572 7389
imp 42573 89
imp 42574 89
imp 24242 42575
imp 42576 89
imp 42577 89
imp 2337 42578
imp 42579 89
imp 42580 1233
imp 6732 1471
imp 42582 89
imp 42583 89
all 42584
imp 42585 89
imp 1481 6747
imp 6741 42587
imp 42588 89
imp 42586 42589
imp 42590 89
imp 42591 89
imp 1469 42592
imp 42593 89
imp 42594 89
imp 6702 42595
imp 42596 89
imp 42597 1415
all 42598
spec 1496 261 5748
spec 42599 5 42600
spec 42581 1 42601
imp 206 1233
= 1379 5
imp 42604 89
imp 2351 42605
imp 42606 89
imp 42607 89
all 42608
imp 42609 89
imp 207 2325
imp 2261 42611
imp 42612 89
imp 42610 42613
imp 42614 89
imp 42615 89
imp 42603 42616
imp 42617 89
imp 42618 89
imp 2337 42619
imp 42620 89
subst 42621 142 0 5748 5748
mp 7375 42602 42622
subst 1687 5 0 42623 6045
imp 1468 1350
imp 37897 89
imp 1541 42626
imp 42627 89
imp 42628 89
all 42629
imp 42630 89
imp 1481 1559
imp 1552 42632
imp 42633 89
imp 42631 42634
imp 42635 89
imp 42636 89
imp 42625 42637
imp 42638 89
imp 42639 89
imp 1508 42640
imp 42641 89
imp 1468 1509
imp 4750 1471
imp 42644 89
imp 42645 89
all 42646
imp 42647 89
imp 42648 7389
imp 42649 89
imp 42650 89
imp 42643 42651
imp 42652 89
imp 42653 89
imp 4736 42654
imp 42655 89
imp 42656 1509
spec 42599 127 42600
spec 42657 17 42658
imp 206 1509
= 4518 5
imp 42661 89
imp 4750 42662
imp 42663 89
imp 42664 89
all 42665
imp 42666 89
imp 207 20823
imp 2261 42668
imp 42669 89
imp 42667 42670
imp 42671 89
imp 42672 89
imp 42660 42673
imp 42674 89
imp 42675 89
imp 4736 42676
imp 42677 89
subst 42678 142 0 5748 5748
mp 42642 42659 42679
subst 9518 0 5 42624 42680
mp 1610 5748 42681
intro 42682
mp 1553 42567 42683
intro 42684
dne 42685
mp 1610 5748 42686
intro 42687
imp 2495 2337
imp 19944 6702
all 42690
imp 6861 6805
all 42692
all 42693
spec 1501 261 5748
spec 42694 142 42695
spec 42691 5 42696
spec 42689 1 42697
mp 1609 42698 5748
mp 1507 42699 5748
subst 1687 5 0 42700 6045
imp 40926 4736
spec 42691 127 42696
spec 42702 17 42703
mp 1570 42704 5748
mp 1507 42705 5748
subst 9518 0 5 42701 42706
mp 1610 5748 42707
intro 42708
mp 42360 42688 42709
intro 42710
dne 42711
intro 42712
intro 42713
gen 42714
gen 42715
gen 42716
gen 42717
gen 42718
gen 42719
mp 1618 42359 42720
intro 42721
mp 1414 5748 5748
intro 42723
mp 1435 5748 5748
intro 42725
intro 42726
mp 1437 5748 42727
intro 42728
dne 42729
mp 1435 42724 42730
intro 42731
mp 1423 5748 5748
intro 42733
intro 42734
mp 1437 5748 42735
intro 42736
dne 42737
mp 1423 42732 42738
intro 42739
mp 1438 5748 5748
intro 42741
intro 42742
mp 1440 5748 42743
intro 42744
dne 42745
mp 1438 42740 42746
intro 42747
mp 1440 5748 41568
intro 42749
dne 42750
mp 1417 42748 42751
intro 42752
mp 1441 5748 5748
intro 42754
intro 42755
mp 1443 5748 42756
intro 42757
dne 42758
mp 1441 42753 42759
intro 42760
mp 1416 5748 5748
intro 42762
intro 42763
mp 1443 5748 42764
intro 42765
dne 42766
mp 1416 42761 42767
intro 42768
mp 1444 42769 5748
intro 42770
intro 42771
gen 42772
gen 42773
gen 42774
gen 42775
mp 1502 42722 42776
intro 42777
mp 1468 5748 20902
intro 42779
mp 1484 5748 5748
intro 42781
intro 42782
mp 1486 5748 42783
intro 42784
dne 42785
mp 1484 42780 42786
intro 42787
mp 1476 5748 5748
intro 42789
intro 42790
mp 1486 5748 42791
intro 42792
dne 42793
mp 1476 42788 42794
intro 42795
mp 1487 5748 5748
intro 42797
intro 42798
mp 1489 5748 42799
intro 42800
dne 42801
mp 1487 42796 42802
intro 42803
mp 1469 5748 5748
intro 42805
intro 42806
mp 1489 5748 42807
intro 42808
dne 42809
mp 1469 42804 42810
intro 42811
mp 1490 5748 5748
intro 42813
intro 42814
mp 1492 5748 42815
intro 42816
dne 42817
mp 1490 42812 42818
intro 42819
mp 1467 5748 5748
intro 42821
intro 42822
mp 1492 5748 42823
intro 42824
dne 42825
mp 1467 42820 42826
intro 42827
mp 1493 42828 5748
intro 42829
gen 42830
gen 42831
gen 42832
mp 1497 42778 42833
intro 42834
spec 656 5 5748
imp 1378 1380
imp 1570 42837
imp 4750 2314
imp 42839 89
imp 42840 89
all 42841
imp 42842 89
imp 42843 2328
imp 42844 89
imp 42845 89
imp 21127 42846
imp 42847 89
imp 42848 89
imp 4736 42849
imp 42850 89
imp 1541 1587
imp 42851 42852
all 42853
imp 2513 2478
imp 20372 42855
all 42856
all 42857
imp 13903 1381
imp 42859 89
imp 42860 89
all 42861
imp 42862 89
= 6845 17
imp 42864 89
all 42865
imp 42866 89
imp 42867 89
imp 1387 42868
imp 6844 42869
imp 42870 89
imp 42863 42871
imp 42872 89
imp 42873 89
imp 1351 42874
imp 42875 89
imp 42876 89
imp 13889 42877
imp 42878 89
imp 42879 30374
all 42880
all 42881
all 42882
spec 1409 142 5748
spec 42883 127 42884
spec 42858 17 42885
spec 42854 5 42886
spec 42838 1 42887
mp 1403 42888 5748
mp 1224 42889 5748
mp 1280 42836 42890
intro 42891
intro 42892
gen 42893
intro 42894
gen 42895
gen 42896
gen 42897
gen 42898
mp 1462 42835 42899
intro 42900
mp 1234 35031 5748
intro 42902
mp 1435 42903 42730
intro 42904
mp 1423 42905 42738
intro 42906
mp 1438 42907 42746
intro 42908
mp 1417 42909 42751
intro 42910
mp 1441 42911 42759
intro 42912
mp 1416 42913 42767
intro 42914
mp 1444 42915 5748
intro 42916
intro 42917
intro 42918
gen 42919
gen 42920
gen 42921
gen 42922
mp 1455 42901 42923
intro 42924
intro 42890
gen 42926
intro 42927
gen 42928
gen 42929
gen 42930
gen 42931
mp 1450 42925 42932
intro 42933
= 13012 142
imp 1354 1199
imp 42936 89
imp 42937 89
imp 393 42938
imp 42939 89
imp 42940 89
all 42941
imp 42942 89
imp 42943 89
all 42944
imp 42945 89
imp 1530 5194
imp 42947 89
imp 42948 89
imp 393 42949
imp 42950 89
imp 42951 89
all 42952
imp 42953 89
imp 42954 89
all 42955
imp 42956 89
imp 1541 119
imp 42957 42958
imp 4739 3674
imp 42960 89
imp 42961 89
imp 393 42962
imp 42963 89
imp 42964 89
all 42965
imp 42966 89
imp 42967 89
all 42968
imp 42969 89
imp 4750 119
imp 42970 42971
all 42972
imp 6721 1082
imp 42974 89
imp 42975 89
imp 393 42976
imp 42977 89
imp 42978 89
all 42979
imp 42980 89
imp 42981 89
all 42982
imp 42983 89
imp 6732 119
imp 42984 42985
all 42986
all 42987
spec 1098 261 5748
spec 42988 127 42989
spec 42973 1 42990
spec 42959 5 42991
mp 1378 42992 5748
mp 42946 42993 5748
subst 1542 1 5 42994 5748
intro 42995
mp 1380 5748 5748
intro 42997
intro 42998
mp 1382 5748 42999
intro 43000
dne 43001
mp 1380 42996 43002
intro 43003
mp 1378 5748 5748
intro 43005
intro 43006
mp 1382 5748 43007
intro 43008
dne 43009
mp 1378 43004 43010
intro 43011
mp 1383 43012 5748
mp 42935 5748 43013
intro 43014
gen 43015
mp 1385 5748 43016
intro 43017
dne 43018
intro 43019
mp 1394 5748 5748
intro 43021
intro 43022
mp 1396 5748 43023
intro 43024
dne 43025
mp 1394 43020 43026
intro 43027
mp 1386 5748 5748
intro 43029
intro 43030
mp 1396 5748 43031
intro 43032
dne 43033
mp 1386 43028 43034
intro 43035
mp 1397 5748 5748
intro 43037
intro 43038
mp 1399 5748 43039
intro 43040
dne 43041
mp 1397 43036 43042
intro 43043
mp 1351 5748 5748
intro 43045
intro 43046
mp 1399 5748 43047
intro 43048
dne 43049
mp 1351 43044 43050
intro 43051
mp 1400 5748 5748
intro 43053
intro 43054
mp 1402 5748 43055
intro 43056
dne 43057
mp 1400 43052 43058
intro 43059
mp 1349 5748 5748
intro 43061
intro 43062
mp 1402 5748 43063
intro 43064
dne 43065
mp 1349 43060 43066
intro 43067
mp 1403 43068 5748
intro 43069
intro 43070
gen 43071
gen 43072
gen 43073
gen 43074
gen 43075
mp 1410 42934 43076
intro 43077
imp 1279 89
all 43079
imp 32996 89
all 43081
imp 43082 89
spec 922 142 5748
spec 43083 5 43084
imp 4205 89
all 43086
imp 770 2298
all 43088
all 43089
imp 43090 864
imp 43091 89
imp 43092 89
imp 393 43093
imp 43094 89
imp 43095 89
all 43096
imp 43097 89
imp 43098 89
all 43099
imp 43100 89
imp 43101 89
all 43102
imp 43103 89
spec 922 261 5748
spec 43104 142 43105
= 39692 261
imp 43107 89
all 43108
imp 43109 89
= 39692 2187
imp 43111 89
all 43112
imp 43113 89
* 39854 1
= 43115 163
imp 43116 89
all 43117
imp 43118 89
imp 43119 6746
imp 1234 43120
* 161 1
= 43122 1965
imp 43123 89
all 43124
imp 43125 89
imp 43126 927
imp 1387 43127
all 43128
spec 1243 5 5748
spec 43129 673 43130
spec 43121 17 43131
subst 37896 13012 142 5748 37901
subst 16793 13012 0 37899 43133
mp 1509 5748 43134
intro 43135
mp 2454 43132 43136
= 43115 5
imp 43138 89
all 43139
imp 43140 89
subst 43141 142 13012 43133 5748
mp 43114 43137 43142
mp 34812 5748 43143
intro 43144
= 39692 5
imp 43146 89
all 43147
imp 43148 89
= 43115 17
imp 43150 89
all 43151
imp 43152 89
imp 927 43141
imp 43153 43154
* 40023 1
= 43156 17
imp 43157 89
all 43158
imp 43159 89
= 43156 5
imp 43161 89
all 43162
imp 43163 89
imp 927 43164
imp 43160 43165
all 43166
spec 935 937 5748
spec 43167 1 43168
spec 43155 142 43169
imp 5646 1527
all 43171
all 43172
s 40023
+ 43174 1
= 43175 5629
imp 43176 89
all 43177
imp 43178 89
+ 5634 40023
= 17 43180
imp 43181 89
all 43182
imp 43183 89
imp 43184 89
imp 43179 43185
imp 43186 89
imp 43187 89
imp 43173 43188
imp 43189 89
imp 43190 89
imp 393 43191
imp 43192 89
imp 43193 89
all 43194
imp 43195 89
imp 43196 89
all 43197
imp 43198 89
imp 26068 2298
all 43200
all 43201
* 261 1249
s 43203
+ 43204 1
= 43205 26074
imp 43206 89
all 43207
imp 43208 89
+ 26079 43203
= 17 43210
imp 43211 89
all 43212
imp 43213 89
imp 43214 89
imp 43209 43215
imp 43216 89
imp 43217 89
imp 43202 43218
imp 43219 89
imp 43220 89
imp 393 43221
imp 43222 89
imp 43223 89
all 43224
imp 43225 89
imp 43226 89
all 43227
imp 43228 89
imp 22637 43141
imp 43229 43230
imp 13888 43231
= 5618 777
imp 43233 89
all 43234
imp 43235 89
imp 4239 6718
all 43237
all 43238
= 260 4245
imp 43240 89
all 43241
imp 43242 89
+ 4250 142
= 17 43244
imp 43245 89
all 43246
imp 43247 89
imp 43248 89
imp 43243 43249
imp 43250 89
imp 43251 89
imp 43239 43252
imp 43253 89
imp 43254 89
imp 393 43255
imp 43256 89
imp 43257 89
all 43258
imp 43259 89
imp 43260 89
all 43261
imp 43262 89
imp 30389 927
imp 43263 43264
imp 43236 43265
all 43266
imp 16995 6821
all 43268
all 43269
= 260 17001
imp 43271 89
all 43272
imp 43273 89
+ 17006 142
= 17 43275
imp 43276 89
all 43277
imp 43278 89
imp 43279 89
imp 43274 43280
imp 43281 89
imp 43282 89
imp 43270 43283
imp 43284 89
imp 43285 89
imp 393 43286
imp 43287 89
imp 43288 89
all 43289
imp 43290 89
imp 43291 89
all 43292
imp 43293 89
imp 6835 927
imp 43294 43295
imp 15265 43296
all 43297
all 43298
imp 13939 1199
imp 43300 89
imp 43301 89
imp 393 43302
imp 43303 89
imp 43304 89
all 43305
imp 43306 89
imp 43307 89
all 43308
imp 43309 89
imp 7784 927
imp 43310 43311
imp 147 43312
all 43313
all 43314
all 43315
spec 1231 673 5748
spec 43316 282 43317
spec 43299 261 43318
spec 43267 937 43319
spec 43232 1 43320
imp 7658 89
spec 42435 127 42436
mp 43322 43323 5748
mp 13884 43321 43324
imp 4866 1199
imp 43326 89
imp 43327 89
imp 393 43328
imp 43329 89
imp 43330 89
all 43331
imp 43332 89
imp 43333 89
all 43334
imp 43335 89
= 41389 26074
imp 43337 89
all 43338
imp 43339 89
+ 26079 41387
= 17 43341
imp 43342 89
all 43343
imp 43344 89
imp 43345 89
imp 43340 43346
imp 43347 89
imp 43348 89
imp 43202 43349
imp 43350 89
imp 43351 89
imp 393 43352
imp 43353 89
imp 43354 89
all 43355
imp 43356 89
imp 43357 89
all 43358
imp 43359 89
imp 2312 43360
spec 41446 127 41447
spec 43361 5 43362
mp 43336 43363 5748
mp 43199 43325 43364
mp 4205 43365 5748
mp 43149 43170 43366
spec 30362 1 5748
mp 4205 43368 5748
mp 548 43367 43369
mp 43110 43145 43370
intro 43371
imp 2312 1542
spec 43373 5 5748
mp 43336 43374 5748
mp 42935 43372 43375
mp 89 5748 43376
intro 43377
gen 43378
mp 43087 43106 43379
intro 43380
dne 43381
mp 89 5748 43382
intro 43383
gen 43384
mp 43080 43085 43385
intro 43386
dne 43387
intro 43388
dne 43389
intro 43390
mp 1330 5748 43391
imp 4877 89
all 43393
spec 43104 17 43105
imp 927 1432
imp 15472 43396
all 43397
spec 935 5 5748
spec 43398 1 43399
spec 933 142 43400
imp 4194 3674
imp 43402 89
imp 43403 89
imp 393 43404
imp 43405 89
imp 43406 89
all 43407
imp 43408 89
imp 43409 89
all 43410
imp 43411 89
imp 22626 3639
imp 43413 89
imp 43414 89
imp 393 43415
imp 43416 89
imp 43417 89
all 43418
imp 43419 89
imp 43420 89
all 43421
imp 43422 89
imp 2312 931
imp 43423 43424
imp 7664 43425
= 6697 673
imp 43427 89
all 43428
imp 43429 89
imp 30378 5310
imp 43431 89
imp 43432 89
imp 393 43433
imp 43434 89
imp 43435 89
all 43436
imp 43437 89
imp 43438 89
all 43439
imp 43440 89
imp 14227 927
imp 43441 43442
imp 43430 43443
all 43444
imp 5096 6821
all 43446
all 43447
imp 43448 5116
imp 43449 89
imp 43450 89
imp 393 43451
imp 43452 89
imp 43453 89
all 43454
imp 43455 89
imp 43456 89
all 43457
imp 43458 89
imp 43459 43295
imp 34541 43460
all 43461
all 43462
spec 43316 261 43317
spec 43463 127 43464
spec 43445 5 43465
spec 43426 1 43466
mp 7658 43467 5748
mp 43412 43468 5748
mp 4877 43469 5748
mp 927 43401 43470
spec 546 17 5748
spec 43373 1 5748
mp 4877 43473 5748
mp 1380 43472 43474
intro 43475
mp 548 43471 43476
mp 39180 5748 43477
intro 43478
gen 43479
mp 43394 43395 43480
intro 43481
dne 43482
intro 43483
gen 43484
intro 43485
mp 1331 43392 43486
intro 43487
intro 43488
intro 43489
intro 43490
intro 43491
gen 43492
gen 43493
gen 43494
gen 43495
gen 43496
mp 1343 43078 43497
intro 43498
spec 452 1 5748
= 142 208
imp 43501 89
all 43502
spec 213 127 5748
mp 1387 43504 5748
= 163 17
* 163 208
= 43507 235
* 161 208
* 127 208
= 43509 43510
= 161 127
imp 43511 43512
* 1138 208
= 43514 236
= 1138 5
imp 43515 43516
all 43517
spec 244 163 5748
spec 43518 17 43519
spec 43513 1 43520
= 43122 450
* 161 261
= 43523 1
* 2376 17
= 43525 1
spec 24910 17 24911
subst 43526 161 2182 43527 5748
= 1 43525
* 37732 17
= 43530 1
* 142 2177
= 43532 1
* 13737 142
spec 37069 142 37070
= 43523 24079
refl 37950
law 43537
subst 43536 163 13737 13758 43538
= 1 43523
* 142 70
= 43122 43541
spec 37056 5 37057
spec 43542 142 43543
subst 43540 37950 37941 43544 43538
subst 43533 37950 43534 43539 43545
subst 43533 43534 37012 43535 43546
* 142 14630
= 43548 1428
spec 24910 5 24911
refl 37961
law 43551
subst 43549 1965 21089 43550 43552
* 37732 1
* 142 1283
= 43554 43555
spec 37056 142 37057
spec 43556 5 43557
subst 43531 37961 37941 43553 43558
subst 43531 37941 37012 43547 43559
= 43525 1379
spec 24910 127 24911
refl 37926
law 43563
subst 43561 2059 13734 43562 43564
subst 43526 37938 37012 43560 43565
subst 43529 37926 37012 43566 43564
subst 43524 43534 37012 43535 43539
subst 43524 37012 37926 43567 43568
subst 43524 37926 2182 43528 43569
subst 43522 142 208 5748 43570
mp 43508 43521 43571
mp 43506 5748 43572
intro 43573
gen 43574
mp 43503 43505 43575
intro 43576
dne 43577
mp 924 43500 43578
intro 43579
mp 454 5748 43580
intro 43581
gen 43582
mp 1238 5748 43583
intro 43584
dne 43585
intro 43586
intro 43587
gen 43588
gen 43589
gen 43590
mp 1244 43499 43591
intro 43592
spec 43104 1 43105
imp 1530 12052
imp 43595 89
imp 43596 89
imp 393 43597
imp 43598 89
imp 43599 89
all 43600
imp 43601 89
imp 43602 89
all 43603
imp 43604 89
= 36872 1298
imp 43606 89
all 43607
imp 43608 89
+ 1303 36870
= 17 43610
imp 43611 89
all 43612
imp 43613 89
imp 43614 89
imp 43609 43615
imp 43616 89
imp 43617 89
imp 1530 43618
imp 43619 89
imp 43620 89
imp 393 43621
imp 43622 89
imp 43623 89
all 43624
imp 43625 89
imp 43626 89
all 43627
imp 43628 89
s 41496
+ 43630 1
= 43631 3660
imp 43632 89
all 43633
imp 43634 89
+ 3665 41496
= 17 43636
imp 43637 89
all 43638
imp 43639 89
imp 43640 89
imp 43635 43641
imp 43642 89
imp 43643 89
imp 4739 43644
imp 43645 89
imp 43646 89
imp 393 43647
imp 43648 89
imp 43649 89
all 43650
imp 43651 89
imp 43652 89
all 43653
imp 43654 89
imp 4750 25139
imp 43655 43656
imp 21150 3885
imp 43658 89
imp 43659 89
imp 393 43660
imp 43661 89
imp 43662 89
all 43663
imp 43664 89
imp 43665 89
all 43666
imp 43667 89
imp 21161 119
imp 43668 43669
all 43670
imp 6824 1082
imp 43672 89
imp 43673 89
imp 393 43674
imp 43675 89
imp 43676 89
all 43677
imp 43678 89
imp 43679 89
all 43680
imp 43681 89
imp 6835 119
imp 43682 43683
all 43684
all 43685
spec 1098 673 5748
spec 43686 142 43687
spec 43671 450 43688
spec 43657 17 43689
imp 672 2298
all 43691
all 43692
= 43631 12105
imp 43694 89
all 43695
imp 43696 89
+ 12110 41496
= 17 43698
imp 43699 89
all 43700
imp 43701 89
imp 43702 89
imp 43697 43703
imp 43704 89
imp 43705 89
imp 43693 43706
imp 43707 89
imp 43708 89
imp 393 43709
imp 43710 89
imp 43711 89
all 43712
imp 43713 89
imp 43714 89
all 43715
imp 43716 89
+ 1511 680
= 184 43718
imp 43719 89
all 43720
imp 43721 89
imp 43722 2298
all 43723
all 43724
s 8472
+ 43726 1
s 24390
* 43728 5
s 43729
= 43727 43730
imp 43731 89
all 43732
imp 43733 89
* 1 43730
+ 43735 8472
= 17 43736
imp 43737 89
all 43738
imp 43739 89
imp 43740 89
imp 43734 43741
imp 43742 89
imp 43743 89
imp 43725 43744
imp 43745 89
imp 43746 89
imp 393 43747
imp 43748 89
imp 43749 89
all 43750
imp 43751 89
imp 43752 89
all 43753
imp 43754 89
imp 2513 43755
imp 21022 6718
all 43757
all 43758
s 38627
+ 43760 1
= 43761 21029
imp 43762 89
all 43763
imp 43764 89
+ 21034 38627
= 17 43766
imp 43767 89
all 43768
imp 43769 89
imp 43770 89
imp 43765 43771
imp 43772 89
imp 43773 89
imp 43759 43774
imp 43775 89
imp 43776 89
imp 393 43777
imp 43778 89
imp 43779 89
all 43780
imp 43781 89
imp 43782 89
all 43783
imp 43784 89
imp 20436 43785
all 43786
= 5618 3660
imp 43788 89
all 43789
imp 43790 89
+ 3665 673
= 17 43792
imp 43793 89
all 43794
imp 43795 89
imp 43796 89
imp 43791 43797
imp 43798 89
imp 43799 89
imp 4194 43800
imp 43801 89
imp 43802 89
imp 393 43803
imp 43804 89
imp 43805 89
all 43806
imp 43807 89
imp 43808 89
all 43809
imp 43810 89
imp 36914 6821
all 43812
all 43813
imp 43814 36935
imp 43815 89
imp 43816 89
imp 393 43817
imp 43818 89
imp 43819 89
all 43820
imp 43821 89
imp 43822 89
all 43823
imp 43824 89
imp 20515 43825
all 43826
all 43827
imp 22637 43828
spec 21077 261 21078
spec 43829 127 43830
mp 43811 43831 5748
spec 43787 5 43832
spec 43756 1 43833
mp 32996 43834 5748
subst 43717 636 142 5748 43835
mp 43629 43690 43836
mp 43605 43837 5748
= 450 450
= 1428 1965
imp 43840 89
spec 43841 1 5748
mp 43839 43842 25143
intro 43843
subst 1287 450 17 43838 43844
mp 1991 5748 43845
intro 43846
gen 43847
mp 43082 43594 43848
intro 43849
dne 43850
mp 454 5748 43851
intro 43852
gen 43853
mp 146 5748 43854
intro 43855
dne 43856
intro 43857
intro 43858
intro 43859
gen 43860
gen 43861
gen 43862
gen 43863
gen 43864
mp 1232 43593 43865
intro 43866
imp 24578 1115
all 43868
all 43869
= 1140 24585
imp 43871 89
all 43872
imp 43873 89
+ 24590 1138
= 17 43875
imp 43876 89
all 43877
imp 43878 89
imp 43879 89
imp 43874 43880
imp 43881 89
imp 43882 89
imp 43870 43883
imp 43884 89
imp 43885 89
imp 393 43886
imp 43887 89
imp 43888 89
all 43889
imp 43890 89
imp 43891 89
all 43892
imp 43893 89
imp 35487 43894
all 43895
imp 1171 43896
all 43897
imp 24618 1027
all 43899
all 43900
= 20953 24623
imp 43902 89
all 43903
imp 43904 89
+ 24628 2059
= 17 43906
imp 43907 89
all 43908
imp 43909 89
imp 43910 89
imp 43905 43911
imp 43912 89
imp 43913 89
imp 43901 43914
imp 43915 89
imp 43916 89
imp 393 43917
imp 43918 89
imp 43919 89
all 43920
imp 43921 89
imp 43922 89
all 43923
imp 43924 89
imp 41139 43925
all 43926
ind 1171
+ 777 0
= 184 43929
imp 43930 89
all 43931
imp 43932 89
imp 43933 1115
all 43934
all 43935
* 17521 5
s 43937
= 752 43938
imp 43939 89
all 43940
imp 43941 89
* 1 43938
+ 43943 127
= 17 43944
imp 43945 89
all 43946
imp 43947 89
imp 43948 89
imp 43942 43949
imp 43950 89
imp 43951 89
imp 43936 43952
imp 43953 89
imp 43954 89
imp 393 43955
imp 43956 89
imp 43957 89
all 43958
imp 43959 89
imp 43960 89
all 43961
imp 43962 89
imp 41107 980
spec 982 127 5748
spec 43964 1 43965
mp 41139 43966 5748
subst 2585 1 51 43967 6191
subst 31067 51 1 43968 31068
subst 31044 59 5 43969 31046
imp 672 1115
all 43971
all 43972
imp 43973 24541
imp 43974 89
imp 43975 89
imp 393 43976
imp 43977 89
imp 43978 89
all 43979
imp 43980 89
imp 43981 89
all 43982
imp 43983 89
= 1 19546
refl 15131
law 43986
subst 43985 15131 17 19550 43987
subst 43984 17 15131 43988 5748
subst 43963 5 59 43970 43989
intro 43990
gen 43991
mp 43927 43928 43992
imp 5535 1265
all 43994
all 43995
imp 43996 25220
imp 43997 89
imp 43998 89
imp 393 43999
imp 44000 89
imp 44001 89
all 44002
imp 44003 89
imp 44004 89
all 44005
imp 44006 89
= 5 20373
imp 44008 89
imp 4877 44009
imp 44010 89
imp 44011 89
all 44012
imp 44013 89
imp 44007 44014
imp 880 1527
all 44016
all 44017
imp 44018 996
imp 44019 89
imp 44020 89
imp 393 44021
imp 44022 89
imp 44023 89
all 44024
imp 44025 89
imp 44026 89
all 44027
imp 44028 89
= 5 19396
imp 44030 89
imp 2513 44031
imp 44032 89
imp 44033 89
all 44034
imp 44035 89
imp 44029 44036
all 44037
spec 1068 142 5748
spec 44038 5 44039
spec 44015 1 44040
mp 35487 44041 5748
+ 810 1296
= 184 44043
imp 44044 89
all 44045
imp 44046 89
imp 44047 1265
all 44048
all 44049
+ 680 262
s 44051
* 44052 5
s 44053
= 41690 44054
imp 44055 89
all 44056
imp 44057 89
* 1 44054
+ 44059 14052
= 17 44060
imp 44061 89
all 44062
imp 44063 89
imp 44064 89
imp 44058 44065
imp 44066 89
imp 44067 89
imp 44050 44068
imp 44069 89
imp 44070 89
imp 393 44071
imp 44072 89
imp 44073 89
all 44074
imp 44075 89
imp 44076 89
all 44077
imp 44078 89
+ 1249 3658
= 184 44080
imp 44081 89
all 44082
imp 44083 89
imp 44084 1527
all 44085
all 44086
s 24574
* 44088 5
s 44089
= 752 44090
imp 44091 89
all 44092
imp 44093 89
* 1 44090
+ 44095 127
= 17 44096
imp 44097 89
all 44098
imp 44099 89
imp 44100 89
imp 44094 44101
imp 44102 89
imp 44103 89
imp 44087 44104
imp 44105 89
imp 44106 89
imp 393 44107
imp 44108 89
imp 44109 89
all 44110
imp 44111 89
imp 44112 89
all 44113
imp 44114 89
* 450 261
* 1965 673
= 44117 1
* 127 24079
* 142 937
= 44120 1428
subst 1687 5 24079 5748 6045
refl 44119
law 44123
subst 44121 24079 5 44122 44124
* 1 884
= 1 44120
= 44120 1
* 1058 261
spec 37043 261 37044
= 44117 20373
refl 44116
law 44132
subst 44131 450 1058 37049 44133
= 1 44117
spec 13745 261 37058
subst 44135 44116 44119 44136 44133
subst 44128 44116 44129 44134 44137
subst 44128 44129 44126 44130 44138
subst 44127 44119 44126 44139 44124
subst 44118 44129 44126 44130 44134
subst 44118 44126 44119 44140 44141
subst 44118 44119 163 44125 44142
imp 672 1527
all 44144
all 44145
* 41496 810
s 44147
+ 44148 1
= 44149 12105
imp 44150 89
all 44151
imp 44152 89
+ 12110 44147
= 17 44154
imp 44155 89
all 44156
imp 44157 89
imp 44158 89
imp 44153 44159
imp 44160 89
imp 44161 89
imp 44146 44162
imp 44163 89
imp 44164 89
imp 393 44165
imp 44166 89
imp 44167 89
all 44168
imp 44169 89
imp 44170 89
all 44171
imp 44172 89
+ 261 282
= 1 44174
= 44174 1
+ 261 18863
= 44177 1
+ 51 3614
= 44179 246
refl 24864
law 44181
subst 44180 148 15702 22618 44182
spec 18875 17 18881
subst 44178 24864 24888 44183 44184
= 44174 1344
refl 24812
law 44187
subst 44186 183 15087 19560 44188
subst 44176 24861 24888 44185 44189
subst 44175 24812 24888 44190 44188
subst 24951 24888 24812 44191 24989
imp 4525 1265
all 44193
all 44194
= 36872 4532
imp 44196 89
all 44197
imp 44198 89
+ 4537 36870
= 17 44200
imp 44201 89
all 44202
imp 44203 89
imp 44204 89
imp 44199 44205
imp 44206 89
imp 44207 89
imp 44195 44208
imp 44209 89
imp 44210 89
imp 393 44211
imp 44212 89
imp 44213 89
all 44214
imp 44215 89
imp 44216 89
all 44217
imp 44218 89
imp 20779 1527
all 44220
all 44221
imp 44222 20799
imp 44223 89
imp 44224 89
imp 393 44225
imp 44226 89
imp 44227 89
all 44228
imp 44229 89
imp 44230 89
all 44231
imp 44232 89
s 20775
= 184 44234
imp 44235 89
all 44236
imp 44237 89
imp 44238 1527
all 44239
all 44240
s 20783
* 44242 5
s 44243
= 41356 44244
imp 44245 89
all 44246
imp 44247 89
* 1 44244
+ 44249 39985
= 17 44250
imp 44251 89
all 44252
imp 44253 89
imp 44254 89
imp 44248 44255
imp 44256 89
imp 44257 89
imp 44241 44258
imp 44259 89
imp 44260 89
imp 393 44261
imp 44262 89
imp 44263 89
all 44264
imp 44265 89
imp 44266 89
all 44267
imp 44268 89
imp 44233 44269
imp 880 2298
all 44271
all 44272
= 41389 889
imp 44274 89
all 44275
imp 44276 89
+ 894 41387
= 17 44278
imp 44279 89
all 44280
imp 44281 89
imp 44282 89
imp 44277 44283
imp 44284 89
imp 44285 89
imp 44273 44286
imp 44287 89
imp 44288 89
imp 393 44289
imp 44290 89
imp 44291 89
all 44292
imp 44293 89
imp 44294 89
all 44295
imp 44296 89
imp 43101 44297
all 44298
spec 917 261 5748
spec 44299 148 44300
spec 44270 450 44301
= 43727 20785
imp 44303 89
all 44304
imp 44305 89
+ 20790 8472
= 17 44307
imp 44308 89
all 44309
imp 44310 89
imp 44311 89
imp 44306 44312
imp 44313 89
imp 44314 89
imp 44222 44315
imp 44316 89
imp 44317 89
imp 393 44318
imp 44319 89
imp 44320 89
all 44321
imp 44322 89
imp 44323 89
all 44324
imp 44325 89
imp 4877 44326
spec 44327 1 5748
mp 1279 44328 5748
mp 44219 44302 44329
subst 44173 4967 24812 44192 44330
subst 44115 44116 163 44143 44331
intro 44332
mp 35488 5748 5748
intro 44334
intro 44335
mp 35490 5748 44336
intro 44337
dne 44338
mp 35488 44333 44339
intro 44340
mp 1279 5748 5748
intro 44342
intro 44343
mp 35490 5748 44344
intro 44345
dne 44346
mp 1279 44341 44347
intro 44348
mp 35491 44349 5748
mp 44079 5748 44350
intro 44351
gen 44352
mp 35493 44042 44353
intro 44354
dne 44355
intro 44356
gen 44357
intro 44358
gen 44359
mp 43898 43993 44360
intro 44361
gen 44362
gen 44363
gen 44364
mp 1176 43867 44365
intro 44366
imp 35454 25962
imp 44368 89
imp 44369 89
imp 393 44370
imp 44371 89
imp 44372 89
all 44373
imp 44374 89
imp 44375 89
all 44376
imp 44377 89
imp 35465 119
imp 44378 44379
all 44380
all 44381
imp 1097 44382
all 44383
imp 35430 25992
imp 44385 89
imp 44386 89
imp 393 44387
imp 44388 89
imp 44389 89
all 44390
imp 44391 89
imp 44392 89
all 44393
imp 44394 89
imp 35441 119
imp 44395 44396
all 44397
all 44398
ind 1097
mp 35441 41970 5748
subst 2585 1 51 44401 6191
spec 41968 5 41969
mp 44395 44403 5748
subst 2074 51 1 44402 44404
intro 44405
intro 44406
gen 44407
gen 44408
mp 44399 44400 44409
= 17 4518
imp 44411 89
imp 1727 44412
imp 44413 89
imp 44414 89
all 44415
imp 5646 1115
all 44417
all 44418
imp 44419 16521
imp 44420 89
imp 44421 89
imp 393 44422
imp 44423 89
imp 44424 89
all 44425
imp 44426 89
imp 44427 89
all 44428
imp 44429 89
imp 1323 35489
imp 44431 89
imp 44432 89
all 44433
imp 44434 89
imp 44430 44435
imp 880 1265
all 44437
all 44438
imp 44439 996
imp 44440 89
imp 44441 89
imp 393 44442
imp 44443 89
imp 44444 89
all 44445
imp 44446 89
imp 44447 89
all 44448
imp 44449 89
imp 1586 44009
imp 44451 89
imp 44452 89
all 44453
imp 44454 89
imp 44450 44455
all 44456
spec 1068 127 5748
spec 44457 17 44458
spec 44436 5 44459
mp 44378 44460 5748
= 17 24079
imp 44462 89
imp 1323 44463
imp 44464 89
imp 44465 89
all 44466
imp 44419 26053
imp 44468 89
imp 44469 89
imp 393 44470
imp 44471 89
imp 44472 89
all 44473
imp 44474 89
imp 44475 89
all 44476
imp 44477 89
imp 26068 1265
all 44479
all 44480
imp 44481 26088
imp 44482 89
imp 44483 89
imp 393 44484
imp 44485 89
imp 44486 89
all 44487
imp 44488 89
imp 44489 89
all 44490
imp 44491 89
imp 4205 44009
imp 44493 89
imp 44494 89
all 44495
imp 44496 89
imp 44492 44497
spec 44038 127 44039
spec 44498 5 44499
mp 44478 44500 5748
= 19405 1
mp 44462 5748 5748
intro 44503
intro 44504
mp 44464 5748 44505
intro 44506
dne 44507
subst 1708 17 24079 44508 12537
= 19405 20373
imp 4194 5170
imp 44511 89
imp 44512 89
imp 393 44513
imp 44514 89
imp 44515 89
all 44516
imp 44517 89
imp 44518 89
all 44519
imp 44520 89
imp 4205 2074
imp 44521 44522
imp 22626 3885
imp 44524 89
imp 44525 89
imp 393 44526
imp 44527 89
imp 44528 89
all 44529
imp 44530 89
imp 44531 89
all 44532
imp 44533 89
imp 22637 119
imp 44534 44535
all 44536
spec 44537 5 5748
spec 44523 1 44538
= 127 398
imp 44540 89
imp 34992 44541
mp 34992 5748 5748
intro 44543
intro 44544
mp 44542 5748 44545
intro 44546
dne 44547
mp 34992 44539 44548
mp 1323 5748 5748
intro 44550
intro 44551
mp 44464 5748 44552
intro 44553
dne 44554
mp 1323 44549 44555
subst 44510 5 1 44556 20911
subst 44502 24079 17 44509 44557
mp 44540 5748 5748
intro 44559
intro 44560
mp 44542 5748 44561
intro 44562
dne 44563
subst 9518 398 17 44558 44564
mp 21633 5748 44565
intro 44566
gen 44567
mp 44467 44501 44568
intro 44569
dne 44570
mp 37 5748 44571
intro 44572
gen 44573
mp 44416 44461 44574
intro 44575
dne 44576
intro 44577
intro 44578
gen 44579
gen 44580
intro 44581
gen 44582
mp 44384 44410 44583
gen 44584
mp 1099 44367 44585
intro 44586
imp 44416 89
= 127 24079
imp 44589 89
imp 1323 44590
imp 44591 89
imp 44592 89
all 44593
imp 44594 89
= 142 20373
imp 44596 89
imp 4205 44597
imp 44598 89
imp 44599 89
all 44600
imp 44601 89
spec 44600 1 5748
= 673 1107
imp 44604 89
all 44605
imp 44606 89
imp 44607 89
imp 1106 44608
imp 44609 89
imp 26288 44610
imp 1180 44611
all 44612
all 44613
imp 44614 26312
imp 44615 89
imp 44616 89
imp 26281 44617
imp 44618 89
imp 44619 89
all 44620
imp 44621 89
spec 1321 17 5748
= 1014 26338
imp 44624 89
all 44625
imp 44626 89
+ 26343 1012
= 261 44628
imp 44629 89
all 44630
imp 44631 89
imp 44632 89
imp 44627 44633
imp 44634 89
imp 834 44635
imp 1011 44636
all 44637
all 44638
imp 44639 26251
imp 44640 89
imp 44641 89
imp 26336 44642
imp 44643 89
spec 44620 5 5748
= 1102 26382
imp 44646 89
all 44647
imp 44648 89
+ 26387 1100
= 673 44650
imp 44651 89
all 44652
imp 44653 89
imp 44654 89
imp 44649 44655
imp 44656 89
imp 26379 44657
imp 26366 44658
= 1252 26399
imp 44660 89
all 44661
imp 44662 89
+ 26404 1250
= 680 44664
imp 44665 89
all 44666
imp 44667 89
imp 44668 89
imp 44663 44669
imp 44670 89
imp 689 44671
imp 26068 44672
all 44673
spec 44674 5 5748
spec 44659 1 44675
mp 5535 44676 26432
mp 834 44677 5748
intro 44678
intro 44679
gen 44680
gen 44681
mp 44639 5748 44682
mp 26250 44683 5748
intro 44684
mp 44641 26362 44685
intro 44686
mp 44644 44645 44687
intro 44688
mp 44622 44623 44689
intro 44690
mp 1323 5748 44691
= 939 26451
imp 44693 89
all 44694
imp 44695 89
+ 26456 937
= 127 44697
imp 44698 89
all 44699
imp 44700 89
imp 44701 89
imp 44696 44702
imp 44703 89
spec 26505 24079 26574
mp 26476 44705 5748
= 847 26478
imp 44707 89
all 44708
imp 44709 89
+ 26483 845
= 142 44711
imp 44712 89
all 44713
imp 44714 89
imp 44715 89
imp 44710 44716
imp 44717 89
imp 26591 44718
imp 21739 44719
imp 5535 44636
all 44721
spec 44722 142 5748
spec 44720 1 44723
mp 21735 44724 21752
mp 26250 44725 5748
mp 44704 44706 44726
mp 44589 44692 44727
intro 44728
mp 44592 44603 44729
intro 44730
mp 44602 5748 44731
intro 44732
gen 44733
mp 26252 26266 44734
intro 44735
dne 44736
intro 44737
mp 997 5748 26627
intro 44739
dne 44740
mp 995 44738 44741
intro 44742
mp 883 5748 5748
intro 44744
intro 44745
mp 997 5748 44746
intro 44747
dne 44748
mp 883 44743 44749
intro 44750
mp 998 5748 5748
intro 44752
intro 44753
mp 1000 5748 44754
intro 44755
dne 44756
mp 998 44751 44757
intro 44758
mp 1000 5748 26651
intro 44760
dne 44761
mp 393 44759 44762
intro 44763
mp 1001 44764 5748
mp 44595 5748 44765
intro 44766
gen 44767
mp 1003 5748 44768
intro 44769
dne 44770
mp 44588 5748 44771
intro 44772
gen 44773
mp 1006 5748 44774
intro 44775
dne 44776
intro 44777
gen 44778
gen 44779
gen 44780
mp 1069 44587 44781
intro 44782
mp 969 5748 26760
intro 44784
dne 44785
mp 967 26757 44786
intro 44787
mp 955 5748 5748
intro 44789
intro 44790
mp 969 5748 44791
intro 44792
dne 44793
mp 955 44788 44794
intro 44795
mp 970 5748 5748
intro 44797
intro 44798
mp 972 5748 44799
intro 44800
dne 44801
mp 970 44796 44802
intro 44803
mp 972 5748 26651
intro 44805
dne 44806
mp 393 44804 44807
intro 44808
mp 973 44809 5748
mp 26675 5748 44810
intro 44811
gen 44812
mp 975 5748 44813
intro 44814
dne 44815
mp 3093 5748 44816
intro 44817
gen 44818
mp 978 5748 44819
intro 44820
dne 44821
intro 44822
gen 44823
gen 44824
mp 983 44783 44825
intro 44826
= 13744 17
spec 40326 59 5748
* 261 69
= 44830 1
* 14630 5
= 44832 1
= 44832 64
refl 13743
law 44835
subst 44834 1965 127 5748 44836
subst 44833 450 17 5748 44837
= 1 44832
* 261 70
= 37795 44840
all 24096
spec 86 142 5748
spec 44842 5 44843
spec 44841 1 44844
subst 44839 13743 13744 44845 44836
subst 44831 13743 17 44838 44846
mp 44828 44829 44847
intro 44848
mp 40328 5748 44849
intro 44850
gen 44851
mp 453 5748 44852
intro 44853
dne 44854
mp 15472 5748 44855
intro 44856
gen 44857
mp 453 5748 44858
intro 44859
dne 44860
intro 44861
intro 44862
gen 44863
gen 44864
gen 44865
mp 936 44827 44866
intro 44867
imp 1007 89
all 44869
imp 44870 89
imp 921 44871
all 44872
imp 979 89
all 44874
imp 44875 89
ind 921
spec 44874 51 5748
mp 432 44878 30145
intro 44879
mp 44876 44877 44880
imp 35465 89
all 44882
imp 44883 89
spec 44882 1379 5748
s 19903
+ 44886 1
= 44887 5518
imp 44888 89
all 44889
imp 44890 89
+ 5523 19903
= 17 44892
imp 44893 89
all 44894
imp 44895 89
imp 44896 89
imp 44891 44897
imp 44898 89
imp 44899 89
imp 35454 44900
imp 44901 89
imp 44902 89
imp 393 44903
imp 44904 89
imp 44905 89
all 44906
imp 44907 89
imp 44908 89
all 44909
imp 44910 89
imp 1057 44911
s 19418
+ 44913 1
= 44914 889
imp 44915 89
all 44916
imp 44917 89
+ 894 19418
= 17 44919
imp 44920 89
all 44921
imp 44922 89
imp 44923 89
imp 44918 44924
imp 44925 89
imp 44926 89
imp 35476 44927
imp 44928 89
imp 44929 89
imp 393 44930
imp 44931 89
imp 44932 89
all 44933
imp 44934 89
imp 44935 89
all 44936
imp 44937 89
imp 1129 44938
all 44939
spec 917 17 5748
spec 44940 5 44941
spec 44912 1 44942
mp 875 44943 5748
mp 914 44885 44944
intro 44945
mp 44884 5748 44946
intro 44947
gen 44948
mp 920 5748 44949
intro 44950
dne 44951
intro 44952
gen 44953
mp 44873 44881 44954
gen 44955
mp 923 44868 44956
intro 44957
s 4613
+ 44959 1
= 44960 5518
imp 44961 89
all 44962
imp 44963 89
+ 5523 4613
= 17 44965
imp 44966 89
all 44967
imp 44968 89
imp 44969 89
imp 44964 44970
imp 44971 89
imp 44972 89
imp 35454 44973
imp 44974 89
imp 44975 89
imp 393 44976
imp 44977 89
imp 44978 89
all 44979
imp 44980 89
imp 44981 89
all 44982
imp 44983 89
s 20114
+ 44985 1
= 44986 5629
imp 44987 89
all 44988
imp 44989 89
+ 5634 20114
= 17 44991
imp 44992 89
all 44993
imp 44994 89
imp 44995 89
imp 44990 44996
imp 44997 89
imp 44998 89
imp 44419 44999
imp 45000 89
imp 45001 89
imp 393 45002
imp 45003 89
imp 45004 89
all 45005
imp 45006 89
imp 45007 89
all 45008
imp 45009 89
imp 44998 26936
imp 45011 89
imp 45012 89
all 45013
imp 45014 89
imp 45015 89
all 45016
spec 26956 2182 26982
s 20139
+ 45019 1
= 45020 26074
imp 45021 89
all 45022
imp 45023 89
+ 26079 20139
= 17 45025
imp 45026 89
all 45027
imp 45028 89
imp 45029 89
imp 45024 45030
imp 45031 89
imp 45032 89
imp 44481 45033
imp 45034 89
imp 45035 89
imp 393 45036
imp 45037 89
imp 45038 89
all 45039
imp 45040 89
imp 45041 89
all 45042
imp 45043 89
imp 4239 1527
all 45045
all 45046
s 20273
+ 45048 1
= 45049 4245
imp 45050 89
all 45051
imp 45052 89
+ 4250 20273
= 17 45054
imp 45055 89
all 45056
imp 45057 89
imp 45058 89
imp 45053 45059
imp 45060 89
imp 45061 89
imp 45047 45062
imp 45063 89
imp 45064 89
imp 393 45065
imp 45066 89
imp 45067 89
all 45068
imp 45069 89
imp 45070 89
all 45071
imp 45072 89
= 261 1257
imp 45074 89
all 45075
imp 45076 89
imp 45077 89
imp 1256 45078
imp 45079 89
imp 26259 45080
imp 26068 45081
all 45082
all 45083
= 127 45025
imp 45085 89
all 45086
imp 45087 89
imp 45088 89
imp 45024 45089
imp 45090 89
imp 45091 89
imp 45084 45092
imp 45093 89
imp 45094 89
imp 27044 45095
imp 45096 89
imp 45097 89
all 45098
imp 45099 89
spec 45071 5 5748
spec 45098 1 5748
= 1102 27115
imp 45103 89
all 45104
imp 45105 89
+ 27120 1100
= 673 45107
imp 45108 89
all 45109
imp 45110 89
imp 45111 89
imp 45106 45112
imp 45113 89
spec 27169 20518 27173
mp 27133 45115 27182
= 1252 27139
imp 45117 89
all 45118
imp 45119 89
+ 27144 1250
= 680 45121
imp 45122 89
all 45123
imp 45124 89
imp 45125 89
imp 45120 45126
imp 45127 89
imp 27202 45128
imp 27187 45129
= 1514 27218
imp 45131 89
all 45132
imp 45133 89
+ 27223 1512
= 777 45135
imp 45136 89
all 45137
imp 45138 89
imp 45139 89
imp 45134 45140
imp 45141 89
imp 786 45142
imp 3654 45143
all 45144
spec 45145 5 5748
spec 45130 1 45146
mp 1180 45147 5748
mp 26931 45148 27396
mp 45114 45116 45149
intro 45150
mp 1180 45151 27417
mp 1114 5748 45152
intro 45153
* 17 1249
s 45155
+ 45156 1
= 45157 27425
imp 45158 89
all 45159
imp 45160 89
+ 27430 45155
= 261 45162
imp 45163 89
all 45164
imp 45165 89
imp 45166 89
imp 45161 45167
imp 45168 89
= 1252 27442
imp 45170 89
all 45171
imp 45172 89
+ 27447 1250
= 261 45174
imp 45175 89
all 45176
imp 45177 89
imp 45178 89
imp 45173 45179
imp 45180 89
subst 45181 673 1 27638 5748
subst 45169 680 5 27439 45182
mp 1114 5748 45183
intro 45184
mp 27113 45154 45185
intro 45186
dne 45187
intro 45188
intro 45189
gen 45190
gen 45191
mp 44419 5748 45192
mp 44998 45193 5748
intro 45194
mp 45001 27111 45195
intro 45196
mp 45004 45102 45197
intro 45198
mp 45100 45101 45199
intro 45200
intro 45201
mp 45011 5748 27662
intro 45203
dne 45204
mp 26935 45202 45205
intro 45206
mp 44998 5748 5748
intro 45208
intro 45209
mp 45011 5748 45210
intro 45211
dne 45212
mp 44998 45207 45213
intro 45214
mp 45012 45215 5748
mp 45073 5748 45216
intro 45217
gen 45218
mp 45014 5748 45219
intro 45220
dne 45221
mp 45044 5748 45222
intro 45223
gen 45224
mp 45017 45018 45225
intro 45226
dne 45227
intro 45228
mp 865 5748 27692
intro 45230
dne 45231
mp 766 45229 45232
intro 45233
mp 863 5748 5748
intro 45235
intro 45236
mp 865 5748 45237
intro 45238
dne 45239
mp 863 45234 45240
intro 45241
mp 866 5748 5748
intro 45243
intro 45244
mp 868 5748 45245
intro 45246
dne 45247
mp 866 45242 45248
intro 45249
mp 868 5748 26651
intro 45251
dne 45252
mp 393 45250 45253
intro 45254
mp 869 45255 5748
mp 45010 5748 45256
intro 45257
gen 45258
mp 871 5748 45259
intro 45260
dne 45261
mp 44984 5748 45262
intro 45263
gen 45264
mp 874 5748 45265
intro 45266
dne 45267
intro 45268
gen 45269
gen 45270
gen 45271
mp 918 44958 45272
intro 45273
s 19401
= 7 45275
imp 45276 89
all 45277
imp 45278 89
* 1 45275
+ 45280 5
= 777 45281
imp 45282 89
all 45283
imp 45284 89
imp 45285 89
imp 45279 45286
imp 45287 89
imp 45288 89
all 45289
imp 819 89
all 45291
imp 45292 89
= 1249 321
imp 45294 89
all 45295
imp 45296 89
imp 45297 89
imp 319 45298
imp 45299 89
imp 45300 89
all 45301
imp 45302 89
all 45303
spec 516 673 5748
spec 45304 261 45305
spec 45293 5 45306
= 184 45275
imp 45308 89
all 45309
imp 45310 89
+ 45280 17
= 777 45312
imp 45313 89
all 45314
imp 45315 89
imp 45316 89
imp 45311 45317
imp 45318 89
* 259 777
s 45320
= 7 45321
imp 45322 89
all 45323
imp 45324 89
* 1 45321
+ 45326 5
= 810 45327
imp 45328 89
all 45329
imp 45330 89
imp 45331 89
imp 45325 45332
imp 45333 89
* 259 673
s 45335
= 184 45336
imp 45337 89
all 45338
imp 45339 89
* 1 45336
+ 45341 17
= 680 45342
imp 45343 89
all 45344
imp 45345 89
imp 45346 89
imp 45340 45347
imp 45348 89
= 7 45336
imp 45350 89
all 45351
imp 45352 89
+ 45341 5
= 680 45354
imp 45355 89
all 45356
imp 45357 89
imp 45358 89
imp 45353 45359
imp 45360 89
imp 45361 119
imp 45349 45362
* 262 680
s 45364
= 184 45365
imp 45366 89
all 45367
imp 45368 89
* 1 45365
+ 45370 17
= 777 45371
imp 45372 89
all 45373
imp 45374 89
imp 45375 89
imp 45369 45376
imp 45377 89
= 7 45365
imp 45379 89
all 45380
imp 45381 89
+ 45370 5
= 777 45383
imp 45384 89
all 45385
imp 45386 89
imp 45387 89
imp 45382 45388
imp 45389 89
imp 45390 119
imp 45378 45391
all 45392
spec 32454 17 32475
spec 45393 1 45394
spec 45363 5 45395
imp 45334 45361
imp 15480 45397
imp 770 27264
all 45399
spec 45400 17 5748
spec 45398 1 45401
mp 15417 45402 5748
mp 45288 45403 5748
mp 26379 45396 45404
mp 26547 45405 5748
subst 45334 1 5 45406 5748
mp 45319 5748 45407
intro 45408
gen 45409
mp 45290 45307 45410
intro 45411
dne 45412
intro 45413
intro 45414
intro 45415
gen 45416
gen 45417
gen 45418
gen 45419
gen 45420
gen 45421
gen 45422
mp 844 45274 45423
intro 45424
imp 544 480
imp 441 45426
all 45427
+ 261 17
+ 45429 1
= 45430 5
imp 45431 89
all 45432
imp 45433 89
imp 45434 89
imp 45428 45435
imp 45436 89
imp 45437 89
imp 441 45438
imp 45439 89
imp 45440 89
all 45441
+ 3836 1
= 45443 5
imp 45444 89
all 45445
imp 45446 89
imp 45447 89
imp 483 45448
imp 45449 89
imp 45450 89
imp 441 45451
imp 45452 89
imp 45453 89
all 45454
imp 45455 89
spec 493 128 5748
spec 45456 5 45457
imp 819 328
imp 1011 45459
all 45460
all 45461
imp 45462 89
imp 1081 45463
imp 45464 89
imp 45465 89
all 45466
imp 45467 89
imp 45468 89
all 45469
imp 45470 89
imp 786 737
imp 770 45472
all 45473
all 45474
imp 45475 89
all 45476
imp 7274 480
imp 441 45478
all 45479
imp 819 737
imp 1011 45481
all 45482
all 45483
imp 45484 89
all 45485
imp 45486 89
imp 6658 45487
imp 45480 45488
imp 441 45489
imp 27263 737
imp 672 45491
all 45492
all 45493
imp 45494 89
all 45495
imp 45496 89
imp 6781 45497
imp 483 45498
imp 441 45499
all 45500
= 1511 682
imp 45502 89
all 45503
imp 45504 89
imp 45505 89
imp 679 45506
imp 45507 89
imp 45508 737
imp 672 45509
all 45510
all 45511
imp 45512 89
all 45513
imp 45514 89
imp 7839 45515
imp 483 45516
imp 441 45517
all 45518
all 45519
spec 750 142 5748
spec 45520 127 45521
spec 45501 17 45522
spec 45490 1 45523
mp 441 45524 5748
mp 45428 45525 5748
= 1344 45429
imp 45527 89
all 45528
imp 45529 89
= 1503 3836
imp 45531 89
all 45532
imp 45533 89
imp 45447 6658
imp 45534 45535
spec 34576 7268 34577
spec 45536 1 45537
= 7268 7268
spec 45528 5 5748
refl 7268
law 45541
mp 45539 45540 45542
intro 45543
mp 45530 45538 45544
mp 45434 45545 5748
mp 6635 45526 45546
imp 27263 328
imp 1180 45548
all 45549
all 45550
imp 45551 89
imp 4598 45552
imp 45553 89
imp 45554 89
all 45555
imp 45556 89
imp 45557 89
all 45558
imp 45559 89
= 260 26822
imp 45561 89
all 45562
imp 45563 89
* 1 26822
+ 45565 142
= 5 45566
imp 45567 89
all 45568
imp 45569 89
imp 45570 89
imp 45564 45571
imp 45572 89
= 142 26924
imp 45574 89
all 45575
imp 45576 89
imp 45577 89
imp 26922 45578
imp 45579 89
= 127 26924
imp 45581 89
all 45582
imp 45583 89
imp 45584 89
imp 26922 45585
imp 45586 89
imp 45580 45587
imp 1011 45588
all 45589
all 45590
imp 45591 89
imp 45573 45592
imp 45593 89
imp 45594 89
all 45595
imp 7274 592
imp 441 45597
all 45598
imp 38784 658
imp 441 45600
all 45601
* 876 142
s 45603
= 184 45604
imp 45605 89
all 45606
imp 45607 89
* 1 45604
+ 45609 17
= 5 45610
imp 45611 89
all 45612
imp 45613 89
imp 45614 89
imp 45608 45615
imp 45616 89
= 261 682
imp 45618 89
all 45619
imp 45620 89
imp 45621 89
imp 679 45622
imp 45623 89
imp 45624 696
imp 1180 45625
all 45626
all 45627
imp 45628 89
imp 45617 45629
imp 45630 89
imp 45631 89
all 45632
imp 45633 89
imp 476 45634
imp 45602 45635
imp 654 45636
imp 476 548
imp 441 45638
all 45639
= 5 26540
imp 45641 89
all 45642
imp 45643 89
imp 45644 89
imp 26539 45645
imp 45646 89
= 673 779
imp 45648 89
all 45649
imp 45650 89
imp 45651 89
imp 776 45652
imp 45653 89
= 127 779
imp 45655 89
all 45656
imp 45657 89
imp 45658 89
imp 776 45659
imp 45660 89
imp 45654 45661
imp 672 45662
all 45663
all 45664
imp 45665 89
imp 45647 45666
imp 45667 89
imp 45668 89
all 45669
imp 45670 89
imp 544 45671
imp 45640 45672
imp 540 45673
all 45674
spec 712 1 5748
spec 711 5 45676
spec 45675 127 45677
spec 45637 17 45678
mp 437 45679 5748
mp 45599 45680 5748
= 45443 17
imp 45682 89
all 45683
imp 45684 89
= 128 3836
imp 45686 89
all 45687
imp 45688 89
= 143 23846
imp 45690 89
all 45691
imp 45692 89
+ 23846 1
= 45694 5
imp 45695 89
all 45696
imp 45697 89
imp 45698 722
imp 45693 45699
spec 42205 45429 42206
spec 45700 5 45701
= 20162 45429
spec 45687 261 5748
spec 9557 261 9558
mp 45703 45704 45705
intro 45706
mp 45689 45702 45707
mp 45685 45708 5748
mp 132 45681 45709
imp 27286 328
imp 1292 45711
all 45712
all 45713
imp 45714 89
imp 15531 45715
imp 45716 89
imp 45717 89
all 45718
imp 45719 89
imp 45720 89
all 45721
imp 45722 89
spec 45721 1 5748
imp 819 45587
imp 1011 45725
all 45726
all 45727
imp 45728 89
imp 45573 45729
imp 45730 89
spec 45555 17 5748
mp 45573 5748 5748
= 261 27195
imp 45734 89
all 45735
imp 45736 89
imp 45737 89
imp 27193 45738
imp 45739 89
= 142 27195
imp 45741 89
all 45742
imp 45743 89
imp 45744 89
imp 27193 45745
imp 45746 89
imp 45740 45747
imp 18415 45748
= 261 779
imp 45750 89
all 45751
imp 45752 89
imp 45753 89
imp 776 45754
imp 45755 89
imp 45654 45756
imp 1292 45757
all 45758
spec 45759 5 5748
spec 45749 1 45760
mp 1011 45761 5748
imp 32888 45740
imp 18415 45763
imp 27286 45654
imp 1292 45765
all 45766
spec 45767 5 5748
spec 45764 1 45768
mp 1011 45769 5748
mp 819 45770 5748
mp 45580 45762 45771
intro 45772
intro 45773
gen 45774
gen 45775
mp 45728 45733 45776
intro 45777
mp 45731 45732 45778
intro 45779
mp 45557 45724 45780
intro 45781
intro 45782
mp 45591 5748 5748
intro 45784
intro 45785
mp 45593 5748 45786
intro 45787
dne 45788
mp 45591 45783 45789
intro 45790
intro 45733
intro 45792
mp 45593 5748 45793
intro 45794
dne 45795
mp 45573 45791 45796
intro 45797
mp 45594 45798 5748
mp 45723 5748 45799
intro 45800
gen 45801
mp 45596 45710 45802
intro 45803
dne 45804
mp 45560 5748 45805
intro 45806
gen 45807
mp 45477 45547 45808
intro 45809
dne 45810
intro 45811
mp 45434 5748 5748
intro 45813
intro 45814
mp 45436 5748 45815
intro 45816
dne 45817
mp 45434 45812 45818
intro 45819
mp 45428 5748 5748
intro 45821
intro 45822
mp 45436 5748 45823
intro 45824
dne 45825
mp 45428 45820 45826
intro 45827
mp 45437 5748 5748
intro 45829
intro 45830
mp 45439 5748 45831
intro 45832
dne 45833
mp 45437 45828 45834
intro 45835
mp 441 5748 5748
intro 45837
intro 45838
mp 45439 5748 45839
intro 45840
dne 45841
mp 441 45836 45842
intro 45843
mp 45440 45844 5748
mp 45471 5748 45845
intro 45846
gen 45847
mp 45442 45458 45848
intro 45849
dne 45850
gen 45851
gen 45852
gen 45853
gen 45854
mp 803 45425 45855
intro 45856
imp 786 45587
imp 2116 45858
all 45859
all 45860
imp 45861 89
all 45862
imp 45863 89
imp 476 45864
all 45865
spec 45865 5 5748
mp 28452 45867 28503
intro 45868
= 184 259
imp 45870 89
all 45871
imp 45872 89
imp 45873 45858
all 45874
all 45875
imp 45876 89
all 45877
imp 45878 89
imp 599 45879
imp 45865 45880
all 45881
imp 397 738
all 45883
all 45884
imp 45885 89
all 45886
imp 45887 89
imp 27883 45888
ind 45865
= 0 321
imp 45891 89
all 45892
imp 45893 89
imp 45894 89
imp 319 45895
imp 45896 89
imp 26931 45897
imp 397 45898
all 45899
all 45900
spec 45886 0 5748
mp 45901 45902 27901
intro 45903
intro 45904
mp 45889 45890 45905
mp 476 5748 5748
imp 819 696
imp 25103 45908
all 45909
all 45910
imp 45911 89
all 45912
imp 45913 89
imp 27202 89
all 45915
imp 786 89
all 45917
imp 45918 89
= 810 321
imp 45920 89
all 45921
imp 45922 89
imp 45923 89
imp 319 45924
imp 45925 89
imp 45926 89
all 45927
imp 45928 89
all 45929
spec 516 261 5748
spec 45930 142 45931
spec 45919 5 45932
imp 27263 45661
imp 880 45934
all 45935
all 45936
imp 45937 89
all 45938
imp 45939 89
= 184 32607
imp 45941 89
all 45942
imp 45943 89
+ 32612 17
= 5 45945
imp 45946 89
all 45947
imp 45948 89
imp 45949 89
imp 45944 45950
imp 45951 89
imp 45756 45661
imp 770 45953
all 45954
all 45955
imp 45956 89
imp 45952 45957
imp 45958 89
imp 45959 89
all 45960
imp 7274 2167
imp 441 45962
all 45963
= 184 34508
imp 45965 89
all 45966
imp 45967 89
+ 34513 17
= 5 45969
imp 45970 89
all 45971
imp 45972 89
imp 45973 89
imp 45968 45974
imp 45975 89
= 673 812
imp 45977 89
all 45978
imp 45979 89
imp 45980 89
imp 809 45981
imp 45982 89
= 127 812
imp 45984 89
all 45985
imp 45986 89
imp 45987 89
imp 809 45988
imp 45989 89
imp 45983 45990
imp 1011 45991
all 45992
all 45993
imp 45994 89
imp 45976 45995
imp 45996 89
imp 45997 89
all 45998
imp 45999 89
imp 7274 46000
imp 45964 46001
imp 10624 46002
imp 476 2546
imp 441 46004
all 46005
= 5 45312
imp 46007 89
all 46008
imp 46009 89
imp 46010 89
imp 45311 46011
imp 46012 89
= 680 27256
imp 46014 89
all 46015
imp 46016 89
imp 46017 89
imp 27254 46018
imp 46019 89
= 127 27256
imp 46021 89
all 46022
imp 46023 89
imp 46024 89
imp 27254 46025
imp 46026 89
imp 46020 46027
imp 672 46028
all 46029
all 46030
imp 46031 89
imp 46013 46032
imp 46033 89
imp 46034 89
all 46035
imp 46036 89
imp 38784 46037
imp 46006 46038
imp 11087 46039
all 46040
= 777 682
imp 46042 89
all 46043
imp 46044 89
imp 46045 89
imp 679 46046
imp 46047 89
imp 46048 696
imp 672 46049
all 46050
all 46051
imp 46052 89
imp 668 46053
imp 46054 89
imp 46055 89
all 46056
imp 46057 89
imp 476 46058
imp 661 46059
imp 654 46060
all 46061
all 46062
spec 712 5 5748
spec 46063 127 46064
spec 46041 17 46065
spec 46003 1 46066
mp 540 46067 5748
= 8 680
imp 46069 89
all 46070
imp 46071 89
imp 46072 2167
imp 441 46073
spec 46074 1 5748
mp 441 46075 5748
= 143 673
imp 46077 89
all 46078
imp 46079 89
imp 6635 123
imp 6206 46081
spec 140 1 5748
spec 139 127 46083
spec 46082 261 46084
mp 544 46085 5748
mp 46080 46086 5748
mp 38784 46076 46087
intro 46088
intro 46089
gen 46090
mp 551 46068 46091
= 2275 142
imp 46093 89
all 46094
imp 46095 89
imp 7839 123
imp 27403 46097
spec 139 673 46083
spec 46098 127 46099
* 259 680
s 46101
= 7 46102
imp 46103 89
all 46104
imp 46105 89
* 1 46102
+ 46107 5
= 777 46108
imp 46109 89
all 46110
imp 46111 89
imp 46112 89
imp 46106 46113
imp 46114 89
= 8 777
imp 46116 89
all 46117
imp 46118 89
imp 46115 46119
imp 819 23714
all 46121
= 8 1249
imp 46123 89
all 46124
imp 46125 89
imp 45300 46126
all 46127
all 46128
spec 717 673 5748
spec 46129 261 46130
spec 46122 17 46131
spec 46120 1 46132
mp 27202 46133 5748
mp 46072 46100 46134
mp 46096 46135 5748
mp 544 46092 46136
imp 27286 45990
imp 5535 46138
all 46139
all 46140
imp 46141 89
all 46142
imp 46143 89
spec 46142 1 5748
imp 16305 89
= 673 32443
imp 46147 89
all 46148
imp 46149 89
imp 46150 89
imp 32442 46151
imp 46152 89
= 142 32443
imp 46154 89
all 46155
imp 46156 89
imp 46157 89
imp 32442 46158
imp 46159 89
imp 46153 46160
imp 32140 46161
= 261 27256
imp 46163 89
all 46164
imp 46165 89
imp 46166 89
imp 27254 46167
imp 46168 89
imp 46020 46169
imp 1180 46170
all 46171
spec 46172 5 5748
spec 46162 1 46173
mp 770 46174 5748
* 282 1249
s 46176
= 7 46177
imp 46178 89
all 46179
imp 46180 89
* 1 46177
+ 46182 5
= 1511 46183
imp 46184 89
all 46185
imp 46186 89
imp 46187 89
imp 46181 46188
imp 46189 89
imp 46190 46153
imp 32140 46191
imp 27310 46020
imp 1180 46193
all 46194
spec 46195 5 5748
spec 46192 1 46196
mp 770 46197 5748
mp 27263 46198 5748
mp 45756 46175 46199
intro 46200
spec 27405 261 27406
spec 27412 261 27413
mp 880 46203 5748
mp 7437 46202 46204
mp 46146 46205 5748
mp 770 46201 46206
mp 45661 5748 46207
intro 46208
* 6 777
s 46210
= 184 46211
imp 46212 89
all 46213
imp 46214 89
* 1 46211
+ 46216 17
= 142 46217
imp 46218 89
all 46219
imp 46220 89
imp 46221 89
imp 46215 46222
imp 46223 89
subst 1687 5 261 5748 6045
* 876 810
s 46226
= 7 46227
imp 46228 89
all 46229
imp 46230 89
* 1 46227
+ 46232 5
= 1249 46233
imp 46234 89
all 46235
imp 46236 89
imp 46237 89
imp 46231 46238
imp 46239 89
* 1296 777
s 46241
= 7 46242
imp 46243 89
all 46244
imp 46245 89
* 1 46242
+ 46247 5
= 142 46248
imp 46249 89
all 46250
imp 46251 89
imp 46252 89
imp 46246 46253
imp 46254 89
= 260 46227
imp 46256 89
all 46257
imp 46258 89
+ 46232 142
= 1249 46260
imp 46261 89
all 46262
imp 46263 89
imp 46264 89
imp 46259 46265
imp 46266 89
* 1296 1249
s 46268
= 3504 46269
imp 46270 89
all 46271
imp 46272 89
* 1 46269
+ 46274 261
= 1511 46275
imp 46276 89
all 46277
imp 46278 89
imp 46279 89
imp 46273 46280
imp 46281 89
= 7 46269
imp 46283 89
all 46284
imp 46285 89
+ 46274 5
= 1511 46287
imp 46288 89
all 46289
imp 46290 89
imp 46291 89
imp 46286 46292
imp 46293 89
imp 46294 9518
imp 46282 46295
* 3658 1511
s 46297
= 184 46298
imp 46299 89
all 46300
imp 46301 89
* 1 46298
+ 46303 17
= 2282 46304
imp 46305 89
all 46306
imp 46307 89
imp 46308 89
imp 46302 46309
imp 46310 89
= 7 46298
imp 46312 89
all 46313
imp 46314 89
+ 46303 5
= 2282 46316
imp 46317 89
all 46318
imp 46319 89
imp 46320 89
imp 46315 46321
imp 46322 89
imp 46323 119
imp 46311 46324
all 46325
* 282 2282
s 46327
= 184 46328
imp 46329 89
all 46330
imp 46331 89
* 1 46328
+ 46333 17
= 3505 46334
imp 46335 89
all 46336
imp 46337 89
imp 46338 89
imp 46332 46339
imp 46340 89
= 7 46328
imp 46342 89
all 46343
imp 46344 89
+ 46333 5
= 3505 46346
imp 46347 89
all 46348
imp 46349 89
imp 46350 89
imp 46345 46351
imp 46352 89
imp 46353 119
imp 46341 46354
all 46355
all 46356
= 3534 350
imp 46358 89
all 46359
imp 46360 89
imp 46361 89
imp 348 46362
imp 46363 89
= 3534 362
imp 46365 89
all 46366
imp 46367 89
imp 46368 89
imp 361 46369
imp 46370 89
imp 46371 119
imp 46364 46372
all 46373
all 46374
all 46375
spec 375 810 5748
spec 46376 777 46377
spec 46357 261 46378
spec 46326 127 46379
spec 46296 1 46380
mp 46267 46381 5748
mp 46240 46382 5748
subst 46255 127 1 46383 5748
intro 46384
* 6 1249
s 46386
= 184 46387
imp 46388 89
all 46389
imp 46390 89
* 1 46387
+ 46392 17
= 1511 46393
imp 46394 89
all 46395
imp 46396 89
imp 46397 89
imp 46391 46398
imp 46399 89
subst 2547 261 5 46225 11143
subst 46400 5 261 46401 5748
mp 46240 46385 46402
subst 46224 261 5 46225 46403
mp 45661 5748 46404
intro 46405
mp 46146 46209 46406
intro 46407
dne 46408
intro 46409
intro 46410
gen 46411
gen 46412
mp 45937 46145 46413
intro 46414
intro 46415
mp 45956 5748 5748
intro 46417
intro 46418
mp 45958 5748 46419
intro 46420
dne 46421
mp 45956 46416 46422
intro 46423
mp 45952 5748 5748
intro 46425
intro 46426
mp 45958 5748 46427
intro 46428
dne 46429
mp 45952 46424 46430
intro 46431
mp 45959 46432 5748
mp 46144 5748 46433
intro 46434
gen 46435
mp 45961 46137 46436
intro 46437
dne 46438
mp 45940 5748 46439
intro 46440
gen 46441
mp 45916 45933 46442
intro 46443
dne 46444
mp 45914 5748 46445
intro 46446
gen 46447
mp 45863 45907 46448
intro 46449
dne 46450
intro 46451
imp 201 123
imp 31728 46453
spec 139 208 46083
spec 46454 17 46455
spec 117 1 5748
mp 117 46456 46457
mp 599 46458 5748
mp 476 46452 46459
intro 46460
intro 46461
gen 46462
mp 45882 45906 46463
mp 45866 45869 46464
intro 46465
intro 46466
intro 46467
gen 46468
gen 46469
gen 46470
gen 46471
mp 751 45857 46472
intro 46473
mp 325 5748 5748
intro 46475
intro 46476
mp 327 5748 46477
intro 46478
dne 46479
+ 5 320
= 46481 142
spec 6204 320 5748
* 5 344
+ 17 46484
= 46485 1
subst 2629 142 321 5748 10667
spec 15123 320 15124
subst 46486 321 142 46487 46488
mp 46482 46483 46489
intro 46490
mp 6206 5748 46491
intro 46492
gen 46493
mp 324 46480 46494
intro 46495
dne 46496
intro 46497
gen 46498
gen 46499
gen 46500
gen 46501
mp 718 46474 46502
intro 46503
s 38852
* 46505 1
* 32607 17
s 46507
= 46506 46508
imp 46509 89
all 46510
imp 46511 89
imp 2027 46512
all 46513
imp 46514 89
all 46515
imp 219 548
imp 441 46517
all 46518
* 6 673
s 46520
* 46521 1
* 27189 17
s 46523
= 46522 46524
imp 46525 89
all 46526
imp 46527 89
imp 599 46528
all 46529
imp 46530 89
all 46531
imp 46532 89
imp 46519 46533
imp 540 46534
spec 616 17 5748
spec 46535 5 46536
mp 654 46537 5748
mp 661 46538 5748
= 752 32607
imp 46540 89
all 46541
imp 46542 89
+ 32612 127
= 5 46544
imp 46545 89
all 46546
imp 46547 89
imp 46548 89
imp 46543 46549
imp 46550 89
imp 786 45661
imp 770 46552
all 46553
all 46554
imp 46555 89
imp 46551 46556
imp 46557 89
imp 46558 89
all 46559
imp 46560 89
* 344 5
s 46562
* 343 261
+ 46564 17
* 46563 46565
+ 261 46566
= 46567 350
imp 46568 89
all 46569
imp 46570 89
imp 46571 89
imp 348 46572
imp 46573 89
* 34508 127
s 46575
* 34507 680
+ 46577 142
* 46576 46578
+ 680 46579
= 46580 682
imp 46581 89
all 46582
imp 46583 89
imp 46584 89
imp 679 46585
imp 46586 89
imp 689 46587
imp 672 46588
all 46589
all 46590
imp 46591 89
imp 46574 46592
imp 46593 89
s 329
* 314 142
+ 46596 5
* 46595 46597
+ 142 46598
spec 46559 46599 5748
= 25 343
imp 46601 89
all 46602
imp 46603 89
spec 31003 314 31004
= 143 343
imp 46606 89
all 46607
imp 46608 89
imp 6635 136
imp 38781 46610
imp 123 722
imp 1329 46612
all 46613
spec 140 5 5748
spec 46614 127 46615
spec 46611 314 46616
mp 38005 46617 5748
+ 5989 1
= 46619 343
imp 46620 89
all 46621
imp 46622 89
= 143 5989
imp 46624 89
all 46625
imp 46626 89
= 1344 32340
imp 46628 89
all 46629
imp 46630 89
+ 32340 1
= 46632 5
imp 46633 89
all 46634
imp 46635 89
imp 46636 6635
imp 46631 46637
spec 25260 5987 25261
spec 46638 314 46639
= 127 5987
spec 40447 5987 40448
= 1 5989
refl 5987
law 46644
subst 46643 5987 127 5995 46645
mp 46641 46642 46646
mp 46627 46640 46647
= 46632 267
imp 46649 89
all 46650
imp 46651 89
imp 6635 46652
imp 26194 46653
+ 26322 1
= 46655 1031
imp 46656 89
all 46657
imp 46658 89
imp 123 46659
imp 21812 46660
all 46661
= 46655 163
imp 46663 89
all 46664
imp 46665 89
imp 123 46666
imp 654 46667
all 46668
all 46669
spec 172 51 5748
spec 46670 183 46671
spec 46662 127 46672
spec 46654 127 46673
mp 26190 46674 26203
mp 14776 46675 32204
mp 46623 46648 46676
mp 46609 46618 46677
mp 46604 46605 46678
mp 348 5748 46679
* 1 46597
+ 46681 142
* 46682 315
+ 46683 5
= 46599 46684
spec 46569 46682 5748
s 631
* 46687 46565
+ 261 46688
* 1 46565
+ 46690 261
* 46691 344
+ 46692 17
= 46689 46693
* 32607 1
s 46695
* 32606 673
+ 46697 5
* 46696 46698
+ 673 46699
* 1 46698
+ 46701 673
* 46702 32607
+ 46703 5
= 46700 46704
all 46705
* 34508 1
s 46707
* 34507 17
+ 46709 5
* 46708 46710
+ 17 46711
* 1 46710
+ 46713 17
* 46714 34508
+ 46715 5
= 46712 46716
all 46717
all 46718
spec 629 314 5748
spec 46719 142 46720
spec 46706 5 46721
spec 46694 1 46722
mp 46685 46686 46723
intro 46724
mp 46571 46680 46725
intro 46726
mp 46574 5748 46727
* 675 1
= 46729 46579
imp 46730 89
all 46731
imp 46732 89
* 45275 1
= 46734 5
imp 46735 89
all 46736
imp 46737 89
+ 777 5
= 46739 45312
imp 46740 89
all 46741
imp 46742 89
imp 46743 89
imp 45311 46744
imp 46745 89
imp 46738 46746
imp 45319 46747
+ 46697 127
* 46508 46749
= 184 45321
imp 46751 89
all 46752
imp 46753 89
+ 45326 17
= 810 46755
imp 46756 89
all 46757
imp 46758 89
imp 46759 89
imp 46754 46760
imp 46761 89
* 45321 1
= 46763 5
imp 46764 89
all 46765
imp 46766 89
= 8492 46755
imp 46768 89
all 46769
imp 46770 89
imp 46771 89
imp 46754 46772
imp 46773 89
imp 46767 46774
imp 46762 46775
all 46776
* 32863 1
= 46778 5
imp 46779 89
all 46780
imp 46781 89
= 8504 32869
imp 46783 89
all 46784
imp 46785 89
imp 46786 89
imp 32867 46787
imp 46788 89
imp 46782 46789
imp 32876 46790
all 46791
all 46792
+ 1511 5
= 46794 350
imp 46795 89
all 46796
imp 46797 89
imp 46798 89
imp 348 46799
imp 46800 89
imp 635 46801
imp 32899 46802
all 46803
all 46804
all 46805
spec 649 673 5748
spec 46806 261 46807
spec 46793 5 46808
spec 46777 1 46809
spec 46748 46750 46810
mp 689 46811 5748
= 46729 46576
imp 46813 89
all 46814
imp 46815 89
* 34523 142
s 46817
= 46734 46818
imp 46819 89
all 46820
imp 46821 89
* 46818 5
= 46734 46823
imp 46824 89
all 46825
imp 46826 89
imp 46822 46827
= 46763 17
imp 46829 89
all 46830
imp 46831 89
= 46763 69
imp 46833 89
all 46834
imp 46835 89
imp 46832 46836
all 46837
spec 461 46505 5748
spec 46838 46508 46839
spec 46828 46749 46840
* 6 680
s 46842
* 46843 1
= 46844 46818
imp 46845 89
all 46846
imp 46847 89
imp 13793 46848
spec 46849 5 5748
mp 672 46850 5748
mp 46816 46841 46851
mp 46733 46812 46852
intro 46853
intro 46854
gen 46855
gen 46856
mp 46591 46728 46857
intro 46858
mp 46594 46600 46859
intro 46860
mp 46561 5748 46861
intro 46862
gen 46863
mp 46516 46539 46864
intro 46865
dne 46866
intro 46867
intro 46868
intro 46869
gen 46870
gen 46871
gen 46872
gen 46873
mp 713 46504 46874
intro 46875
mp 348 5748 5748
intro 46877
intro 46878
mp 356 5748 46879
intro 46880
dne 46881
mp 348 5748 46882
mp 354 5748 5748
intro 46884
intro 46885
mp 356 5748 46886
intro 46887
dne 46888
= 7247 46544
imp 46890 89
all 46891
imp 46892 89
= 46695 17
imp 46894 89
all 46895
+ 34513 142
= 5272 46897
imp 46898 89
all 46899
imp 46900 89
* 8 32607
+ 46902 127
= 7247 46903
spec 46899 8 5748
* 18 34508
+ 46906 142
= 4652 46907
* 5 32607
+ 46909 127
subst 2266 673 46910 5748 25724
* 17 34508
+ 46912 142
+ 46913 1
= 46914 46907
* 34508 5
= 1 46916
refl 46695
law 46918
subst 46917 46695 17 5748 46919
subst 1708 17 46695 46920 12537
+ 46913 46916
= 46922 1
* 1 37732
* 5 37732
+ 398 127
+ 46925 46926
+ 5 46927
+ 24079 46928
+ 46924 46929
+ 1 46930
= 1 46907
= 46907 1
+ 46925 398
+ 5 46934
+ 24079 46935
+ 46924 46936
+ 1 46937
+ 46938 127
* 5 22347
* 17 22347
+ 46941 19405
+ 17 46942
+ 937 46943
+ 46940 46944
+ 5 46945
+ 46946 142
= 46947 1
+ 46937 127
+ 1 46949
+ 46945 142
+ 5 46951
= 46952 8
= 46951 1
+ 46936 127
+ 46924 46955
+ 46944 142
+ 46940 46957
+ 46940 1
= 46958 46959
= 46957 1
+ 46935 127
+ 24079 46962
+ 46943 142
+ 937 46964
+ 937 1
= 46965 46966
= 46964 1
+ 46934 127
+ 5 46969
+ 46942 142
+ 17 46971
= 46972 25
+ 46942 1
+ 19405 1
+ 46941 46975
= 46974 46976
* 127 22353
+ 46978 5
+ 46979 1
+ 46978 8
= 46980 46981
all 46982
spec 23 46925 5748
spec 46983 398 46984
spec 46977 127 46985
refl 46970
law 46987
subst 46973 46969 46927 46986 46988
+ 46943 1
+ 17 46974
= 46990 46991
spec 9574 46934 9575
spec 46992 127 46993
subst 46968 46970 46928 46989 46994
refl 46963
law 46996
subst 46967 46962 46928 46995 46997
+ 46944 1
+ 937 46990
= 46999 47000
+ 39648 5
+ 47002 1
+ 39648 8
= 47003 47004
all 47005
spec 23 24079 5748
spec 47006 46935 47007
spec 47001 127 47008
subst 46961 46963 46929 46998 47009
refl 46956
law 47011
subst 46960 46955 46929 47010 47012
+ 46945 1
+ 46940 46999
= 47014 47015
* 17 22353
+ 47017 5
+ 47018 1
+ 47017 8
= 47019 47020
all 47021
spec 23 46924 5748
spec 47022 46936 47023
spec 47016 127 47024
subst 46954 46956 46930 47013 47025
refl 46950
law 47027
subst 46953 46949 46930 47026 47028
+ 46946 1
+ 5 47014
= 47030 47031
spec 22 46937 17504
spec 47032 127 47033
subst 46948 46950 46931 47029 47034
= 46907 18885
= 46906 1
+ 37732 261
+ 51 47038
* 13 47039
+ 22347 673
+ 51 47041
* 9529 47042
= 47043 1
+ 46924 24079
+ 1 47045
+ 47046 46935
+ 46940 937
+ 5 47048
+ 47049 46943
= 47050 1
+ 47045 46935
+ 1 47052
+ 47048 46943
+ 5 47054
= 47055 8
+ 47048 1
+ 46940 46966
= 47057 47058
spec 47022 24079 47023
spec 47059 46935 47060
refl 47053
law 47062
subst 47056 47052 46937 47061 47063
+ 47049 1
+ 5 47057
= 47065 47066
spec 22 47045 17504
spec 47067 46935 47068
subst 47051 47053 46938 47064 47069
* 1 47039
* 5 47039
+ 47071 47072
* 5 47042
* 17 47042
+ 47074 47075
= 47076 1
+ 47046 47072
+ 47049 47075
= 47079 47065
= 47075 1
* 5 47038
+ 25000 47082
* 17 47041
+ 15092 47084
= 47085 1
+ 5 47082
+ 17 47084
= 47088 25
+ 22347 1
* 17 47090
+ 46941 70
= 47091 47092
* 127 8
+ 163 450
= 47094 47095
all 47096
spec 74 5 5748
spec 47097 37732 47098
spec 47093 261 47099
refl 47087
law 47101
subst 47089 47082 46934 47100 47102
+ 1 47084
= 47085 47104
refl 47083
law 47106
subst 47105 25000 5 31068 47107
subst 47086 47087 46935 47103 47108
* 17 246
+ 15092 70
= 47110 47111
spec 47097 51 47098
spec 47112 47038 47113
subst 47081 47083 46935 47109 47114
refl 47078
law 47116
subst 47080 47072 46935 47115 47117
+ 1 47075
= 47076 47119
= 47074 1
* 1 47038
+ 52 47122
* 5 47041
+ 25000 47124
= 47125 1
+ 1 47122
+ 5 47124
= 47128 8
* 5 47090
+ 46940 59
= 47130 47131
spec 73 37732 25010
spec 47132 261 47133
refl 47127
law 47135
subst 47129 47122 47045 47134 47136
+ 1 47124
= 47125 47138
refl 47123
law 47140
subst 47139 52 1 25018 47141
subst 47126 47127 47046 47137 47142
spec 25025 47038 25026
subst 47121 47123 47046 47143 47144
refl 47073
law 47146
subst 47120 47071 47046 47145 47147
subst 47077 47078 47047 47118 47148
* 9529 1
+ 59 70
= 47150 47151
spec 80 1 5748
spec 79 5 47153
spec 47152 47039 47154
subst 47044 47073 47047 47149 47155
subst 47044 47047 46938 47070 47156
* 13 32607
* 9529 34508
= 47159 47150
= 34508 1
+ 47038 51
+ 47041 51
= 47163 1
+ 37732 17473
+ 22347 246
+ 51 47090
= 47166 47167
+ 22353 8
+ 5 22365
= 47169 47170
all 47171
spec 34 37732 5748
spec 47172 51 47173
spec 47168 261 47174
+ 37732 17513
+ 22347 17515
= 47177 47090
refl 47176
law 47179
subst 47178 17513 17473 17514 47180
+ 47041 1
+ 22347 1503
= 47182 47183
+ 22353 5
+ 47185 1
= 47186 47169
all 47187
spec 23 37732 5748
spec 47188 261 47189
spec 47184 51 47190
subst 47164 47176 47165 47181 47191
subst 47164 47165 47039 47175 47192
s 47038
= 1 47163
+ 47038 0
s 47196
+ 47041 0
s 47198
= 47199 208
add0 47038
law 47201
refl 47197
law 47203
subst 47200 47196 47038 47202 47204
addS 47038 0
law 47206
subst 47164 47197 47194 47205 47207
refl 47162
law 47209
subst 47195 47162 47194 47208 47210
= 34508 208
= 34507 1
* 18825 261
* 17473 673
= 47215 1
+ 261 37732
spec 13695 37732 13696
+ 32340 37732
+ 19485 22347
+ 1 22347
= 47220 47221
spec 56 261 5748
refl 47219
law 47224
subst 47222 32340 261 47223 47225
* 17473 1
+ 55 1283
= 47227 47228
spec 6012 142 6013
spec 47229 261 47230
subst 47216 47219 47217 47226 47231
subst 47216 47217 47038 47218 47232
= 34507 20373
refl 32606
law 47235
subst 47234 259 18825 22463 47236
subst 47213 47214 47038 47233 47237
refl 32607
law 47239
subst 47212 32606 47038 47238 47240
subst 47161 47194 47162 47211 47241
subst 47161 47162 47039 47193 47242
refl 47158
law 47244
subst 47160 32607 47039 47243 47245
= 46906 34513
refl 46902
law 47248
subst 47247 8 13 17539 47249
subst 47037 47158 47040 47246 47250
subst 47037 47040 46938 47157 47251
refl 46903
law 47253
subst 47036 46902 46938 47252 47254
subst 46933 46939 46931 47035 47255
subst 46932 46903 46931 47256 47254
+ 46928 47046
+ 19405 142
+ 46941 47259
+ 17 47260
+ 47261 47049
= 47262 1
+ 24079 46927
+ 46924 47264
+ 1 47265
+ 5 47266
+ 937 47260
+ 46940 47268
+ 5 47269
+ 17 47270
= 47271 1
+ 5 47265
+ 1 47273
+ 17 47269
+ 5 47275
= 47276 8
= 47275 1
+ 5 47264
+ 46924 47279
+ 17 47268
+ 46940 47281
= 47282 46959
+ 17 46966
+ 937 25
= 47284 47285
spec 17495 24079 17496
spec 47286 46927 47287
refl 47280
law 47289
subst 47283 47279 46929 47288 47290
+ 17 46959
+ 46940 25
= 47292 47293
spec 17495 46924 17496
spec 47294 47264 47295
subst 47278 47280 46930 47291 47296
refl 47274
law 47298
subst 47277 47273 46930 47297 47299
spec 32 47265 17583
subst 47272 47274 46931 47300 47301
+ 46927 47046
+ 5 47303
+ 47260 47049
+ 17 47305
= 47306 25
= 47305 1
+ 24079 46926
+ 46924 47309
+ 1 47310
+ 46925 47311
+ 937 47259
+ 46940 47313
+ 5 47314
+ 46941 47315
= 47316 1
+ 46925 47310
+ 1 47318
+ 46941 47314
+ 5 47320
= 47321 8
= 47320 1
+ 46925 47309
+ 46924 47324
+ 46941 47313
+ 46940 47326
= 47327 46959
+ 46941 46966
+ 46941 1
+ 937 47330
= 47329 47331
+ 46978 1
+ 5 47333
= 46981 47334
all 47335
spec 34 46925 5748
spec 47336 24079 47337
spec 47332 46926 47338
refl 47325
law 47340
subst 47328 47324 47264 47339 47341
+ 46941 46959
+ 46940 47330
= 47343 47344
spec 47336 46924 47337
spec 47345 47309 47346
subst 47323 47325 47265 47342 47347
refl 47319
law 47349
subst 47322 47318 47265 47348 47350
+ 46941 8
+ 5 47330
= 47352 47353
spec 47336 1 47337
spec 47354 47310 47355
subst 47317 47319 47266 47351 47356
+ 46926 47046
+ 46925 47358
+ 47259 47049
+ 46941 47360
= 47361 47330
= 47360 1
+ 24079 127
+ 46924 47364
+ 1 47365
+ 398 47366
+ 937 142
+ 46940 47368
+ 5 47369
+ 19405 47370
= 47371 1
+ 398 47365
+ 1 47373
+ 19405 47369
+ 5 47375
= 47376 8
= 47375 1
+ 398 47364
+ 46924 47379
+ 19405 47368
+ 46940 47381
= 47382 46959
+ 19405 46966
+ 937 46975
= 47384 47385
+ 19418 8
+ 5 19592
= 47387 47388
all 47389
spec 34 398 5748
spec 47390 24079 47391
spec 47386 127 47392
refl 47380
law 47394
subst 47383 47379 47309 47393 47395
+ 19405 46959
+ 46940 46975
= 47397 47398
spec 47390 46924 47391
spec 47399 47364 47400
subst 47378 47380 47310 47396 47401
refl 47374
law 47403
subst 47377 47373 47310 47402 47404
+ 19405 8
+ 5 46975
= 47406 47407
spec 47390 1 47391
spec 47408 47365 47409
subst 47372 47374 47311 47405 47410
+ 127 47046
+ 398 47412
+ 142 47049
+ 19405 47414
= 47415 46975
= 47414 1
+ 127 47045
+ 1 47418
+ 142 47048
+ 5 47420
= 47421 8
= 47420 1
+ 127 24079
+ 46924 47424
+ 142 937
+ 46940 47426
= 47427 46959
spec 18886 24079 18887
refl 47425
law 47430
subst 47428 47424 47364 47429 47431
+ 142 46959
+ 46940 143
= 47433 47434
spec 18832 46924 18833
spec 47435 24079 47436
subst 47423 47425 47365 47432 47437
refl 47419
law 47439
subst 47422 47418 47365 47438 47440
spec 18832 1 18833
spec 19579 47045 47442
subst 47417 47419 47366 47441 47443
refl 47413
law 47445
subst 47416 47412 47366 47444 47446
+ 47259 1
+ 19405 143
= 47448 47449
+ 19418 5
+ 47451 1
= 47452 47387
all 47453
spec 23 398 5748
spec 47454 127 47455
spec 47450 47046 47456
subst 47363 47413 47367 47447 47457
subst 47363 47367 47311 47411 47458
refl 47359
law 47460
subst 47362 47358 47311 47459 47461
+ 47260 1
+ 46941 47448
= 47463 47464
spec 46983 46926 46984
spec 47465 47046 47466
subst 47308 47359 47312 47462 47467
subst 47308 47312 47266 47357 47468
refl 47304
law 47470
subst 47307 47303 47266 47469 47471
+ 47261 1
+ 17 47463
= 47473 47474
spec 9574 46927 9575
spec 47475 47046 47476
subst 47263 47304 47267 47472 47477
subst 47263 47267 46931 47302 47478
+ 46928 46695
+ 47261 46916
= 47481 47473
= 46916 1
* 47039 1
* 47042 5
= 47485 1
* 47038 1
+ 55 47487
* 47041 5
+ 379 47489
= 47490 1
+ 1 47487
+ 5 47489
= 47493 8
= 47489 1
+ 43554 1283
* 22347 5
+ 47497 14652
= 47498 1
+ 46924 1283
+ 46940 14652
= 47501 46959
refl 47500
law 47503
subst 47502 1283 24079 24089 47504
= 47498 40575
= 47497 1
* 142 24079
* 261 937
= 47509 1
* 4518 261
* 398 1
* 5 1283
= 47512 47513
spec 85 142 21101
spec 47514 261 47515
* 1428 261
* 1933 673
= 47518 20373
refl 47517
law 47520
subst 47519 1428 4518 24912 47521
= 1 47518
spec 44842 1 44843
spec 37055 261 47524
subst 47523 47517 47508 47525 47521
subst 47510 47517 47511 47522 47526
subst 47510 47511 46924 47516 47527
* 261 14652
= 47529 1283
refl 43555
law 47531
subst 47530 1283 24079 24089 47532
* 22347 1
* 261 1554
= 47534 47535
spec 44842 261 44843
spec 47536 1 47537
subst 47507 43555 47508 47533 47538
subst 47507 47508 46924 47528 47539
refl 47496
law 47541
subst 47506 43554 46924 47540 47542
subst 47499 47500 47045 47505 47543
* 47041 1
+ 47534 1554
= 47545 47546
* 47185 1
* 22353 1
+ 47549 59
= 47548 47550
all 47551
spec 80 37732 5748
spec 47552 261 47553
spec 47547 1 47554
subst 47495 47496 47045 47544 47555
refl 47492
law 47557
subst 47494 47487 47045 47556 47558
+ 1 47489
= 47490 47560
refl 47488
law 47562
subst 47561 55 1 24939 47563
subst 47491 47492 47046 47559 47564
* 47042 1
+ 55 47545
= 47566 47567
spec 6012 47038 6013
spec 47568 1 47569
subst 47486 47488 47046 47565 47570
= 46916 64
subst 47572 32607 47039 47243 46919
subst 47483 47484 47046 47571 47573
refl 47480
law 47575
subst 47482 46695 47046 47574 47576
+ 1 46916
= 46922 47578
= 46913 1
= 46913 18885
= 46912 1
= 46912 70
refl 46909
law 47584
subst 47583 32607 47039 47243 47585
subst 47582 47072 46935 47115 47586
refl 46910
law 47588
subst 47581 46909 46935 47587 47589
subst 47580 46962 46928 46995 47590
+ 46910 46695
refl 47592
law 47593
subst 47579 46910 46928 47591 47594
subst 46923 47480 47258 47577 47595
subst 46923 47258 46931 47479 47596
subst 46923 46931 46903 47257 47597
subst 46915 46695 17 46921 47598
subst 46908 46910 673 46911 47599
mp 46904 46905 47600
intro 47601
mp 46901 5748 47602
intro 47603
gen 47604
mp 46896 5748 47605
intro 47606
dne 47607
mp 46893 5748 47608
intro 47609
gen 47610
mp 353 46889 47611
intro 47612
dne 47613
mp 640 46883 47614
intro 47615
intro 47616
intro 47617
gen 47618
gen 47619
gen 47620
gen 47621
gen 47622
mp 650 46876 47623
intro 47624
* 753 2060
+ 127 47626
= 47627 1
* 17 31082
* 1 47629
+ 17 2187
+ 5 47631
+ 47630 47632
+ 37010 47633
+ 21095 47634
+ 64 47635
* 5 2060
+ 47637 127
* 47638 259
+ 47639 17
= 1 47640
= 47640 1
+ 47630 47631
+ 37010 47643
+ 21095 47644
+ 64 47645
+ 47646 5
* 5 2182
* 127 31124
* 5 47649
+ 127 13734
+ 47650 47651
+ 37012 47652
+ 47648 47653
+ 13012 47654
+ 47655 17
= 47656 1
+ 47645 5
+ 64 47658
+ 47654 17
+ 13012 47660
= 47661 14991
= 47660 1
+ 47644 5
+ 21095 47664
+ 47653 17
+ 47648 47666
+ 47648 1
= 47667 47668
= 47666 1
+ 47643 5
+ 37010 47671
+ 47652 17
+ 37012 47673
+ 37012 1
= 47674 47675
= 47673 1
+ 47631 5
+ 47630 47678
+ 47651 17
+ 47650 47680
+ 47650 1
= 47681 47682
= 47680 1
+ 5 2187
+ 17 47685
+ 127 25
+ 17 128
= 47687 47688
spec 19580 5 19581
spec 47689 2187 47690
+ 2187 5
+ 17 47692
+ 13734 17
+ 127 47694
= 47695 128
+ 13734 1
+ 1 13734
= 47697 47698
spec 15 2187 5748
spec 47699 5 47700
refl 47693
law 47702
subst 47696 47692 47685 47701 47703
+ 47651 1
+ 127 47697
= 47705 47706
spec 19630 2187 19631
spec 47707 5 47708
subst 47684 47693 47686 47704 47709
subst 47684 47686 47632 47691 47710
refl 47679
law 47712
subst 47683 47678 47632 47711 47713
+ 47652 1
+ 47650 47705
= 47715 47716
* 142 31210
* 17 47718
+ 47719 5
+ 47720 1
+ 47719 8
= 47721 47722
all 47723
spec 23 47630 5748
spec 47724 47631 47725
spec 47717 5 47726
subst 47677 47679 47633 47714 47727
refl 47672
law 47729
subst 47676 47671 47633 47728 47730
+ 47653 1
+ 37012 47715
= 47732 47733
* 17 37732
+ 47735 5
+ 47736 1
+ 47735 8
= 47737 47738
all 47739
spec 23 37010 5748
spec 47740 47643 47741
spec 47734 5 47742
subst 47670 47672 47634 47731 47743
refl 47665
law 47745
subst 47669 47664 47634 47744 47746
+ 47654 1
+ 47648 47732
= 47748 47749
* 17 884
+ 47751 5
+ 47752 1
+ 47751 8
= 47753 47754
all 47755
spec 23 21095 5748
spec 47756 47644 47757
spec 47750 5 47758
subst 47663 47665 47635 47747 47759
refl 47659
law 47761
subst 47662 47658 47635 47760 47762
+ 47655 1
+ 13012 47748
= 47764 47765
+ 47692 1
+ 2187 8
= 47767 47768
all 47769
spec 23 64 5748
spec 47770 47645 47771
spec 47766 5 47772
subst 47657 47659 47636 47763 47773
= 47640 42
= 47639 1
+ 37010 17
+ 64 47777
* 47778 18863
+ 37012 127
+ 13012 47780
* 47781 18825
= 47782 1
+ 64 21095
+ 47784 47644
+ 13012 47648
+ 47786 1
+ 13012 47668
= 47787 47788
spec 47770 21095 47771
spec 47789 47644 47790
* 64 18863
* 47777 18863
+ 47792 47793
* 13012 18825
* 47780 18825
+ 47795 47796
= 47797 1
+ 47784 47793
+ 47786 47796
= 47800 47787
= 47796 1
+ 37010 47630
+ 47803 47631
+ 37012 47650
+ 47805 1
+ 37012 47682
= 47806 47807
spec 47740 47630 47741
spec 47808 47631 47809
* 37010 18863
* 17 18863
+ 47811 47812
* 37012 18825
* 127 18825
+ 47814 47815
= 47816 1
+ 47803 47812
+ 47805 47815
= 47819 47806
= 47815 1
+ 15092 2187
+ 15094 13734
= 47823 47698
refl 47822
law 47825
subst 47824 15092 17 15103 47826
spec 15110 127 15116
subst 47821 47822 47631 47827 47828
refl 47818
law 47830
subst 47820 47812 47631 47829 47831
+ 1 47815
= 47816 47833
= 47814 1
* 37010 51
* 37010 127
+ 47836 47837
* 37012 51
* 37012 142
+ 47839 47840
= 47841 1
+ 37010 47837
+ 37012 47840
= 47844 47675
= 47840 1
* 2187 127
* 1 47847
* 13734 142
* 5 47849
= 47850 59
spec 13764 127 13765
refl 47848
law 47853
subst 47851 47847 47629 47852 47854
* 37012 1
* 5 13762
= 47856 47857
spec 85 2187 21101
spec 47858 127 47859
subst 47846 47848 47630 47855 47860
refl 47843
law 47862
subst 47845 47837 47630 47861 47863
+ 1 47840
= 47841 47865
spec 53 37010 5748
refl 47838
law 47868
subst 47866 47836 37010 47867 47869
subst 47842 47843 47803 47864 47870
* 37012 246
+ 47839 47856
= 47872 47873
* 47735 8
* 47735 5
* 47735 1
+ 47876 47877
= 47875 47878
all 47879
spec 74 37010 5748
spec 47880 51 47881
spec 47874 127 47882
subst 47835 47838 47803 47871 47883
refl 47813
law 47885
subst 47834 47811 47803 47884 47886
subst 47817 47818 47804 47832 47887
* 47780 1
+ 47856 450
= 47889 47890
* 47736 1
+ 47877 59
= 47892 47893
all 47894
spec 80 37010 5748
spec 47895 17 47896
spec 47891 18863 47897
subst 47802 47813 47804 47888 47898
subst 47802 47804 47644 47810 47899
refl 47799
law 47901
subst 47801 47793 47644 47900 47902
+ 1 47796
= 47797 47904
= 47795 1
* 64 51
+ 47907 20946
* 13012 51
+ 47909 21086
= 47910 1
+ 64 20946
+ 13012 21086
= 47913 14991
refl 47912
law 47915
subst 47914 20946 21095 21103 47916
+ 1 21086
= 47910 47918
spec 53 64 5748
refl 47908
law 47921
subst 47919 47907 64 47920 47922
subst 47911 47912 47784 47917 47923
* 13012 246
+ 47909 21098
= 47925 47926
* 2187 8
+ 13733 13708
= 47928 47929
all 47930
spec 74 64 5748
spec 47931 51 47932
spec 47927 127 47933
subst 47906 47908 47784 47924 47934
refl 47794
law 47936
subst 47905 47792 47784 47935 47937
subst 47798 47799 47785 47903 47938
* 47781 1
+ 21098 47889
= 47940 47941
* 47692 1
+ 13708 59
= 47943 47944
all 47945
spec 80 64 5748
spec 47946 47777 47947
spec 47942 18863 47948
subst 47783 47794 47785 47939 47949
subst 47783 47785 47646 47791 47950
* 47778 282
* 47781 259
= 47953 47940
refl 47952
law 47955
subst 47954 282 18863 41912 47956
* 1 259
= 47639 47958
= 47638 1
+ 64 37010
+ 47961 17
+ 13012 37012
+ 47963 1
+ 13012 47675
= 47964 47965
spec 47770 37010 47771
spec 47966 17 47967
= 47638 4652
= 47637 1
* 1 47685
* 5 25
+ 13012 59
= 47972 47973
spec 73 5 25010
spec 47974 2187 47975
= 47637 59
= 2060 1
= 2060 42
refl 619
law 47980
subst 47979 529 2187 13770 47981
subst 47978 47692 47685 47701 47982
refl 622
law 47984
subst 47977 619 47685 47983 47985
subst 47970 47971 47961 47976 47986
refl 623
law 47988
subst 47969 622 47961 47987 47989
subst 47960 47962 47778 47968 47990
refl 624
law 47992
subst 47959 623 47778 47991 47993
subst 47776 47952 47779 47957 47994
subst 47776 47779 47646 47951 47995
refl 625
law 47997
subst 47775 624 47646 47996 47998
subst 47642 47647 47636 47774 47999
subst 47641 625 47636 48000 47998
+ 47630 47685
+ 37010 48002
+ 21095 48003
+ 64 48004
+ 17 48005
+ 17 13734
+ 47650 48007
+ 37012 48008
+ 47648 48009
+ 13012 48010
+ 127 48011
= 48012 1
+ 17 48004
+ 64 48014
+ 127 48010
+ 13012 48016
= 48017 14991
= 48016 1
+ 17 48003
+ 21095 48020
+ 127 48009
+ 47648 48022
= 48023 47668
= 48022 1
+ 17 48002
+ 37010 48026
+ 127 48008
+ 37012 48028
= 48029 47675
= 48028 1
+ 47630 47686
+ 127 48007
+ 47650 48033
= 48034 47682
refl 48032
law 48036
subst 48035 47686 47632 47691 48037
+ 127 47682
+ 47650 128
= 48039 48040
spec 19580 47630 19581
spec 48041 47685 48042
subst 48031 48032 47633 48038 48043
refl 48027
law 48045
subst 48030 48026 47633 48044 48046
+ 127 47675
+ 37012 128
= 48048 48049
spec 19580 37010 19581
spec 48050 48002 48051
subst 48025 48027 47634 48047 48052
refl 48021
law 48054
subst 48024 48020 47634 48053 48055
+ 127 47668
+ 47648 128
= 48057 48058
spec 19580 21095 19581
spec 48059 48003 48060
subst 48019 48021 47635 48056 48061
refl 48015
law 48063
subst 48018 48014 47635 48062 48064
+ 127 14991
+ 13012 128
= 48066 48067
spec 19580 64 19581
spec 48068 48004 48069
subst 48013 48015 47636 48065 48070
= 47627 128
= 47626 1
+ 1 1058
+ 51 48074
* 48075 47685
+ 5 21089
+ 51 48077
* 48078 48007
= 48079 1
+ 21095 47803
+ 64 48081
+ 47685 48082
+ 47648 47805
+ 13012 48084
+ 48007 48085
= 48086 1
+ 47630 2187
+ 37010 48088
+ 21095 48089
+ 64 48090
+ 5 48091
+ 47650 13734
+ 37012 48093
+ 47648 48094
+ 13012 48095
+ 17 48096
= 48097 1
+ 5 48090
+ 64 48099
+ 17 48095
+ 13012 48101
= 48102 14991
= 48101 1
+ 5 48089
+ 21095 48105
+ 17 48094
+ 47648 48107
= 48108 47668
= 48107 1
+ 5 48088
+ 37010 48111
+ 17 48093
+ 37012 48113
= 48114 47675
+ 17 47682
+ 47650 25
= 48116 48117
spec 17495 47630 17496
spec 48118 2187 48119
refl 48112
law 48121
subst 48115 48111 48002 48120 48122
+ 17 47675
+ 37012 25
= 48124 48125
spec 17495 37010 17496
spec 48126 48088 48127
subst 48110 48112 48003 48123 48128
refl 48106
law 48130
subst 48109 48105 48003 48129 48131
+ 17 47668
+ 47648 25
= 48133 48134
spec 17495 21095 17496
spec 48135 48089 48136
subst 48104 48106 48004 48132 48137
refl 48100
law 48139
subst 48103 48099 48004 48138 48140
+ 17 14991
+ 13012 25
= 48142 48143
spec 17495 64 17496
spec 48144 48090 48145
subst 48098 48100 48005 48141 48146
+ 2187 48082
+ 5 48148
+ 13734 48085
+ 17 48150
= 48151 25
= 48150 1
+ 2187 48081
+ 64 48154
+ 13734 48084
+ 13012 48156
= 48157 14991
= 48156 1
+ 2187 47803
+ 21095 48160
+ 13734 47805
+ 47648 48162
= 48163 47668
= 48162 1
+ 2187 47630
+ 37010 48166
+ 13734 47650
+ 37012 48168
= 48169 47675
spec 47699 47630 47700
refl 48167
law 48172
subst 48170 48166 48088 48171 48173
+ 13734 47675
+ 37012 47697
= 48175 48176
+ 37732 8
+ 37732 1
+ 5 48179
= 48178 48180
all 48181
spec 34 2187 5748
spec 48182 37010 48183
spec 48177 47630 48184
subst 48165 48167 48089 48174 48185
refl 48161
law 48187
subst 48164 48160 48089 48186 48188
+ 13734 47668
+ 47648 47697
= 48190 48191
spec 48182 21095 48183
spec 48192 47803 48193
subst 48159 48161 48090 48189 48194
refl 48155
law 48196
subst 48158 48154 48090 48195 48197
+ 13734 14991
+ 13012 47697
= 48199 48200
spec 48182 64 48183
spec 48201 48081 48202
subst 48153 48155 48091 48198 48203
refl 48149
law 48205
subst 48152 48148 48091 48204 48206
+ 48007 1
+ 17 47697
= 48208 48209
spec 9574 2187 9575
spec 48210 48082 48211
subst 48087 48149 48092 48207 48212
subst 48087 48092 48005 48147 48213
* 51 47685
* 48074 47685
+ 48215 48216
* 51 48007
* 48077 48007
+ 48218 48219
= 48220 1
+ 47685 48216
+ 48007 48219
= 48223 48208
= 48219 1
+ 21095 47630
+ 47961 48226
+ 47648 47650
+ 47963 48228
= 48229 1
+ 37010 48226
+ 64 48231
+ 37012 48228
+ 13012 48233
= 48234 14991
+ 37012 47668
+ 47648 47675
= 48236 48237
+ 47735 1
+ 5 48239
= 47738 48240
all 48241
spec 34 37010 5748
spec 48242 21095 48243
spec 48238 47630 48244
refl 48232
law 48246
subst 48235 48231 48081 48245 48247
spec 47966 48226 47967
subst 48230 48232 48082 48248 48249
* 1058 47685
+ 47971 48251
* 5 48007
* 21089 48007
+ 48253 48254
= 48255 1
+ 47961 48251
+ 47963 48254
= 48258 47964
= 48254 1
* 1058 5
* 1058 2187
+ 48261 48262
* 21089 17
* 21089 13734
+ 48264 48265
= 48266 1
+ 21095 48262
+ 47648 48265
= 48269 47668
= 48265 1
* 127 2187
* 1 48272
* 142 13734
* 5 48274
= 48275 59
= 48274 1
* 529 127
* 2059 142
= 48279 4518
refl 48278
law 48281
subst 48280 529 2187 13770 48282
= 1 48279
* 142 450
= 37920 48285
spec 37056 17 37057
spec 48286 127 48287
subst 48284 48278 48272 48288 48282
subst 48277 48278 47847 48283 48289
subst 48277 47847 47629 47852 48290
refl 48273
law 48292
subst 48276 48272 47629 48291 48293
spec 37043 2187 37044
subst 48271 48273 47630 48294 48295
refl 48268
law 48297
subst 48270 48262 47630 48296 48298
+ 1 48265
= 48266 48300
= 48264 1
* 5 161
= 48303 59
refl 36109
law 48305
subst 48304 163 13737 13758 48306
spec 37043 5 37044
subst 48302 36109 21095 48307 48308
refl 48263
law 48310
subst 48301 48261 21095 48309 48311
subst 48267 48268 48226 48299 48312
* 21089 25
+ 48264 37041
= 48314 48315
* 2177 8
* 2177 5
* 2177 1
+ 48318 48319
= 48317 48320
all 48321
spec 74 1058 5748
spec 48322 5 48323
spec 48316 2187 48324
subst 48260 48263 48226 48313 48325
refl 48257
law 48327
subst 48259 48251 48226 48326 48328
+ 1 48254
= 48255 48330
refl 48252
law 48332
subst 48331 47971 47961 47976 48333
subst 48256 48257 48227 48329 48334
* 48077 1
+ 59 37041
= 48336 48337
spec 79 1058 47153
spec 48338 47685 48339
subst 48225 48252 48227 48335 48340
subst 48225 48227 48082 48250 48341
refl 48222
law 48343
subst 48224 48216 48082 48342 48344
+ 1 48219
= 48220 48346
= 48218 1
* 51 2187
+ 379 48349
* 51 13734
+ 26322 48351
= 48352 1
+ 5 48349
+ 17 48351
= 48355 25
spec 56 2187 5748
refl 48354
law 48358
subst 48356 48349 2187 48357 48359
+ 1 48351
= 48352 48361
refl 48350
law 48363
subst 48362 379 5 28410 48364
subst 48353 48354 47685 48360 48365
* 51 25
+ 26322 55
= 48367 48368
spec 7019 5 7020
spec 48369 2187 48370
subst 48348 48350 47685 48366 48371
refl 48217
law 48373
subst 48347 48215 47685 48372 48374
subst 48221 48222 48083 48345 48375
* 48078 1
+ 55 48336
= 48377 48378
spec 6012 48074 6013
spec 48379 47685 48380
subst 48080 48217 48083 48376 48381
subst 48080 48083 48005 48214 48382
* 48075 619
* 48078 2060
= 48385 48377
refl 48384
law 48387
subst 48386 619 47685 47983 48388
* 1 2060
= 47626 48390
= 753 1
+ 48074 51
+ 48077 51
= 48394 1
+ 51 1058
+ 1 48396
spec 17481 1058 17483
+ 1058 51
+ 1 48399
+ 21089 51
+ 5 48401
= 48402 8
+ 21089 1
+ 1 21089
= 48404 48405
spec 15 1058 5748
spec 48406 51 48407
refl 48400
law 48409
subst 48403 48399 48396 48408 48410
+ 48077 1
+ 5 48404
= 48412 48413
spec 22 1058 17504
spec 48414 51 48415
subst 48395 48400 48397 48411 48416
subst 48395 48397 48075 48398 48417
s 48074
= 1 48394
+ 48074 0
s 48421
+ 48077 0
s 48423
= 48424 208
add0 48074
law 48426
refl 48422
law 48428
subst 48425 48421 48074 48427 48429
addS 48074 0
law 48431
subst 48395 48422 48419 48430 48432
refl 48393
law 48434
subst 48420 48393 48419 48433 48435
= 753 208
= 267 1
* 18825 5
= 48439 1
+ 379 1965
= 48441 1
+ 1 450
+ 5 1965
= 48444 8
refl 48443
law 48446
subst 48445 450 1058 37049 48447
+ 1 1965
= 48441 48449
refl 19510
law 48451
subst 48450 55 1 24939 48452
subst 48442 48443 48074 48448 48453
spec 41895 1 41896
subst 48440 19510 48074 48454 48455
= 267 64
refl 287
law 48458
subst 48457 282 18863 41912 48459
subst 48438 19509 48074 48456 48460
refl 618
law 48462
subst 48437 287 48074 48461 48463
subst 48392 48419 48393 48436 48464
subst 48392 48393 48075 48418 48465
refl 620
law 48467
subst 48391 618 48075 48466 48468
subst 48073 48384 48076 48389 48469
subst 48073 48076 48005 48383 48470
refl 621
law 48472
subst 48072 620 48005 48471 48473
subst 47628 48006 47636 48071 48474
subst 47628 47636 625 48001 48475
gen 48476
gen 48477
gen 48478
gen 48479
mp 630 47625 48480
intro 48481
imp 599 46512
all 48483
imp 48484 89
all 48485
imp 48486 89
imp 219 48487
all 48488
spec 48488 1 5748
mp 107 48490 31543
intro 48491
imp 299 46512
all 48493
imp 48494 89
all 48495
imp 48496 89
imp 255 48497
imp 48488 48498
all 48499
imp 28347 608
all 48501
imp 48502 89
all 48503
imp 48504 89
imp 112 48505
ind 48488
s 38789
* 48508 1
* 315 0
s 48510
= 48509 48511
imp 48512 89
all 48513
imp 48514 89
imp 28347 48515
all 48516
spec 48503 0 5748
mp 48517 48518 28362
intro 48519
intro 48520
mp 48506 48507 48521
spec 46454 5 46455
mp 117 48523 46457
mp 255 48524 5748
mp 219 5748 48525
* 34508 17
s 48527
= 46522 48528
imp 48529 89
all 48530
imp 48531 89
imp 38090 48532
all 48533
imp 48534 89
all 48535
imp 48536 89
* 560 5
= 48538 46696
imp 48539 89
all 48540
imp 48541 89
imp 48542 89
all 48543
* 675 5
= 48545 46708
imp 48546 89
all 48547
imp 48548 89
imp 48549 89
all 48550
imp 48551 89
imp 2027 48552
imp 14776 48553
imp 45964 48554
imp 10624 48555
imp 38784 2546
imp 441 48557
all 48558
* 772 5
s 46734
= 48560 48561
imp 48562 89
all 48563
imp 48564 89
imp 48565 89
all 48566
imp 48567 89
imp 255 48568
imp 6206 48569
imp 48559 48570
imp 11087 48571
all 48572
imp 544 2265
imp 441 48574
all 48575
* 805 5
* 32425 1
s 48578
= 48577 48579
imp 48580 89
all 48581
imp 48582 89
imp 48583 89
all 48584
imp 48585 89
imp 255 48586
imp 555 48587
imp 48576 48588
imp 14061 48589
all 48590
all 48591
spec 576 127 5748
spec 48592 17 48593
spec 48573 17 48594
spec 48556 5 48595
mp 540 48596 5748
mp 551 48597 5748
mp 14772 48598 14810
mp 827 48599 5748
* 34523 17
s 48601
= 46844 48602
imp 48603 89
all 48604
imp 48605 89
imp 40818 48606
all 48607
imp 48608 89
all 48609
imp 48610 89
= 7 876
imp 48612 89
all 48613
imp 48614 89
* 46211 1
* 46242 17
s 48617
= 48616 48618
imp 48619 89
all 48620
imp 48621 89
imp 48615 48622
all 48623
imp 48624 89
all 48625
imp 48626 89
* 142 48602
+ 48628 17
* 34523 48629
s 48630
= 46844 48631
imp 48632 89
all 48633
imp 48634 89
imp 40818 48635
all 48636
* 17 46696
+ 48638 1
spec 48625 48639 5748
* 805 1
= 48641 5
imp 48642 89
all 48643
imp 48644 89
s 46916
* 46576 48646
* 127 48646
+ 48648 5
* 34508 48649
s 48650
= 1 48631
* 34523 1
s 48653
* 142 48654
+ 48655 1
* 34523 48656
s 48657
* 46818 48654
= 48658 48659
* 46242 1
s 48661
* 5 48662
+ 48663 1
* 46242 48664
s 48665
* 46242 5
s 48667
* 48668 48662
= 48666 48669
all 48670
spec 587 34508 5748
spec 48671 127 48672
spec 48660 5 48673
refl 48651
law 48675
subst 48652 48651 48647 48674 48676
imp 2620 89
* 46818 48602
= 46844 48679
imp 48680 89
all 48681
imp 48682 89
* 46242 261
s 48684
= 48641 48685
imp 48686 89
all 48687
imp 48688 89
* 48685 5
= 48641 48690
imp 48691 89
all 48692
imp 48693 89
imp 48689 48694
= 46778 17
imp 48696 89
all 48697
imp 48698 89
= 46778 69
imp 48700 89
all 48701
imp 48702 89
imp 48699 48703
all 48704
* 208 673
s 48706
spec 461 48707 5748
spec 48705 46576 48708
spec 48695 48646 48709
= 48616 48685
imp 48711 89
all 48712
imp 48713 89
imp 13793 48714
spec 48715 1 5748
spec 224 142 31990
spec 463 142 38091
mp 40818 48718 5748
mp 7274 48717 48719
mp 48678 48720 5748
mp 2068 48716 48721
mp 46848 48710 48722
mp 48683 5748 48723
intro 48724
* 46242 127
s 48726
* 48685 48727
= 48616 48728
imp 48729 89
all 48730
imp 48731 89
subst 2585 1 142 5748 6191
* 876 777
s 48734
* 48735 1
= 48736 5
imp 48737 89
all 48738
imp 48739 89
* 48646 46576
= 1 48679
* 46818 1
* 1 46818
= 48743 48744
spec 66 46576 5748
spec 48745 48646 48746
refl 48647
law 48748
subst 48742 48647 48741 48747 48749
* 45365 1
= 48751 48602
imp 48752 89
all 48753
imp 48754 89
= 48736 48727
imp 48756 89
all 48757
imp 48758 89
* 48727 5
= 48736 48760
imp 48761 89
all 48762
imp 48763 89
imp 48759 48764
* 1296 810
s 48766
* 48767 1
= 48768 17
imp 48769 89
all 48770
imp 48771 89
= 48768 69
imp 48773 89
all 48774
imp 48775 89
imp 48772 48776
all 48777
spec 461 45336 5748
spec 48778 48646 48779
spec 48765 46576 48780
* 45336 17
= 48782 48646
spec 48753 17 5748
mp 48783 48784 5748
intro 48785
mp 48755 48781 48786
subst 48740 48741 48647 48750 48787
subst 48732 142 1 48733 48788
mp 48683 5748 48789
intro 48790
mp 48678 48725 48791
intro 48792
dne 48793
subst 48645 48647 48651 48677 48794
intro 48795
gen 48796
mp 48637 48640 48797
intro 48798
mp 48627 5748 48799
intro 48800
gen 48801
mp 48541 5748 48802
intro 48803
dne 48804
mp 48611 5748 48805
intro 48806
gen 48807
mp 48544 48600 48808
intro 48809
dne 48810
mp 48537 5748 48811
intro 48812
gen 48813
mp 48486 48526 48814
intro 48815
dne 48816
intro 48817
intro 48818
gen 48819
mp 48500 48522 48820
mp 48489 48492 48821
intro 48822
intro 48823
gen 48824
gen 48825
mp 617 48482 48826
intro 48827
* 17 2905
+ 48829 5
* 127 48830
s 48831
= 48832 1
* 5 3118
* 1 48834
+ 1379 13012
+ 48835 48836
+ 51 48837
s 529
* 48839 2905
= 1 48840
= 48840 1
+ 51 13012
+ 51 1379
* 48843 48844
+ 51 2187
* 48846 41735
= 48847 1
+ 48835 13012
+ 48844 48849
* 5 47629
+ 48851 2187
+ 41735 48852
= 48853 1
+ 1379 48849
+ 51 48855
+ 13737 48852
+ 51 48857
= 48858 246
+ 48851 1
+ 13737 48860
+ 48851 24908
= 48861 48862
+ 2182 8
+ 5 41739
= 48864 48865
all 48866
spec 34 1379 5748
spec 48867 48835 48868
spec 48863 13012 48869
refl 48856
law 48871
subst 48859 48855 48837 48870 48872
+ 41735 1
+ 51 24908
= 48874 48875
spec 6974 1379 6975
spec 48876 48849 48877
subst 48854 48856 48838 48873 48878
* 51 48844
* 13012 48844
+ 48880 48881
* 51 41735
* 2187 41735
+ 48883 48884
= 48885 1
+ 48844 48881
+ 41735 48884
= 48888 48874
= 48884 1
+ 13012 48835
spec 14994 48835 14995
* 13012 1379
+ 47909 48893
* 2187 51
* 2187 13737
+ 48895 48896
= 48897 1
+ 13012 48893
+ 2187 48896
= 48900 14992
= 48896 1
* 1 3118
* 5 48903
* 5 31082
* 17 48905
= 48906 1
* 64 3118
spec 21100 3118 21102
* 59 3118
* 69 31082
* 1 31082
= 48911 48912
refl 48910
law 48914
subst 48913 59 64 21109 48915
= 1 48911
spec 84 3118 21114
subst 48917 48910 48904 48918 48915
subst 48907 48910 48908 48916 48919
subst 48907 48908 48835 48909 48920
* 17 1379
* 5 48922
* 127 13737
* 17 48924
= 48925 70
= 48924 1
* 1379 17
spec 37946 17 37947
* 70 17
* 163 127
= 48931 1058
refl 48930
law 48933
subst 48932 70 1379 24918 48934
= 1 48931
spec 13713 17 37956
subst 48936 48930 48922 48937 48934
subst 48927 48930 48928 48935 48938
subst 48927 48928 48903 48929 48939
refl 48923
law 48941
subst 48926 48922 48903 48940 48942
spec 13710 1379 13716
subst 48902 48923 48904 48943 48944
subst 48902 48904 48835 48921 48945
refl 48899
law 48947
subst 48901 48893 48835 48946 48948
+ 1 48896
= 48897 48950
spec 53 13012 5748
refl 48894
law 48953
subst 48951 47909 13012 48952 48954
subst 48898 48899 48891 48949 48955
* 2187 246
+ 48895 13708
= 48957 48958
* 13734 8
+ 37938 13762
= 48960 48961
all 48962
spec 74 13012 5748
spec 48963 51 48964
spec 48959 1379 48965
subst 48890 48894 48891 48956 48966
subst 48890 48891 48849 48892 48967
refl 48887
law 48969
subst 48889 48881 48849 48968 48970
+ 1 48884
= 48885 48972
= 48883 1
* 51 1379
+ 3030 48975
* 51 13737
+ 3030 48977
= 48978 1
+ 51 48975
+ 51 48977
= 48981 246
spec 56 1379 5748
refl 48980
law 48984
subst 48982 48975 1379 48983 48985
+ 1 48977
= 48978 48987
refl 48976
law 48989
subst 48988 3030 51 7003 48990
subst 48979 48980 48844 48986 48991
spec 7015 1379 7021
subst 48974 48976 48844 48992 48993
refl 48882
law 48995
subst 48973 48880 48844 48994 48996
subst 48886 48887 48850 48971 48997
* 48846 1
+ 55 13708
= 48999 49000
spec 6012 13012 6013
spec 49001 48844 49002
subst 48848 48882 48850 48998 49003
subst 48848 48850 48838 48879 49004
* 48843 578
* 48846 2905
= 49007 48999
= 2905 1
+ 1379 51
+ 1 13737
= 24908 49011
spec 15 1379 5748
spec 49012 51 49013
s 1379
= 1 41738
= 41738 1
+ 1379 0
s 49018
= 41755 208
add0 1379
law 49021
refl 49019
law 49023
subst 49020 49018 1379 49022 49024
addS 1379 0
law 49026
subst 49017 49019 49015 49025 49027
refl 49010
law 49029
subst 49016 49010 49015 49028 49030
= 2905 208
refl 578
law 49033
subst 49032 70 1379 24918 49034
subst 49009 49015 49010 49031 49035
subst 49009 49010 48844 49014 49036
refl 49006
law 49038
subst 49008 578 48844 49037 49039
* 1 2905
= 48840 49041
= 48839 1
+ 13012 51
spec 14994 51 14995
s 13012
+ 2187 51
= 1 49047
= 49047 1
+ 13012 0
s 49050
s 21461
= 49052 208
add0 13012
law 49054
refl 49051
law 49056
subst 49053 49050 13012 49055 49057
addS 13012 0
law 49059
subst 49049 49051 49046 49058 49060
refl 49044
law 49062
subst 49048 49044 49046 49061 49063
= 48839 208
refl 583
law 49066
subst 49065 69 13012 13724 49067
subst 49043 49046 49044 49064 49068
subst 49043 49044 48843 49045 49069
refl 584
law 49071
subst 49042 583 48843 49070 49072
subst 48842 49006 48845 49040 49073
subst 48842 48845 48838 49005 49074
subst 48841 584 48838 49075 49072
+ 48837 51
+ 13737 2187
+ 48851 49078
+ 49079 51
= 49080 1
+ 51 48836
+ 48835 49082
+ 48851 246
+ 51 48860
= 49084 49085
* 17 47649
+ 49087 8
+ 49087 1
+ 5 49089
= 49088 49090
all 49091
spec 34 48835 5748
spec 49092 51 49093
spec 49086 48836 49094
+ 48836 51
+ 48835 49096
+ 49078 51
+ 48851 49098
= 49099 48860
= 49098 1
+ 1379 48843
+ 13737 246
= 49103 48875
spec 48867 51 48868
spec 49104 13012 49105
+ 1379 49044
+ 13737 49047
= 49108 24908
refl 49107
law 49110
subst 49109 49044 48843 49045 49111
+ 49078 1
+ 13737 14992
= 49113 49114
+ 2182 5
+ 49116 1
= 49117 48864
all 49118
spec 23 1379 5748
spec 49119 13012 49120
spec 49115 51 49121
subst 49101 49107 49102 49112 49122
subst 49101 49102 49082 49106 49123
refl 49097
law 49125
subst 49100 49096 49082 49124 49126
+ 49079 1
+ 48851 49113
= 49128 49129
+ 49087 5
+ 49131 1
= 49132 49088
all 49133
spec 23 48835 5748
spec 49134 48836 49135
spec 49130 51 49136
subst 49081 49097 49083 49127 49137
subst 49081 49083 48838 49095 49138
s 48837
= 1 49080
+ 48837 0
s 49142
+ 49079 0
s 49144
= 49145 208
add0 48837
law 49147
refl 49143
law 49149
subst 49146 49142 48837 49148 49150
addS 48837 0
law 49152
subst 49081 49143 49140 49151 49153
refl 49077
law 49155
subst 49141 49077 49140 49154 49156
= 48832 208
= 48831 1
* 1 13012
+ 49160 5
+ 1 49161
* 17 49162
+ 13705 17
+ 5 49164
* 127 49165
= 49166 1
* 17 49161
+ 70 49168
* 127 49164
+ 163 49170
= 49171 1
+ 1379 49168
+ 13737 49170
= 49174 24908
= 49170 1
* 17 49160
+ 49177 69
* 127 13705
+ 49179 529
= 49180 1
+ 48835 69
+ 48851 529
= 49183 48860
refl 49182
law 49185
subst 49184 69 13012 13724 49186
= 49180 15101
= 49179 1
* 17 13012
* 1 49190
* 5 48272
= 49192 59
= 48272 1
* 13012 17
spec 13710 17 13716
* 69 17
= 48278 1058
refl 49197
law 49199
subst 49198 69 13012 13724 49200
= 1 48278
spec 13742 17 13748
subst 49202 49197 49190 49203 49200
subst 49194 49197 49195 49201 49204
subst 49194 49195 48834 49196 49205
refl 49191
law 49207
subst 49193 49190 48834 49206 49208
* 1379 13012
spec 37946 13012 37947
* 70 13012
* 163 2187
= 49213 37010
refl 49212
law 49215
subst 49214 70 1379 24918 49216
= 1 49213
spec 13713 13012 37956
subst 49218 49212 49177 49219 49216
subst 49189 49212 49210 49217 49220
subst 49189 49210 49191 49211 49221
subst 49189 49191 48835 49209 49222
refl 49178
law 49224
subst 49188 49177 48835 49223 49225
subst 49181 49182 48849 49187 49226
+ 13705 1
* 127 49228
+ 49179 450
= 49229 49230
spec 15114 49160 15115
spec 49231 5 49232
subst 49176 49178 48849 49227 49233
refl 49173
law 49235
subst 49175 49168 48849 49234 49236
+ 1 49170
= 49171 49238
refl 49169
law 49240
subst 49239 70 1379 24918 49241
subst 49172 49173 48855 49237 49242
spec 15114 1 15115
spec 47096 49161 49244
subst 49167 49169 48855 49243 49245
subst 49167 48855 48837 48870 49246
= 48831 450
= 48830 1
+ 49161 1
+ 49164 5
= 49251 1
+ 49160 13
+ 13705 8
+ 5 49228
= 49254 49255
* 17 13734
+ 49257 8
+ 49257 1
+ 5 49259
= 49258 49260
all 49261
spec 34 49160 5748
spec 49262 1 49263
spec 49256 5 49264
+ 49160 8
+ 13705 18
= 49267 49228
refl 49266
law 49269
subst 49268 8 13 17539 49270
+ 49164 1
+ 13705 25
= 49272 49273
+ 49257 5
+ 49275 1
= 49276 49258
all 49277
spec 23 49160 5748
spec 49278 5 49279
spec 49274 1 49280
subst 49252 49266 49253 49271 49281
subst 49252 49253 49162 49265 49282
= 48830 13
= 48829 1
* 5 48844
* 17 41735
= 49287 1
+ 5 49160
spec 15123 49160 15124
* 5 1379
+ 25000 49291
+ 15092 13738
= 49293 1
+ 5 49291
+ 17 13738
= 49296 25
= 13738 1
* 64 17
spec 21100 17 21102
* 59 17
= 13009 1058
refl 49301
law 49303
subst 49302 59 64 21109 49304
= 1 13009
spec 84 17 21114
subst 49306 49301 49291 49307 49304
subst 49298 49301 49299 49305 49308
subst 49298 49299 49160 49300 49309
refl 49295
law 49311
subst 49297 49291 49160 49310 49312
+ 1 13738
= 49293 49314
refl 49292
law 49316
subst 49315 25000 5 31068 49317
subst 49294 49295 49289 49313 49318
spec 47112 1379 47113
subst 49288 49292 49289 49319 49320
subst 49288 49289 49161 49290 49321
= 48829 70
refl 579
law 49324
subst 49323 578 48844 49037 49325
subst 49285 49286 49161 49322 49326
refl 580
law 49328
subst 49284 579 49161 49327 49329
subst 49249 49250 49162 49283 49330
refl 581
law 49332
subst 49248 580 49162 49331 49333
subst 49159 49163 48837 49247 49334
refl 582
law 49336
subst 49158 581 48837 49335 49337
subst 48833 49140 49077 49157 49338
subst 48833 49077 48838 49139 49339
subst 48833 48838 584 49076 49340
gen 49341
gen 49342
gen 49343
mp 588 48828 49344
intro 49345
* 27189 5
* 45336 1
s 49348
= 49347 49349
imp 49350 89
all 49351
imp 49352 89
imp 49353 89
all 49354
imp 49355 89
= 58 261
imp 49357 89
all 49358
spec 45963 208 5748
spec 250 1 5748
mp 250 49360 49361
spec 22548 127 22553
+ 208 5
= 49364 17
spec 597 5 5748
+ 6 17
= 49367 1
+ 51 13
+ 183 5
= 1 49370
= 49370 1
+ 15087 5
= 49373 1
+ 51 18
= 49375 246
refl 6972
law 49377
subst 49376 8 13 17539 49378
+ 15087 1
= 49380 17491
spec 6974 5 6975
spec 49381 1 49382
subst 49374 6972 49369 49379 49383
= 49370 13
refl 7
law 49386
subst 49385 6 6008 15145 49387
subst 49372 6971 49369 49384 49388
subst 49371 7 49369 49389 49387
+ 246 5
spec 6973 5 31783
= 49367 42
refl 49364
law 49394
subst 49393 208 246 31508 49395
subst 49368 49391 49369 49392 49396
subst 49368 49369 7 49390 49397
subst 49368 7 17 5748 49398
mp 49365 49366 49399
intro 49400
mp 599 49363 49401
mp 3835 49402 5748
mp 2027 49362 49403
* 46102 5
s 48751
= 49405 49406
imp 49407 89
all 49408
imp 49409 89
imp 49410 89
all 49411
imp 49412 89
* 27189 1
* 27188 27188
* 27188 49415
s 49416
= 49414 49417
imp 49418 89
all 49419
= 246 27188
imp 49421 89
all 49422
imp 49423 89
spec 527 556 5748
spec 26200 261 26201
mp 26190 49426 26203
mp 11087 49427 5748
mp 49424 49425 49428
* 262 777
s 49430
* 49431 5
s 48736
= 49432 49433
imp 49434 89
all 49435
imp 49436 89
imp 49437 89
all 49438
imp 49439 89
* 259 46101
* 25290 49441
+ 49442 5
* 46102 49443
= 49444 49406
imp 49445 89
all 49446
imp 49447 89
* 282 27188
* 12104 49449
+ 49450 1
spec 49438 49451 5748
* 27189 49451
* 45336 49450
s 49454
= 49453 49455
spec 49446 49450 5748
= 49444 1
* 27189 49450
+ 49459 49414
* 46102 49442
+ 49461 49405
= 49462 1
+ 49459 49417
* 46101 46101
* 46101 49465
s 49466
+ 49461 49467
= 49468 1
* 674 49450
s 49470
+ 49459 49471
* 19401 49442
s 49473
+ 49461 49474
= 49475 1
+ 27189 674
* 49477 49450
s 49478
+ 46102 19401
* 49480 49442
s 49481
* 1 49442
s 49483
= 49482 49484
= 1 45365
= 45365 1
+ 282 183
* 49488 673
s 49489
+ 259 282
* 49491 680
s 49492
= 49493 1
+ 27188 674
s 49495
= 1 49480
+ 46102 1
+ 46101 1
s 49499
= 49498 49500
spec 11 27188 5748
spec 49501 674 49502
refl 49477
law 49504
subst 49497 49477 49496 49503 49505
= 49493 208
* 49491 1
+ 270 287
= 49508 49509
+ 262 5
* 49511 1
+ 26100 59
= 49512 49513
all 49514
spec 80 282 5748
spec 49515 183 49516
spec 49510 673 49517
refl 49490
law 49519
subst 49507 49489 49495 49518 49520
subst 49494 49496 49477 49506 49521
s 19396
= 45365 49523
+ 282 17
s 49525
= 1 49491
addS 282 17
law 49528
refl 49488
law 49530
subst 49527 49488 49526 49529 49531
= 262 208
+ 259 127
= 1 49534
refl 49525
law 49536
subst 49535 49525 142 5748 49537
refl 259
law 49539
subst 49533 142 49525 49538 49540
subst 22446 49526 49488 49532 49541
refl 45336
law 49543
subst 49524 259 49488 49542 49544
subst 49487 49490 49477 49522 49545
subst 49486 45336 49477 49546 49544
refl 49479
law 49548
subst 49485 49477 45336 49547 49549
+ 49459 49470
s 49551
+ 49461 49473
s 49553
= 49554 208
= 1 49481
* 49480 1
* 46102 1
* 19401 1
+ 49558 49559
= 49557 49560
+ 49431 5
* 49562 1
* 49431 1
+ 49564 59
= 49563 49565
all 49566
spec 80 27189 5748
spec 49567 674 49568
spec 49561 49450 49569
refl 49478
law 49571
subst 49556 49478 49551 49570 49572
refl 49552
law 49574
subst 49555 49551 49478 49573 49575
addS 49459 49470
law 49577
subst 49476 49552 49479 49576 49578
subst 49476 49479 49455 49550 49579
+ 49461 208
= 49468 49581
= 1 49473
= 49473 1
* 183 12104
* 673 49449
* 49585 49586
* 680 49441
* 1 49588
= 49589 49466
* 282 25290
= 1 49591
= 49591 1
* 282 3335
* 259 26957
= 49595 270
refl 49594
law 49597
subst 49596 3335 673 5748 49598
+ 13705 13737
+ 13012 49600
+ 5 49601
= 1 49595
= 49595 1
+ 5 13012
* 18863 49605
* 18825 47631
= 49607 1
+ 49605 49600
+ 47631 1
+ 17 14992
= 49610 49611
spec 9574 13012 9575
spec 49612 49600 49613
* 51 49605
* 127 49605
+ 49615 49616
* 51 47631
* 142 47631
+ 49618 49619
= 49620 1
+ 49605 49616
+ 47631 49619
= 49623 49610
= 49619 1
+ 13737 13705
spec 41741 13705 41742
* 127 13012
+ 163 49628
* 142 2187
+ 161 49630
= 49631 1
+ 13737 49628
+ 2182 49630
= 49634 41739
= 49630 1
* 5 529
* 17 2059
= 49638 70
refl 49637
law 49640
subst 49639 529 2187 13770 49641
* 13737 17
spec 37069 17 37070
* 163 17
* 161 127
= 49646 1058
refl 49645
law 49648
subst 49647 163 13737 13758 49649
= 1 49646
spec 43542 17 43543
subst 49651 49645 49628 49652 49649
subst 49636 49645 49643 49650 49653
subst 49636 49643 49637 49644 49654
subst 49636 49637 13705 49642 49655
refl 49633
law 49657
subst 49635 49628 13705 49656 49658
+ 1 49630
= 49631 49660
refl 49629
law 49662
subst 49661 163 13737 13758 49663
subst 49632 49633 49626 49659 49664
* 142 25
+ 161 1428
= 49666 49667
* 261 8
+ 1933 1283
= 49669 49670
all 49671
spec 74 127 5748
spec 49672 5 49673
spec 49668 13012 49674
subst 49625 49629 49626 49665 49675
subst 49625 49626 49600 49627 49676
refl 49622
law 49678
subst 49624 49616 49600 49677 49679
+ 1 49619
= 49620 49681
= 49618 1
* 51 13012
+ 379 49684
+ 26322 48349
= 49686 1
+ 5 49684
+ 17 48349
= 49689 25
spec 56 13012 5748
refl 49688
law 49692
subst 49690 49684 13012 49691 49693
+ 1 48349
= 49686 49695
refl 49685
law 49697
subst 49696 379 5 28410 49698
subst 49687 49688 49605 49694 49699
spec 48369 13012 48370
subst 49683 49685 49605 49700 49701
refl 49617
law 49703
subst 49682 49615 49605 49702 49704
subst 49621 49622 49609 49680 49705
spec 41895 49605 41896
subst 49608 49617 49609 49706 49707
subst 49608 49609 49602 49614 49708
* 18863 3335
* 18825 26957
= 49711 41893
= 26957 1
* 15087 5
* 18863 17
= 49715 1
+ 379 69
+ 26322 529
= 49718 1
+ 5 69
+ 17 529
= 49721 25
refl 49720
law 49723
subst 49722 69 13012 13724 49724
= 49718 15101
refl 49717
law 49727
subst 49726 379 5 28410 49728
subst 49719 49720 49605 49725 49729
spec 19511 5 19512
subst 49716 49717 49605 49730 49731
= 26957 1379
refl 3335
law 49734
subst 49733 183 15087 19560 49735
subst 49713 49714 49605 49732 49736
refl 49710
law 49738
subst 49712 3335 49605 49737 49739
* 1 26957
= 49595 49741
subst 49742 282 18863 41912 49598
subst 49604 49710 49606 49740 49743
subst 49604 49606 49602 49709 49744
subst 49603 49594 49602 49745 49598
* 15087 41872
+ 17 2182
* 18863 49748
= 49749 1
+ 13012 13705
+ 41872 49751
+ 2187 49257
+ 49748 49753
= 49754 1
+ 13737 49751
+ 5 49756
+ 2182 49753
+ 17 49758
= 49759 25
= 49758 1
+ 13012 49626
+ 2182 49257
+ 2187 49763
= 49764 14992
refl 49762
law 49766
subst 49765 49626 49600 49627 49767
+ 2182 14992
+ 2187 41739
= 49769 49770
+ 884 8
+ 884 1
+ 5 49773
= 49772 49774
all 49775
spec 34 13737 5748
spec 49776 13012 49777
spec 49771 13705 49778
subst 49761 49762 49601 49768 49779
refl 49757
law 49781
subst 49760 49756 49601 49780 49782
+ 49748 1
+ 17 41739
= 49784 49785
spec 9574 13737 9575
spec 49786 49751 49787
subst 49755 49757 49602 49783 49788
* 51 41872
* 17 41872
+ 49790 49791
* 51 49748
* 127 49748
+ 49793 49794
= 49795 1
+ 41872 49791
+ 49748 49794
= 49798 49784
= 49794 1
+ 69 13738
+ 529 13739
= 49802 1
+ 13012 13738
+ 2187 13739
= 49805 14992
refl 49804
law 49807
subst 49806 13738 13705 13752 49808
+ 1 13739
= 49802 49810
refl 49801
law 49812
subst 49811 69 13012 13724 49813
subst 49803 49804 49751 49809 49814
* 127 25
+ 529 450
= 49816 49817
spec 15114 5 15115
spec 49818 13737 49819
subst 49800 49801 49751 49815 49820
refl 49797
law 49822
subst 49799 49791 49751 49821 49823
+ 1 49794
= 49795 49825
= 49793 1
+ 379 48977
* 51 2182
+ 26322 49829
= 49830 1
+ 5 48977
+ 17 49829
= 49833 25
spec 56 13737 5748
refl 49832
law 49836
subst 49834 48977 13737 49835 49837
+ 1 49829
= 49830 49839
refl 49828
law 49841
subst 49840 379 5 28410 49842
subst 49831 49832 41872 49838 49843
spec 48369 13737 48370
subst 49827 49828 41872 49844 49845
refl 49792
law 49847
subst 49826 49790 41872 49846 49848
subst 49796 49797 49752 49824 49849
spec 19511 41872 19512
subst 49750 49792 49752 49850 49851
subst 49750 49752 49602 49789 49852
* 15087 12104
* 18863 25290
= 49855 19509
refl 49854
law 49857
subst 49856 12104 41872 41916 49858
* 1 25290
= 49591 49860
refl 49585
law 49862
subst 49861 183 15087 19560 49863
subst 49593 49854 49747 49859 49864
subst 49593 49747 49602 49853 49865
subst 49593 49602 49594 49746 49866
subst 49593 49594 27188 49599 49867
subst 49592 49585 27188 49868 49863
* 46101 1
= 49870 49466
= 1 49588
= 49588 1
* 673 282
* 49874 27188
* 680 259
* 49876 46101
* 1 46101
= 49877 49878
spec 22407 282 22408
refl 49875
law 49881
subst 49879 49874 27188 49880 49882
= 1 49877
* 49876 1
* 680 270
= 49885 49886
spec 39559 282 39560
spec 49887 27188 49888
subst 49884 49875 49586 49889 49882
subst 49873 49875 49415 49883 49890
refl 49586
law 49892
subst 49872 49586 49415 49891 49893
refl 49416
law 49895
subst 49871 49415 49586 49894 49896
subst 49590 27188 49585 49869 49897
* 25290 1
* 19401 49899
* 49591 2320
= 49900 49901
* 45320 59
* 267 6742
= 49903 49904
all 49905
* 25308 59
* 1031 70
= 49907 49908
all 49909
all 49910
spec 535 183 5748
spec 49911 673 49912
spec 49906 12104 49913
spec 49902 49449 49914
subst 49584 49587 49416 49898 49915
refl 49470
law 49917
subst 49583 49470 49416 49916 49918
refl 49464
law 49920
subst 49582 49416 49470 49919 49921
subst 49469 49472 49455 49580 49922
+ 49461 1
= 49462 49924
refl 49460
law 49926
subst 49925 49414 49417 5748 49927
subst 49463 49464 49455 49923 49928
+ 49442 1
* 46102 49930
+ 49461 49558
= 49931 49932
* 49431 8
+ 49432 49564
= 49934 49935
all 49936
spec 74 27189 5748
spec 49937 49450 49938
spec 49933 1 49939
subst 49458 49460 49455 49929 49940
mp 49456 49457 49941
intro 49942
mp 49448 49452 49943
intro 49944
mp 49440 5748 49945
intro 49946
gen 49947
mp 49420 49429 49948
intro 49949
dne 49950
mp 49413 5748 49951
intro 49952
gen 49953
mp 49359 49404 49954
intro 49955
dne 49956
mp 49356 5748 49957
intro 49958
gen 49959
mp 254 5748 49960
intro 49961
dne 49962
intro 49963
intro 49964
intro 49965
intro 49966
gen 49967
gen 49968
gen 49969
gen 49970
mp 577 49346 49971
intro 49972
* 2059 69
= 49974 1
* 127 83
* 127 69
* 142 49977
= 49978 1
* 127 21099
* 161 163
= 1 49981
spec 43542 70 43543
refl 531
law 49984
subst 49982 531 49980 49983 49985
= 49978 1428
= 49977 1
= 1 13753
= 13753 1
= 13753 70
refl 21099
law 49992
subst 49991 70 1379 24918 49993
subst 49990 49291 49160 49310 49994
subst 49989 21099 49160 49995 49993
* 17 64
= 49628 1
= 49637 59
refl 2416
law 50000
subst 49999 69 13012 13724 50001
* 1379 5
spec 37946 5 37947
* 70 5
= 49645 1379
refl 50005
law 50007
subst 50006 70 1379 24918 50008
= 1 49645
spec 13713 5 37956
subst 50010 50005 49997 50011 50008
subst 49998 50005 50003 50009 50012
subst 49998 50003 2416 50004 50013
subst 49998 2416 49160 50002 50014
= 49977 450
refl 83
law 50017
subst 50016 59 64 21109 50018
subst 49988 49997 49160 50015 50019
subst 49988 49160 21099 49996 50020
refl 49976
law 50022
subst 49987 83 21099 50021 50023
subst 49979 49980 531 49986 50024
spec 48286 59 48287
subst 49975 49976 531 50025 50026
gen 50027
gen 50028
gen 50029
gen 50030
mp 536 49973 50031
intro 50032
* 17 3118
s 50034
= 3454 50035
imp 50036 89
all 50037
imp 50038 89
s 59
* 6 50040
= 50041 522
spec 50037 50040 5748
s 64
* 208 50044
* 1 30885
s 50046
= 50045 50047
* 6 5
s 50049
* 21282 50050
= 50051 1
+ 30885 50046
+ 30885 50053
+ 30885 50054
+ 1 50055
+ 1 50056
+ 1 50057
+ 51 50058
+ 51 50059
* 208 31312
s 50061
* 6 3044
s 50063
= 1 50064
= 50064 1
+ 50059 51
+ 520 521
+ 520 50068
+ 520 50069
+ 5 50070
+ 5 50071
+ 5 50072
+ 51 50073
+ 50074 51
= 50075 1
+ 50058 51
+ 51 50077
+ 50073 51
+ 51 50079
= 50080 246
= 50079 1
+ 51 50057
+ 1 50083
spec 17481 50057 17483
+ 50057 51
+ 1 50086
+ 50072 51
+ 5 50088
= 50089 8
= 50088 1
+ 51 50056
+ 1 50092
spec 17481 50056 17483
+ 50056 51
+ 1 50095
+ 50071 51
+ 5 50097
= 50098 8
= 50097 1
+ 51 50055
+ 1 50101
spec 17481 50055 17483
+ 50055 51
+ 1 50104
+ 50070 51
+ 5 50106
= 50107 8
= 50106 1
+ 51 50054
+ 30885 50110
+ 520 246
= 50112 31885
spec 31876 51 31877
spec 50113 50054 50114
+ 50054 51
+ 30885 50116
+ 50069 51
+ 520 50118
= 50119 3050
= 50118 1
+ 51 50053
+ 30885 50122
spec 50113 50053 50114
+ 50053 51
+ 30885 50125
+ 50068 51
+ 520 50127
= 50128 3050
= 50127 1
+ 51 50046
+ 30885 50131
spec 50113 50046 50114
+ 50046 51
+ 30885 50134
+ 521 51
+ 520 50136
= 50137 3050
+ 521 1
+ 1 521
= 50139 50140
spec 15 50046 5748
spec 50141 51 50142
refl 50135
law 50144
subst 50138 50134 50131 50143 50145
+ 50068 1
+ 520 50139
= 50147 50148
+ 3118 5
+ 50150 1
= 50151 31873
all 50152
spec 23 30885 5748
spec 50153 50046 50154
spec 50149 51 50155
subst 50130 50135 50132 50146 50156
subst 50130 50132 50122 50133 50157
refl 50126
law 50159
subst 50129 50125 50122 50158 50160
+ 50069 1
+ 520 50147
= 50162 50163
spec 50153 50053 50154
spec 50164 51 50165
subst 50121 50126 50123 50161 50166
subst 50121 50123 50110 50124 50167
refl 50117
law 50169
subst 50120 50116 50110 50168 50170
+ 50070 1
+ 520 50162
= 50172 50173
spec 50153 50054 50154
spec 50174 51 50175
subst 50109 50117 50111 50171 50176
subst 50109 50111 50101 50115 50177
refl 50105
law 50179
subst 50108 50104 50101 50178 50180
+ 50071 1
+ 5 50172
= 50182 50183
spec 22 50055 17504
spec 50184 51 50185
subst 50100 50105 50102 50181 50186
subst 50100 50102 50092 50103 50187
refl 50096
law 50189
subst 50099 50095 50092 50188 50190
+ 50072 1
+ 5 50182
= 50192 50193
spec 22 50056 17504
spec 50194 51 50195
subst 50091 50096 50093 50191 50196
subst 50091 50093 50083 50094 50197
refl 50087
law 50199
subst 50090 50086 50083 50198 50200
+ 50073 1
+ 5 50192
= 50202 50203
spec 22 50057 17504
spec 50204 51 50205
subst 50082 50087 50084 50201 50206
subst 50082 50084 50059 50085 50207
refl 50078
law 50209
subst 50081 50077 50059 50208 50210
+ 50074 1
+ 51 50202
= 50212 50213
spec 6974 50058 6975
spec 50214 51 50215
subst 50076 50078 50060 50211 50216
s 50059
= 1 50075
+ 50059 0
s 50220
+ 50074 0
s 50222
= 50223 208
add0 50059
law 50225
refl 50221
law 50227
subst 50224 50220 50059 50226 50228
addS 50059 0
law 50230
subst 50076 50221 50218 50229 50231
refl 50067
law 50233
subst 50219 50067 50218 50232 50234
= 50064 208
= 50063 1
* 246 31777
+ 5 520
+ 5 50239
+ 51 50240
* 6008 50241
= 50242 1
+ 1 50054
+ 31777 50244
+ 5 50069
+ 50241 50246
= 50247 1
+ 31776 50244
+ 51 50249
+ 50240 50246
+ 51 50251
= 50252 246
= 50251 1
+ 31775 50244
+ 1 50255
+ 50239 50246
+ 5 50257
= 50258 8
= 50257 1
+ 30885 50244
+ 1 50261
+ 520 50246
+ 5 50263
= 50264 8
spec 31872 50054 31878
refl 50262
law 50267
subst 50265 50261 50056 50266 50268
+ 50239 1
= 50270 31871
spec 22 30885 17504
spec 50271 50244 50272
subst 50260 50262 50057 50269 50273
refl 50256
law 50275
subst 50259 50255 50057 50274 50276
+ 50240 1
+ 5 50270
= 50278 50279
spec 22 31775 17504
spec 50280 50244 50281
subst 50254 50256 50058 50277 50282
refl 50250
law 50284
subst 50253 50249 50058 50283 50285
+ 50241 1
+ 51 50278
= 50287 50288
spec 6974 31776 6975
spec 50289 50244 50290
subst 50248 50250 50059 50286 50291
* 51 31777
* 1 31777
+ 50293 50294
* 51 50241
* 5 50241
+ 50296 50297
= 50298 1
+ 31777 50294
+ 50241 50297
= 50301 50287
= 50297 1
* 1 31776
+ 52 50304
* 5 50240
+ 25000 50306
= 50307 1
+ 1 50304
+ 5 50306
= 50310 8
= 50306 1
* 1 31775
+ 30885 50313
* 5 50239
+ 520 50315
= 50316 3050
* 5 8
+ 520 59
= 50318 50319
spec 73 1 25010
spec 50320 30885 50321
refl 50314
law 50323
subst 50317 50313 50053 50322 50324
spec 50320 31775 50321
subst 50312 50314 50054 50325 50326
refl 50309
law 50328
subst 50311 50304 50054 50327 50329
+ 1 50306
= 50307 50331
refl 50305
law 50333
subst 50332 52 1 25018 50334
subst 50308 50309 50244 50330 50335
spec 25025 31776 25026
subst 50303 50305 50244 50336 50337
refl 50300
law 50339
subst 50302 50294 50244 50338 50340
+ 1 50297
= 50298 50342
= 50296 1
* 51 31776
+ 3030 50345
* 51 50240
+ 3030 50347
= 50348 1
+ 51 50345
+ 51 50347
= 50351 246
= 50347 1
* 51 31775
+ 55 50354
* 51 50239
+ 379 50356
= 50357 1
+ 1 50354
+ 5 50356
= 50360 8
= 50356 1
* 51 30885
+ 55 50363
* 51 520
+ 379 50365
= 50366 1
+ 1 50363
+ 5 50365
= 50369 8
spec 56 30885 5748
refl 50368
law 50372
subst 50370 50363 30885 50371 50373
+ 1 50365
= 50366 50375
refl 50364
law 50377
subst 50376 55 1 24939 50378
subst 50367 50368 31775 50374 50379
spec 7019 1 7020
spec 7018 30885 50381
subst 50362 50364 31775 50380 50382
refl 50359
law 50384
subst 50361 50354 31775 50383 50385
+ 1 50356
= 50357 50387
refl 50355
law 50389
subst 50388 55 1 24939 50390
subst 50358 50359 31776 50386 50391
spec 7018 31775 50381
subst 50353 50355 31776 50392 50393
refl 50350
law 50395
subst 50352 50345 31776 50394 50396
+ 1 50347
= 50348 50398
refl 50346
law 50400
subst 50399 3030 51 7003 50401
subst 50349 50350 31777 50397 50402
spec 7015 31776 7021
subst 50344 50346 31777 50403 50404
refl 50295
law 50406
subst 50343 50293 31777 50405 50407
subst 50299 50300 50245 50341 50408
spec 6011 31777 31830
subst 50243 50295 50245 50409 50410
subst 50243 50245 50059 50292 50411
* 246 31312
* 6008 3044
= 50414 6009
refl 50413
law 50416
subst 50415 31312 31777 31846 50417
* 1 3044
= 50063 50419
refl 50061
law 50421
subst 50420 208 246 31508 50422
subst 50237 50413 50238 50418 50423
subst 50237 50238 50059 50412 50424
refl 50062
law 50426
subst 50236 50061 50059 50425 50427
subst 50066 50218 50067 50235 50428
subst 50066 50067 50060 50217 50429
subst 50065 50062 50060 50430 50427
+ 51 31775
* 6969 50432
+ 51 6008
+ 51 50239
* 50434 50435
= 50436 1
+ 1 50244
+ 51 50438
+ 50432 50439
+ 5 50246
+ 51 50441
+ 50435 50442
= 50443 1
+ 31775 50439
+ 51 50445
+ 50239 50442
+ 51 50447
= 50448 246
= 50447 1
+ 30885 50439
+ 1 50451
+ 520 50442
+ 5 50453
= 50454 8
= 50453 1
+ 30885 50438
+ 51 50457
+ 520 50441
+ 51 50459
= 50460 246
= 50459 1
spec 31872 50244 31878
subst 50462 50262 50057 50269 50463
refl 50458
law 50465
subst 50461 50457 50057 50464 50466
spec 50113 50438 50114
subst 50456 50458 50083 50467 50468
refl 50452
law 50470
subst 50455 50451 50083 50469 50471
spec 50271 50439 50272
subst 50450 50452 50084 50472 50473
subst 50450 50084 50059 50085 50474
refl 50446
law 50476
subst 50449 50445 50059 50475 50477
+ 50435 1
+ 51 50270
= 50479 50480
spec 6974 31775 6975
spec 50481 50439 50482
subst 50444 50446 50060 50478 50483
* 51 50432
* 246 50432
+ 50485 50486
* 51 50435
* 6008 50435
+ 50488 50489
= 50490 1
+ 50432 50486
+ 50435 50489
= 50493 50479
= 50489 1
+ 1 50053
+ 50432 50496
+ 5 50068
+ 50435 50498
= 50499 1
+ 31775 50496
+ 51 50501
+ 50239 50498
+ 51 50503
= 50504 246
= 50503 1
+ 30885 50496
+ 1 50507
+ 520 50498
+ 5 50509
= 50510 8
spec 31872 50053 31878
refl 50508
law 50513
subst 50511 50507 50244 50512 50514
spec 50271 50496 50272
subst 50506 50508 50438 50515 50516
refl 50502
law 50518
subst 50505 50501 50438 50517 50519
spec 50481 50496 50482
subst 50500 50502 50439 50520 50521
* 1 50432
+ 50485 50523
* 5 50435
+ 50488 50525
= 50526 1
+ 50432 50523
+ 50435 50525
= 50529 50479
= 50525 1
+ 52 50313
+ 25000 50315
= 50533 1
+ 1 50313
+ 5 50315
= 50536 8
refl 50535
law 50538
subst 50537 50313 50053 50322 50539
+ 1 50315
= 50533 50541
refl 50532
law 50543
subst 50542 52 1 25018 50544
subst 50534 50535 50496 50540 50545
spec 25025 31775 25026
subst 50531 50532 50496 50546 50547
refl 50528
law 50549
subst 50530 50523 50496 50548 50550
+ 1 50525
= 50526 50552
= 50488 1
+ 3030 50354
+ 3030 50356
= 50556 1
+ 51 50354
+ 51 50356
= 50559 246
refl 50558
law 50561
subst 50560 50354 31775 50383 50562
= 50556 50387
refl 50555
law 50565
subst 50564 3030 51 7003 50566
subst 50557 50558 50432 50563 50567
spec 7015 31775 7021
subst 50554 50555 50432 50568 50569
refl 50524
law 50571
subst 50553 50485 50432 50570 50572
subst 50527 50528 50497 50551 50573
spec 6011 50432 31830
subst 50495 50524 50497 50574 50575
subst 50495 50497 50439 50522 50576
refl 50492
law 50578
subst 50494 50486 50439 50577 50579
+ 1 50489
= 50490 50581
refl 50487
law 50583
subst 50582 50485 50432 50570 50584
subst 50491 50492 50440 50580 50585
* 50434 1
+ 55 6009
= 50587 50588
spec 6012 246 6013
spec 50589 50432 50590
subst 50437 50487 50440 50586 50591
subst 50437 50440 50060 50484 50592
* 208 1
s 50594
* 6969 50595
* 50434 50050
= 50597 50587
= 50050 1
+ 31775 51
+ 50239 51
= 50601 1
+ 1 31848
spec 17481 30885 17483
+ 1 31893
+ 5 31895
= 50606 8
refl 50605
law 50608
subst 50607 31893 31848 31894 50609
spec 50271 51 50272
subst 50602 50605 50603 50610 50611
subst 50602 50603 50432 50604 50612
s 31775
= 1 50601
+ 31775 0
s 50616
+ 50239 0
s 50618
= 50619 208
add0 31775
law 50621
refl 50617
law 50623
subst 50620 50616 31775 50622 50624
addS 31775 0
law 50626
subst 50602 50617 50614 50625 50627
refl 50600
law 50629
subst 50615 50600 50614 50628 50630
= 50050 208
= 50049 1
* 246 1
* 6008 5
= 50635 1
+ 55 30885
+ 379 520
= 50638 31797
refl 50637
law 50640
subst 50639 55 1 24939 50641
spec 6011 1 31830
subst 50636 50637 31775 50642 50643
= 50049 64
refl 50594
law 50646
subst 50645 208 246 31508 50647
subst 50633 50634 31775 50644 50648
refl 50595
law 50650
subst 50632 50594 31775 50649 50651
subst 50599 50614 50600 50631 50652
subst 50599 50600 50432 50613 50653
refl 50596
law 50655
subst 50598 50595 50432 50654 50656
* 1 50050
= 50051 50658
s 208
= 21282 1
+ 246 51
+ 6008 51
= 50663 1
+ 51 4689
+ 51 15122
= 50666 246
refl 50665
law 50668
subst 50667 4689 246 31487 50669
spec 6973 51 31783
subst 50664 50665 6969 50670 50671
s 246
= 1 50663
+ 246 0
s 50675
+ 6008 0
s 50677
= 50678 208
add0 246
law 50680
refl 50676
law 50682
subst 50679 50675 246 50681 50683
addS 246 0
law 50685
subst 50664 50676 50673 50684 50686
refl 50662
law 50688
subst 50674 50662 50673 50687 50689
= 21282 208
refl 50660
law 50692
subst 50691 208 246 31508 50693
subst 50661 50673 50662 50690 50694
subst 50661 50662 6969 50672 50695
* 50660 50595
refl 50697
law 50698
subst 50659 50660 6969 50696 50699
subst 50052 50596 50433 50657 50700
subst 50052 50433 50060 50593 50701
subst 50052 50060 50062 50431 50702
subst 50048 208 5 40791 50703
mp 50042 50043 50704
intro 50705
mp 50039 5748 50706
intro 50707
gen 50708
mp 211 40784 50709
intro 50710
dne 50711
intro 50712
gen 50713
mp 528 50033 50714
intro 50715
spec 213 1 5748
mp 207 50717 22598
intro 50718
gen 50719
mp 519 50716 50720
intro 50721
imp 337 89
all 50723
+ 631 5
= 50725 17
imp 50726 89
all 50727
imp 50728 89
imp 50729 89
imp 361 50730
imp 50731 89
imp 50732 89
all 50733
imp 50734 89
* 208 5
spec 505 50736 5748
spec 50735 17 50737
imp 32499 89
spec 32498 1 5748
= 50725 261
imp 50741 89
all 50742
imp 50743 89
imp 50744 89
imp 361 50745
imp 50746 89
imp 50747 369
* 557 1
+ 50749 5
= 50750 673
imp 50751 89
all 50752
imp 50753 89
imp 50754 89
imp 26922 50755
imp 50756 89
imp 50757 26931
all 50758
= 330 680
imp 50760 89
all 50761
imp 50762 89
imp 50763 89
imp 319 50764
imp 50765 89
imp 50766 32509
all 50767
all 50768
spec 510 127 5748
spec 50769 17 50770
spec 50759 5 50771
spec 50748 1 50772
mp 337 50773 5748
mp 328 50740 50774
intro 50775
mp 50739 5748 50776
intro 50777
gen 50778
mp 50724 50738 50779
intro 50780
dne 50781
gen 50782
gen 50783
gen 50784
mp 517 50722 50785
intro 50786
mp 319 5748 5748
intro 50788
intro 50789
mp 336 5748 50790
intro 50791
dne 50792
mp 319 5748 50793
mp 334 5748 5748
intro 50795
intro 50796
mp 336 5748 50797
intro 50798
dne 50799
spec 352 1 5748
+ 46562 17
= 50802 42
= 631 349
spec 66 315 5748
spec 50804 1 50805
refl 330
law 50807
subst 50803 329 320 50806 50808
= 1 50802
subst 50810 330 142 5748 50808
subst 16793 330 321 50809 50811
mp 322 50801 50812
intro 50813
mp 354 5748 50814
intro 50815
gen 50816
mp 333 50800 50817
intro 50818
dne 50819
mp 325 50794 50820
intro 50821
intro 50822
gen 50823
gen 50824
gen 50825
gen 50826
mp 511 50787 50827
intro 50828
= 300 183
imp 50830 89
all 50831
imp 50832 89
imp 50833 89
imp 299 50834
imp 50835 89
imp 50836 89
all 50837
imp 50838 89
imp 504 50839
all 50840
= 40792 0
imp 50842 89
all 50843
imp 50844 89
imp 50845 89
imp 28333 50846
imp 50847 89
imp 50848 89
all 50849
imp 50850 89
ind 504
+ 58 0
= 50853 0
imp 50854 89
all 50855
imp 50856 89
imp 50857 89
imp 250 50858
imp 50859 89
spec 50849 0 5748
mp 250 5748 49361
* 208 0
+ 50863 0
= 50864 0
spec 50855 0 5748
* 6 0
+ 50867 0
= 50868 1
mul0 208
law 50870
add0 50863
law 50872
subst 50869 50863 0 50871 50873
mp 50865 50866 50874
intro 50875
mp 50857 50862 50876
intro 50877
mp 50860 50861 50878
intro 50879
mp 50851 50852 50880
+ 270 5
= 50882 282
imp 50883 89
all 50884
imp 50885 89
imp 50886 89
imp 38090 50887
imp 50888 89
imp 50889 89
all 50890
imp 50891 89
mp 498 5748 5748
intro 50893
intro 50894
mp 500 5748 50895
intro 50896
dne 50897
+ 26100 5
= 50899 259
imp 50900 89
all 50901
imp 50902 89
imp 50903 89
imp 40818 50904
imp 50905 89
imp 50906 89
all 50907
imp 50908 89
= 6 282
imp 50910 89
= 27129 259
imp 50912 89
all 50913
imp 50914 89
+ 270 183
= 50916 282
imp 50917 89
all 50918
imp 50919 89
imp 50920 89
imp 50915 50921
imp 50922 89
spec 50907 6 5748
imp 15121 89
imp 50925 31700
imp 14591 50926
spec 225 6 5748
spec 50927 282 50928
mp 45873 50929 5748
mp 50911 50930 5748
mp 50915 5748 50931
+ 287 6
= 50933 183
spec 50918 1 5748
+ 267 183
= 50936 1
s 300
+ 267 17
s 50939
= 50940 208
refl 50938
law 50942
subst 50941 300 17 5748 50943
addS 287 5
law 50945
subst 50937 50938 183 50944 50946
mp 50934 50935 50947
intro 50948
mp 50920 50932 50949
intro 50950
mp 50923 50924 50951
intro 50952
mp 50909 5748 50953
intro 50954
+ 270 0
= 50956 282
imp 50957 89
all 50958
imp 50959 89
imp 50960 89
imp 26194 50961
imp 50962 89
spec 50907 0 5748
spec 250 127 5748
mp 26194 5748 50965
* 282 208
+ 50967 0
= 50968 183
spec 50958 208 5748
* 259 6
+ 50971 0
= 50972 1
+ 287 282
+ 267 259
= 50975 1
+ 64 1
+ 64 183
= 50977 50978
= 1 259
= 1 183
refl 6
law 50982
subst 50981 6 282 5748 50983
subst 50980 282 6 50984 15007
+ 58 6
refl 50986
law 50987
subst 50979 6 282 50985 50988
subst 50976 50933 183 50947 50989
mulS 282 1
law 50991
add0 50967
law 50993
subst 50973 50967 50974 50992 50994
subst 50973 50974 183 50990 50995
mp 50969 50970 50996
intro 50997
mp 50960 50966 50998
intro 50999
mp 50963 50964 51000
intro 51001
mp 50909 5748 51002
intro 51003
mp 50911 50955 51004
intro 51005
dne 51006
mp 50909 5748 51007
intro 51008
gen 51009
mp 497 50898 51010
intro 51011
dne 51012
intro 51013
mp 299 5748 5748
intro 51015
intro 51016
mp 500 5748 51017
intro 51018
dne 51019
mp 299 51014 51020
mp 50892 5748 51021
intro 51022
gen 51023
mp 503 5748 51024
intro 51025
dne 51026
intro 51027
gen 51028
mp 50841 50881 51029
gen 51030
mp 506 50829 51031
intro 51032
imp 31705 480
imp 441 51034
all 51035
imp 51036 484
imp 51037 89
imp 51038 89
imp 441 51039
imp 51040 89
imp 51041 89
all 51042
imp 51043 89
imp 492 51044
all 51045
imp 1822 480
imp 441 51047
all 51048
imp 51049 215
imp 51050 89
imp 51051 89
imp 441 51052
imp 51053 89
imp 51054 89
all 51055
imp 51056 89
ind 492
= 59 183
imp 51059 89
all 51060
imp 51061 89
imp 1822 51062
imp 441 51063
all 51064
imp 117 89
imp 51065 51066
imp 51067 89
imp 51068 89
imp 250 51069
imp 51070 89
spec 51055 208 5748
= 246 0
imp 51073 89
all 51074
imp 51075 89
spec 196 0 5748
spec 14180 1 14181
spec 14179 0 51078
mp 441 51079 5748
mp 1822 51080 5748
mp 51076 51077 51081
intro 51082
dne 51083
intro 51084
intro 51085
gen 51086
mp 51065 5748 51087
mp 117 51088 46457
intro 51089
mp 51068 50862 51090
intro 51091
mp 51071 51072 51092
intro 51093
mp 51057 51058 51094
= 8 259
imp 51096 89
all 51097
imp 51098 89
imp 51099 480
imp 441 51100
all 51101
imp 51102 7495
imp 51103 89
imp 51104 89
imp 441 51105
imp 51106 89
imp 51107 89
all 51108
imp 51109 89
* 5 183
= 246 51111
imp 51112 89
all 51113
imp 51114 89
* 17 282
= 59 51116
imp 51117 89
all 51118
imp 51119 89
imp 31705 51120
imp 441 51121
all 51122
= 128 51111
imp 51124 89
all 51125
imp 51126 89
imp 51127 89
imp 51123 51128
imp 51129 89
imp 51130 89
imp 51115 51131
imp 51132 89
spec 51108 31840 5748
spec 447 6 42023
mp 441 51135 5748
spec 250 5 5748
mp 39054 51136 51137
mp 51115 5748 51138
imp 50981 89
spec 37494 183 37496
imp 544 592
imp 441 51142
spec 51143 1 5748
mp 441 51144 5748
spec 463 17 38091
spec 224 183 31990
mp 31705 51147 5748
mp 51140 51148 5748
mp 299 51146 51149
mp 476 51145 51150
mp 480 51141 51151
mp 51120 5748 51152
intro 51153
= 64 51111
spec 51118 5 5748
= 1379 51116
subst 2585 1 183 5748 6191
* 1 282
= 287 51159
spec 66 183 5748
spec 51160 5 51161
subst 51157 183 1 51158 51162
mp 51155 51156 51163
intro 51164
mp 51120 5748 51165
intro 51166
mp 51140 51154 51167
intro 51168
dne 51169
intro 51170
intro 51171
gen 51172
mp 51123 5748 51173
= 8 51111
imp 51175 89
all 51176
imp 51177 89
spec 42205 1 42206
spec 46613 31840 51179
mp 136 51180 5748
spec 471 1 5748
spec 470 6 51182
mp 39054 51183 51137
mp 51178 51181 51184
mp 51127 51174 51185
intro 51186
mp 51130 51139 51187
intro 51188
mp 51133 51134 51189
intro 51190
intro 51191
mp 136 5748 5748
intro 51193
intro 51194
mp 485 5748 51195
intro 51196
dne 51197
mp 136 51192 51198
intro 51199
mp 483 5748 5748
intro 51201
intro 51202
mp 485 5748 51203
intro 51204
dne 51205
mp 483 51200 51206
intro 51207
mp 486 5748 5748
intro 51209
intro 51210
mp 488 5748 51211
intro 51212
dne 51213
mp 486 51208 51214
intro 51215
mp 488 5748 45839
intro 51217
dne 51218
mp 441 51216 51219
intro 51220
mp 489 51221 5748
mp 51110 5748 51222
intro 51223
gen 51224
mp 491 5748 51225
intro 51226
dne 51227
intro 51228
gen 51229
mp 51046 51095 51230
gen 51231
mp 494 51033 51232
intro 51233
+ 15092 1
= 51235 69
imp 51236 89
all 51237
imp 51238 89
= 25 15092
imp 51240 89
all 51241
imp 51242 89
= 128 15094
imp 51244 89
all 51245
imp 51246 89
+ 15094 1
= 51248 5
imp 51249 89
all 51250
imp 51251 89
imp 51252 136
imp 51247 51253
spec 46614 25000 46615
spec 51254 59 51255
= 5 25000
imp 2074 136
spec 125 5 5748
spec 51258 25000 51259
= 1 15092
refl 25000
law 51262
subst 51261 25000 5 31068 51263
mp 51257 51260 51264
mp 51243 51256 51265
= 51248 163
imp 51267 89
all 51268
imp 51269 89
imp 441 51270
imp 14772 51271
all 14782
spec 31160 5 31161
spec 51273 51 51274
spec 51272 1 51275
mp 28452 51276 28503
mp 441 51277 5748
mp 51239 51266 51278
intro 51279
gen 51280
gen 51281
mp 472 51234 51282
intro 51283
+ 15126 1
= 51285 15122
imp 51286 89
all 51287
imp 51288 89
= 19628 18
imp 51290 89
all 51291
imp 51292 89
imp 51293 1329
all 51294
spec 181 5 5748
spec 51295 1 51296
spec 179 51 51297
= 184 15122
imp 51299 89
all 51300
imp 51301 89
= 51285 183
imp 51303 89
all 51304
imp 51305 89
+ 18652 1
= 51307 282
imp 51308 89
all 51309
imp 51310 89
= 51307 5
imp 51312 89
all 51313
imp 51314 89
imp 14591 51315
imp 51311 51316
+ 18815 1
= 51318 17
imp 51319 89
all 51320
imp 51321 89
= 51318 5
imp 51323 89
all 51324
imp 51325 89
imp 123 51326
imp 51322 51327
all 51328
spec 140 15122 5748
spec 51329 6 51330
spec 51317 4689 51331
= 15122 6
imp 15128 51315
spec 125 15122 5748
spec 51334 6 51335
subst 50981 6 6008 15145 50983
subst 15128 6008 6 51337 15125
mp 51333 51336 51338
mp 51306 51332 51339
= 7 15122
imp 51341 89
all 51342
imp 51343 89
spec 31000 4689 31001
mp 188 51345 5748
= 208 4689
spec 31481 4689 31482
subst 31488 4689 246 31487 31499
subst 31480 246 4689 51349 31508
mp 51347 51348 51350
mp 51344 51346 51351
mp 51302 51340 51352
mp 51289 51298 51353
intro 51354
gen 51355
gen 51356
mp 465 51284 51357
intro 51358
= 1428 529
imp 51360 89
all 51361
imp 51362 89
* 127 64
= 51364 69
spec 51361 64 5748
* 142 13012
= 51367 1
* 450 5
* 1965 17
= 51370 1379
refl 51369
law 51372
subst 51371 450 17 5748 51373
= 1 51370
spec 13745 5 37058
subst 51375 51369 51364 51376 51373
subst 51368 51369 69 51374 51377
mp 51365 51366 51378
intro 51379
mp 51363 5748 51380
intro 51381
gen 51382
mp 453 5748 51383
intro 51384
dne 51385
intro 51386
gen 51387
gen 51388
gen 51389
mp 462 51359 51390
intro 51391
+ 3030 1
= 51393 69
imp 51394 89
all 51395
imp 51396 89
= 51393 5
imp 51398 89
all 51399
imp 51400 89
imp 51401 441
imp 3034 51402
spec 14180 3030 14181
spec 51403 59 51404
= 51 3030
imp 30559 441
spec 125 51 5748
spec 51407 3030 51408
mp 51406 51409 31956
mp 3034 51405 51410
= 51393 163
imp 51412 89
all 51413
imp 51414 89
imp 441 51415
imp 654 51416
= 46655 1965
imp 51418 89
all 51419
imp 51420 89
imp 123 51421
imp 540 51422
all 51423
spec 46670 5 46671
spec 51424 51 51425
spec 51417 1 51426
mp 437 51427 5748
mp 441 51428 5748
mp 51397 51411 51429
intro 51430
intro 51431
gen 51432
gen 51433
mp 449 51392 51434
intro 51435
s 21089
+ 51437 1
= 51438 403
imp 51439 89
all 51440
imp 51441 89
+ 408 21089
= 51 51443
imp 51444 89
all 51445
imp 51446 89
imp 51447 89
imp 51442 51448
imp 51449 89
imp 27750 51450
imp 397 51451
all 51452
all 51453
imp 51454 27762
imp 51455 89
imp 51456 89
imp 27743 51457
imp 51458 89
imp 51459 89
all 51460
imp 51461 89
spec 430 51 5748
+ 41750 1
= 51464 27802
imp 51465 89
all 51466
imp 51467 89
+ 27807 13737
= 51 51469
imp 51470 89
all 51471
imp 51472 89
imp 51473 89
imp 51468 51474
imp 51475 89
imp 27800 51476
imp 397 51477
all 51478
all 51479
imp 51480 27820
imp 51481 89
imp 51482 89
imp 27785 51483
imp 51484 89
spec 51460 51 5748
mp 51480 5748 27901
mp 27785 51487 27873
intro 51488
mp 51482 27874 51489
intro 51490
mp 51485 51486 51491
intro 51492
mp 51462 51463 51493
intro 51494
gen 51495
mp 433 51436 51496
intro 51497
+ 631 17
= 51499 261
imp 51500 89
all 51501
imp 51502 89
imp 51503 89
imp 348 51504
imp 51505 89
+ 46695 127
= 51507 673
imp 51508 89
all 51509
imp 51510 89
imp 51511 89
imp 46543 51512
imp 51513 89
+ 46695 5
= 51515 673
imp 51516 89
all 51517
imp 51518 89
imp 51519 89
imp 32611 51520
imp 51521 89
imp 51522 2074
imp 51514 51523
+ 46707 17
= 51525 680
imp 51526 89
all 51527
imp 51528 89
imp 51529 89
imp 45968 51530
imp 51531 89
= 7 34508
imp 51533 89
all 51534
imp 51535 89
+ 46707 5
= 51537 680
imp 51538 89
all 51539
imp 51540 89
imp 51541 89
imp 51536 51542
imp 51543 89
imp 51544 119
imp 51532 51545
all 51546
= 288 777
imp 51548 89
all 51549
imp 51550 89
imp 51551 89
imp 286 51552
imp 51553 89
= 300 777
imp 51555 89
all 51556
imp 51557 89
imp 51558 89
imp 299 51559
imp 51560 89
imp 51561 119
imp 51554 51562
all 51563
all 51564
spec 312 142 5748
spec 51565 314 51566
spec 51547 5 51567
spec 51524 1 51568
imp 32620 51522
+ 46729 5
= 51571 680
imp 51572 89
all 51573
imp 51574 89
imp 51575 89
imp 679 51576
imp 51577 89
imp 689 51578
all 51579
= 777 321
imp 51581 89
all 51582
imp 51583 89
imp 51584 89
imp 319 51585
imp 51586 89
= 330 777
imp 51588 89
all 51589
imp 51590 89
imp 51591 89
imp 319 51592
imp 51593 89
imp 51587 51594
all 51595
all 51596
spec 341 142 5748
spec 51597 127 51598
spec 51580 17 51599
spec 51570 5 51600
mp 357 51601 5748
mp 51506 51569 51602
spec 51570 1 51600
mp 369 51604 5748
mp 50747 51603 51605
intro 51606
intro 51607
gen 51608
gen 51609
gen 51610
gen 51611
gen 51612
mp 376 51498 51613
intro 51614
mp 327 5748 50790
intro 51616
dne 51617
mp 319 5748 51618
spec 51501 1 5748
= 50802 1
subst 51621 321 142 46487 50809
mp 331 51620 51622
intro 51623
mp 51503 5748 51624
intro 51625
gen 51626
mp 324 46480 51627
intro 51628
dne 51629
mp 334 51619 51630
intro 51631
intro 51632
gen 51633
gen 51634
gen 51635
gen 51636
mp 342 51615 51637
intro 51638
imp 272 89
all 51640
= 268 50939
= 18885 4652
imp 51643 28373
spec 25829 17 25830
spec 51644 267 51645
+ 25308 142
= 51647 1
+ 26100 127
+ 25308 127
= 51649 51650
= 260 876
imp 51652 89
all 51653
imp 51654 89
+ 1031 127
= 51656 673
+ 26100 142
= 51658 673
imp 51659 219
imp 51657 51660
imp 51655 51661
= 3504 1296
imp 51663 89
all 51664
imp 51665 89
+ 1184 142
= 51667 680
* 876 1
+ 51669 261
= 51670 680
imp 51671 219
imp 51668 51672
imp 51666 51673
all 51674
= 5618 3658
imp 51676 89
all 51677
imp 51678 89
+ 1297 261
= 51680 777
* 1296 1
+ 51682 17
= 51683 777
imp 51684 219
imp 51681 51685
imp 51679 51686
all 51687
all 51688
+ 3659 127
= 51690 810
* 3658 1
+ 51692 17
= 51693 810
imp 51694 219
imp 51691 51695
imp 33019 51696
all 51697
all 51698
all 51699
all 38828
spec 280 261 5748
spec 51701 142 51702
spec 51700 17 51703
spec 51689 127 51704
spec 51675 1 51705
spec 51662 5 51706
mp 32224 51707 5748
mp 272 51708 5748
mp 269 51709 5748
mp 123 42131 51710
= 3504 876
imp 51712 89
all 51713
imp 51714 89
= 51647 673
= 51649 673
imp 51717 476
imp 51716 51718
imp 51715 51719
= 5618 1296
imp 51721 89
all 51722
imp 51723 89
+ 1184 261
= 51725 680
+ 51669 142
= 51727 680
imp 51728 219
imp 51726 51729
imp 51724 51730
all 51731
= 3484 3658
imp 51733 89
all 51734
imp 51735 89
+ 1297 673
= 51737 777
imp 51738 51685
imp 51736 51739
all 51740
all 51741
spec 51700 127 51703
spec 51742 17 51743
spec 51732 5 51744
spec 51720 1 51745
mp 266 51746 5748
mp 269 51747 5748
mp 272 51748 5748
mp 219 51711 51749
subst 1687 5 1 51750 6045
subst 2585 1 5 51751 6191
refl 50939
law 51753
subst 51651 5 1 51752 51754
= 1 51656
refl 271
law 51757
subst 51756 271 261 5748 51758
subst 18265 271 50939 51755 51759
subst 51648 261 50939 51760 5748
mp 51642 51646 51761
mp 21633 5748 51762
intro 51763
gen 51764
mp 51641 5748 51765
intro 51766
dne 51767
mp 37 5748 51768
intro 51769
gen 51770
mp 291 5748 51771
intro 51772
dne 51773
intro 51774
mp 304 5748 5748
intro 51776
intro 51777
mp 306 5748 51778
intro 51779
dne 51780
mp 304 51775 51781
intro 51782
mp 306 5748 51017
intro 51784
dne 51785
mp 299 51783 51786
intro 51787
mp 307 51788 5748
intro 51789
mp 292 5748 5748
intro 51791
intro 51792
mp 294 5748 51793
intro 51794
dne 51795
mp 292 51790 51796
intro 51797
intro 40834
intro 51799
mp 294 5748 51800
intro 51801
dne 51802
mp 286 51798 51803
intro 51804
mp 295 51805 5748
intro 51806
intro 51807
gen 51808
gen 51809
gen 51810
gen 51811
mp 313 51639 51812
intro 51813
s 51647
+ 51815 1
= 51816 51647
imp 51817 89
all 51818
imp 51819 89
spec 196 268 5748
+ 51656 1
= 51822 51647
imp 51823 89
all 51824
imp 51825 89
= 51816 51656
imp 51827 89
all 51828
imp 51829 89
+ 26577 261
s 51831
+ 51832 1
+ 30911 142
= 51833 51834
imp 51835 89
all 51836
imp 51837 89
+ 51834 1
= 51839 5
imp 51840 89
all 51841
imp 51842 89
= 51833 5
imp 51844 89
all 51845
imp 51846 89
imp 51843 51847
imp 51838 51848
* 1296 142
+ 51850 673
s 51851
+ 51852 1
= 51853 17
imp 51854 89
all 51855
imp 51856 89
= 51853 5
imp 51858 89
all 51859
imp 51860 89
imp 123 51861
imp 51857 51862
all 51863
s 268
spec 140 51865 5748
spec 51864 271 51866
spec 51849 268 51867
+ 25308 262
+ 51869 1
= 51870 51656
imp 51871 89
all 51872
imp 51873 89
= 51816 51869
imp 51875 89
all 51876
imp 51877 89
+ 26577 876
= 51833 51879
imp 51880 89
all 51881
imp 51882 89
+ 51879 1
= 51884 5
imp 51885 89
all 51886
imp 51887 89
imp 51888 51847
imp 51883 51889
spec 51864 50975 51866
spec 51890 271 51891
+ 25308 259
+ 51893 1
= 51894 51869
imp 51895 89
all 51896
imp 51897 89
= 51816 51893
imp 51899 89
all 51900
imp 51901 89
+ 26577 262
= 51833 51903
imp 51904 89
all 51905
imp 51906 89
+ 51903 1
= 51908 5
imp 51909 89
all 51910
imp 51911 89
imp 51912 51847
imp 51907 51913
+ 267 282
spec 51864 51915 51866
spec 51914 50975 51916
= 51865 51915
= 51815 1
imp 51919 51847
spec 125 51865 5748
spec 51920 51915 51921
= 1 51893
addS 267 127
law 51924
refl 51915
law 51926
subst 51923 51915 51865 51925 51927
mp 51918 51922 51928
mp 51902 51917 51929
= 30899 25308
imp 51931 89
all 51932
imp 51933 89
+ 26577 1
= 51935 26577
imp 51936 89
all 51937
imp 51938 89
+ 26577 5
= 51908 51940
imp 51941 89
all 51942
imp 51943 89
imp 6066 51944
imp 51939 51945
+ 51850 1
= 51947 51850
imp 51948 89
all 51949
imp 51950 89
+ 51850 17
+ 51952 1
+ 51850 5
= 51953 51954
imp 51955 89
all 51956
imp 51957 89
imp 123 51958
imp 51951 51959
all 51960
+ 27578 1
= 51962 127
imp 51963 89
all 51964
imp 51965 89
+ 27578 17
+ 51967 1
= 51968 150
imp 51969 89
all 51970
imp 51971 89
imp 123 51972
imp 51966 51973
all 51974
all 51975
spec 159 267 5748
spec 51976 267 51977
spec 51961 282 51978
spec 51946 259 51979
spec 107 267 5748
mp 51934 51980 51981
mp 266 51982 5748
mp 51898 51930 51983
mp 51878 51892 51984
+ 1031 1
= 51986 51656
imp 51987 89
all 51988
imp 51989 89
= 51870 1031
imp 51991 89
all 51992
imp 51993 89
= 51884 30911
imp 51995 89
all 51996
imp 51997 89
= 30912 5
imp 51999 89
all 52000
imp 52001 89
imp 52002 51888
imp 51998 52003
+ 51850 1296
+ 52005 1
= 52006 17
imp 52007 89
all 52008
imp 52009 89
= 52006 5
imp 52011 89
all 52012
imp 52013 89
imp 123 52014
imp 52010 52015
all 52016
spec 140 50975 5748
spec 52017 270 52018
spec 52004 271 52019
* 262 183
+ 52021 1
= 52022 1031
imp 52023 89
all 52024
imp 52025 89
= 51870 52021
imp 52027 89
all 52028
imp 52029 89
* 876 282
= 51884 52031
imp 52032 89
all 52033
imp 52034 89
+ 52031 1
= 52036 5
imp 52037 89
all 52038
imp 52039 89
imp 52040 51888
imp 52035 52041
spec 52017 50971 52018
spec 52042 270 52043
= 50975 50971
= 51869 1
imp 52046 51888
spec 125 50975 5748
spec 52047 50971 52048
= 1 52021
mulS 259 5
law 52051
refl 50971
law 52053
subst 52050 50971 50975 52052 52054
mp 52045 52049 52055
mp 52030 52044 52056
= 52036 1184
imp 52058 89
all 52059
imp 52060 89
imp 14591 52061
imp 21739 52062
= 3484 1296
imp 52064 89
all 52065
imp 52066 89
= 41943 1297
imp 52068 89
all 52069
imp 52070 89
imp 123 52071
imp 52067 52072
all 52073
* 3658 17
+ 52075 1
= 52076 163
imp 52077 89
all 52078
imp 52079 89
imp 123 52080
imp 32769 52081
all 52082
all 52083
spec 172 259 5748
spec 52084 259 52085
spec 52074 6 52086
spec 52063 1 52087
mp 21735 52088 21752
mp 201 52089 5748
mp 52026 52057 52090
mp 51994 52020 52091
= 271 271
spec 51988 17 5748
mp 52093 52094 51758
intro 52095
mp 51990 52092 52096
mp 51874 51985 52097
mp 51830 51868 52098
= 271 268
= 51656 1
imp 52101 51843
spec 125 271 5748
spec 52102 268 52103
= 1 51647
refl 268
law 52106
subst 52105 268 261 5748 52107
subst 52101 261 268 52108 5748
mp 52100 52104 52109
mp 51826 52099 52110
mp 51820 51821 52111
intro 52112
mp 201 52113 14923
intro 52114
dne 52115
intro 52116
intro 52117
intro 52118
gen 52119
gen 52120
gen 52121
gen 52122
gen 52123
gen 52124
mp 281 51814 52125
intro 52126
mp 219 31991 23420
spec 51258 1 51259
subst 2585 1 5 5748 6191
mp 119 52129 52130
mp 123 5748 52131
intro 52132
mp 2995 52128 52133
intro 52134
gen 52135
gen 52136
mp 258 52127 52137
intro 52138
gen 39060
mp 251 52139 52140
intro 52141
= 236 235
= 235 43510
imp 52144 13873
imp 3835 52145
= 43510 236
imp 52147 1610
imp 1329 52148
all 52149
spec 241 5 5748
spec 52150 17 52151
spec 52146 1 52152
mp 555 52153 31169
= 1 14621
refl 235
law 52156
subst 52155 235 236 5748 52157
mp 52143 52154 52158
subst 1687 5 17 52159 6045
mp 37 5748 52160
intro 52161
= 43510 235
imp 52163 21633
imp 147 52164
* 142 208
= 52166 236
imp 52167 38589
imp 40364 52168
all 52169
spec 241 17 5748
spec 52170 5 52171
spec 52165 1 52172
mp 132 52173 5748
mp 237 52174 5748
mp 37 5748 52175
intro 52176
mp 31165 52162 52177
intro 52178
dne 52179
intro 52180
gen 52181
gen 52182
gen 52183
mp 245 52142 52184
intro 52185
= 31840 0
= 142 143
= 1 22449
refl 19546
law 52190
subst 52189 19546 127 33669 52191
subst 52188 0 1 22596 52192
subst 9518 128 17 5748 52193
intro 52194
= 50977 0
= 14991 0
imp 52197 206
spec 233 64 5748
spec 52198 1 52199
+ 13012 5
= 52201 1
= 1 51111
mulS 1 5
law 52204
refl 31840
law 52206
subst 52203 31840 50977 52205 52207
subst 52202 31840 0 5748 52208
mp 52196 52200 52209
mp 206 52195 52210
intro 52211
+ 14621 31840
+ 14621 0
= 52213 52214
+ 1 51111
= 52216 16593
= 51111 0
imp 52217 52218
+ 1 51116
= 52220 13
= 51116 5
imp 52221 52222
all 52223
spec 46 31840 5748
spec 52224 0 52225
spec 52219 14621 52226
+ 5008 51111
= 52228 1
* 128 6
* 7268 183
= 52231 1
+ 5008 0
= 1 52233
add0 14621
law 52235
refl 52214
law 52237
subst 52234 52214 14621 52236 52238
= 1 5008
refl 14621
law 52241
subst 52240 14621 4979 5748 52242
subst 15085 14621 52214 52239 52243
* 1 183
= 52231 52245
refl 52230
law 52247
subst 52246 128 17 5748 52248
subst 52232 4979 52214 52244 52249
+ 13737 127
+ 64 52251
+ 1 52252
= 1 52231
* 4652 6008
* 20095 15087
= 52256 1
+ 1 64
+ 52258 52251
+ 49605 1
+ 5 14991
= 52260 52261
spec 22 64 17504
spec 52262 52251 52263
* 1 6008
* 127 6008
+ 52265 52266
* 5 15087
* 142 15087
+ 52268 52269
= 52270 1
+ 52258 52266
+ 49605 52269
= 52273 52260
= 52269 1
+ 127 13737
spec 18886 13737 18887
+ 15094 163
+ 37539 161
= 52279 1
+ 127 163
+ 142 161
= 52282 143
refl 52281
law 52284
subst 52283 163 13737 13758 52285
= 52279 41887
spec 53 127 5748
refl 52278
law 52289
subst 52287 15094 127 52288 52290
subst 52280 52281 52276 52286 52291
* 142 246
+ 37539 1428
= 52293 52294
spec 49672 51 49673
spec 52295 5 52296
subst 52275 52278 52276 52292 52297
subst 52275 52276 52251 52277 52298
refl 52272
law 52300
subst 52274 52266 52251 52299 52301
+ 1 52269
= 52270 52303
= 52268 1
+ 52 64
+ 25000 13012
= 52307 14984
refl 52306
law 52309
subst 52308 52 1 25018 52310
spec 25025 5 25026
subst 52305 52306 52258 52311 52312
refl 52267
law 52314
subst 52304 52265 52258 52313 52315
subst 52271 52272 52259 52302 52316
* 20095 1
+ 59 1428
= 52318 52319
spec 79 127 47153
spec 52320 6008 52321
subst 52257 52267 52259 52317 52322
subst 52257 52259 52253 52264 52323
* 4652 6
* 20095 183
= 52326 52318
refl 52325
law 52328
subst 52327 6 6008 15145 52329
spec 18886 1 18887
subst 52246 128 4652 52331 52248
subst 52232 52325 52255 52330 52332
subst 52232 52255 52253 52324 52333
subst 52254 52230 52253 52334 52248
+ 52251 52258
+ 2182 142
+ 52337 49605
= 52338 1
+ 64 127
+ 1 52340
+ 13737 52341
+ 13012 142
+ 5 52343
+ 2182 52344
= 52345 1
+ 13737 52340
+ 1 52347
+ 2182 52343
+ 5 52349
= 52350 8
+ 2182 14991
+ 13012 41739
= 52352 52353
spec 49776 64 49777
spec 52354 127 52355
refl 52348
law 52357
subst 52351 52347 52252 52356 52358
spec 49776 1 49777
spec 48866 52340 52360
subst 52346 52348 52253 52359 52361
+ 127 52258
+ 13737 52363
+ 142 49605
+ 2182 52365
= 52366 41739
= 52365 1
+ 127 64
+ 1 52369
+ 142 13012
+ 5 52371
= 52372 8
spec 18886 64 18887
refl 52370
law 52375
subst 52373 52369 52340 52374 52376
spec 19579 64 47442
subst 52368 52370 52341 52377 52378
refl 52364
law 52380
subst 52367 52363 52341 52379 52381
+ 52337 1
+ 2182 143
= 52383 52384
+ 884 5
+ 52386 1
= 52387 49772
all 52388
spec 23 13737 5748
spec 52389 127 52390
spec 52385 52258 52391
subst 52339 52364 52342 52382 52392
subst 52339 52342 52253 52362 52393
+ 52251 31840
+ 52337 51111
= 52396 52383
= 51111 1
= 51111 59
subst 52399 6 6008 15145 52207
subst 52398 52265 52258 52313 52400
refl 52395
law 52402
subst 52397 31840 52258 52401 52403
= 52228 52216
= 5008 1
= 5008 1428
subst 52407 6 6008 15145 52242
subst 52406 52266 52251 52299 52408
refl 52213
law 52410
subst 52405 14621 52251 52409 52411
subst 52229 52395 52336 52404 52412
subst 52229 52336 52253 52394 52413
subst 52229 52253 52230 52335 52414
subst 52229 52230 52214 52250 52415
mp 52215 52227 52416
mp 52187 52212 52417
mp 21633 5748 52418
intro 52419
gen 52420
mp 131 5748 52421
intro 52422
dne 52423
intro 52424
intro 52425
gen 52426
gen 52427
gen 52428
mp 242 52186 52429
intro 52430
+ 5 208
= 52432 0
= 208 0
imp 52433 52434
imp 232 52435
all 52436
= 16593 0
imp 52438 1468
ind 232
mp 52439 52440 23461
= 9 0
nz 8
law 52443
s 18
= 52445 1
+ 17 6
= 1 52447
addS 5 1
law 52449
refl 52432
law 52451
subst 52448 52432 9 52450 52452
subst 52446 52432 0 5748 52453
mp 52442 52444 52454
intro 52455
dne 52456
intro 52457
intro 52458
gen 52459
mp 52437 52441 52460
gen 52461
mp 234 52431 52462
intro 52463
spec 26426 1 26427
spec 22550 5 52465
spec 27405 1 27406
mp 123 52467 5748
mp 202 52468 5748
mp 201 52466 52469
mp 219 52470 5748
mp 27878 27879 52471
intro 52472
dne 52473
intro 52474
intro 52475
gen 52476
gen 52477
mp 230 52464 52478
intro 52479
mp 207 50717 5748
spec 1759 1 5748
+ 259 5
= 52483 1
= 1 148
refl 150
law 52486
subst 52485 150 17 5748 52487
subst 1708 17 150 52488 12537
= 52483 143
+ 51 4652
+ 127 208
+ 142 6
= 1 52493
= 52493 1
+ 142 6008
= 52496 1
+ 51 7268
= 52498 246
refl 19575
law 52500
subst 52499 128 4652 52331 52501
spec 18829 1 18834
subst 52497 19575 52491 52502 52503
= 52493 143
refl 52492
law 52506
subst 52505 208 246 31508 52507
subst 52495 19574 52491 52504 52508
subst 52494 52492 52491 52509 52507
+ 18863 1
+ 18825 5
= 52512 1
+ 18825 1
= 52514 18828
spec 6974 127 6975
spec 52515 1 52516
subst 52513 19575 52491 52502 52517
= 52483 13
refl 752
law 52520
subst 52519 282 18863 41912 52521
subst 52484 52511 52491 52518 52522
subst 52484 52491 52492 52510 52523
subst 52490 208 5 40791 52524
subst 52484 150 17 52489 52525
mp 3700 52482 52526
intro 52527
mp 1761 5748 52528
intro 52529
gen 52530
mp 211 52481 52531
intro 52532
dne 52533
mp 3703 5748 52534
intro 52535
= 127 128
subst 52537 0 1 22596 43988
subst 13874 25 5 5748 52538
mp 37 5748 52539
intro 52540
dne 52541
mp 3703 5748 52542
intro 52543
mp 207 52536 52544
intro 52545
dne 52546
mp 3703 5748 52547
intro 52548
gen 52549
mp 122 5748 52550
intro 52551
dne 52552
intro 52553
intro 52554
gen 52555
gen 52556
mp 226 52480 52557
intro 52558
= 8 183
imp 52560 89
all 52561
imp 52562 89
imp 3038 52563
all 52564
imp 221 52565
all 52566
imp 112 89
imp 52568 1822
all 52569
ind 221
mp 112 5748 28356
intro 52572
dne 52573
intro 52574
gen 52575
mp 52570 52571 52576
spec 190 1 5748
spec 189 17 52578
spec 31166 1 5748
imp 722 38765
spec 190 17 5748
spec 52581 1 52582
mp 136 52583 5748
subst 5443 208 5 40791 52584
mp 3703 5748 52585
intro 52586
mp 484 52580 52587
mp 476 52579 52588
subst 51099 208 5 40791 52589
mp 38019 5748 52590
intro 52591
gen 52592
mp 211 52481 52593
intro 52594
dne 52595
mp 52563 5748 52596
intro 52597
spec 112 6 5748
subst 31705 0 1 22596 52599
mp 52563 5748 52600
intro 52601
mp 207 52598 52602
intro 52603
dne 52604
intro 52605
gen 52606
intro 52607
gen 52608
mp 52567 52577 52609
mp 222 52559 52610
intro 52611
imp 52434 89
= 6 208
imp 52614 89
all 52615
imp 52616 89
imp 52613 52617
imp 213 52618
all 52619
= 0 208
imp 52621 89
all 52622
imp 52623 89
imp 1481 52624
ind 213
dne 42780
intro 52627
mp 52625 52626 52628
= 208 208
spec 52615 1 5748
refl 208
law 52632
mp 52630 52631 52633
intro 52634
intro 52635
intro 52636
gen 52637
mp 52620 52629 52638
mp 214 52612 52639
intro 52640
mp 201 52466 5748
spec 124 5 42076
subst 1687 5 1 5748 6045
mp 2585 52643 52644
mp 219 52642 52645
mp 27878 27879 52646
intro 52647
intro 52648
gen 52649
gen 52650
mp 205 52641 52651
intro 52652
nz 1
law 52654
= 52432 15129
+ 1 6
= 52657 16593
= 6 0
imp 52658 52659
= 16538 13
= 183 5
imp 52661 52662
all 52663
spec 46 208 5748
spec 52664 0 52665
spec 52660 5 52666
= 52447 1
= 1 15131
refl 15129
law 52670
subst 52669 15129 5 15135 52671
subst 49372 5 15129 52672 5748
+ 17 6008
= 52674 1
spec 17492 1 17497
subst 52675 6972 49369 49379 52676
= 52447 25
subst 52678 208 246 31508 52452
subst 52668 17480 49369 52677 52679
subst 52668 49369 7 49390 52680
subst 52668 7 15129 52673 52681
mp 52656 52667 52682
mp 52434 52655 52683
mp 89 5748 52684
intro 52685
gen 52686
mp 194 5748 52687
intro 52688
dne 52689
intro 52690
gen 52691
mp 197 52653 52692
intro 52693
spec 30996 1 5748
= 15227 208
= 1 150
refl 25
law 52698
subst 52697 25 5 5748 52699
subst 1687 5 25 52700 6045
= 15227 1
+ 51 42
s 25
= 1 15228
= 15228 1
+ 42 51
= 24816 1
+ 1 15087
spec 17481 17 17483
+ 1 15126
= 24821 8
refl 52711
law 52713
subst 52712 15126 15087 19543 52714
+ 9519 1
= 52716 17493
spec 22 17 17504
spec 52717 51 52718
subst 52708 52711 52709 52715 52719
subst 52708 52709 52703 52710 52720
s 42
= 1 24816
+ 42 0
s 52724
= 24837 208
add0 42
law 52727
refl 52725
law 52729
subst 52726 52724 42 52728 52730
addS 42 0
law 52732
subst 52708 52725 52722 52731 52733
refl 52707
law 52735
subst 52723 52707 52722 52734 52736
= 15228 208
refl 52704
law 52739
subst 52738 25 42 39910 52740
subst 52706 52722 52707 52737 52741
subst 52706 52707 52703 52721 52742
subst 52705 52704 52703 52743 52740
+ 18863 5
= 52745 1
= 24863 246
refl 17491
law 52748
subst 52747 25 42 39910 52749
= 52511 19575
spec 6974 17 6975
spec 52751 1 52752
subst 52746 17491 52703 52750 52753
= 15227 13
refl 184
law 52756
subst 52755 183 15087 19560 52757
subst 52702 49380 52703 52754 52758
subst 52702 52703 52704 52744 52759
subst 52696 25 5 52701 52760
mp 185 52695 52761
intro 52762
mp 30998 5748 52763
intro 52764
gen 52765
mp 122 5748 52766
intro 52767
dne 52768
intro 52769
gen 52770
gen 52771
mp 191 52694 52772
intro 52773
spec 145 1 5748
+ 128 5
= 52776 18
= 19628 128
= 7268 127
imp 52778 52779
= 45430 8
= 45429 5
imp 52781 52782
all 52783
spec 40 128 5748
spec 52784 17 52785
spec 52780 5 52786
+ 7268 17
= 52788 1
+ 1 9519
+ 148 5
= 1 52791
= 52791 1
+ 15702 5
= 52794 1
+ 5 4652
spec 32 127 17583
+ 17 7268
= 52798 25
refl 17493
law 52800
subst 52799 128 4652 52331 52801
spec 24829 1 24830
subst 52795 17493 52796 52802 52803
subst 52795 52796 52790 52797 52804
= 52791 13
refl 174
law 52807
subst 52806 150 9519 24853 52808
subst 52793 52716 52790 52805 52809
subst 52792 174 52790 52810 52808
+ 4652 5
+ 20095 17
= 52813 1
+ 1 150
+ 5 148
= 52816 8
refl 52815
law 52818
subst 52817 150 9519 24853 52819
+ 20095 1
= 52821 19578
spec 22 127 17504
spec 52822 5 52823
subst 52814 52815 52790 52820 52824
= 52788 42
refl 52776
law 52827
subst 52826 128 4652 52331 52828
subst 52789 52812 52790 52825 52829
subst 52789 52790 174 52811 52830
subst 52789 174 18 5748 52831
mp 52777 52787 52832
mp 129 52775 52833
intro 52834
mp 147 5748 52835
intro 52836
gen 52837
mp 177 5748 52838
intro 52839
dne 52840
intro 52841
gen 52842
gen 52843
gen 52844
mp 182 52774 52845
intro 52846
= 14754 161
imp 52848 89
all 52849
imp 52850 89
= 14053 1138
imp 52852 89
all 52853
imp 52854 89
+ 13737 1428
+ 1138 52856
= 52857 161
spec 52853 52856 5748
+ 2182 64
+ 14052 52860
= 52861 1058
= 1 7247
refl 636
law 52864
subst 52863 636 142 5748 52865
subst 2629 142 636 52866 10667
* 7247 5
+ 2182 52868
+ 14052 52869
* 7247 1
= 52870 52871
= 1 7268
refl 128
law 52874
subst 52873 128 17 5748 52875
subst 1708 17 128 52876 12537
= 52870 1
+ 13737 884
+ 24079 52879
+ 64 52880
* 636 128
* 7247 7268
= 1 52883
= 52883 1
* 16798 4652
* 16987 20095
= 52887 1
+ 64 13737
+ 24079 884
+ 52889 52890
+ 13012 2182
+ 937 4613
+ 52892 52893
= 52894 1
+ 13737 52890
+ 64 52896
+ 2182 52893
+ 13012 52898
= 52899 14991
+ 2182 46966
+ 937 41739
= 52901 52902
spec 49776 24079 49777
spec 52903 884 52904
refl 52897
law 52906
subst 52900 52896 52880 52905 52907
+ 52892 1
= 52909 52353
spec 47770 13737 47771
spec 52910 52890 52911
subst 52895 52897 52881 52908 52912
* 5 4652
* 261 4652
+ 52914 52915
* 17 20095
* 673 20095
+ 52917 52918
= 52919 1
+ 52889 52915
+ 52892 52918
= 52922 52909
= 52918 1
+ 1283 1138
+ 14652 14052
= 52926 1
+ 24079 1138
+ 937 14052
= 52929 46966
spec 24073 127 24074
refl 52928
law 52932
subst 52930 1138 884 52931 52933
+ 1 14052
= 52926 52935
refl 52925
law 52937
subst 52936 1283 24079 24089 52938
subst 52927 52928 52890 52934 52939
* 673 8
+ 14652 1554
= 52941 52942
spec 40606 1 40607
spec 52943 127 52944
subst 52924 52925 52890 52940 52945
refl 52921
law 52947
subst 52923 52915 52890 52946 52948
+ 1 52918
= 52919 52950
= 52917 1
+ 59 13737
+ 69 2182
= 52954 41740
refl 52953
law 52956
subst 52955 59 64 21109 52957
spec 47097 1 47098
spec 72 127 52959
subst 52952 52953 52889 52958 52960
refl 52916
law 52962
subst 52951 52914 52889 52961 52963
subst 52920 52921 52891 52949 52964
* 16987 1
+ 70 1554
= 52966 52967
* 150 1
+ 450 59
= 52969 52970
all 52971
spec 80 5 5748
spec 52972 261 52973
spec 52968 4652 52974
subst 52888 52916 52891 52965 52975
subst 52888 52891 52881 52913 52976
* 16798 128
* 16987 7268
= 52979 52966
refl 52978
law 52981
subst 52980 128 4652 52331 52982
* 1 7268
= 52883 52984
spec 13695 5 13696
refl 52882
law 52987
subst 52985 636 16798 52986 52988
subst 52885 52978 52886 52983 52989
subst 52885 52886 52881 52977 52990
subst 52884 52882 52881 52991 52988
+ 24079 13737
+ 64 52993
+ 884 52994
+ 937 2182
+ 13012 52996
+ 4613 52997
= 52998 1
+ 884 52993
+ 64 53000
+ 4613 52996
+ 13012 53002
= 53003 14991
= 53002 1
+ 884 13737
+ 24079 53006
+ 4613 2182
+ 937 53008
= 53009 46966
+ 4613 1
+ 1 4613
= 53011 53012
spec 15 884 5748
spec 53013 13737 53014
refl 53007
law 53016
subst 53010 53006 52879 53015 53017
+ 4613 46966
+ 937 53011
= 53019 53020
+ 20114 8
+ 20114 1
+ 5 53023
= 53022 53024
all 53025
spec 34 884 5748
spec 53026 24079 53027
spec 53021 13737 53028
subst 53005 53007 52880 53018 53029
refl 53001
law 53031
subst 53004 53000 52880 53030 53032
+ 4613 14991
+ 13012 53011
= 53034 53035
spec 53026 64 53027
spec 53036 52993 53037
subst 52999 53001 52881 53033 53038
* 636 1
+ 13737 53040
+ 884 53041
+ 4613 52869
= 53043 53011
= 52869 1
+ 64 24079
+ 13737 53046
+ 13012 937
+ 2182 53048
= 53049 1
+ 13737 24079
+ 64 53051
+ 2182 937
+ 13012 53053
= 53054 14991
spec 41741 24079 41742
refl 53052
law 53057
subst 53055 53051 52993 53056 53058
spec 52354 24079 52355
subst 53050 53052 52994 53059 53060
= 52869 41739
= 52868 1
* 16798 1
* 16987 5
= 53065 1
+ 59 1283
+ 69 14652
= 53068 1
+ 64 1283
+ 13012 14652
= 53071 14991
refl 53070
law 53073
subst 53072 1283 24079 24089 53074
= 53068 40575
refl 53067
law 53077
subst 53076 59 64 21109 53078
subst 53069 53070 53046 53075 53079
spec 52968 1 52974
subst 53066 53067 53046 53080 53081
= 52868 64
refl 53040
law 53084
subst 53083 636 16798 52986 53085
subst 53063 53064 53046 53082 53086
refl 53041
law 53088
subst 53062 53040 53046 53087 53089
subst 53045 53047 52994 53061 53090
refl 53042
law 53092
subst 53044 53041 52994 53091 53093
+ 1 52869
= 52870 53095
+ 1138 53041
refl 53097
law 53098
subst 53096 1138 884 52931 53099
subst 52878 53042 52995 53094 53100
subst 52878 52995 52881 53039 53101
subst 52878 52881 52882 52992 53102
subst 52872 128 17 52877 53103
subst 52862 636 142 52867 53104
mp 52858 52859 53105
intro 53106
mp 52855 5748 53107
intro 53108
gen 53109
mp 131 5748 53110
intro 53111
dne 53112
mp 52851 5748 53113
intro 53114
gen 53115
mp 146 5748 53116
intro 53117
dne 53118
intro 53119
intro 53120
gen 53121
gen 53122
gen 53123
gen 53124
mp 173 52847 53125
intro 53126
+ 3614 1
= 53128 148
imp 53129 89
all 53130
imp 53131 89
+ 1141 1
= 53133 3614
imp 53134 89
all 53135
imp 53136 89
+ 3614 8
= 53138 148
spec 53135 8 5748
+ 1141 18
= 53141 4652
= 53141 7254
= 53141 1
+ 5 24890
+ 1 53145
+ 636 128
+ 7247 7268
= 1 53148
= 53148 1
+ 16798 4652
+ 16987 20095
= 53152 1
+ 1 24890
+ 5 53154
spec 32 24890 17583
+ 261 4652
+ 5 53157
+ 673 20095
+ 17 53159
= 53160 25
= 53159 1
+ 1 3614
+ 5 1141
= 53164 8
spec 13695 127 13696
refl 53163
law 53167
subst 53165 3614 24890 53166 53168
+ 680 8
+ 5 2275
= 53170 53171
all 53172
spec 34 261 5748
spec 53173 1 53174
spec 18878 127 53175
subst 53162 53163 53154 53169 53176
refl 53158
law 53178
subst 53161 53157 53154 53177 53179
spec 17564 4652 17565
subst 53153 53158 53155 53180 53181
subst 53153 53155 53146 53156 53182
+ 16798 128
+ 16987 7268
= 53185 17562
refl 53184
law 53187
subst 53186 128 4652 52331 53188
+ 1 7268
= 53148 53190
refl 53147
law 53192
subst 53191 636 16798 52986 53193
subst 53150 53184 53151 53189 53194
subst 53150 53151 53146 53183 53195
subst 53149 53147 53146 53196 53193
+ 24890 13
+ 142 673
+ 53199 9529
= 53200 1
+ 127 17467
+ 142 17547
= 53203 1
+ 127 16798
+ 1 53205
+ 142 16987
+ 5 53207
= 53208 8
+ 142 25
= 53210 24828
spec 18832 5 18833
spec 53211 261 53212
refl 53206
law 53214
subst 53209 53205 53145 53213 53215
spec 19579 16798 47442
subst 53204 53206 53146 53216 53217
+ 261 13
+ 127 53219
+ 673 9529
+ 142 53221
= 53222 143
= 53221 1
+ 1 636
+ 5 7247
= 53226 8
refl 53225
law 53228
subst 53227 636 16798 52986 53229
spec 18878 5 53175
subst 53224 53225 17467 53230 53231
refl 53220
law 53233
subst 53223 53219 17467 53232 53234
+ 53199 1
+ 142 1503
= 53236 53237
spec 18850 261 18851
spec 53238 13 53239
subst 53201 53220 53202 53235 53240
subst 53201 53202 53146 53218 53241
+ 24890 8
+ 53199 18
= 53244 53236
refl 53243
law 53246
subst 53245 8 13 17539 53247
+ 1 18
= 53141 53249
refl 53138
law 53251
subst 53250 3614 24890 53166 53252
subst 53144 53243 53198 53248 53253
subst 53144 53198 53146 53242 53254
subst 53144 53146 53147 53197 53255
subst 53143 128 17 52877 53256
subst 53142 636 142 52867 53257
mp 53139 53140 53258
intro 53259
mp 53137 5748 53260
intro 53261
gen 53262
mp 131 5748 53263
intro 53264
dne 53265
mp 53132 5748 53266
intro 53267
gen 53268
mp 146 5748 53269
intro 53270
dne 53271
intro 53272
intro 53273
gen 53274
gen 53275
gen 53276
gen 53277
mp 160 53127 53278
intro 53279
= 19577 17
spec 2975 8 5748
+ 261 18
= 53283 1
= 53283 13
= 1 45429
subst 53286 7268 127 5748 45542
subst 2620 127 7268 53287 6951
+ 1 20095
+ 45429 5
= 1 53290
= 53290 1
+ 20162 5
= 53293 1
+ 5 18885
spec 32 142 17583
+ 17 636
= 53297 25
spec 18839 1 18840
refl 19578
law 53300
subst 53298 143 18885 53299 53301
+ 20162 1
+ 17 1344
= 53303 53304
spec 9574 142 9575
spec 53305 1 53306
subst 53294 19578 53295 53302 53307
subst 53294 53295 53289 53296 53308
= 53290 13
spec 18839 5 18840
refl 19628
law 53312
subst 53310 7268 20095 53311 53313
subst 53292 52821 53289 53309 53314
subst 53291 19628 53289 53315 53313
+ 142 13
+ 261 9529
= 53318 1
+ 5 45429
= 53320 8
refl 53190
law 53322
subst 53321 7268 20095 53311 53323
spec 18879 1 18880
spec 18831 5 53325
subst 53319 53190 53289 53324 53326
= 53283 1344
refl 19577
law 53329
subst 53328 8 13 17539 53330
subst 53284 53317 53289 53327 53331
subst 53284 53289 19628 53316 53332
subst 53285 7268 127 53288 53333
subst 53284 128 17 52877 53334
mp 53281 53282 53335
intro 53336
mp 2977 5748 53337
intro 53338
gen 53339
mp 131 5748 53340
intro 53341
dne 53342
mp 1329 5748 53343
intro 53344
gen 53345
mp 131 5748 53346
intro 53347
dne 53348
intro 53349
intro 53350
gen 53351
gen 53352
gen 53353
mp 141 53280 53354
intro 53355
spec 121 0 5748
= 15131 1
subst 53358 5 1 5748 15135
mp 23455 53357 53359
intro 53360
intro 53361
gen 53362
gen 53363
mp 126 53356 53364
intro 53365
= 4689 208
spec 115 51 5748
= 1 6
subst 53369 208 246 31508 52633
subst 31489 246 208 53370 31487
mp 53367 53368 53371
intro 53372
gen 53373
mp 118 53366 53374
intro 53375
spec 110 1 5748
mp 3 53377 38528
intro 53378
gen 53379
mp 113 53376 53380
intro 53381
= 16593 1
spec 105 0 5748
mp 53383 53384 16602
intro 53385
gen 53386
mp 108 53382 53387
intro 53388
= 25429 0
spec 100 0 5748
mul0 1
law 53392
mp 53390 53391 53393
intro 53394
gen 53395
mp 103 53389 53396
intro 53397
spec 95 1 5748
mp 56 53399 24939
intro 53400
gen 53401
mp 98 53398 53402
intro 53403
spec 90 51 5748
mp 53 53405 25018
intro 53406
gen 53407
mp 93 53404 53408
intro 53409
* 69 208
* 17 236
= 53411 53412
imp 84 53413
all 53414
* 5 25429
= 25431 53416
ind 84
= 16649 70
= 1 39021
refl 25429
law 53421
subst 53420 25429 0 53393 53422
refl 39021
law 53424
subst 53419 0 25429 53423 53425
= 1 16649
mul0 5
law 53428
subst 53427 39021 0 53429 53425
subst 5753 39021 53416 53426 53430
mul0 59
law 53432
subst 25425 0 53416 53431 53433
mp 53417 53418 53434
* 529 6
= 53436 1
+ 82 69
+ 5243 529
= 53439 1
+ 83 69
+ 49977 529
= 53442 1
+ 59 5
* 17 53444
+ 69 17
* 127 53446
= 53447 450
= 1 4979
mulS 5 1
law 53450
refl 236
law 53452
subst 53449 236 53444 53451 53453
refl 53445
law 53455
subst 53448 53444 236 53454 53456
= 1 53447
* 127 1835
+ 49977 450
= 53459 53460
spec 15114 59 15115
spec 53461 5 53462
subst 53458 53445 53441 53463 53456
subst 53443 53445 53412 53457 53464
= 53439 15101
refl 53438
law 53467
subst 53466 82 83 5748 53468
subst 53440 53441 53412 53465 53469
mulS 69 1
law 53471
subst 53437 53438 53412 53470 53472
intro 53473
gen 53474
mp 53415 53435 53475
gen 53476
gen 53477
mp 87 53410 53478
intro 53479
* 2373 5
= 53481 1
* 1 18
* 5 2373
= 53484 1
+ 1379 64
+ 13737 13012
= 53487 1
+ 70 64
+ 163 13012
= 53490 4914
spec 66 1 5748
spec 65 5 53492
refl 53489
law 53494
subst 53491 64 59 53493 53495
= 53487 14984
spec 65 17 53492
refl 53486
law 53499
subst 53497 1379 70 53498 53500
subst 53488 53489 77 53496 53501
spec 25009 5 25011
subst 53485 53486 77 53502 53503
* 2373 1
* 1 2373
= 53505 53506
spec 66 18 5748
spec 53507 1 53508
subst 53482 53483 77 53504 53509
gen 53510
gen 53511
gen 53512
mp 81 53480 53513
intro 53514
* 17 52432
+ 69 235
= 53516 53517
imp 72 53518
all 53519
* 5 16593
+ 59 39021
= 53521 53522
ind 72
* 17 15129
= 53525 1
= 69 1
+ 59 0
+ 69 0
= 53529 1835
refl 53528
law 53531
subst 53530 0 39021 53430 53532
= 1 53529
add0 59
law 53535
subst 53534 53528 59 53536 53532
subst 53527 53528 53522 53533 53537
= 53525 70
refl 53521
law 53540
subst 53539 16593 1 16602 53541
subst 53526 59 53522 53538 53542
mp 53523 53524 53543
* 127 52447
= 53545 1
* 17 9
* 127 52445
= 53548 1
+ 68 17
* 127 18
+ 53551 127
= 53552 1
+ 71 17
+ 529 163
+ 53555 127
= 53556 1
+ 70 17
+ 69 53558
+ 163 127
+ 529 53560
= 53561 2028
mulS 17 1
law 53563
subst 52155 235 53558 53564 52157
refl 53559
law 53566
subst 53562 53558 235 53565 53567
+ 53555 1
+ 529 4914
= 53569 53570
+ 22568 1
+ 2059 8
= 53572 53573
all 53574
spec 23 69 5748
spec 53575 70 53576
spec 53571 17 53577
subst 53557 53559 53517 53568 53578
= 53552 4652
refl 53550
law 53581
subst 53580 68 71 5748 53582
subst 53553 53554 53517 53579 53583
mulS 17 8
law 53585
subst 53549 53550 53517 53584 53586
= 53545 450
refl 53516
law 53589
subst 53588 52432 9 52450 53590
subst 53546 53547 53517 53587 53591
intro 53592
gen 53593
mp 53520 53544 53594
gen 53595
gen 53596
mp 75 53515 53597
intro 53598
= 236 50736
imp 65 53600
all 53601
= 25429 48
ind 65
= 39021 1
subst 42176 48 0 42175 42178
subst 53605 0 48 53606 53393
mp 53603 53604 53607
= 4979 1
= 53446 1
+ 64 5
= 1 27421
spec 62 1 5748
spec 61 5 53613
refl 50736
law 53615
subst 53612 50736 53611 53614 53616
= 53446 42
refl 53444
law 53619
subst 53618 59 64 5748 53620
subst 53610 53611 50736 53617 53621
subst 53609 53444 50736 53622 53451
intro 53623
gen 53624
mp 53602 53608 53625
gen 53626
mp 67 53599 53627
intro 53628
* 6 208
+ 236 208
= 53630 53631
imp 61 53632
all 53633
+ 25429 0
= 50863 53635
ind 61
= 50867 1
+ 39021 0
= 1 53639
add0 25429
law 53641
refl 53635
law 53643
subst 53640 53635 25429 53642 53644
subst 5753 25429 53635 53645 53423
subst 53638 0 53635 53646 50871
mp 53636 53637 53647
* 183 6
= 53649 1
+ 3335 183
= 53651 1
+ 60 6
+ 69 5
+ 53654 183
= 53655 1
+ 60 5
s 53657
+ 53654 17
s 53659
= 53660 1
+ 53444 1
s 53662
+ 53446 5
s 53664
= 53665 1
+ 53444 208
+ 53446 6
= 53668 52657
refl 53667
law 53670
subst 53669 53444 236 53454 53671
= 1 53668
addS 53444 1
law 53674
subst 53673 53667 53663 53675 53671
subst 53666 53667 53631 53672 53676
= 53660 208
+ 53654 1
+ 1835 5
= 53679 53680
+ 619 1
+ 2028 5
= 53682 53683
all 53684
spec 29 59 5748
spec 53685 1 53686
spec 53681 5 53687
refl 53658
law 53689
subst 53678 53657 53662 53688 53690
subst 53661 53663 53631 53677 53691
addS 60 5
law 53693
subst 53656 53658 53631 53692 53694
= 53651 16538
subst 53696 58 60 5748 50988
subst 53652 53653 53631 53695 53697
mulS 6 1
law 53699
subst 53650 50986 53631 53698 53700
intro 53701
gen 53702
mp 53634 53648 53703
gen 53704
mp 63 53629 53705
intro 53706
* 51 208
= 53708 208
imp 56 53709
all 53710
* 51 0
= 53712 0
ind 56
mul0 51
law 53715
mp 53713 53714 53716
* 51 6
= 53718 1
+ 55 51
+ 379 51
= 53721 1
+ 55 0
s 53723
+ 379 0
s 53725
= 53726 1
subst 31501 55 1 5748 31503
= 53726 208
add0 55
law 53730
refl 53724
law 53732
subst 53729 53723 55 53731 53733
subst 53727 31476 208 53728 53734
addS 55 0
law 53736
subst 53722 53724 208 53735 53737
mulS 51 1
law 53739
subst 53719 53720 208 53738 53740
intro 53741
gen 53742
mp 53711 53717 53743
mp 57 53707 53744
intro 53745
= 25000 1
+ 25429 1
+ 39021 5
= 53749 1
= 53749 13
refl 53748
law 53752
subst 53751 25429 0 53393 53753
subst 53750 2 1 38528 53754
mulS 1 0
law 53756
subst 53747 53748 1 53755 53757
gen 53758
mp 54 53746 53759
intro 53760
* 0 208
= 53762 0
imp 49 53763
all 53764
= 3024 0
ind 49
mp 53766 53767 31942
* 0 6
= 53769 1
+ 48 0
+ 38529 0
= 53772 1
add0 48
law 53774
subst 53773 48 0 5748 53775
mulS 0 1
law 53777
subst 53770 53771 0 53776 53778
intro 53779
gen 53780
mp 53765 53768 53781
mp 50 53761 53782
intro 53783
= 128 25
imp 53785 21633
= 143 8
imp 53787 38589
all 53788
spec 40 17 5748
spec 53789 5 53790
spec 53786 1 53791
= 150 1
spec 14 5 31486
subst 9520 13 8 53794 5748
subst 53793 42 8 53795 39910
mp 36 53792 53796
intro 53797
gen 53798
gen 53799
gen 53800
mp 47 53784 53801
intro 53802
+ 17 208
= 53804 52432
imp 53805 37
imp 38 53806
all 53807
= 15129 16593
imp 53809 119
ind 38
subst 53358 16593 1 16602 5748
subst 2074 15129 1 53812 52672
intro 53813
mp 53810 53811 53814
= 52704 9
inj 25 8
law 53817
= 24811 1
subst 53819 52432 9 52450 5748
= 1 24811
addS 17 1
law 53822
refl 53804
law 53824
subst 53821 53804 52704 53823 53825
subst 52706 53804 9 53820 53826
mp 53816 53818 53827
mp 36 5748 53828
intro 53829
intro 53830
gen 53831
mp 53808 53815 53832
gen 53833
gen 53834
mp 41 53803 53835
intro 53836
+ 127 18
= 53838 1
+ 2373 5
= 53840 1
+ 9531 1
= 53842 47688
spec 9574 17 9575
spec 53843 1 53844
= 53840 13
refl 19
law 53847
subst 53846 18 9529 9559 53848
subst 53841 17502 31 53845 53849
= 1 53840
= 5408 47687
spec 19630 5 19631
spec 53852 1 53853
subst 53851 19 20 53854 53848
subst 53839 19 31 53850 53855
gen 53856
gen 53857
gen 53858
mp 35 53837 53859
intro 53860
+ 17 13
+ 150 17
= 1 53863
spec 19630 1 19631
spec 9573 5 53865
refl 26
law 53867
subst 53864 26 53862 53866 53868
= 53838 128
refl 20
law 53871
subst 53870 8 13 17539 53872
subst 53839 53862 26 53869 53873
subst 53841 20 26 53874 53854
gen 53875
gen 53876
gen 53877
mp 30 53861 53878
intro 53879
+ 18 208
+ 17 52432
= 53881 53882
imp 21 53883
all 53884
+ 8 0
+ 5 16593
= 53886 53887
ind 21
+ 18 0
= 53890 1
= 18 25
subst 53892 1 16593 16605 35630
add0 8
law 53894
subst 53891 8 53887 53893 53895
mp 53888 53889 53896
+ 2373 6
= 53898 1
s 19
s 53840
= 53901 1
s 20
s 53838
= 53904 1
+ 17 9
+ 127 52445
= 53907 128
refl 53906
law 53909
subst 53908 9 52432 52453 53910
= 1 53907
addS 17 8
law 53913
subst 53912 53906 53903 53914 53910
subst 53905 53906 53882 53911 53915
= 53901 208
refl 53900
law 53918
subst 53917 19 20 5748 53919
subst 53902 53903 53882 53916 53920
addS 18 1
law 53922
subst 53899 53900 53882 53921 53923
intro 53924
gen 53925
mp 53885 53897 53926
gen 53927
gen 53928
mp 24 53880 53929
intro 53930
= 52432 49364
imp 14 53932
all 53933
= 16593 2
ind 14
= 1 8494
refl 2
law 53938
subst 53937 2 1 38528 53939
subst 23455 1 2 53940 16602
mp 53935 53936 53941
s 13
= 1 49367
spec 11 1 5748
spec 10 5 53945
subst 53944 49364 53943 53946 49395
= 52445 208
refl 9
law 53949
subst 53948 8 13 5748 53950
subst 52446 53943 49364 53947 53951
subst 52668 9 49364 53952 52450
intro 53953
gen 53954
mp 53934 53942 53955
gen 53956
mp 16 53931 53957
intro 53958
+ 6 208
s 52432
= 53960 53961
imp 10 53962
all 53963
+ 208 0
= 53965 31490
ind 10
+ 6 0
= 53968 1
subst 52614 1 16593 16605 52633
add0 208
law 53971
subst 53969 208 31490 53970 53972
mp 53966 53967 53973
+ 183 6
= 53975 1
s 7
s 49370
= 53978 1
s 9
s 52445
= 53981 208
refl 53980
law 53983
subst 53982 9 52432 52453 53984
= 53978 208
refl 53977
law 53987
subst 53986 7 9 5748 53988
subst 53979 53980 53961 53985 53989
addS 6 1
law 53991
subst 53976 53977 53961 53990 53992
intro 53993
gen 53994
mp 53964 53974 53995
gen 53996
mp 12 53959 53997
intro 53998
+ 0 208
= 54000 208
imp 3 54001
all 54002
= 31937 0
ind 3
mp 54004 54005 31939
+ 0 6
= 54007 1
s 2
s 8494
= 54010 208
refl 54009
law 54012
subst 54011 2 1 5748 54013
addS 0 1
law 54015
subst 54008 54009 208 54014 54016
intro 54017
gen 54018
mp 54003 54006 54019
mp 4 53999 54020"
run_cmd BertrandSupportMeta.Checked.install ``target ``certificate `BertrandSupportReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ BertrandSupportKernel.Derives .pa [] target :=
  (BertrandSupportKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : BertrandSupportKernel.Env) : BertrandSupportKernel.Holds ρ target :=
  BertrandSupportKernel.accept_sound verified ρ
theorem paConsistent : ¬ BertrandSupportKernel.Derives .pa [] .bot := BertrandSupportKernel.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4)))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n5) = n4) → False)) → False)))) → ((((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n1 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((Nat.succ (Nat.succ (Nat.succ 0))) * n1) + n4) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n4) = n0) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n6) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n6)))) → False)) → False) → ((∀ n10 : Nat, ((((((∀ n11 : Nat, (((n6 + n11) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → (((((n2 = 0) → (n8 = 0)) → (((((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n6)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n11 * n10) = n2) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n6) → False)) → False) → (((n2 = 0) → False) → (((∀ n11 : Nat, (((n6 * n11) = n10) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n6) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n6)))) → False)) → False) → False) → (n8 = 0)) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n6)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n8) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n7 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3)))))))))) :=
  BertrandSupportKernel.export_negative verified BertrandSupportKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n0)) → ((∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n4)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4))))) → ((∃ n5 : Nat, (((Nat.succ n0) + n5) = n4)) → (∃ n5 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n5) = n4))))) → (((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n1 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((((Nat.succ (Nat.succ (Nat.succ 0))) * n1) + n4) = ((Nat.succ (Nat.succ 0)) * n0)))))) → ((((∃ n4 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n4) = n0)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (∃ n8 : Nat, (∃ n9 : Nat, (((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n6)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n6)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n6))))) → (∃ n10 : Nat, (((∃ n11 : Nat, ((n6 + n11) = (Nat.succ 0))) → (n8 = 0)) ∧ (((n2 = 0) → (n8 = 0)) ∧ ((∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n6)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n6))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ ((n11 * n10) = n2))) ∧ ((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n6)) → (((n2 = 0) → False) → ((∃ n11 : Nat, ((n6 * n11) = n10)) → False)))))))) ∧ ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n6)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n6)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n6))))) → False) → (n8 = 0))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n6)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n6))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n8) * n11))) + n9)))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n7 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n9))))))))))))))))) → (n2 = n3)))))))))) :=
  BertrandSupportKernel.export_correct verified BertrandSupportKernel.emptyEnv em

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
end BertrandSupportReplay
