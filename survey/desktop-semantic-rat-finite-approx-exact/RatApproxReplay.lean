-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact RatApproxReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace RatApproxPA.Peanis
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

end RatApproxPA.Peanis



namespace RatApproxPA.Peanis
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

end RatApproxPA.Peanis



namespace RatApproxPA.Peanis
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

end RatApproxPA.Peanis



namespace RatApproxPA.Peanis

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

end RatApproxPA.Peanis



namespace RatApproxPA.Peanis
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

end RatApproxPA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace RatApproxPA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``RatApproxPA.Peanis.Term.var
  | "z" => some ``RatApproxPA.Peanis.Term.zero
  | "s" => some ``RatApproxPA.Peanis.Term.succ
  | "+" => some ``RatApproxPA.Peanis.Term.add
  | "*" => some ``RatApproxPA.Peanis.Term.mul
  | "bot" => some ``RatApproxPA.Peanis.Form.bot
  | "=" => some ``RatApproxPA.Peanis.Form.eq
  | "in" => some ``RatApproxPA.Peanis.Form.mem
  | "imp" => some ``RatApproxPA.Peanis.Form.imp
  | "all" => some ``RatApproxPA.Peanis.Form.allN
  | "allS" => some ``RatApproxPA.Peanis.Form.allS
  | "refl" => some ``RatApproxPA.Peanis.Law.refl
  | "inj" => some ``RatApproxPA.Peanis.Law.injective
  | "nz" => some ``RatApproxPA.Peanis.Law.nonzero
  | "add0" => some ``RatApproxPA.Peanis.Law.addZero
  | "addS" => some ``RatApproxPA.Peanis.Law.addSucc
  | "mul0" => some ``RatApproxPA.Peanis.Law.mulZero
  | "mulS" => some ``RatApproxPA.Peanis.Law.mulSucc
  | "?" => some ``RatApproxPA.Peanis.Proof.hole
  | "hyp" => some ``RatApproxPA.Peanis.Proof.hyp
  | "law" => some ``RatApproxPA.Peanis.Proof.law
  | "intro" => some ``RatApproxPA.Peanis.Proof.intro
  | "mp" => some ``RatApproxPA.Peanis.Proof.app
  | "dne" => some ``RatApproxPA.Peanis.Proof.dne
  | "gen" => some ``RatApproxPA.Peanis.Proof.genN
  | "genS" => some ``RatApproxPA.Peanis.Proof.genS
  | "spec" => some ``RatApproxPA.Peanis.Proof.specN
  | "specS" => some ``RatApproxPA.Peanis.Proof.specS
  | "subst" => some ``RatApproxPA.Peanis.Proof.subst
  | "ind" => some ``RatApproxPA.Peanis.Proof.ind
  | "comp" => some ``RatApproxPA.Peanis.Proof.comp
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

elab "ratapprox_pa_table% " table:str : term => readTable constructorName table.getString

end RatApproxPA.Peanis.Export



namespace RatApproxPA.PeanisMeta.Direct
open RatApproxPA.Peanis Lean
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
  | term (t : RatApproxPA.Peanis.Term)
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

def termM : RatApproxPA.Peanis.Term → M Expr
  | .var n => do aM ``RatApproxPA.Peanis.Term.var #[← natM n]
  | .zero => cM ``RatApproxPA.Peanis.Term.zero
  | .succ x => do aM ``RatApproxPA.Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``RatApproxPA.Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``RatApproxPA.Peanis.Term.mul #[← termM x,← termM y]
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

end RatApproxPA.PeanisMeta.Direct

open RatApproxPA.Peanis Lean
namespace RatApproxPA.PeanisMeta.Checked
open RatApproxPA.PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (RatApproxPA.Peanis.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : RatApproxPA.Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : RatApproxPA.Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end RatApproxPA.PeanisMeta.Checked

namespace RatApproxPA.PeanisMeta.Checked
open RatApproxPA.Peanis Lean Direct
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
end RatApproxPA.PeanisMeta.Checked



namespace RatApproxReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : RatApproxPA.Peanis.Form :=
  ratapprox_pa_table% "z
s 0
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
= 3 10
imp 11 6
all 12
imp 13 6
v n1
* 15 2
v n6
= 16 17
imp 18 6
all 19
imp 20 6
v n5
= 16 22
imp 23 6
all 24
imp 25 6
= 2 1
imp 26 27
imp 21 28
all 29
= 16 4
imp 31 6
all 32
imp 33 6
v n3
= 16 35
imp 36 6
all 37
imp 38 6
imp 39 27
imp 34 40
all 41
* 15 10
s 43
+ 44 2
= 45 4
imp 46 6
all 47
imp 48 6
* 4 15
+ 50 2
* 10 35
= 51 52
+ 35 10
+ 54 2
+ 22 4
= 55 56
imp 57 6
all 58
imp 59 6
imp 53 60
+ 52 2
= 62 50
imp 63 60
+ 50 52
= 2 65
imp 66 60
imp 67 6
imp 64 68
imp 69 6
imp 70 6
imp 61 71
imp 72 6
imp 49 73
imp 42 74
imp 30 75
imp 14 76
imp 9 77
all 78
all 79
all 80
all 81
all 82"
noncomputable def certificate : RatApproxPA.Peanis.Proof :=
  ratapprox_pa_table% "z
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
imp 188 123
all 246
all 247
= 7 17
imp 249 89
all 250
imp 251 89
imp 215 252
all 253
all 254
s 163
+ 256 1
= 257 69
imp 258 89
all 259
imp 260 89
s 127
+ 262 1
= 263 17
imp 264 89
all 265
imp 266 89
imp 261 267
all 268
all 269
all 270
s 142
+ 272 1
= 273 127
imp 274 89
all 275
imp 276 89
s 148
+ 278 1
= 279 150
imp 280 89
all 281
imp 282 89
imp 123 283
imp 277 284
all 285
all 286
all 287
all 288
+ 51 1
= 290 5
imp 291 89
all 292
imp 293 89
= 25 69
imp 295 89
all 296
imp 297 89
imp 294 298
all 299
all 300
= 70 5
imp 302 89
all 303
imp 304 89
imp 207 123
imp 305 306
all 307
all 308
imp 231 89
all 310
imp 311 89
imp 312 206
all 313
= 59 17
imp 315 89
all 316
imp 317 89
imp 318 318
imp 102 319
all 320
imp 321 89
imp 92 322
imp 323 89
imp 324 89
imp 102 325
imp 326 89
all 327
imp 294 212
all 329
= 290 6
imp 331 89
all 332
imp 333 89
all 334
= 7 262
imp 336 89
all 337
imp 338 89
* 262 1
+ 340 5
= 341 17
imp 342 89
all 343
imp 344 89
imp 345 89
imp 339 346
imp 347 89
imp 348 89
all 349
imp 350 89
all 351
all 352
= 7 127
imp 354 89
all 355
imp 356 89
+ 69 1
= 358 127
imp 359 89
imp 357 360
imp 361 89
imp 362 89
all 363
imp 364 89
imp 365 89
all 366
imp 367 89
imp 294 368
all 369
all 370
= 17 0
= 1 127
imp 372 373
= 290 127
imp 375 89
all 376
imp 377 89
* 127 1
+ 379 5
= 380 142
imp 381 89
all 382
imp 383 89
imp 384 89
imp 357 385
imp 386 89
imp 378 387
imp 388 89
imp 374 389
imp 390 89
imp 362 391
all 392
all 393
all 394
all 395
= 5 0
= 1 17
imp 397 398
= 290 17
imp 400 89
all 401
imp 402 89
+ 70 5
= 404 127
imp 405 89
all 406
imp 407 89
imp 408 89
imp 252 409
imp 410 89
imp 403 411
imp 412 89
imp 399 413
imp 414 89
imp 415 89
all 416
imp 417 89
all 418
all 419
= 59 127
imp 421 89
all 422
imp 423 89
= 59 142
imp 425 89
all 426
imp 427 89
imp 424 318
imp 428 429
all 430
imp 431 89
imp 318 432
imp 433 89
imp 434 89
imp 424 435
imp 436 89
imp 428 318
imp 424 438
all 439
imp 440 89
imp 424 441
imp 442 89
imp 443 89
imp 318 444
imp 445 89
imp 437 446
all 447
all 448
all 449
= 379 17
imp 451 89
all 452
imp 453 89
= 379 18
imp 455 89
all 456
imp 457 89
= 379 5
imp 459 89
all 460
imp 461 89
imp 458 462
imp 454 463
all 464
all 465
all 466
imp 458 454
imp 462 468
all 469
all 470
all 471
+ 17 163
+ 0 379
= 473 474
imp 475 89
all 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 481 305
all 482
all 483
v n5
* 485 5
+ 142 486
* 485 1
+ 127 488
= 487 489
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
+ 127 486
+ 17 488
= 497 498
imp 499 89
all 500
imp 501 89
imp 502 89
all 503
imp 504 89
= 487 498
imp 506 89
all 507
imp 508 89
imp 509 89
all 510
imp 511 89
imp 505 512
imp 496 513
all 514
all 515
all 516
all 517
* 142 5
+ 127 519
* 142 1
+ 17 521
= 520 522
imp 523 89
all 524
imp 525 89
imp 526 89
all 527
imp 528 89
+ 17 519
+ 127 521
= 530 531
imp 532 89
all 533
imp 534 89
imp 535 89
all 536
imp 537 89
imp 529 538
all 539
all 540
all 541
= 521 127
imp 543 89
all 544
imp 545 89
imp 529 505
imp 546 547
all 548
all 549
all 550
all 551
imp 305 481
all 553
all 554
= 59 485
imp 556 89
all 557
imp 558 89
imp 559 318
imp 428 560
all 561
imp 562 89
imp 428 563
imp 564 89
imp 565 89
imp 424 566
imp 567 89
imp 424 560
all 569
imp 570 89
imp 428 571
imp 572 89
imp 573 89
imp 318 574
imp 575 89
imp 568 576
imp 496 577
all 578
all 579
all 580
all 581
imp 372 397
= 7 142
imp 584 89
all 585
imp 586 89
* 127 17
+ 588 1
= 589 142
imp 590 89
imp 587 591
imp 592 89
imp 593 89
all 594
imp 595 89
imp 378 596
imp 597 89
imp 583 598
imp 599 89
imp 362 600
all 601
all 602
all 603
all 604
imp 397 206
imp 403 365
imp 607 89
imp 606 608
imp 609 89
imp 610 89
all 611
imp 612 89
all 613
all 614
s 485
= 273 616
imp 617 89
all 618
imp 619 89
* 272 5
+ 621 127
= 622 485
* 272 1
+ 624 17
= 625 485
imp 626 219
imp 623 627
imp 620 628
all 629
all 630
all 631
all 632
all 633
all 634
= 263 485
imp 636 89
all 637
imp 638 89
* 142 127
+ 640 17
= 641 485
imp 642 89
imp 639 643
imp 644 89
= 7 485
imp 646 89
all 647
imp 648 89
+ 519 1
= 650 485
imp 651 89
imp 649 652
imp 653 89
= 127 5
= 17 1
imp 656 89
imp 655 657
imp 658 89
imp 654 659
imp 645 660
all 661
all 662
all 663
all 664
all 665
all 666
imp 391 362
imp 600 668
imp 378 669
all 670
all 671
all 672
all 673
imp 391 359
imp 600 675
all 676
all 677
all 678
all 679
+ 142 379
= 473 681
imp 682 89
all 683
imp 684 89
imp 685 89
all 686
imp 687 89
imp 415 688
all 689
all 690
all 691
= 127 0
= 5 17
imp 693 694
= 290 142
imp 696 89
all 697
imp 698 89
= 184 142
imp 700 89
all 701
imp 702 89
+ 521 17
= 704 127
imp 705 89
all 706
imp 707 89
imp 708 89
imp 703 709
imp 710 89
imp 699 711
imp 712 89
imp 695 713
imp 714 89
imp 559 438
all 716
imp 717 89
imp 424 718
imp 719 89
imp 720 89
imp 428 721
imp 722 89
imp 576 723
imp 715 724
all 725
all 726
all 727
all 728
= 25 127
imp 730 89
all 731
imp 732 89
imp 437 89
all 734
imp 735 89
imp 733 736
all 737
all 738
all 739
all 736
all 741
imp 305 462
imp 454 743
all 744
all 745
all 746
* 588 1
= 748 163
imp 749 89
all 750
imp 751 89
imp 305 752
all 753
all 754
all 755
imp 372 89
imp 752 305
imp 757 758
all 759
all 760
all 761
= 379 485
imp 763 89
all 764
imp 765 89
= 379 142
imp 767 89
all 768
imp 769 89
v n6
= 59 771
imp 772 89
all 773
imp 774 89
imp 559 428
imp 775 776
all 777
imp 778 89
imp 770 779
imp 780 89
imp 781 89
imp 766 782
imp 783 89
* 17 485
= 59 785
imp 786 89
all 787
imp 788 89
* 17 142
= 59 790
imp 791 89
all 792
imp 793 89
* 17 127
= 59 795
imp 796 89
all 797
imp 798 89
imp 794 799
imp 789 800
imp 784 801
all 802
all 803
all 804
all 805
all 806
imp 119 305
all 808
all 809
= 1 51
imp 318 811
imp 424 812
all 813
= 55 17
imp 815 89
all 816
imp 817 89
= 59 51
imp 819 89
all 820
imp 821 89
imp 318 822
imp 424 823
all 824
imp 825 89
imp 97 826
imp 827 89
imp 828 89
imp 818 829
imp 830 89
imp 814 831
all 832
all 833
= 379 69
imp 835 89
all 836
imp 837 89
imp 454 838
all 839
all 840
all 841
imp 424 811
imp 318 843
all 844
= 59 588
imp 846 89
all 847
imp 848 89
imp 849 424
imp 424 849
imp 851 89
imp 850 852
imp 853 89
imp 845 854
all 855
all 856
all 857
imp 814 845
all 859
all 860
imp 428 811
imp 559 862
all 863
* 5 17
= 379 865
imp 866 398
imp 814 867
imp 864 868
imp 294 869
imp 378 870
all 871
all 872
all 873
all 874
imp 559 811
imp 775 876
all 877
imp 428 843
all 879
s 865
+ 881 1
= 882 142
imp 883 89
all 884
imp 885 89
= 650 795
+ 127 17
+ 888 1
+ 485 142
= 889 890
imp 891 89
all 892
imp 893 89
imp 887 894
imp 886 895
imp 880 896
imp 878 897
imp 403 898
imp 699 899
all 900
all 901
all 902
all 903
all 904
+ 795 1
= 906 519
imp 907 894
imp 886 908
imp 880 909
imp 878 910
imp 403 911
imp 699 912
all 913
all 914
all 915
all 916
all 917
+ 379 865
= 919 0
imp 920 866
all 921
all 922
all 923
all 924
+ 519 795
= 1 926
imp 927 894
imp 886 928
imp 880 929
imp 878 930
imp 403 931
imp 699 932
all 933
all 934
all 935
all 936
all 937
imp 928 89
imp 908 939
imp 940 89
hyp
= 290 485
imp 943 89
all 944
imp 945 89
v n7
= 59 947
imp 948 89
all 949
imp 950 89
imp 775 811
imp 951 952
all 953
* 5 127
s 955
+ 956 1
= 957 485
imp 958 89
all 959
imp 960 89
* 485 17
+ 962 1
* 127 142
= 963 964
+ 142 127
+ 966 1
+ 771 485
= 967 968
imp 969 89
all 970
imp 971 89
imp 965 972
imp 961 973
imp 864 974
imp 954 975
imp 378 976
imp 946 977
= 290 771
imp 979 89
all 980
imp 981 89
v n8
= 59 983
imp 984 89
all 985
imp 986 89
imp 951 811
imp 987 988
all 989
imp 775 843
all 991
= 882 771
imp 993 89
all 994
imp 995 89
* 771 5
+ 997 1
* 142 485
= 998 999
+ 485 17
+ 1001 1
+ 947 771
= 1002 1003
imp 1004 89
all 1005
imp 1006 89
imp 1000 1007
imp 996 1008
imp 992 1009
imp 990 1010
imp 403 1011
imp 982 1012
all 1013
= 290 947
imp 1015 89
all 1016
imp 1017 89
v n9
= 59 1019
imp 1020 89
all 1021
imp 1022 89
imp 987 811
imp 1023 1024
all 1025
= 882 947
imp 1027 89
all 1028
imp 1029 89
* 947 5
+ 1031 1
* 17 771
= 1032 1033
+ 983 947
= 889 1035
imp 1036 89
all 1037
imp 1038 89
imp 1034 1039
imp 1030 1040
imp 880 1041
imp 1026 1042
imp 403 1043
imp 1018 1044
all 1045
all 1046
v n10
= 59 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 876
all 1053
* 983 5
+ 1055 1
= 1056 795
+ 1019 142
= 889 1058
imp 1059 89
all 1060
imp 1061 89
imp 1057 1062
imp 886 1063
imp 880 1064
imp 1054 1065
imp 403 1066
imp 699 1067
all 1068
all 1069
all 1070
spec 904 142 942
spec 1071 127 1072
spec 1047 17 1073
spec 1014 5 1074
spec 978 1 1075
mp 699 1076 942
mp 403 1077 942
mp 878 1078 942
mp 880 1079 942
mp 886 1080 942
mp 887 1081 942
intro 1082
mp 895 942 1083
+ 964 1
= 1085 962
imp 1086 972
imp 961 1087
imp 864 1088
imp 954 1089
imp 378 1090
imp 946 1091
+ 999 1
= 1093 997
imp 1094 1007
imp 996 1095
imp 992 1096
imp 990 1097
imp 403 1098
imp 982 1099
all 1100
+ 1033 1
= 1102 1031
imp 1103 1039
imp 1030 1104
imp 880 1105
imp 1026 1106
imp 403 1107
imp 1018 1108
all 1109
all 1110
= 906 1055
imp 1112 1062
imp 886 1113
imp 880 1114
imp 1054 1115
imp 403 1116
imp 699 1117
all 1118
all 1119
all 1120
spec 917 142 942
spec 1121 127 1122
spec 1111 17 1123
spec 1101 5 1124
spec 1092 1 1125
mp 699 1126 942
mp 403 1127 942
mp 878 1128 942
mp 880 1129 942
mp 886 1130 942
mp 907 1131 942
intro 1132
mp 908 942 1133
+ 962 964
= 1 1135
imp 1136 972
imp 961 1137
imp 864 1138
imp 954 1139
imp 378 1140
imp 946 1141
+ 997 999
= 1 1143
imp 1144 1007
imp 996 1145
imp 992 1146
imp 990 1147
imp 403 1148
imp 982 1149
all 1150
+ 1031 1033
= 1 1152
imp 1153 1039
imp 1030 1154
imp 880 1155
imp 1026 1156
imp 403 1157
imp 1018 1158
all 1159
all 1160
+ 1055 795
= 1 1162
imp 1163 1062
imp 886 1164
imp 880 1165
imp 1054 1166
imp 403 1167
imp 699 1168
all 1169
all 1170
all 1171
spec 937 142 942
spec 1172 127 1173
spec 1161 17 1174
spec 1151 5 1175
spec 1142 1 1176
mp 699 1177 942
mp 403 1178 942
mp 878 1179 942
mp 880 1180 942
mp 886 1181 942
mp 927 1182 942
intro 1183
mp 928 1134 1184
intro 1185
mp 941 1084 1186
intro 1187
intro 1188
intro 1189
intro 1190
intro 1191
intro 1192
gen 1193
gen 1194
gen 1195
gen 1196
gen 1197
intro 1198
= 25 142
imp 1200 89
all 1201
imp 1202 89
= 128 485
imp 1204 89
all 1205
imp 1206 89
= 143 771
imp 1208 89
all 1209
imp 1210 89
+ 771 5
= 967 1212
imp 1213 89
all 1214
imp 1215 89
imp 136 1216
imp 1211 1217
+ 485 1
= 1219 947
imp 1220 89
all 1221
imp 1222 89
+ 947 5
= 1002 1224
imp 1225 89
all 1226
imp 1227 89
imp 123 1228
imp 1223 1229
all 1230
+ 771 1
= 1232 127
imp 1233 89
all 1234
imp 1235 89
+ 771 17
+ 1237 1
= 1238 150
imp 1239 89
all 1240
imp 1241 89
imp 123 1242
imp 1236 1243
all 1244
all 1245
spec 159 17 942
spec 1246 142 1247
spec 1231 5 1248
spec 1218 127 1249
= 263 616
imp 1251 89
all 1252
imp 1253 89
= 273 6
imp 1255 89
all 1256
imp 1257 89
= 143 5
imp 1259 89
all 1260
imp 1261 89
imp 1258 1262
spec 247 17 942
spec 1263 142 1264
s 964
+ 1266 1
* 616 142
= 1267 1268
imp 1269 89
all 1270
imp 1271 89
s 519
+ 1273 1
s 771
* 1275 5
= 1274 1276
imp 1277 89
all 1278
imp 1279 89
= 273 1275
imp 1281 89
all 1282
imp 1283 89
imp 1280 1284
s 486
+ 1286 1
= 1287 69
imp 1288 89
all 1289
imp 1290 89
+ 616 1
= 1292 17
imp 1293 89
all 1294
imp 1295 89
imp 1291 1296
all 1297
spec 270 17 942
spec 1298 272 1299
spec 1285 127 1300
+ 962 5
s 1302
+ 1303 1
= 1304 1268
imp 1305 89
all 1306
imp 1307 89
= 1267 1303
imp 1309 89
all 1310
imp 1311 89
s 999
+ 1313 1
* 771 127
+ 1315 17
s 1316
= 1314 1317
imp 1318 89
all 1319
imp 1320 89
+ 1317 1
= 1322 5
imp 1323 89
all 1324
imp 1325 89
= 1314 5
imp 1327 89
all 1328
imp 1329 89
imp 1326 1330
imp 1321 1331
* 272 127
* 485 771
s 1334
+ 1335 1
= 1336 17
imp 1337 89
all 1338
imp 1339 89
= 1336 5
imp 1341 89
all 1342
imp 1343 89
imp 123 1344
imp 1340 1345
all 1346
s 650
s 795
spec 140 1349 942
spec 1347 1348 1350
spec 1332 1333 1351
= 1085 1302
imp 1353 89
all 1354
imp 1355 89
= 1093 5
imp 1357 89
all 1358
imp 1359 89
= 1314 6
imp 1361 89
all 1362
imp 1363 89
imp 1360 1364
spec 190 795 942
spec 1365 650 1366
+ 0 964
+ 1368 1
= 1369 1302
imp 1370 89
all 1371
imp 1372 89
= 1085 1368
imp 1374 89
all 1375
imp 1376 89
+ 0 999
= 1093 1378
imp 1379 89
all 1380
imp 1381 89
+ 1378 1
= 1383 5
imp 1384 89
all 1385
imp 1386 89
imp 1387 1360
imp 1382 1388
+ 1334 1
= 1390 17
imp 1391 89
all 1392
imp 1393 89
= 1390 5
imp 1395 89
all 1396
imp 1397 89
imp 123 1398
imp 1394 1399
all 1400
+ 0 795
spec 140 795 942
spec 1401 1402 1403
spec 1389 650 1404
= 795 1402
= 964 1
imp 1407 1360
spec 125 795 942
spec 1408 1402 1409
= 1 1368
spec 3 795 942
refl 1402
law 1413
subst 1411 1402 795 1412 1414
mp 1406 1410 1415
mp 1377 1405 1416
+ 962 1135
+ 1418 1
= 1419 1302
imp 1420 89
all 1421
imp 1422 89
= 1369 1418
imp 1424 89
all 1425
imp 1426 89
+ 1315 999
+ 1315 1428
= 1383 1429
imp 1430 89
all 1431
imp 1432 89
+ 1429 1
= 1434 5
imp 1435 89
all 1436
imp 1437 89
imp 1438 1387
imp 1433 1439
+ 0 1334
+ 1441 1
= 1442 17
imp 1443 89
all 1444
imp 1445 89
= 1442 5
imp 1447 89
all 1448
imp 1449 89
imp 123 1450
imp 1446 1451
all 1452
+ 519 926
spec 140 1402 942
spec 1453 1454 1455
spec 1440 650 1456
= 1085 1135
imp 1458 89
all 1459
imp 1460 89
= 2 962
imp 1462 89
all 1463
imp 1464 89
= 2 1315
imp 1466 89
all 1467
imp 1468 89
+ 1315 5
= 1383 1470
imp 1471 89
all 1472
imp 1473 89
imp 1360 1474
imp 1469 1475
* 947 142
= 2 1477
imp 1478 89
all 1479
imp 1480 89
+ 0 17
+ 1482 1
+ 1477 5
= 1483 1484
imp 1485 89
all 1486
imp 1487 89
imp 123 1488
imp 1481 1489
all 1490
= 2 127
imp 1492 89
all 1493
imp 1494 89
= 1483 150
imp 1496 89
all 1497
imp 1498 89
imp 123 1499
imp 1495 1500
all 1501
all 1502
spec 159 0 942
spec 1503 519 1504
spec 1491 795 1505
spec 1476 926 1506
spec 112 519 942
mp 1465 1507 1508
= 1369 1135
imp 1510 89
all 1511
imp 1512 89
spec 1389 926 1404
mp 1377 1514 1416
+ 1135 1
= 1516 1135
imp 1517 89
all 1518
imp 1519 89
= 1383 1428
imp 1521 89
all 1522
imp 1523 89
+ 1428 1
= 1525 5
imp 1526 89
all 1527
imp 1528 89
imp 1529 1387
imp 1524 1530
spec 1453 926 1455
spec 1531 926 1532
= 1085 964
imp 1534 89
all 1535
imp 1536 89
spec 1476 795 1506
mp 1465 1538 1508
spec 107 795 942
mp 1537 1539 1540
mp 1513 1533 1541
= 926 926
= 1135 1
imp 1544 1529
spec 125 926 942
spec 1545 926 1546
refl 926
law 1548
mp 1543 1547 1549
mp 1520 1542 1550
mp 1513 1515 1551
mp 1461 1509 1552
mp 1427 1457 1553
= 1454 650
= 1418 1
imp 1556 1438
spec 125 1454 942
spec 1557 650 1558
= 1418 963
= 1 5
refl 1
law 1562
subst 1561 1 926 942 1563
refl 1454
law 1565
subst 1560 926 1 1564 1566
mp 1555 1559 1567
mp 1423 1554 1568
mp 1373 1417 1569
mp 1356 1367 1570
mp 1312 1352 1571
+ 5 962
s 1573
+ 1574 1
= 1575 1268
imp 1576 89
all 1577
imp 1578 89
= 1304 1574
imp 1580 89
all 1581
imp 1582 89
+ 17 1315
s 1584
= 1322 1585
imp 1586 89
all 1587
imp 1588 89
+ 1585 1
= 1590 5
imp 1591 89
all 1592
imp 1593 89
imp 1594 1326
imp 1589 1595
+ 1477 127
s 1597
+ 1598 1
= 1599 17
imp 1600 89
all 1601
imp 1602 89
= 1599 5
imp 1604 89
all 1605
imp 1606 89
imp 123 1607
imp 1603 1608
all 1609
+ 1 519
s 1611
spec 140 1348 942
spec 1610 1612 1613
spec 1596 1333 1614
= 1348 1612
= 1303 1
imp 1617 1326
spec 125 1348 942
spec 1618 1612 1619
* 5 142
+ 1 1621
+ 51 1622
= 1 1574
= 1574 1
+ 1622 51
+ 5 785
+ 1627 51
= 1628 1
+ 51 1621
+ 1 1630
+ 5 290
+ 51 8
= 1632 1633
spec 34 1 942
spec 33 51 1635
spec 1634 1621 1636
+ 1621 51
+ 1 1638
+ 785 51
+ 5 1640
= 1641 8
+ 785 1
+ 1 785
= 1643 1644
spec 15 1621 942
spec 1645 51 1646
refl 1639
law 1648
subst 1642 1638 1630 1647 1649
+ 1627 1
+ 5 1643
= 1651 1652
spec 23 1 942
spec 22 1621 1654
spec 1653 51 1655
subst 1629 1639 1631 1650 1656
subst 1629 1631 1623 1637 1657
s 1622
= 1 1628
+ 1622 0
s 1661
+ 1627 0
s 1663
= 1664 208
add0 1622
law 1666
refl 1662
law 1668
subst 1665 1661 1622 1667 1669
addS 1622 0
law 1671
subst 1629 1662 1659 1670 1672
refl 1626
law 1674
subst 1660 1626 1659 1673 1675
= 1574 208
= 1573 8
* 1 485
= 488 1679
spec 66 142 942
spec 1680 5 1681
refl 1611
law 1683
subst 1678 519 1621 1682 1684
refl 1612
law 1686
subst 1677 1611 1622 1685 1687
subst 1625 1659 1626 1676 1688
subst 1625 1626 1623 1658 1689
subst 1624 1612 1623 1690 1687
= 1303 208
= 1302 1
+ 1621 1
spec 1645 1 1646
= 1302 13
refl 650
law 1697
subst 1696 519 1621 1682 1698
subst 1693 1694 1622 1695 1699
refl 1348
law 1701
subst 1692 650 1622 1700 1702
subst 1617 1659 1626 1676 1703
subst 1617 1626 1623 1658 1704
subst 1617 1623 1612 1691 1705
mp 1616 1620 1706
mp 1583 1615 1707
* 485 142
+ 142 1709
+ 1710 1
= 1711 1268
imp 1712 89
all 1713
imp 1714 89
= 1575 1710
imp 1716 89
all 1717
imp 1718 89
* 771 485
+ 485 1720
= 1590 1721
imp 1722 89
all 1723
imp 1724 89
+ 1721 1
= 1726 5
imp 1727 89
all 1728
imp 1729 89
imp 1730 1594
imp 1725 1731
+ 127 1477
s 1733
+ 1734 1
= 1735 17
imp 1736 89
all 1737
imp 1738 89
= 1735 5
imp 1740 89
all 1741
imp 1742 89
imp 123 1743
imp 1739 1744
all 1745
+ 127 640
spec 140 1612 942
spec 1746 1747 1748
spec 1732 1333 1749
= 963 1709
imp 1751 89
all 1752
imp 1753 89
= 184 485
imp 1755 89
all 1756
imp 1757 89
+ 1315 1
= 1759 5
imp 1760 89
all 1761
imp 1762 89
+ 485 5
= 1590 1764
imp 1765 89
all 1766
imp 1767 89
imp 1763 1768
imp 1758 1769
= 263 771
imp 1771 89
all 1772
imp 1773 89
s 888
+ 1775 1
= 1776 1212
imp 1777 89
all 1778
imp 1779 89
imp 123 1780
imp 1774 1781
all 1782
spec 288 1 942
spec 287 127 1784
spec 1783 519 1785
spec 1770 640 1786
= 7 881
imp 1788 89
all 1789
imp 1790 89
= 184 1349
imp 1792 89
all 1793
imp 1794 89
+ 1349 1
= 1796 5
imp 1797 89
all 1798
imp 1799 89
imp 1800 201
imp 1795 1801
= 263 5
imp 1803 89
all 1804
imp 1805 89
imp 123 1806
imp 267 1807
all 1808
s 64
spec 140 208 942
spec 1809 1810 1811
spec 1802 127 1812
= 8 865
imp 1814 89
all 1815
imp 1816 89
spec 190 1 942
spec 189 64 1818
spec 300 1 942
spec 299 5 1820
mp 403 1821 942
mp 1817 1819 1822
mp 1791 1813 1823
mp 886 1824 942
mp 587 1787 1825
= 1219 485
imp 1827 89
all 1828
imp 1829 89
= 1232 771
imp 1831 89
all 1832
imp 1833 89
= 1759 997
imp 1835 89
all 1836
imp 1837 89
imp 136 1838
imp 1834 1839
+ 947 1
= 1841 947
imp 1842 89
all 1843
imp 1844 89
* 947 17
+ 1846 1
= 1847 1031
imp 1848 89
all 1849
imp 1850 89
imp 123 1851
imp 1845 1852
all 1853
+ 983 1
= 1855 127
imp 1856 89
all 1857
imp 1858 89
* 983 17
+ 1860 1
= 1861 163
imp 1862 89
all 1863
imp 1864 89
imp 123 1865
imp 1859 1866
all 1867
all 1868
spec 172 142 942
spec 1869 142 1870
spec 1854 5 1871
spec 1840 127 1872
spec 107 142 942
mp 1830 1873 1874
= 25 183
imp 1876 89
all 1877
imp 1878 89
= 128 262
imp 1880 89
all 1881
imp 1882 89
imp 1806 136
imp 1883 1884
= 143 17
imp 1886 89
all 1887
imp 1888 89
imp 123 1262
imp 1889 1890
all 1891
spec 140 5 942
spec 1892 6 1893
spec 1885 127 1894
spec 117 5 942
mp 1879 1895 1896
= 184 881
imp 1898 89
all 1899
imp 1900 89
= 263 1349
imp 1902 89
all 1903
imp 1904 89
imp 1800 1806
imp 1905 1906
= 273 17
imp 1908 89
all 1909
imp 1910 89
= 273 5
imp 1912 89
all 1913
imp 1914 89
imp 123 1915
imp 1911 1916
all 1917
spec 140 6 942
spec 1918 1810 1919
spec 1907 127 1920
= 25 865
imp 1922 89
all 1923
imp 1924 89
= 263 6
imp 1926 89
all 1927
imp 1928 89
imp 136 1929
spec 190 5 942
spec 1930 64 1931
= 25 17
imp 1933 89
all 1934
imp 1935 89
= 128 127
imp 1937 89
all 1938
imp 1939 89
imp 136 136
imp 1940 1941
spec 1892 5 1893
spec 1942 64 1943
= 5 5
imp 656 136
spec 125 5 942
spec 1946 5 1947
refl 5
law 1949
mp 1945 1948 1950
mp 1936 1944 1951
= 358 865
imp 1953 89
all 1954
imp 1955 89
= 128 588
imp 1957 89
all 1958
imp 1959 89
= 589 5
imp 1961 89
all 1962
imp 1963 89
imp 1964 136
imp 1960 1965
spec 1892 59 1893
spec 1966 64 1967
= 128 163
imp 1969 89
all 1970
imp 1971 89
imp 294 1972
spec 300 5 942
spec 1973 1 1974
= 0 1
imp 1976 89
imp 1977 294
imp 112 1978
spec 225 0 942
spec 1979 1 1980
spec 112 1 942
mp 112 1981 1982
refl 0
law 1984
subst 206 0 1 942 1985
mp 206 942 1986
intro 1987
mp 1977 1983 1988
mp 294 1975 1989
mp 298 1968 1990
= 69 1
imp 1992 1964
spec 125 59 942
spec 1993 64 1994
* 1 17
= 70 1996
spec 66 5 942
spec 1997 1 1998
mp 65 1995 1999
mp 1956 1991 2000
mp 1925 1952 2001
mp 1925 1932 2002
mp 1901 1921 2003
mp 886 2004 942
mp 703 1897 2005
mp 1203 942 2006
intro 2007
= 5 127
spec 1946 127 1947
= 519 795
imp 559 812
all 2012
= 488 964
= 1 142
imp 2014 2015
imp 2013 2016
imp 954 2017
imp 294 2018
imp 946 2019
* 771 1
* 5 485
= 2021 2022
= 1 485
imp 2023 2024
imp 814 2025
imp 990 2026
imp 294 2027
imp 982 2028
all 2029
imp 1023 862
all 2031
* 947 1
= 2033 865
imp 2034 398
imp 814 2035
imp 2032 2036
imp 294 2037
imp 378 2038
all 2039
all 2040
spec 874 142 942
spec 2041 127 2042
spec 2030 17 2043
spec 2020 5 2044
mp 699 2045 942
mp 403 2046 942
mp 878 2047 942
mp 880 2048 942
= 926 0
+ 488 964
= 2051 0
imp 2052 2014
+ 2021 2022
= 2054 0
imp 2055 2023
all 2056
+ 2033 865
= 2058 0
imp 2059 2034
all 2060
all 2061
spec 924 142 942
spec 2062 127 2063
spec 2057 17 2064
spec 2053 5 2065
subst 1544 1 0 942 1564
mp 2050 2066 2067
mp 2011 2049 2068
mp 2009 2010 2069
mp 1203 942 2070
intro 2071
mp 207 2008 2072
intro 2073
dne 2074
mp 1203 1875 2075
mp 1754 1826 2076
mp 1719 1750 2077
= 1747 1333
= 1710 1
imp 2080 1730
spec 125 1747 942
spec 2081 1333 2082
+ 127 964
= 1 1268
= 1268 1
+ 51 142
* 2087 127
+ 51 485
* 2089 142
= 2090 1
* 51 127
+ 2092 640
* 51 142
+ 2094 1709
= 2095 1
= 1710 143
spec 1680 127 1681
refl 1747
law 2099
subst 2097 640 964 2098 2100
+ 1 1709
= 2095 2102
spec 56 127 942
refl 2093
law 2105
subst 2103 2092 127 2104 2106
subst 2096 1747 2084 2101 2107
* 2089 1
+ 55 488
= 2109 2110
+ 51 5
* 2112 1
+ 55 59
= 2113 2114
all 2115
spec 80 51 942
spec 2116 142 2117
spec 2111 127 2118
subst 2091 2093 2084 2108 2119
* 1 142
= 1268 2121
= 616 1
+ 142 51
+ 1 485
= 1219 2125
spec 15 142 942
spec 2126 51 2127
+ 485 51
= 1 2129
= 2129 1
+ 142 0
s 2132
+ 485 0
s 2134
= 2135 208
add0 142
law 2137
refl 2133
law 2139
subst 2136 2132 142 2138 2140
addS 142 0
law 2142
subst 2131 2133 272 2141 2143
refl 2124
law 2145
subst 2130 2124 272 2144 2146
subst 2123 2124 2087 2128 2147
refl 1333
law 2149
subst 2122 272 2087 2148 2150
subst 2086 2088 2084 2120 2151
subst 2085 1333 2084 2152 2150
subst 2080 2084 1333 2153 2101
mp 2079 2083 2154
mp 1715 2078 2155
mp 1579 1708 2156
mp 1308 1572 2157
mp 1272 1301 2158
mp 1254 1265 2159
mp 1207 1250 2160
mp 1203 2161 2075
intro 2162
intro 2163
intro 2164
intro 2165
intro 2166
intro 2167
gen 2168
gen 2169
gen 2170
gen 2171
gen 2172
mp 938 1199 2173
intro 2174
= 519 1
= 1 795
= 2 795
imp 2178 89
all 2179
imp 2180 89
= 906 0
imp 2182 89
all 2183
imp 2184 89
= 1085 5
imp 2186 89
all 2187
imp 2188 89
= 8 964
imp 2190 89
all 2191
imp 2192 89
= 795 1
imp 2193 2194
imp 2189 2195
spec 229 865 942
spec 2196 0 2197
+ 1402 1
= 2199 0
imp 2200 89
all 2201
imp 2202 89
= 906 1402
imp 2204 89
all 2205
imp 2206 89
= 1369 5
imp 2208 89
all 2209
imp 2210 89
imp 2211 2189
imp 1377 2212
= 1093 17
imp 2214 89
all 2215
imp 2216 89
imp 123 1360
imp 2217 2218
all 2219
+ 0 865
spec 140 865 942
spec 2220 2221 2222
spec 2213 0 2223
= 865 2221
imp 2194 2189
spec 125 865 942
spec 2226 2221 2227
= 1 1402
spec 3 865 942
refl 2221
law 2231
subst 2229 2221 865 2230 2232
mp 2225 2228 2233
mp 2207 2224 2234
+ 926 1
= 2236 0
imp 2237 89
all 2238
imp 2239 89
= 2199 926
imp 2241 89
all 2242
imp 2243 89
= 1516 5
imp 2245 89
all 2246
imp 2247 89
imp 2248 2211
imp 1513 2249
= 1383 17
imp 2251 89
all 2252
imp 2253 89
imp 123 1387
imp 2254 2255
all 2256
spec 140 2221 942
spec 2257 919 2258
spec 2250 0 2259
= 906 795
imp 2261 89
all 2262
imp 2263 89
= 2 519
imp 2265 89
all 2266
imp 2267 89
imp 2189 1373
imp 1465 2269
= 1483 1470
imp 2271 89
all 2272
imp 2273 89
imp 123 2274
imp 1469 2275
all 2276
spec 1503 379 1504
spec 2277 865 2278
spec 2270 865 2279
spec 112 379 942
mp 2268 2280 2281
spec 107 865 942
mp 2264 2282 2283
mp 2244 2260 2284
= 926 1
imp 2286 2248
spec 125 919 942
spec 2287 0 2288
mp 920 2289 942
mp 2240 2285 2290
mp 2203 2235 2291
mp 2185 2198 2292
spec 112 865 942
mp 2181 2293 2294
refl 865
law 2296
subst 2177 865 0 2295 2297
= 650 0
imp 2299 89
all 2300
imp 2301 89
= 963 5
imp 2303 89
all 2304
imp 2305 89
= 8 962
imp 2307 89
all 2308
imp 2309 89
imp 2310 2176
imp 2306 2311
spec 229 379 942
spec 2312 0 2313
+ 519 0
+ 2315 1
= 2316 0
imp 2317 89
all 2318
imp 2319 89
= 650 2315
imp 2321 89
all 2322
imp 2323 89
+ 962 0
= 963 2325
imp 2326 89
all 2327
imp 2328 89
+ 2325 1
= 2330 5
imp 2331 89
all 2332
imp 2333 89
imp 2334 2306
imp 2329 2335
= 1759 17
imp 2337 89
all 2338
imp 2339 89
imp 123 1763
imp 2340 2341
all 2342
+ 379 0
spec 140 379 942
spec 2343 2344 2345
spec 2336 0 2346
= 379 2344
imp 2176 2306
spec 125 379 942
spec 2349 2344 2350
* 1 127
= 1 2315
= 2315 1
+ 2352 0
add0 2352
law 2356
+ 1 0
= 2315 2358
= 521 2121
spec 66 127 942
spec 2360 1 2361
refl 2344
law 2363
subst 2359 379 2352 2362 2364
subst 2354 2355 2352 2357 2365
subst 2353 2344 2352 2366 2364
subst 2176 2352 2344 2367 2362
mp 2348 2351 2368
mp 2324 2347 2369
= 2316 926
imp 2371 89
all 2372
imp 2373 89
= 2330 1135
imp 2375 89
all 2376
imp 2377 89
imp 2248 2334
imp 2378 2379
+ 1315 0
+ 2381 1
= 2382 17
imp 2383 89
all 2384
imp 2385 89
= 2382 5
imp 2387 89
all 2388
imp 2389 89
imp 123 2390
imp 2386 2391
all 2392
spec 140 2344 942
spec 2393 919 2394
spec 2380 0 2395
= 650 519
imp 2397 89
all 2398
imp 2399 89
= 963 962
imp 2401 89
all 2402
imp 2403 89
= 2330 1302
imp 2405 89
all 2406
imp 2407 89
imp 112 2408
imp 2404 2409
= 1759 1315
imp 2411 89
all 2412
imp 2413 89
+ 1316 1
= 2415 1470
imp 2416 89
all 2417
imp 2418 89
imp 123 2419
imp 2414 2420
all 2421
+ 1477 1
= 2423 127
imp 2424 89
all 2425
imp 2426 89
+ 1477 17
+ 2428 1
= 2429 150
imp 2430 89
all 2431
imp 2432 89
imp 123 2433
imp 2427 2434
all 2435
all 2436
spec 159 379 942
spec 2437 379 2438
spec 2422 0 2439
spec 2410 865 2440
spec 107 379 942
mp 2400 2441 2442
mp 2181 2443 2294
mp 2374 2396 2444
mp 2240 2445 2290
mp 2320 2370 2446
mp 2302 2314 2447
mp 2268 2448 2281
subst 2176 0 865 2298 2449
intro 2450
gen 2451
gen 2452
gen 2453
gen 2454
mp 925 2175 2455
intro 2456
= 963 1302
imp 2458 89
all 2459
imp 2460 89
imp 1086 89
all 2462
imp 2463 89
= 1093 1315
imp 2465 89
all 2466
imp 2467 89
imp 1763 1360
imp 2468 2469
spec 1401 519 1403
spec 2470 650 2471
+ 964 0
+ 2473 1
= 2474 962
imp 2475 89
all 2476
imp 2477 89
= 1085 2473
imp 2479 89
all 2480
imp 2481 89
+ 999 0
= 1093 2483
imp 2484 89
all 2485
imp 2486 89
+ 2483 1
= 2488 5
imp 2489 89
all 2490
imp 2491 89
imp 2492 1360
imp 2487 2493
+ 795 0
spec 1401 2495 1403
spec 2494 519 2496
= 795 2495
spec 1408 2495 1409
= 1 2473
add0 795
law 2501
refl 2495
law 2503
subst 2500 2495 795 2502 2504
mp 2498 2499 2505
mp 2482 2497 2506
+ 964 5
+ 2508 1
= 2509 962
imp 2510 89
all 2511
imp 2512 89
= 2474 2508
imp 2514 89
all 2515
imp 2516 89
+ 999 17
= 2488 2518
imp 2519 89
all 2520
imp 2521 89
+ 2518 1
= 2523 5
imp 2524 89
all 2525
imp 2526 89
imp 2527 2492
imp 2522 2528
+ 1334 0
+ 2530 1
= 2531 17
imp 2532 89
all 2533
imp 2534 89
= 2531 5
imp 2536 89
all 2537
imp 2538 89
imp 123 2539
imp 2535 2540
all 2541
spec 140 2495 942
spec 2542 906 2543
spec 2529 519 2544
= 1093 999
imp 2546 89
all 2547
imp 2548 89
+ 999 5
= 2488 2550
imp 2551 89
all 2552
imp 2553 89
imp 112 2554
imp 2549 2555
= 1390 1334
imp 2557 89
all 2558
imp 2559 89
+ 1334 17
+ 2561 1
+ 1334 5
= 2562 2563
imp 2564 89
all 2565
imp 2566 89
imp 123 2567
imp 2560 2568
all 2569
* 771 947
+ 2571 1
= 2572 127
imp 2573 89
all 2574
imp 2575 89
+ 2571 17
+ 2577 1
= 2578 150
imp 2579 89
all 2580
imp 2581 89
imp 123 2582
imp 2576 2583
all 2584
all 2585
spec 159 795 942
spec 2586 795 2587
spec 2570 0 2588
spec 2556 1 2589
mp 1537 2590 1540
mp 112 2591 1982
mp 2517 2545 2592
= 2508 1
imp 2594 2527
spec 125 906 942
spec 2595 519 2596
mp 907 2597 942
mp 2513 2593 2598
mp 2478 2507 2599
mp 2464 2472 2600
= 1759 2381
imp 2602 89
all 2603
imp 2604 89
imp 2390 1763
imp 2605 2606
= 2423 17
imp 2608 89
all 2609
imp 2610 89
= 2423 5
imp 2612 89
all 2613
imp 2614 89
imp 123 2615
imp 2611 2616
all 2617
spec 140 519 942
spec 2618 2315 2619
spec 2607 650 2620
= 519 2315
= 962 1
imp 2623 1763
spec 125 519 942
spec 2624 2315 2625
= 1 2325
= 2325 1
+ 1621 0
add0 1621
law 2630
= 2325 2358
refl 2315
law 2633
subst 2632 519 1621 1682 2634
subst 2628 2629 1621 2631 2635
subst 2627 2315 1621 2636 2634
subst 2623 1621 2315 2637 1682
mp 2622 2626 2638
mp 2329 2621 2639
+ 1302 1
= 2641 1302
imp 2642 89
all 2643
imp 2644 89
= 2382 1316
imp 2646 89
all 2647
imp 2648 89
= 2415 5
imp 2650 89
all 2651
imp 2652 89
imp 2653 2390
imp 2649 2654
+ 1477 0
+ 2656 1
= 2657 17
imp 2658 89
all 2659
imp 2660 89
= 2657 5
imp 2662 89
all 2663
imp 2664 89
imp 123 2665
imp 2661 2666
all 2667
spec 140 2315 942
spec 2668 650 2669
spec 2655 650 2670
= 2382 1470
imp 2672 89
all 2673
imp 2674 89
imp 112 2675
imp 2414 2676
= 2423 1477
imp 2678 89
all 2679
imp 2680 89
= 2429 1484
imp 2682 89
all 2683
imp 2684 89
imp 123 2685
imp 2681 2686
all 2687
* 983 485
+ 2689 1
= 2690 127
imp 2691 89
all 2692
imp 2693 89
+ 2689 17
+ 2695 1
= 2696 150
imp 2697 89
all 2698
imp 2699 89
imp 123 2700
imp 2694 2701
all 2702
all 2703
spec 159 519 942
spec 2704 519 2705
spec 2688 0 2706
spec 2677 1 2707
spec 107 519 942
mp 2404 2708 2709
mp 112 2710 1982
mp 2408 2671 2711
= 650 650
imp 1693 2653
spec 125 650 942
spec 2714 650 2715
mp 2713 2716 1698
mp 2645 2712 2717
mp 2408 2640 2718
mp 2461 2601 2719
mp 1356 1367 2720
mp 1312 1352 2721
= 2508 1085
refl 906
law 2724
subst 2723 1 0 942 2725
subst 2594 2495 795 2502 2726
= 1 2508
subst 2728 906 519 942 2725
subst 2623 906 795 2727 2729
mp 2011 2049 2730
mp 2009 2010 2731
mp 1203 942 2732
intro 2733
mp 207 2008 2734
intro 2735
dne 2736
mp 1203 1875 2737
mp 1754 1826 2738
mp 1719 1750 2739
mp 1715 2740 2155
mp 1579 1708 2741
mp 1308 2722 2742
mp 1272 1301 2743
mp 1254 1265 2744
mp 1207 1250 2745
mp 1203 2746 2737
intro 2747
intro 2748
intro 2749
intro 2750
intro 2751
intro 2752
gen 2753
gen 2754
gen 2755
gen 2756
gen 2757
mp 918 2457 2758
intro 2759
= 795 650
spec 1408 650 1409
= 1 1302
subst 2763 650 795 942 1698
mp 2761 2762 2764
mp 1356 1367 2765
mp 1312 1352 2766
= 2325 963
subst 1561 1 0 942 1563
subst 2768 0 1 2769 2634
subst 2628 650 795 942 2770
subst 2623 2315 795 2771 2638
mp 2011 2049 2772
mp 2009 2010 2773
mp 1203 942 2774
intro 2775
mp 207 2008 2776
intro 2777
dne 2778
mp 1203 1875 2779
mp 1754 1826 2780
mp 1719 1750 2781
mp 1715 2782 2155
mp 1579 1708 2783
mp 1308 2767 2784
mp 1272 1301 2785
mp 1254 1265 2786
mp 1207 1250 2787
mp 1203 2788 2779
intro 2789
intro 2790
intro 2791
intro 2792
intro 2793
intro 2794
gen 2795
gen 2796
gen 2797
gen 2798
gen 2799
mp 905 2760 2800
intro 2801
= 8 127
imp 2803 89
all 2804
imp 2805 89
spec 229 1 942
spec 228 17 2807
spec 308 1 942
spec 307 17 2809
imp 318 862
all 2811
= 59 640
imp 2813 89
all 2814
imp 2815 89
imp 2816 428
imp 428 2816
imp 2818 89
imp 2817 2819
imp 2820 89
imp 2812 2821
= 59 962
imp 2823 89
all 2824
imp 2825 89
imp 2826 559
imp 559 2826
imp 2828 89
imp 2827 2829
imp 2830 89
imp 845 2831
all 2832
spec 857 17 942
spec 2833 5 2834
spec 2822 1 2835
imp 428 812
all 2837
imp 2838 2812
spec 860 5 942
spec 2839 1 2840
mp 814 2841 942
mp 845 2836 2842
mp 850 942 942
intro 2844
intro 2845
mp 853 2843 2846
intro 2847
dne 2848
= 2352 69
spec 847 127 942
= 1621 1
= 1 588
= 379 2352
spec 66 17 942
spec 2854 5 2855
refl 69
law 2857
subst 2853 69 865 2856 2858
subst 2176 865 69 2859 942
refl 379
law 2861
subst 2176 379 69 2860 2862
= 1 519
subst 2864 379 2352 2362 2862
subst 2852 379 69 2863 2865
mp 2850 2851 2866
intro 2867
mp 849 2849 2868
mp 424 2810 2869
= 0 17
imp 294 1977
spec 204 0 942
spec 2872 17 2873
mp 378 2874 942
refl 17
law 2876
subst 373 17 0 942 2877
mp 2871 2875 2878
intro 2879
mp 757 2870 2880
mp 2806 2808 2881
= 521 5
imp 2883 89
all 2884
imp 2885 89
imp 207 1262
imp 2886 2887
spec 308 17 942
spec 2888 1 2889
= 379 1621
imp 2891 89
all 2892
imp 2893 89
imp 2894 462
imp 462 2894
imp 2896 89
imp 2895 2897
imp 428 876
all 2899
imp 318 952
all 2901
imp 789 318
imp 318 789
imp 2904 89
imp 2903 2905
imp 2906 89
imp 2902 2907
spec 857 1 942
spec 856 127 2909
spec 2908 17 2910
imp 775 812
all 2912
imp 2913 2902
spec 860 127 942
spec 2914 17 2915
mp 864 2916 942
mp 2900 2911 2917
mp 2895 942 942
intro 2919
intro 2920
mp 2898 2918 2921
intro 2922
dne 2923
= 69 2352
spec 2892 5 942
= 588 1
subst 2864 379 865 942 2862
subst 2194 379 2352 2362 2928
subst 2194 865 2352 2929 2297
subst 2927 865 2352 2930 2856
mp 2925 2926 2931
intro 2932
mp 2894 2924 2933
mp 462 2890 2934
spec 2872 1 2873
mp 294 2936 942
mp 1976 2937 2769
intro 2938
mp 207 2935 2939
mp 136 2882 2940
intro 2941
intro 2942
intro 2943
intro 2944
intro 2945
gen 2946
gen 2947
gen 2948
gen 2949
mp 875 2802 2950
intro 2951
spec 879 1 942
mp 424 2953 942
mp 318 2954 942
intro 2955
intro 2956
gen 2957
intro 2958
gen 2959
gen 2960
mp 861 2952 2961
intro 2962
* 17 51
spec 53 17 942
= 59 163
imp 2966 89
all 2967
imp 2968 89
imp 424 822
imp 318 2970
all 2971
imp 2972 89
imp 818 2973
imp 2974 89
imp 2975 89
imp 97 2976
imp 2977 89
= 55 127
imp 2979 89
all 2980
imp 2981 89
imp 428 822
imp 424 2983
all 2984
imp 2985 89
imp 2982 2986
imp 2987 89
imp 2988 89
imp 818 2989
imp 2990 89
= 59 161
imp 2992 89
all 2993
imp 2994 89
* 142 51
= 59 2996
imp 2997 89
all 2998
imp 2999 89
imp 2816 3000
imp 2995 3001
imp 2991 3002
= 55 142
imp 3004 89
all 3005
imp 3006 89
imp 559 822
imp 428 3008
all 3009
imp 3010 89
imp 3007 3011
imp 3012 89
imp 3013 89
imp 2982 3014
imp 3015 89
= 59 2964
imp 3017 89
all 3018
imp 3019 89
imp 794 3020
imp 799 3021
imp 3016 3022
all 3023
imp 775 428
imp 559 3025
all 3026
imp 3027 89
imp 766 3028
imp 3029 89
imp 3030 89
imp 770 3031
imp 3032 89
imp 789 799
imp 794 3034
imp 3033 3035
all 3036
all 3037
spec 806 1 942
spec 805 5 3039
spec 3038 51 3040
spec 3024 17 3041
spec 3003 1 3042
spec 833 1 942
spec 832 5 3044
mp 845 3045 942
mp 2978 3043 3046
= 1996 70
spec 2967 17 942
= 1 163
spec 2854 1 2855
refl 70
law 3052
subst 3050 70 1996 3051 3053
mp 3048 3049 3054
intro 3055
mp 2969 3047 3056
mp 849 3057 942
subst 305 2964 17 2965 3058
intro 3059
mp 850 942 3060
= 70 142
imp 3062 89
all 3063
imp 3064 89
= 70 519
imp 3066 89
all 3067
imp 3068 89
imp 3065 3069
spec 841 1 942
spec 840 17 3071
spec 3070 5 3072
mp 424 3073 942
intro 3074
mp 851 3061 3075
intro 3076
intro 3077
gen 3078
gen 3079
gen 3080
mp 858 2963 3081
intro 3082
= 521 588
imp 3084 89
all 3085
imp 3086 89
* 127 64
= 3088 69
spec 3085 64 942
* 142 865
= 3091 1
* 379 5
* 519 17
= 3094 1996
refl 3093
law 3096
subst 3095 379 17 942 3097
= 1 3094
* 519 1
* 142 59
= 3100 3101
* 486 1
* 485 59
= 3103 3104
all 3105
spec 86 127 942
spec 3106 1 3107
spec 3102 5 3108
subst 3099 3093 3088 3109 3097
subst 3092 3093 69 3098 3110
mp 3089 3090 3111
intro 3112
mp 3087 942 3113
intro 3114
gen 3115
mp 453 942 3116
intro 3117
dne 3118
intro 3119
gen 3120
gen 3121
gen 3122
mp 842 3083 3123
intro 3124
spec 97 5 942
mp 818 942 3126
spec 97 1 942
mp 97 942 3128
spec 809 1 942
spec 808 51 3130
mp 811 3131 2955
intro 3132
intro 3133
gen 3134
mp 825 3129 3135
intro 3136
mp 828 3127 3137
intro 3138
intro 3139
gen 3140
gen 3141
mp 834 3125 3142
intro 3143
spec 92 5 942
subst 462 5 1 942 3145
intro 3146
gen 3147
gen 3148
mp 810 3144 3149
intro 3150
imp 397 89
* 127 771
= 59 3153
imp 3154 89
all 3155
imp 3156 89
* 127 485
= 59 3158
imp 3159 89
all 3160
imp 3161 89
* 142 947
= 59 3163
imp 3164 89
all 3165
imp 3166 89
* 142 771
= 59 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 318
imp 3167 3173
all 3174
imp 3175 89
imp 3162 3176
imp 3177 89
imp 3178 89
imp 3157 3179
imp 3180 89
imp 3181 89
all 3182
* 485 983
= 59 3184
imp 3185 89
all 3186
imp 3187 89
imp 3188 429
all 3189
imp 3190 89
imp 318 3191
imp 3192 89
imp 3193 89
imp 3167 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
spec 741 1621 942
spec 3199 955 3200
= 70 964
imp 3202 89
all 3203
imp 3204 89
= 379 3158
imp 3206 89
all 3207
imp 3208 89
= 379 3153
imp 3210 89
all 3211
imp 3212 89
mp 3178 942 942
intro 3214
intro 3215
mp 3180 942 3216
intro 3217
dne 3218
mp 3175 942 942
intro 3220
intro 3221
mp 3177 3219 3222
intro 3223
dne 3224
spec 3174 17 3225
= 785 785
spec 3211 485 942
refl 785
law 3229
mp 3227 3228 3230
intro 3231
mp 3213 3226 3232
= 790 790
spec 3207 142 942
refl 790
law 3236
mp 3234 3235 3237
intro 3238
mp 3209 3233 3239
= 379 999
imp 3241 89
all 3242
imp 3243 89
= 70 999
imp 3245 89
all 3246
imp 3247 89
imp 462 2886
imp 546 3249
= 488 17
imp 3251 89
all 3252
imp 3253 89
= 488 5
imp 3255 89
all 3256
imp 3257 89
imp 305 3258
imp 3254 3259
all 3260
spec 746 17 942
spec 3261 5 3262
spec 3250 964 3263
= 379 3168
imp 3265 89
all 3266
imp 3267 89
= 379 3163
imp 3269 89
all 3270
imp 3271 89
* 485 947
= 59 3273
imp 3274 89
all 3275
imp 3276 89
imp 3277 424
imp 3188 3278
= 70 3168
imp 3280 89
all 3281
imp 3282 89
all 3279
imp 3284 89
imp 3283 3285
= 70 3163
imp 3287 89
all 3288
imp 3289 89
imp 3286 89
imp 3291 89
imp 3290 3292
mp 3291 942 942
intro 3294
intro 3295
mp 3293 942 3296
intro 3297
dne 3298
mp 3284 942 942
intro 3300
intro 3301
mp 3286 3299 3302
intro 3303
dne 3304
spec 3279 17 3305
mp 3272 3306 942
mp 3268 3307 942
mp 454 3264 3308
= 59 1334
imp 3310 89
all 3311
imp 3312 89
* 962 1
= 3314 486
imp 3315 89
all 3316
imp 3317 89
imp 305 3318
* 771 17
* 3320 1
= 3321 997
imp 3322 89
all 3323
imp 3324 89
imp 305 3325
all 3326
spec 755 127 942
spec 3327 1 3328
spec 3319 142 3329
imp 951 775
imp 987 3331
= 488 771
imp 3333 89
all 3334
imp 3335 89
all 3332
imp 3337 89
imp 3336 3338
= 488 947
imp 3340 89
all 3341
imp 3342 89
imp 3339 89
imp 3344 89
imp 3343 3345
mp 3344 942 942
intro 3347
intro 3348
mp 3346 942 3349
intro 3350
dne 3351
mp 3337 942 942
intro 3353
intro 3354
mp 3339 3352 3355
intro 3356
dne 3357
spec 3332 1 3358
= 3100 3163
imp 3360 89
all 3361
imp 3362 89
imp 693 89
= 142 0
imp 3365 89
imp 3318 305
imp 3366 3367
= 485 0
imp 3369 89
imp 3325 305
imp 3370 3371
all 3372
spec 761 127 942
spec 3373 1 3374
spec 3368 771 3375
mp 3364 3376 942
subst 2864 379 5 942 2862
mp 3290 942 942
intro 3379
intro 3380
mp 3293 942 3381
intro 3382
dne 3383
subst 3188 5 379 3378 3384
mp 3363 3377 3385
mp 951 3359 3386
= 3100 3168
imp 3388 89
all 3389
imp 3390 89
spec 3368 485 3375
mp 3364 3392 942
mp 3283 942 942
intro 3394
intro 3395
mp 3286 3299 3396
intro 3397
dne 3398
subst 3277 5 379 3378 3399
mp 3391 3393 3400
mp 775 3387 3401
mp 559 3330 3402
subst 3313 379 5 942 3403
mp 3248 3309 3404
mp 3244 942 3405
intro 3406
gen 3407
mp 461 3240 3408
intro 3409
dne 3410
mp 3205 942 3411
intro 3412
gen 3413
mp 3183 3201 3414
intro 3415
dne 3416
mp 799 942 3417
intro 3418
= 2352 0
subst 398 5 0 942 1950
spec 49 17 942
subst 3420 0 5 3421 3422
subst 2177 865 0 3423 2297
spec 102 1 942
subst 305 0 865 3424 3425
mp 799 942 3426
intro 3427
mp 3152 3419 3428
intro 3429
dne 3430
intro 3431
intro 3432
intro 3433
gen 3434
gen 3435
gen 3436
gen 3437
gen 3438
mp 807 3151 3439
intro 3440
spec 452 1 942
= 142 208
imp 3443 89
all 3444
spec 213 127 942
mp 3364 3446 942
= 163 17
* 163 208
= 3449 235
* 161 208
* 127 208
= 3451 3452
= 161 127
imp 3453 3454
* 485 127
* 3456 208
= 3457 236
= 3456 5
imp 3458 3459
all 3460
spec 244 163 942
spec 3461 17 3462
spec 3455 1 3463
* 161 1
= 3465 379
* 161 485
= 3467 1
* 640 5
* 1709 17
= 3470 1
spec 1680 17 1681
subst 3471 161 790 3472 942
* 5 964
= 1 3470
* 964 5
* 999 17
= 3477 1
* 127 1621
* 142 785
= 3480 1
* 955 142
* 790 1
* 17 521
= 3483 3484
* 163 1
* 127 59
= 3486 3487
all 3488
spec 86 5 942
spec 3489 127 3490
spec 3485 142 3491
* 163 142
= 3467 1679
spec 2360 5 2361
refl 3493
law 3496
subst 3494 163 955 3495 3497
= 1 3467
* 142 70
= 3465 3500
spec 3106 5 3107
spec 3501 142 3502
subst 3499 3493 3479 3503 3497
subst 3481 3493 3482 3498 3504
subst 3481 3482 3474 3492 3505
* 127 519
* 142 962
= 3508 521
refl 3507
law 3510
subst 3509 519 1621 1682 3511
* 999 1
* 142 488
= 3513 3514
spec 3106 142 3107
spec 3515 5 3516
subst 3478 3507 3479 3512 3517
subst 3478 3479 3474 3506 3518
= 3470 1996
refl 3469
law 3521
subst 3520 640 964 2098 3522
subst 3471 3476 3474 3519 3523
subst 3475 3469 3474 3524 3522
subst 3468 3482 3474 3492 3498
subst 3468 3474 3469 3525 3526
subst 3468 3469 790 3473 3527
subst 3466 142 208 942 3528
mp 3450 3464 3529
mp 3448 942 3530
intro 3531
gen 3532
mp 3445 3447 3533
intro 3534
dne 3535
mp 302 3442 3536
intro 3537
mp 454 942 3538
intro 3539
gen 3540
mp 751 942 3541
intro 3542
dne 3543
intro 3544
intro 3545
gen 3546
gen 3547
gen 3548
mp 762 3441 3549
intro 3550
* 640 1
= 3552 161
imp 3553 89
all 3554
imp 3555 89
spec 3554 1 942
= 3469 1
* 127 70
* 142 163
= 3560 521
refl 3559
law 3562
subst 3561 70 5 942 3563
* 1 795
= 1 3560
= 3560 1
* 127 1996
* 142 955
= 3569 1
* 1 588
* 5 640
= 3572 59
spec 2360 17 2361
refl 3571
law 3575
subst 3573 588 795 3574 3576
* 2352 17
* 1621 1
* 5 521
= 3579 3580
spec 86 1 942
spec 85 127 3582
spec 3581 17 3583
* 379 17
* 519 127
= 3586 2352
refl 3585
law 3588
subst 3587 379 2352 2362 3589
= 1 3586
spec 3102 17 3108
subst 3591 3585 3568 3592 3589
subst 3570 3585 3578 3590 3593
subst 3570 3578 3571 3584 3594
subst 3570 3571 3565 3577 3595
subst 3561 70 1996 3051 3563
subst 3567 3568 3565 3596 3597
subst 3566 3559 3565 3598 3563
* 795 1
= 3476 1
* 17 2352
= 3479 1
* 1996 127
* 955 1
* 5 379
= 3605 3606
spec 85 17 3582
spec 3607 127 3608
* 70 127
= 3493 2121
refl 3610
law 3612
subst 3611 70 1996 3051 3613
= 1 3493
all 3102
spec 86 17 942
spec 3616 1 3617
spec 3488 127 3618
subst 3615 3610 3602 3619 3613
subst 3603 3610 3604 3614 3620
subst 3603 3604 3565 3609 3621
* 17 379
= 3507 379
refl 3623
law 3625
subst 3624 379 2352 2362 3626
* 964 1
* 127 521
= 3628 3629
spec 3616 127 3617
spec 3630 1 3631
subst 3601 3623 3602 3627 3632
subst 3601 3602 3565 3622 3633
= 3469 64
refl 748
law 3636
subst 3635 588 795 3574 3637
subst 3558 3600 3565 3634 3638
subst 3558 3565 3559 3599 3639
subst 3558 3559 163 3564 3640
mp 749 3557 3641
intro 3642
mp 3556 942 3643
intro 3644
gen 3645
mp 304 942 3646
intro 3647
dne 3648
intro 3649
gen 3650
gen 3651
gen 3652
mp 756 3551 3653
intro 3654
= 521 17
imp 3656 89
all 3657
imp 3658 89
= 488 127
imp 3660 89
all 3661
imp 3662 89
= 3101 17
spec 3661 59 942
* 485 69
= 3666 1
* 962 5
= 3668 1
= 3668 64
refl 3100
law 3671
subst 3670 519 127 942 3672
subst 3669 379 17 942 3673
= 1 3668
* 485 70
= 3314 3676
* 997 1
* 771 59
= 3678 3679
all 3680
spec 86 142 942
spec 3681 5 3682
spec 3677 1 3683
subst 3675 3100 3101 3684 3672
subst 3667 3100 17 3674 3685
mp 3664 3665 3686
intro 3687
mp 3663 942 3688
intro 3689
gen 3690
mp 453 942 3691
intro 3692
dne 3693
mp 3659 942 3694
intro 3695
gen 3696
mp 453 942 3697
intro 3698
dne 3699
intro 3700
intro 3701
gen 3702
gen 3703
gen 3704
mp 747 3655 3705
intro 3706
imp 559 429
all 3708
imp 3709 89
imp 318 3710
imp 3711 89
imp 3712 89
imp 428 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 1940 3718
imp 1203 736
all 3720
spec 739 5 942
spec 3721 5 3722
spec 3719 1 3723
spec 107 5 942
mp 1936 3724 3725
gen 3726
gen 3727
mp 742 3707 3728
intro 3729
= 25 262
imp 3731 89
all 3732
imp 3733 89
imp 3734 736
all 3735
all 3736
imp 739 3737
all 3738
= 25 0
imp 3740 89
all 3741
imp 3742 89
imp 3743 736
all 3744
all 3745
ind 739
imp 424 319
all 3748
imp 3749 89
imp 92 3750
imp 3751 89
imp 3752 89
imp 318 3753
imp 3754 89
spec 734 1 942
= 70 17
imp 3757 89
all 3758
imp 3759 89
imp 424 424
imp 318 3761
all 3762
imp 3763 89
imp 3760 3764
imp 3765 89
imp 3766 89
imp 305 3767
imp 3768 89
spec 313 5 942
mp 3743 3770 942
subst 398 5 0 3771 1950
spec 327 1 942
subst 3769 0 5 3772 3773
mp 3755 3756 3774
intro 3775
intro 3776
gen 3777
gen 3778
mp 3746 3747 3779
imp 372 1561
= 380 17
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
imp 357 3786
imp 3787 89
imp 378 3788
imp 3789 89
imp 3781 3790
imp 3791 89
imp 3792 89
all 3793
spec 419 1 942
spec 418 5 3795
imp 723 89
all 3797
imp 3798 89
imp 576 89
all 3800
= 8 142
imp 3802 89
all 3803
imp 3804 89
= 25 485
imp 3806 89
all 3807
imp 3808 89
imp 3809 736
= 25 771
imp 3811 89
all 3812
imp 3813 89
imp 3814 736
all 3815
spec 3816 1 942
spec 3810 17 3817
= 7 272
imp 3819 89
all 3820
imp 3821 89
spec 247 1 942
spec 246 127 3823
= 128 272
imp 3825 89
all 3826
imp 3827 89
imp 1262 201
imp 703 3829
spec 1809 17 1811
spec 3830 262 3831
mp 3789 942 942
intro 3833
intro 3834
mp 3791 942 3835
intro 3836
dne 3837
imp 2871 89
spec 1979 17 1980
spec 112 17 942
mp 1495 3840 3841
subst 206 0 17 942 1985
mp 372 942 3843
intro 3844
mp 3839 3842 3845
mp 378 3838 3846
mp 357 942 942
intro 3848
intro 3849
mp 3787 3847 3850
intro 3851
dne 3852
mp 357 3832 3853
mp 3828 3854 942
mp 3822 3824 3855
mp 3805 3818 3856
imp 775 560
all 3858
imp 3859 89
imp 428 3860
imp 3861 89
imp 3862 89
imp 559 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
spec 3866 1 942
= 17 127
imp 3365 3870
+ 488 127
= 3872 142
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
imp 639 3877
imp 3878 89
imp 946 3879
imp 3880 89
imp 3871 3881
imp 3882 89
imp 775 318
imp 428 3884
all 3885
imp 3886 89
imp 559 3887
imp 3888 89
imp 3889 89
imp 424 3890
imp 3891 89
imp 3892 3865
imp 3883 3893
= 5 142
imp 3369 3895
= 184 771
imp 3897 89
all 3898
imp 3899 89
+ 2021 17
= 3901 485
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3900 3906
imp 3907 89
imp 982 3908
imp 3909 89
imp 3896 3910
imp 3911 89
imp 951 318
imp 424 3913
all 3914
imp 3915 89
imp 775 3916
imp 3917 89
imp 3918 89
imp 318 3919
imp 3920 89
imp 951 3884
all 3922
imp 3923 89
imp 559 3924
imp 3925 89
imp 3926 89
imp 775 3927
imp 3928 89
imp 3921 3929
imp 3912 3930
all 3931
= 771 0
imp 3933 694
= 184 947
imp 3935 89
all 3936
imp 3937 89
+ 2033 17
= 3939 127
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3938 3944
imp 3945 89
imp 1018 3946
imp 3947 89
imp 3934 3948
imp 3949 89
imp 987 318
imp 424 3951
all 3952
imp 3953 89
imp 951 3954
imp 3955 89
imp 3956 89
imp 318 3957
imp 3958 89
imp 987 438
all 3960
imp 3961 89
imp 424 3962
imp 3963 89
imp 3964 89
imp 951 3965
imp 3966 89
imp 3959 3967
imp 3950 3968
all 3969
all 3970
spec 728 127 942
spec 3971 17 3972
spec 3932 5 3973
spec 3894 1 3974
mp 715 3975 942
mp 576 3976 942
mp 723 3869 3977
intro 3978
mp 3868 942 3979
intro 3980
gen 3981
mp 3801 3857 3982
intro 3983
dne 3984
mp 3799 942 3985
intro 3986
gen 3987
mp 3794 3796 3988
intro 3989
dne 3990
mp 736 942 3991
intro 3992
subst 3769 0 5 3421 3773
mp 3755 3756 3994
intro 3995
mp 736 942 3996
intro 3997
mp 3152 3993 3998
intro 3999
dne 4000
intro 4001
gen 4002
gen 4003
intro 4004
gen 4005
mp 3739 3780 4006
mp 740 3730 4007
intro 4008
imp 559 3884
all 4010
imp 4011 89
imp 559 4012
imp 4013 89
imp 4014 89
imp 428 4015
imp 4016 89
imp 4017 3865
imp 775 429
all 4019
imp 4020 89
imp 318 4021
imp 4022 89
imp 4023 89
imp 559 4024
imp 4025 89
imp 424 3884
all 4027
imp 4028 89
imp 559 4029
imp 4030 89
imp 4031 89
imp 318 4032
imp 4033 89
imp 4026 4034
all 4035
spec 449 17 942
spec 4036 127 4037
spec 4018 1 4038
+ 142 488
= 497 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
+ 142 997
+ 485 2021
= 4048 4049
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 3892 4017
imp 4056 4057
+ 485 1031
+ 127 2033
= 4059 4060
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 559 3913
all 4068
imp 4069 89
imp 775 4070
imp 4071 89
imp 4072 89
imp 428 4073
imp 4074 89
imp 4075 3921
imp 4067 4076
all 4077
+ 142 1055
* 983 1
+ 127 4080
= 4079 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 428 3951
all 4089
imp 4090 89
imp 951 4091
imp 4092 89
imp 4093 89
imp 424 4094
imp 4095 89
imp 4096 3959
imp 4088 4097
all 4098
all 4099
spec 581 127 942
spec 4100 5 4101
spec 4078 17 4102
spec 4058 1 4103
imp 3365 373
+ 488 5
= 4106 142
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 649 4111
imp 4112 89
imp 946 4113
imp 4114 89
imp 4105 4115
imp 4116 89
+ 17 997
= 4118 4049
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4117 4125
imp 397 2015
= 404 485
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 252 4132
imp 4133 89
imp 403 4134
imp 4135 89
imp 4127 4136
imp 4137 89
+ 771 379
= 473 4139
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4138 4146
all 4147
spec 691 17 942
spec 4148 127 4149
spec 4126 5 4150
mp 715 4151 942
mp 4047 4104 4152
mp 576 4153 942
mp 568 4039 4154
intro 4155
intro 4156
gen 4157
gen 4158
gen 4159
gen 4160
mp 729 4009 4161
intro 4162
imp 372 206
+ 163 1
= 4165 142
imp 4166 89
imp 587 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 378 4172
imp 4173 89
imp 4164 4174
imp 4175 89
imp 4176 89
all 4177
= 358 485
imp 4179 89
imp 357 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 403 4185
imp 4186 89
imp 606 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
spec 614 17 942
spec 4192 5 4193
+ 485 521
= 520 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
spec 4200 1 942
+ 5 70
* 17 0
+ 127 4205
= 4204 4206
spec 683 0 942
= 473 1
+ 163 17
= 4210 1
* 127 0
+ 142 4212
= 1 4213
= 4213 1
+ 127 0
add0 127
law 4217
= 4213 143
mul0 17
law 4220
refl 4206
law 4222
subst 4219 4205 0 4221 4223
subst 4215 4216 127 4218 4224
subst 4214 4206 127 4225 4223
imp 372 2009
= 184 127
imp 4228 89
all 4229
imp 4230 89
+ 379 17
= 4232 142
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 4231 4237
imp 4238 89
imp 378 4239
imp 4240 89
imp 4227 4241
imp 4242 89
imp 693 397
= 162 485
imp 4245 89
imp 649 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 699 4251
imp 4252 89
imp 4244 4253
imp 4254 89
imp 693 2015
+ 521 5
= 4257 485
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
imp 587 4262
imp 4263 89
imp 699 4264
imp 4265 89
imp 4256 4266
imp 4267 89
imp 4268 4166
imp 4255 4269
imp 3365 397
= 7 771
imp 4272 89
all 4273
imp 4274 89
= 963 771
imp 4276 89
imp 4275 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 946 4282
imp 4283 89
imp 4271 4284
imp 4285 89
imp 3365 2024
= 4106 771
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
imp 649 4292
imp 4293 89
imp 946 4294
imp 4295 89
imp 4287 4296
imp 4297 89
imp 4298 651
imp 4286 4299
all 4300
= 589 947
imp 4302 89
imp 587 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 378 4308
imp 4309 89
imp 583 4310
imp 4311 89
= 1 771
imp 372 4313
= 380 947
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
imp 357 4319
imp 4320 89
imp 378 4321
imp 4322 89
imp 4314 4323
imp 4324 89
= 358 771
imp 4325 4326
imp 4312 4327
all 4328
all 4329
spec 679 127 942
spec 4330 17 4331
spec 4301 1 4332
spec 4270 5 4333
mp 4176 4334 942
mp 4243 4335 942
subst 4211 127 4206 4226 4336
+ 1996 5
= 1 4210
= 4210 42
refl 404
law 4341
subst 4340 70 1996 3051 4342
subst 4339 404 4338 4343 4342
+ 5 1996
= 25 42
spec 15 5 942
spec 4346 1996 4347
= 473 25
refl 4204
law 4350
subst 4349 70 1996 3051 4351
subst 4209 4345 4338 4348 4352
subst 4209 4338 404 4344 4353
subst 4209 404 4206 4337 4354
mp 4207 4208 4355
intro 4356
mp 685 4203 4357
intro 4358
mp 4202 942 4359
intro 4360
gen 4361
mp 4178 4194 4362
intro 4363
dne 4364
intro 4365
gen 4366
gen 4367
gen 4368
mp 692 4163 4369
intro 4370
imp 693 372
+ 640 1
= 4373 485
imp 4374 89
imp 649 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 699 4380
imp 4381 89
imp 4372 4382
imp 4383 89
imp 4268 593
imp 4384 4385
imp 699 4386
imp 4298 654
imp 4286 4388
imp 946 4389
all 4390
imp 4326 89
imp 357 4392
imp 4393 89
imp 4325 4394
imp 4312 4395
imp 378 4396
all 4397
all 4398
spec 673 127 942
spec 4399 17 4400
spec 4391 5 4401
spec 4387 1 4402
mp 378 4403 3846
mp 600 4404 942
mp 391 4405 942
mp 359 942 942
intro 4407
intro 4408
mp 361 4406 4409
intro 4410
dne 4411
mp 359 942 4412
intro 4413
+ 588 5
= 4415 1
mp 374 942 942
intro 4417
intro 4418
mp 390 942 4419
intro 4420
dne 4421
mp 372 4422 942
spec 3 1 942
= 4415 13
* 0 5
spec 49 5 942
= 588 1996
subst 4428 17 0 942 2858
subst 2927 4426 0 4427 4429
refl 358
law 4431
subst 4425 69 0 4430 4432
subst 4416 2 1 4424 4433
subst 4416 1 127 4423 4434
mp 359 942 4435
intro 4436
mp 757 4414 4437
intro 4438
dne 4439
intro 4440
intro 4441
gen 4442
gen 4443
gen 4444
gen 4445
mp 680 4371 4446
intro 4447
mp 597 942 942
intro 4449
intro 4450
mp 599 942 4451
intro 4452
dne 4453
mp 378 4454 942
= 4415 142
imp 4456 89
imp 703 4457
imp 4458 89
= 704 485
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 703 4464
imp 4465 89
imp 639 4461
imp 4467 89
+ 1709 1
= 4469 771
imp 4470 89
imp 4275 4471
imp 4472 89
= 127 1
imp 694 89
imp 4474 4475
+ 640 5
= 4477 485
imp 4478 89
imp 1758 4479
imp 4480 89
+ 1709 17
= 4482 771
imp 4483 89
imp 1774 4484
imp 4485 89
+ 486 1
= 4487 771
imp 4488 89
imp 4275 4489
imp 4490 89
= 142 5
imp 4492 657
imp 4493 89
imp 4491 4494
imp 4486 4495
= 273 947
imp 4497 89
all 4498
imp 4499 89
+ 1720 127
= 4501 947
imp 4502 89
imp 4500 4503
imp 4504 89
= 7 947
imp 4506 89
all 4507
imp 4508 89
= 998 947
imp 4510 89
imp 4509 4511
imp 4512 89
= 485 5
imp 4474 89
imp 4514 4515
imp 4516 89
imp 4513 4517
imp 4505 4518
all 4519
= 263 983
imp 4521 89
all 4522
imp 4523 89
* 947 771
+ 4525 17
= 4526 983
imp 4527 89
imp 4524 4528
imp 4529 89
= 7 983
imp 4531 89
all 4532
imp 4533 89
= 1032 983
imp 4535 89
imp 4534 4536
imp 4537 89
= 771 5
imp 4539 657
imp 4540 89
imp 4538 4541
imp 4530 4542
all 4543
all 4544
= 263 1019
imp 4546 89
all 4547
imp 4548 89
* 983 127
+ 4550 17
= 4551 1019
imp 4552 89
imp 4549 4553
imp 4554 89
= 7 1019
imp 4556 89
all 4557
imp 4558 89
= 1056 1019
imp 4560 89
imp 4559 4561
imp 4562 89
imp 4563 659
imp 4555 4564
all 4565
all 4566
all 4567
= 641 1048
imp 4569 89
imp 639 4570
imp 4571 89
= 650 1048
imp 4573 89
imp 649 4574
imp 4575 89
imp 4576 659
imp 4572 4577
all 4578
all 4579
all 4580
all 4581
spec 666 485 942
spec 4582 142 4583
spec 4568 127 4584
spec 4545 5 4585
spec 4520 1 4586
spec 4496 17 4587
mp 4481 4588 942
mp 4468 4589 942
mp 694 942 942
intro 4591
intro 4592
mp 4476 4590 4593
intro 4594
dne 4595
subst 4473 5 17 4596 942
intro 4597
mp 639 942 942
mp 4460 4599 942
intro 4600
mp 4468 4598 4601
mp 645 942 4602
intro 4603
gen 4604
mp 4462 942 4605
intro 4606
dne 4607
intro 4608
mp 4463 942 942
intro 4610
intro 4611
mp 4465 942 4612
intro 4613
dne 4614
mp 4463 4609 4615
intro 4616
mp 703 942 942
intro 4618
intro 4619
mp 4465 942 4620
intro 4621
dne 4622
mp 703 4617 4623
intro 4624
imp 693 3895
imp 699 4466
imp 4627 89
imp 4626 4628
mp 4627 942 942
intro 4630
intro 4631
mp 4629 942 4632
intro 4633
dne 4634
mp 699 4635 942
mp 4466 4625 4636
intro 4637
mp 590 942 942
intro 4639
intro 4640
mp 592 942 4641
intro 4642
dne 4643
mp 590 4638 4644
intro 4645
mp 587 942 942
intro 4647
intro 4648
mp 592 942 4649
intro 4650
dne 4651
mp 587 4646 4652
intro 4653
mp 593 4654 942
mp 4459 942 4655
intro 4656
gen 4657
mp 595 4455 4658
intro 4659
dne 4660
intro 4661
intro 4662
intro 4663
gen 4664
gen 4665
gen 4666
gen 4667
mp 674 4448 4668
intro 4669
= 485 208
imp 4671 89
all 4672
spec 329 142 942
= 290 262
imp 4675 89
all 4676
imp 4677 89
= 290 272
imp 4679 89
all 4680
imp 4681 89
imp 1915 294
imp 4682 4683
imp 123 294
imp 403 4685
all 4686
spec 140 51 942
spec 4687 183 4688
spec 4684 142 4689
imp 112 334
spec 190 0 942
spec 4691 17 4692
mp 1495 4693 3841
mp 4678 4690 4694
intro 4599
intro 4696
mp 644 942 4697
intro 4698
dne 4699
mp 639 4695 4700
mp 946 4674 4701
= 142 17
imp 655 89
imp 4703 4704
imp 4705 89
* 208 142
+ 4707 127
= 4708 771
imp 4709 89
imp 1258 4710
imp 4711 89
* 208 17
+ 4713 5
= 4714 771
imp 4715 89
imp 188 4716
imp 4717 89
= 1219 127
imp 4719 89
all 4720
imp 4721 89
= 1232 5
imp 4723 89
all 4724
imp 4725 89
= 8 771
imp 4727 89
all 4728
imp 4729 89
= 485 1
imp 4730 4731
imp 4726 4732
spec 229 142 942
spec 4733 17 4734
= 263 183
imp 4736 89
all 4737
imp 4738 89
* 6 127
+ 4740 17
= 4741 947
+ 58 142
= 4743 947
imp 4744 3805
imp 4742 4745
imp 4739 4746
= 273 262
imp 4748 89
all 4749
imp 4750 89
* 183 5
+ 4752 127
= 4753 983
* 183 1
+ 4755 485
= 4756 983
imp 4757 219
imp 4754 4758
imp 4751 4759
all 4760
= 1292 272
imp 4762 89
all 4763
imp 4764 89
* 262 5
+ 4766 142
= 4767 1019
+ 340 17
= 4769 1019
imp 4770 219
imp 4768 4771
imp 4765 4772
all 4773
all 4774
= 622 1048
= 625 1048
imp 4777 219
imp 4776 4778
imp 620 4779
all 4780
all 4781
all 4782
v n11
= 622 4784
= 625 4784
imp 4786 219
imp 4785 4787
imp 620 4788
all 4789
all 4790
all 4791
all 4792
spec 634 771 942
spec 4793 1 4794
spec 4783 5 4795
spec 4775 127 4796
spec 4761 17 4797
spec 4747 142 4798
mp 188 4799 942
mp 4715 4800 942
mp 4709 4801 942
mp 4722 4735 4802
= 1292 183
imp 4804 89
all 4805
imp 4806 89
* 6 485
+ 4808 142
= 4809 947
+ 58 17
= 4811 947
imp 4812 4730
imp 4810 4813
imp 4807 4814
+ 1275 1
= 4816 262
imp 4817 89
all 4818
imp 4819 89
+ 4752 485
= 4821 983
+ 4755 127
= 4823 983
imp 4824 219
imp 4822 4825
imp 4820 4826
all 4827
s 947
+ 4829 1
= 4830 272
imp 4831 89
all 4832
imp 4833 89
+ 4766 771
= 4835 1019
imp 4836 4771
imp 4834 4837
all 4838
all 4839
spec 4783 127 4795
spec 4840 5 4841
spec 4828 142 4842
spec 4815 17 4843
mp 1258 4844 942
mp 4709 4845 942
mp 4715 4846 942
mp 1207 4803 4847
mp 4703 942 4848
+ 4707 5
= 4708 4850
+ 1 142
= 4852 42
imp 4853 4703
= 2125 13
imp 4855 4514
all 4856
spec 46 127 942
spec 4857 5 4858
spec 4854 4707 4859
= 4809 1
= 947 1
= 4741 4811
refl 142
law 4864
subst 2024 142 17 4848 4865
refl 4714
law 4867
subst 4863 17 142 4866 4868
= 1 4741
subst 4870 4714 771 942 4868
subst 4862 4714 4850 4869 4871
subst 4861 771 4850 4872 942
mp 4851 4860 4873
mp 655 4849 4874
intro 4875
intro 4876
mp 4715 942 942
intro 4878
intro 4879
mp 4717 942 4880
intro 4881
dne 4882
mp 4715 4877 4883
intro 4884
mp 188 942 942
intro 4886
intro 4887
mp 4717 942 4888
intro 4889
dne 4890
mp 188 4885 4891
intro 4892
+ 2352 17
= 4894 947
imp 4895 89
imp 1806 4896
imp 4897 89
subst 4898 485 208 942 942
mp 4718 4893 4899
intro 4900
mp 4709 942 942
intro 4902
intro 4903
mp 4711 942 4904
intro 4905
dne 4906
mp 4709 4901 4907
intro 4908
mp 1258 942 942
intro 4910
intro 4911
mp 4711 942 4912
intro 4913
dne 4914
mp 1258 4909 4915
intro 4916
= 1292 5
imp 4918 89
all 4919
imp 4920 89
+ 1679 142
= 4922 947
imp 4923 89
imp 4921 4924
imp 4925 89
subst 4926 485 208 942 942
mp 4712 4917 4927
mp 4706 942 4928
intro 4929
gen 4930
mp 4673 4702 4931
intro 4932
dne 4933
intro 4934
intro 4935
gen 4936
gen 4937
gen 4938
gen 4939
gen 4940
gen 4941
mp 667 4670 4942
intro 4943
* 616 17
+ 4945 142
s 4946
+ 4947 1
= 4948 4946
imp 4949 89
all 4950
imp 4951 89
spec 196 622 942
* 616 5
+ 4954 127
+ 4955 1
= 4956 4946
imp 4957 89
all 4958
imp 4959 89
= 4948 4955
imp 4961 89
all 4962
imp 4963 89
* 1275 127
+ 4965 485
s 4966
+ 4967 1
* 1275 17
+ 4969 142
= 4968 4970
imp 4971 89
all 4972
imp 4973 89
+ 4970 1
= 4975 5
imp 4976 89
all 4977
imp 4978 89
= 4968 5
imp 4980 89
all 4981
imp 4982 89
imp 4979 4983
imp 4974 4984
* 4829 142
+ 4986 771
s 4987
+ 4988 1
= 4989 17
imp 4990 89
all 4991
imp 4992 89
= 4989 5
imp 4994 89
all 4995
imp 4996 89
imp 123 4997
imp 4993 4998
all 4999
s 622
spec 140 5001 942
spec 5000 625 5002
spec 4985 622 5003
+ 4945 616
+ 5005 1
= 5006 4955
imp 5007 89
all 5008
imp 5009 89
= 4948 5005
imp 5011 89
all 5012
imp 5013 89
+ 4965 1275
= 4968 5015
imp 5016 89
all 5017
imp 5018 89
+ 5015 1
= 5020 5
imp 5021 89
all 5022
imp 5023 89
imp 5024 4983
imp 5019 5025
+ 621 272
spec 5000 5027 5002
spec 5026 625 5028
+ 4945 272
+ 5030 1
= 5031 5005
imp 5032 89
all 5033
imp 5034 89
= 4948 5030
imp 5036 89
all 5037
imp 5038 89
+ 4965 616
= 4968 5040
imp 5041 89
all 5042
imp 5043 89
+ 5040 1
= 5045 5
imp 5046 89
all 5047
imp 5048 89
imp 5049 4983
imp 5044 5050
+ 621 262
spec 5000 5052 5002
spec 5051 5027 5053
= 5001 5052
= 4947 1
imp 5056 4983
spec 125 5001 942
spec 5057 5052 5058
= 1 5030
addS 621 127
law 5061
refl 5052
law 5063
subst 5060 5052 5001 5062 5064
mp 5055 5059 5065
mp 5039 5054 5066
+ 4945 1
= 5068 4945
imp 5069 89
all 5070
imp 5071 89
+ 4965 1
= 5073 4965
imp 5074 89
all 5075
imp 5076 89
+ 4965 5
= 5045 5078
imp 5079 89
all 5080
imp 5081 89
imp 4921 5082
imp 5077 5083
+ 4986 1
= 5085 4986
imp 5086 89
all 5087
imp 5088 89
+ 4986 17
+ 5090 1
+ 4986 5
= 5091 5092
imp 5093 89
all 5094
imp 5095 89
imp 123 5096
imp 5089 5097
all 5098
s 983
* 5100 485
+ 5101 1
= 5102 127
imp 5103 89
all 5104
imp 5105 89
+ 5101 17
+ 5107 1
= 5108 150
imp 5109 89
all 5110
imp 5111 89
imp 123 5112
imp 5106 5113
all 5114
all 5115
spec 159 621 942
spec 5116 621 5117
spec 5099 262 5118
spec 5084 272 5119
spec 107 621 942
mp 5072 5120 5121
mp 620 5122 942
mp 5035 5067 5123
mp 5014 5029 5124
+ 4954 1
= 5126 4955
imp 5127 89
all 5128
imp 5129 89
= 5006 4954
imp 5131 89
all 5132
imp 5133 89
= 5020 4969
imp 5135 89
all 5136
imp 5137 89
+ 4969 1
= 5139 5
imp 5140 89
all 5141
imp 5142 89
imp 5143 5024
imp 5138 5144
+ 4986 4829
+ 5146 1
= 5147 17
imp 5148 89
all 5149
imp 5150 89
= 5147 5
imp 5152 89
all 5153
imp 5154 89
imp 123 5155
imp 5151 5156
all 5157
spec 140 5027 942
spec 5158 624 5159
spec 5145 625 5160
* 616 183
+ 5162 1
= 5163 4954
imp 5164 89
all 5165
imp 5166 89
= 5006 5162
imp 5168 89
all 5169
imp 5170 89
* 1275 262
= 5020 5172
imp 5173 89
all 5174
imp 5175 89
+ 5172 1
= 5177 5
imp 5178 89
all 5179
imp 5180 89
imp 5181 5024
imp 5176 5182
* 272 6
spec 5158 5184 5159
spec 5183 624 5185
= 5027 5184
= 5005 1
imp 5188 5024
spec 125 5027 942
spec 5189 5184 5190
= 1 5162
mulS 272 5
law 5193
refl 5184
law 5195
subst 5192 5184 5027 5194 5196
mp 5187 5191 5197
mp 5171 5186 5198
= 1292 616
imp 5200 89
all 5201
imp 5202 89
= 4816 1275
imp 5204 89
all 5205
imp 5206 89
= 5177 1276
imp 5208 89
all 5209
imp 5210 89
imp 1806 5211
imp 5207 5212
= 4830 4829
imp 5214 89
all 5215
imp 5216 89
* 4829 17
+ 5218 1
* 4829 5
= 5219 5220
imp 5221 89
all 5222
imp 5223 89
imp 123 5224
imp 5217 5225
all 5226
+ 5100 1
= 5228 127
imp 5229 89
all 5230
imp 5231 89
* 5100 17
+ 5233 1
= 5234 163
imp 5235 89
all 5236
imp 5237 89
imp 123 5238
imp 5232 5239
all 5240
all 5241
spec 172 272 942
spec 5242 272 5243
spec 5227 6 5244
spec 5213 1 5245
spec 107 272 942
mp 5203 5246 5247
mp 201 5248 942
mp 5167 5199 5249
mp 5134 5161 5250
= 625 625
spec 5128 17 942
refl 625
law 5254
mp 5252 5253 5255
intro 5256
mp 5130 5251 5257
mp 5010 5125 5258
mp 4964 5004 5259
= 625 622
= 4955 1
imp 5262 4979
spec 125 625 942
spec 5263 622 5264
= 1 4946
refl 622
law 5267
subst 5266 622 485 942 5268
subst 5262 485 622 5269 942
mp 5261 5265 5270
mp 4960 5260 5271
mp 4952 4953 5272
intro 5273
imp 219 89
spec 254 1 942
spec 253 5 5276
mp 5275 5277 942
mp 201 5274 5278
intro 5279
dne 5280
intro 5281
intro 5282
intro 5283
gen 5284
gen 5285
gen 5286
gen 5287
gen 5288
gen 5289
mp 635 4944 5290
intro 5291
= 358 142
imp 5293 89
imp 357 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 294 5302
spec 370 5 942
spec 5303 1 5304
mp 294 5305 1989
imp 4178 89
imp 693 206
imp 654 89
all 5309
imp 5310 89
imp 699 5311
imp 5312 89
imp 5308 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
spec 5316 5 942
imp 593 4384
imp 654 4286
all 5321
imp 4394 4312
all 5323
all 5324
spec 604 127 942
spec 5325 17 5326
spec 5322 5 5327
spec 5320 1 5328
mp 362 5329 942
mp 600 5319 5330
intro 5331
mp 5318 942 5332
intro 5333
gen 5334
mp 364 942 5335
intro 5336
dne 5337
mp 5307 942 5338
intro 5339
gen 5340
mp 367 5306 5341
intro 5342
dne 5343
mp 613 942 5344
intro 5345
= 0 0
imp 206 5347
* 5 0
+ 5349 1
= 5350 17
imp 5351 89
imp 252 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
imp 294 5357
imp 5358 89
imp 5348 5359
imp 5360 89
spec 611 0 942
intro 1985
mp 5348 942 5363
dne 2939
intro 5365
mp 5358 5364 5366
intro 5367
mp 5361 5362 5368
intro 5369
mp 613 942 5370
intro 5371
mp 207 5346 5372
intro 5373
dne 5374
gen 5375
gen 5376
mp 615 5292 5377
intro 5378
= 290 183
imp 5380 89
all 5381
imp 5382 89
imp 201 294
imp 5383 5384
spec 4687 208 4688
spec 5385 17 5386
spec 4691 1 4692
mp 112 5388 1982
mp 334 5387 5389
mp 361 942 3850
intro 5391
dne 5392
mp 357 5390 5393
mp 378 2874 5394
mp 2871 5395 2878
intro 5396
dne 5397
intro 5398
mp 583 942 5399
spec 594 1 942
mp 362 5401 942
intro 5402
intro 5403
mp 597 5400 5404
intro 5405
intro 5406
gen 5407
gen 5408
gen 5409
gen 5410
mp 605 5379 5411
intro 5412
+ 127 69
+ 0 70
= 5414 5415
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
spec 483 1 942
spec 482 5 5423
+ 142 69
= 5425 5415
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
+ 142 70
= 5414 5433
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
+ 142 163
+ 485 379
= 5441 5442
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
+ 485 163
+ 17 379
= 5450 5451
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
= 5441 5451
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5458 5465
imp 5449 5466
+ 485 519
= 5468 531
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
= 5468 522
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 529 5482
imp 5475 5483
all 5484
spec 517 1 942
spec 516 5 5486
spec 5485 17 5487
spec 5467 0 5488
+ 127 70
= 5425 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
= 473 5442
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5458 5504
spec 541 1 942
spec 540 17 5506
spec 5505 5 5507
= 70 485
imp 5509 89
all 5510
imp 5511 89
+ 485 997
+ 17 2021
= 5513 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 5521 5458
imp 5512 5522
= 379 771
imp 5524 89
all 5525
imp 5526 89
+ 127 1031
+ 17 2033
= 5528 5529
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
imp 5536 529
imp 5527 5537
all 5538
spec 551 1 942
spec 550 127 5540
spec 5539 17 5541
spec 5523 5 5542
mp 565 942 942
intro 5544
intro 5545
mp 567 942 5546
intro 5547
dne 5548
mp 428 942 942
intro 5550
intro 5551
mp 564 5549 5552
intro 5553
dne 5554
mp 428 5543 5555
mp 496 5556 942
mp 5497 5508 5557
mp 5440 5489 5558
spec 554 1 942
spec 553 17 5560
mp 424 942 942
intro 5562
intro 5563
mp 567 942 5564
intro 5565
dne 5566
mp 424 5561 5567
mp 5432 5559 5568
mp 5422 5424 5569
mp 318 942 5570
mp 428 942 5555
imp 775 424
imp 559 5573
all 5574
imp 5575 89
imp 5512 5576
imp 5577 89
imp 5578 89
imp 3065 5579
mp 5578 942 942
intro 5581
intro 5582
mp 5580 942 5583
intro 5584
dne 5585
mp 5575 942 942
intro 5587
intro 5588
mp 5577 5586 5589
intro 5590
dne 5591
spec 5574 1 5592
+ 485 69
= 5594 5415
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
spec 482 127 5423
= 5594 5433
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
+ 771 163
= 5610 5442
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
= 5610 5451
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5458 5624
imp 5617 5625
+ 947 519
= 5627 531
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
= 5627 522
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 529 5641
imp 5634 5642
all 5643
spec 516 127 5486
spec 5644 17 5645
spec 5626 0 5646
+ 485 70
= 5425 5648
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
spec 5505 127 5507
= 70 771
imp 5657 89
all 5658
imp 5659 89
= 4059 5529
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 5458
imp 5660 5668
= 379 947
imp 5670 89
all 5671
imp 5672 89
+ 127 1055
+ 17 4080
= 5674 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 5682 529
imp 5673 5683
all 5684
spec 550 142 5540
spec 5685 17 5686
spec 5669 127 5687
mp 559 5688 942
+ 142 2021
= 5513 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
+ 771 1031
= 5698 5529
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
+ 17 1031
+ 771 2033
= 5706 5707
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5705 5714
+ 17 1055
= 5716 4081
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5682 5723
all 5724
spec 541 142 942
spec 5725 127 5726
spec 5715 17 5727
mp 5697 5728 942
mp 4056 5689 5729
mp 5655 5656 5730
mp 5609 5647 5731
mp 424 5561 942
mp 5432 5732 5733
mp 5601 5602 5734
mp 428 5593 5735
mp 559 5736 942
intro 5737
intro 5738
gen 5739
mp 570 5572 5740
intro 5741
mp 573 5571 5742
intro 5743
intro 5744
intro 5745
gen 5746
gen 5747
gen 5748
gen 5749
mp 582 5413 5750
intro 5751
+ 0 521
= 520 5753
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
+ 17 4212
= 5761 474
imp 5762 89
all 5763
imp 5764 89
spec 5758 0 942
+ 5 4205
= 5767 5415
spec 5763 1 942
= 5761 1
= 163 1
+ 0 163
= 1 5772
= 5772 1
+ 0 1996
spec 3 1996 942
= 5772 2
refl 5415
law 5778
subst 5777 70 1996 3051 5779
subst 5774 5775 1996 5776 5780
subst 5773 5415 1996 5781 5779
subst 5771 1996 5415 5782 3051
subst 3050 70 5 942 3053
subst 656 70 5415 5783 5784
+ 5 0
add0 5
law 5787
= 5761 25
refl 5767
law 5790
subst 5789 4205 0 4221 5791
subst 5770 5786 5 5788 5792
subst 5770 5 5415 5785 5793
mp 5768 5769 5794
intro 5795
mp 5765 5766 5796
intro 5797
mp 5760 942 5798
intro 5799
gen 5800
mp 304 942 5801
intro 5802
dne 5803
intro 5804
gen 5805
gen 5806
mp 555 5752 5807
intro 5808
+ 127 2021
= 4048 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
+ 142 2033
= 4059 5818
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
+ 771 1055
+ 485 4080
= 5826 5827
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
* 947 588
+ 485 5835
= 5836 5818
imp 5837 89
all 5838
imp 5839 89
spec 5832 69 942
* 771 69
+ 142 5842
* 771 70
+ 127 5844
= 5843 5845
spec 5838 70 942
= 5836 1
* 3320 5
+ 142 5849
* 947 127
* 5851 17
+ 485 5852
= 5853 1
+ 485 3320
= 5855 1
= 4048 1
+ 127 3321
* 5851 5
+ 142 5859
= 5860 1
* 1 1033
+ 5862 127
* 947 163
+ 142 5864
= 1 5865
= 5865 1
+ 127 5862
= 143 4852
spec 15 127 942
spec 5869 5862 5870
= 5865 143
= 5864 1
* 771 1996
* 947 955
= 5875 1
* 1 3320
* 5 5851
= 5878 59
* 1 947
= 2033 5880
spec 66 771 942
spec 5881 17 5882
refl 5877
law 5884
subst 5879 3320 1033 5883 5885
* 1 771
* 5887 17
* 5 947
* 5889 1
* 5 2033
= 5890 5891
spec 85 771 3582
spec 5892 17 5893
* 2021 17
* 1031 127
= 5896 2352
spec 5881 1 5882
refl 5895
law 5899
subst 5897 2021 5887 5898 5900
= 1 5896
* 1031 1
* 947 59
= 5903 5904
* 1055 1
* 983 59
= 5906 5907
all 5908
spec 86 771 942
spec 5909 1 5910
spec 5905 17 5911
subst 5902 5895 5874 5912 5900
subst 5876 5895 5888 5901 5913
subst 5876 5888 5877 5894 5914
subst 5876 5877 5862 5886 5915
= 5864 2033
refl 5844
law 5918
subst 5917 70 1996 3051 5919
subst 5873 5874 5862 5916 5920
refl 5845
law 5922
subst 5872 5844 5862 5921 5923
subst 5867 5868 5863 5871 5924
subst 5866 5845 5863 5925 5923
= 5860 143
= 5859 1
* 1033 1
* 127 947
* 5930 5
= 5931 1
* 17 5887
* 127 5889
= 5934 1
* 1996 771
spec 3607 771 3608
* 70 771
* 163 947
= 5939 5880
refl 5938
law 5941
subst 5940 70 1996 3051 5942
= 1 5939
spec 3488 771 3618
subst 5944 5938 5933 5945 5942
subst 5935 5938 5936 5943 5946
subst 5935 5936 5862 5937 5947
* 17 2021
* 127 1031
= 5950 379
refl 5949
law 5952
subst 5951 2021 5887 5898 5953
* 5930 1
* 127 2033
= 5955 5956
spec 3616 771 3617
spec 5957 1 5958
subst 5932 5949 5933 5954 5959
subst 5932 5933 5862 5948 5960
= 5859 64
refl 3321
law 5963
subst 5962 3320 1033 5883 5964
subst 5928 5929 5862 5961 5965
refl 5858
law 5967
subst 5927 3321 5862 5966 5968
subst 5861 5868 5863 5871 5969
subst 5861 5863 5845 5926 5970
+ 142 64
= 4048 5972
= 1 5851
refl 3320
law 5975
subst 5974 3320 485 942 5976
refl 489
law 5978
subst 5973 485 3320 5977 5979
subst 5857 5858 5845 5971 5980
subst 5856 489 5845 5981 942
+ 485 1996
= 5853 5983
refl 5850
law 5985
subst 5984 3320 485 942 5986
subst 5854 487 5845 5982 5987
* 5 1033
+ 5989 142
= 1 5853
+ 142 5989
spec 2126 5989 2127
= 5853 1219
= 5852 1
* 1033 5
* 5930 17
= 5997 1
* 5 771
* 17 5999
* 17 947
* 127 6001
= 6002 1
* 865 771
= 3600 3623
spec 3489 17 3490
spec 6005 771 6006
* 69 771
* 588 947
= 6009 5880
refl 6008
law 6011
subst 6010 69 865 2856 6012
= 1 6009
= 748 3559
spec 3616 5 3617
spec 6015 771 6016
subst 6014 6008 6000 6017 6012
subst 6003 6008 6004 6013 6018
subst 6003 6004 5989 6007 6019
* 17 997
* 127 1846
= 6022 379
spec 5881 5 5882
refl 6021
law 6025
subst 6023 997 5999 6024 6026
spec 5957 5 5958
subst 5998 6021 6000 6027 6028
subst 5998 6000 5989 6020 6029
= 5852 1996
refl 5849
law 6032
subst 6031 3320 1033 5883 6033
subst 5995 5996 5989 6030 6034
subst 5994 5849 5989 6035 5986
subst 5854 5992 5990 5993 6036
subst 5991 5850 5990 6037 5986
= 5836 1219
= 5835 1
* 771 865
* 947 795
= 6042 1
* 5 3320
* 17 5851
= 6045 70
refl 6044
law 6047
subst 6046 3320 1033 5883 6048
* 5999 17
* 6001 1
* 17 2033
= 6051 6052
spec 3489 771 3490
spec 6053 17 6054
* 997 17
* 1846 127
= 6057 2352
refl 6056
law 6059
subst 6058 997 5999 6024 6060
= 1 6057
* 1846 1
* 947 70
= 6063 6064
spec 5909 5 5910
spec 6065 17 6066
subst 6062 6056 6041 6067 6060
subst 6043 6056 6050 6061 6068
subst 6043 6050 6044 6055 6069
subst 6043 6044 5989 6049 6070
= 5835 2033
refl 5842
law 6073
subst 6072 69 865 2856 6074
subst 6040 6041 5989 6071 6075
refl 5843
law 6077
subst 6039 5842 5989 6076 6078
subst 5848 5992 5990 5993 6079
subst 5848 5990 5850 6038 6080
subst 5848 5850 5845 5988 6081
mp 5846 5847 6082
intro 6083
mp 5840 5841 6084
intro 6085
mp 5834 942 6086
intro 6087
gen 6088
mp 492 942 6089
intro 6090
dne 6091
mp 5825 942 6092
intro 6093
gen 6094
mp 495 942 6095
intro 6096
dne 6097
mp 5817 942 6098
intro 6099
gen 6100
mp 545 942 6101
intro 6102
dne 6103
intro 6104
intro 6105
gen 6106
gen 6107
gen 6108
gen 6109
mp 552 5809 6110
intro 6111
spec 4054 1 942
= 522 520
spec 4042 5 942
+ 142 962
= 1 6116
refl 520
law 6118
subst 6117 520 522 942 6119
mp 6114 6115 6120
intro 6121
mp 4044 6113 6122
intro 6123
mp 4056 942 6124
intro 6125
gen 6126
mp 525 942 6127
intro 6128
dne 6129
mp 4047 942 6130
intro 6131
gen 6132
mp 528 942 6133
intro 6134
dne 6135
intro 6136
gen 6137
gen 6138
gen 6139
mp 542 6112 6140
intro 6141
= 5513 5810
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
= 5698 5818
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
+ 947 1055
= 6157 5827
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
* 1019 5
+ 983 6165
* 1019 1
+ 771 6167
= 6166 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
* 983 148
+ 947 6176
= 6177 5827
imp 6178 89
all 6179
imp 6180 89
spec 6173 150 942
* 947 150
+ 771 6183
* 947 25
+ 142 6185
= 6184 6186
spec 6179 25 942
= 6177 1
+ 771 5851
+ 6190 1031
* 983 142
+ 947 6192
+ 6193 1860
= 6194 1
+ 485 1846
+ 6196 1031
+ 771 4550
+ 6198 1860
= 6199 1
+ 4059 1846
+ 771 1860
+ 6202 4550
= 6203 1
+ 5818 1846
+ 485 1055
+ 6206 4550
= 6207 1
+ 6001 142
+ 5880 6209
* 983 150
+ 485 6211
= 1 6212
= 6212 1
+ 5880 6001
+ 142 6215
* 5 983
* 127 983
+ 6217 6218
+ 485 6219
= 6220 1
+ 142 6001
+ 5880 6222
+ 485 6218
+ 6217 6224
+ 6217 1
= 6225 6226
spec 2126 6001 2127
refl 6223
law 6229
subst 6227 6222 6209 6228 6230
+ 485 6226
+ 6217 1219
= 6232 6233
+ 771 8
+ 5 1232
= 6235 6236
all 6237
spec 34 142 942
spec 6238 5880 6239
spec 6234 6001 6240
subst 6221 6223 6210 6231 6241
= 6212 1219
= 6211 1
* 947 42
+ 5 127
* 983 6246
= 6247 1
+ 2033 1846
+ 1055 4550
= 6250 1
+ 5880 1846
+ 6217 4550
= 6253 6226
* 1 983
= 4080 6255
spec 66 947 942
spec 6256 17 6257
refl 6252
law 6259
subst 6254 1846 6001 6258 6260
+ 1 4550
= 6250 6262
spec 6256 1 6257
refl 6249
law 6265
subst 6263 2033 5880 6264 6266
subst 6251 6252 6215 6261 6267
* 983 8
+ 1055 4080
= 6269 6270
* 1019 8
+ 6165 6167
= 6272 6273
all 6274
spec 74 947 942
spec 6275 1 6276
spec 6271 17 6277
subst 6248 6249 6215 6268 6278
= 6211 4080
+ 1 127
= 128 6281
spec 15 17 942
spec 6282 1 6283
refl 6185
law 6285
subst 6280 25 42 6284 6286
subst 6244 6245 6215 6279 6287
refl 6186
law 6289
subst 6243 6185 6215 6288 6290
subst 6214 6216 6210 6242 6291
subst 6213 6186 6210 6292 6290
+ 5880 142
+ 6294 6001
+ 6217 485
+ 6296 6218
= 6297 1
+ 6296 1
= 6299 6233
* 17 1019
+ 6301 5
+ 6302 1
+ 6301 8
= 6303 6304
all 6305
spec 23 5880 942
spec 6306 142 6307
spec 6300 6001 6308
subst 6298 6223 6210 6231 6309
+ 6294 1846
+ 6296 4550
= 6312 6299
refl 6311
law 6314
subst 6313 1846 6001 6258 6315
= 6207 6262
= 6206 1
+ 142 5880
spec 2126 5880 2127
= 6206 1219
refl 5818
law 6322
subst 6321 2033 5880 6264 6323
subst 6318 6319 6294 6320 6324
refl 6205
law 6326
subst 6317 5818 6294 6325 6327
subst 6208 6311 6295 6316 6328
subst 6208 6295 6210 6310 6329
subst 6208 6210 6186 6293 6330
= 6203 6262
refl 6201
law 6333
subst 6332 4059 5818 942 6334
subst 6204 6205 6186 6331 6335
+ 6001 485
+ 5889 6337
= 1 6203
+ 5889 485
+ 6340 6001
* 17 983
+ 6342 771
+ 6343 6218
= 6344 1
+ 485 6001
+ 5889 6346
+ 771 6218
+ 6342 6348
+ 6342 1
= 6349 6350
+ 1 771
= 1232 6352
spec 15 485 942
spec 6353 6001 6354
refl 6347
law 6356
subst 6351 6346 6337 6355 6357
+ 6343 1
+ 6342 1232
= 6359 6360
* 127 1019
+ 6362 5
+ 6363 1
+ 6362 8
= 6364 6365
all 6366
spec 23 5889 942
spec 6367 485 6368
spec 6361 6001 6369
subst 6345 6347 6338 6358 6370
+ 6340 1846
+ 6343 4550
= 6373 6359
refl 6372
law 6375
subst 6374 1846 6001 6258 6376
= 6202 1
+ 485 5889
spec 6353 5889 6354
= 6202 1232
spec 6256 5 6257
refl 4059
law 6383
subst 6381 1031 5889 6382 6384
subst 6378 6379 6340 6380 6385
subst 6332 4059 6340 6386 6334
subst 6204 6372 6341 6377 6387
subst 6204 6341 6338 6371 6388
subst 6339 6201 6338 6389 6334
+ 6337 5889
+ 6218 771
+ 6392 6342
= 6393 1
+ 6001 6340
+ 6218 6350
+ 6218 1
+ 6342 6397
= 6396 6398
* 142 1019
+ 6400 8
+ 6400 1
+ 5 6402
= 6401 6403
all 6404
spec 34 6001 942
spec 6405 5889 6406
spec 6399 485 6407
+ 6001 6379
+ 771 6342
+ 6218 6410
= 6411 6397
refl 6409
law 6413
subst 6412 6379 6340 6380 6414
+ 6392 1
+ 6218 1232
= 6416 6417
+ 6400 5
+ 6419 1
= 6420 6401
all 6421
spec 23 6001 942
spec 6422 485 6423
spec 6418 5889 6424
subst 6394 6409 6395 6415 6425
subst 6394 6395 6338 6408 6426
+ 6337 1031
+ 6392 1860
= 6429 6416
refl 6428
law 6431
subst 6430 1031 5889 6382 6432
+ 1 1860
= 6199 6434
= 6198 1
= 6198 1232
refl 6196
law 6438
subst 6437 1846 6001 6258 6439
subst 6436 6346 6337 6355 6440
refl 6197
law 6442
subst 6435 6196 6337 6441 6443
subst 6200 6428 6391 6433 6444
subst 6200 6391 6338 6427 6445
subst 6200 6338 6201 6390 6446
subst 6200 6201 6186 6336 6447
= 6194 6434
refl 6191
law 6450
subst 6449 6190 6196 942 6451
subst 6195 6197 6186 6448 6452
+ 5930 771
+ 5889 6454
= 1 6194
+ 6454 5889
* 142 983
+ 6458 947
+ 6459 6342
= 6460 1
+ 5889 771
+ 5930 6462
+ 6458 6350
+ 6458 1
+ 6342 6465
= 6464 6466
* 485 1019
+ 6468 8
+ 6468 1
+ 5 6470
= 6469 6471
all 6472
spec 34 5930 942
spec 6473 5889 6474
spec 6467 771 6475
+ 771 5889
+ 5930 6477
+ 947 6342
+ 6458 6479
= 6480 6465
+ 1 947
= 1841 6482
spec 15 771 942
spec 6483 5889 6484
refl 6478
law 6486
subst 6481 6477 6462 6485 6487
+ 6459 1
+ 6458 1841
= 6489 6490
+ 6468 5
+ 6492 1
= 6493 6469
all 6494
spec 23 5930 942
spec 6495 771 6496
spec 6491 5889 6497
subst 6461 6478 6463 6488 6498
subst 6461 6463 6455 6476 6499
+ 6454 1031
+ 6459 1860
= 6502 6489
refl 6501
law 6504
subst 6503 1031 5889 6382 6505
= 6193 1
+ 771 5930
spec 6483 5930 6484
= 6193 1841
spec 6256 127 6257
refl 6190
law 6512
subst 6510 5851 5930 6511 6513
subst 6507 6508 6454 6509 6514
subst 6449 6190 6454 6515 6451
subst 6195 6501 6457 6506 6516
subst 6195 6457 6455 6500 6517
subst 6456 6191 6455 6518 6451
+ 5889 5930
+ 771 6520
+ 6342 6458
+ 947 6522
= 6523 1
+ 5889 6508
+ 947 6458
+ 6342 6526
= 6527 6350
refl 6525
law 6529
subst 6528 6508 6454 6509 6530
+ 947 6350
+ 6342 1841
= 6532 6533
+ 983 8
+ 5 1855
= 6535 6536
all 6537
spec 34 771 942
spec 6538 5889 6539
spec 6534 5930 6540
subst 6524 6525 6455 6531 6541
= 6177 1841
= 6176 1
* 947 6246
+ 17 142
* 983 6546
= 6547 1
+ 1031 5851
+ 1860 6192
= 6550 1
+ 5889 5851
+ 6342 6192
= 6553 6350
refl 6552
law 6555
subst 6554 5851 5930 6511 6556
+ 1 6192
= 6550 6558
refl 6549
law 6560
subst 6559 1031 5889 6382 6561
subst 6551 6552 6520 6557 6562
* 983 25
+ 1860 4080
= 6564 6565
spec 6275 5 6276
spec 6566 127 6567
subst 6548 6549 6520 6563 6568
= 6176 4080
spec 5869 5 5870
refl 6183
law 6572
subst 6570 150 6246 6571 6573
subst 6544 6545 6520 6569 6574
refl 6184
law 6576
subst 6543 6183 6520 6575 6577
subst 6189 6521 6455 6542 6578
subst 6189 6455 6191 6519 6579
subst 6189 6191 6186 6453 6580
mp 6187 6188 6581
intro 6582
mp 6181 6182 6583
intro 6584
mp 6175 942 6585
intro 6586
gen 6587
mp 5821 942 6588
intro 6589
dne 6590
mp 6164 942 6591
intro 6592
gen 6593
mp 5824 942 6594
intro 6595
dne 6596
mp 6156 942 6597
intro 6598
gen 6599
mp 492 942 6600
intro 6601
dne 6602
mp 6149 942 6603
intro 6604
gen 6605
mp 495 942 6606
intro 6607
dne 6608
intro 6609
intro 6610
gen 6611
gen 6612
gen 6613
gen 6614
mp 518 6142 6615
intro 6616
+ 127 161
= 521 6618
imp 6619 89
all 6620
imp 6621 89
= 521 161
imp 6623 89
all 6624
imp 6625 89
+ 142 5
= 488 6627
imp 6628 89
all 6629
imp 6630 89
= 488 142
imp 6632 89
all 6633
imp 6634 89
imp 6631 6635
imp 3258 6636
= 2021 5
imp 6638 89
all 6639
imp 6640 89
= 2021 18
imp 6642 89
all 6643
imp 6644 89
= 2021 17
imp 6646 89
all 6647
imp 6648 89
imp 6645 6649
imp 6641 6650
all 6651
spec 471 127 942
spec 6652 17 6653
spec 6637 163 6654
= 163 163
spec 6624 5 942
refl 163
law 6658
mp 6656 6657 6659
intro 6660
mp 6626 6655 6661
= 379 473
spec 6620 1 942
= 1 6618
refl 473
law 6666
subst 6665 473 474 942 6667
+ 0 519
= 1 6669
= 6669 1
+ 0 2352
spec 3 2352 942
= 6669 2
refl 474
law 6675
subst 6674 379 2352 2362 6676
subst 6671 6672 2352 6673 6677
subst 6670 474 2352 6678 6676
subst 2176 2352 474 6679 2362
subst 2176 474 473 6668 6680
mp 6663 6664 6681
intro 6682
mp 6622 6662 6683
mp 546 942 6684
intro 6685
gen 6686
mp 477 942 6687
intro 6688
dne 6689
mp 454 942 6690
intro 6691
gen 6692
mp 480 942 6693
intro 6694
dne 6695
intro 6696
gen 6697
gen 6698
mp 484 6617 6699
intro 6700
+ 5 17
= 379 6702
imp 6703 89
all 6704
imp 6705 89
= 521 18
imp 6707 89
all 6708
imp 6709 89
imp 6710 2886
imp 3659 6711
= 488 18
imp 6713 89
all 6714
imp 6715 89
imp 6716 3258
imp 3254 6717
all 6718
spec 466 17 942
spec 6719 1 6720
spec 6712 5 6721
mp 462 6722 942
spec 4346 1 4347
subst 2886 8 13 6724 942
mp 6706 6723 6725
intro 6726
intro 6727
gen 6728
gen 6729
gen 6730
mp 472 6701 6731
intro 6732
= 521 888
imp 6734 89
all 6735
= 967 142
imp 6737 89
all 6738
imp 6739 89
spec 102 142 942
subst 6641 0 17 2878 6741
intro 6742
= 128 0
imp 6744 89
all 6745
imp 6746 89
spec 313 17 942
+ 127 142
+ 6749 1
+ 0 142
= 6750 6751
imp 6752 89
all 6753
imp 6754 89
+ 6627 1
+ 0 5
= 6756 6757
imp 6758 89
all 6759
imp 6760 89
= 143 0
imp 6762 89
all 6763
imp 6764 89
imp 6761 6765
+ 1764 1
= 6767 18
imp 6768 89
all 6769
imp 6770 89
= 1219 17
imp 6772 89
all 6773
imp 6774 89
imp 6771 6775
all 6776
spec 181 17 942
spec 6777 0 6778
spec 6766 127 6779
= 967 6751
imp 6781 89
all 6782
imp 6783 89
= 6750 966
imp 6785 89
all 6786
imp 6787 89
+ 142 485
+ 6789 1
= 6790 890
imp 6791 89
all 6792
imp 6793 89
+ 890 1
= 6795 5
imp 6796 89
all 6797
imp 6798 89
= 6790 5
imp 6800 89
all 6801
imp 6802 89
imp 6799 6803
imp 6794 6804
+ 0 127
+ 485 771
+ 6807 1
= 6808 17
imp 6809 89
all 6810
imp 6811 89
= 6808 5
imp 6813 89
all 6814
imp 6815 89
imp 123 6816
imp 6812 6817
all 6818
+ 17 127
spec 140 6820 942
spec 6819 888 6821
spec 6805 6806 6822
= 6820 888
= 6749 1
imp 6825 6803
spec 125 6820 942
spec 6826 888 6827
= 1 966
spec 5869 17 5870
refl 888
law 6831
subst 6829 888 6820 6830 6832
mp 6824 6828 6833
mp 6788 6823 6834
= 143 6751
imp 6836 89
all 6837
imp 6838 89
= 6795 485
imp 6840 89
all 6841
imp 6842 89
= 1219 5
imp 6844 89
all 6845
imp 6846 89
imp 6847 6799
imp 6843 6848
+ 968 1
= 6850 17
imp 6851 89
all 6852
imp 6853 89
= 6850 5
imp 6855 89
all 6856
imp 6857 89
imp 123 6858
imp 6854 6859
all 6860
spec 140 888 942
spec 6861 127 6862
spec 6849 6806 6863
mp 6740 6864 942
= 127 6806
= 142 1
imp 6867 6847
spec 125 127 942
spec 6868 6806 6869
= 1 6751
spec 3 127 942
refl 6806
law 6873
subst 6871 6806 127 6872 6874
mp 6866 6870 6875
mp 6839 6865 6876
mp 6784 6835 6877
mp 6755 6780 6878
mp 6747 6748 6879
mp 372 6743 6880
intro 6881
= 4487 142
imp 6883 89
all 6884
imp 6885 89
= 967 486
imp 6887 89
all 6888
imp 6889 89
= 6795 3320
imp 6891 89
all 6892
imp 6893 89
+ 3320 1
= 6895 5
imp 6896 89
all 6897
imp 6898 89
imp 6899 6799
imp 6894 6900
spec 6861 521 6862
spec 6901 127 6902
= 888 521
= 966 1
imp 6905 6799
spec 125 888 942
spec 6906 521 6907
= 1 486
refl 521
law 6910
subst 6909 521 888 942 6911
mp 6904 6908 6912
mp 6890 6903 6913
= 963 142
imp 6915 89
all 6916
imp 6917 89
= 4487 962
imp 6919 89
all 6920
imp 6921 89
= 6895 1315
imp 6923 89
all 6924
imp 6925 89
imp 1763 6899
imp 6926 6927
+ 5851 1
= 6929 17
imp 6930 89
all 6931
imp 6932 89
= 6929 5
imp 6934 89
all 6935
imp 6936 89
imp 123 6937
imp 6933 6938
all 6939
spec 140 521 942
spec 6940 519 6941
spec 6928 127 6942
= 6895 997
imp 6944 89
all 6945
imp 6946 89
imp 123 6947
imp 1834 6948
spec 1854 1 1871
spec 6949 5 6950
mp 1830 6951 1874
imp 136 89
imp 6953 2806
spec 221 5 942
spec 6954 1 6955
mp 215 6956 942
mp 219 6952 6957
mp 6922 6943 6958
= 519 127
spec 2624 127 2625
mp 6960 6961 942
mp 6918 6959 6962
mp 6886 6914 6963
mp 6740 6882 6964
mp 3663 942 6965
intro 6966
= 2021 142
imp 6968 89
all 6969
imp 6970 89
spec 6969 1 942
= 4040 966
+ 1 997
= 6974 4852
= 997 142
imp 6975 6976
+ 1 1846
= 6978 13
= 1846 5
imp 6979 6980
all 6981
spec 46 488 942
spec 6982 127 6983
spec 6977 142 6984
= 5513 1
+ 962 488
+ 1315 997
= 6988 1
* 485 25
* 771 150
= 6991 1
= 6991 2021
refl 6990
law 6994
subst 6993 25 5 942 6995
subst 6992 486 966 942 6996
= 1 6991
* 771 128
+ 1315 2021
= 6999 7000
* 947 8
+ 1031 2033
= 7002 7003
all 7004
spec 74 485 942
spec 7005 17 7006
spec 7001 1 7007
subst 6998 6990 6987 7008 6995
subst 6989 6990 966 6997 7009
= 5513 6974
= 1 1315
refl 962
law 7013
subst 7012 962 142 942 7014
refl 4040
law 7016
subst 7011 142 962 7015 7017
subst 6986 6987 966 7010 7018
mp 6973 6985 7019
mp 3660 6972 7020
intro 7021
mp 6971 942 7022
intro 7023
gen 7024
mp 122 942 7025
intro 7026
dne 7027
mp 3663 942 7028
intro 7029
mp 215 6967 7030
intro 7031
dne 7032
mp 3663 942 7033
intro 7034
gen 7035
mp 6736 942 7036
intro 7037
dne 7038
mp 3659 942 7039
intro 7040
gen 7041
mp 453 942 7042
intro 7043
dne 7044
intro 7045
intro 7046
gen 7047
gen 7048
gen 7049
mp 467 6733 7050
intro 7051
mp 434 942 942
intro 7053
intro 7054
mp 436 942 7055
intro 7056
dne 7057
mp 318 942 942
intro 7059
intro 7060
mp 433 7058 7061
intro 7062
dne 7063
mp 318 942 7064
mp 436 942 5564
intro 7066
dne 7067
mp 424 942 7068
imp 428 424
imp 559 7070
= 70 127
imp 7072 89
all 7073
imp 7074 89
all 7071
imp 7076 89
imp 7075 7077
imp 7078 89
imp 7079 89
imp 3065 7080
mp 7079 942 942
intro 7082
intro 7083
mp 7081 942 7084
intro 7085
dne 7086
mp 7076 942 942
intro 7088
intro 7089
mp 7078 7087 7090
intro 7091
dne 7092
spec 7071 1 7093
mp 428 7094 942
mp 424 7095 942
intro 7096
intro 7097
gen 7098
mp 440 7069 7099
intro 7100
mp 443 7065 7101
intro 7102
intro 7103
gen 7104
gen 7105
gen 7106
mp 450 7052 7107
intro 7108
imp 391 89
all 7110
imp 7111 89
imp 4268 89
all 7113
imp 7114 89
spec 7113 1 942
imp 593 4268
imp 654 4298
all 7118
imp 4394 4325
all 7120
all 7121
spec 395 127 942
spec 7122 17 7123
spec 7119 5 7124
spec 7117 1 7125
mp 362 7126 942
mp 391 7116 7127
intro 7128
mp 7115 942 7129
intro 7130
gen 7131
mp 364 942 7132
intro 7133
dne 7134
mp 7112 942 7135
intro 7136
gen 7137
mp 367 5306 7138
intro 7139
dne 7140
mp 418 942 7141
intro 7142
imp 206 1945
+ 59 17
= 7145 17
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
imp 201 7150
imp 7151 89
imp 294 7152
imp 7153 89
imp 7144 7154
imp 7155 89
spec 416 5 942
intro 1950
mp 7144 942 7158
mp 7153 7159 5366
intro 7160
mp 7156 7157 7161
intro 7162
mp 418 942 7163
intro 7164
mp 207 7143 7165
intro 7166
dne 7167
gen 7168
gen 7169
mp 420 7109 7170
intro 7171
mp 374 942 5399
mp 357 942 5393
spec 382 5 942
mp 361 942 4409
intro 7176
dne 7177
mp 359 7175 7178
intro 7179
mp 384 7174 7180
intro 7181
intro 7182
mp 388 7173 7183
intro 7184
intro 7185
gen 7186
gen 7187
gen 7188
gen 7189
mp 396 7172 7190
intro 7191
spec 329 1 942
mp 294 7193 942
imp 4172 89
all 7195
imp 7196 89
imp 4185 89
all 7198
imp 7199 89
subst 398 5 208 942 1950
= 7 183
imp 7202 89
all 7203
imp 7204 89
+ 4755 5
= 7206 142
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
imp 7205 7211
imp 7212 89
imp 7213 89
all 7214
spec 352 1 942
spec 351 17 7216
+ 4766 1
= 7218 485
imp 7219 89
imp 3822 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
= 7 616
imp 7229 89
all 7230
imp 7231 89
+ 621 1
= 7233 771
imp 7234 89
imp 7232 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
spec 7241 1 942
= 184 262
imp 7245 89
all 7246
imp 7247 89
imp 7248 7208
imp 7249 89
spec 7223 5 942
mp 7248 942 942
mp 7207 7252 942
intro 7253
mp 7250 7251 7254
intro 7255
mp 7225 7244 7256
intro 7257
mp 7243 942 7258
intro 7259
gen 7260
mp 7209 942 7261
intro 7262
dne 7263
intro 7264
mp 7210 942 942
intro 7266
intro 7267
mp 7212 942 7268
intro 7269
dne 7270
mp 7210 7265 7271
intro 7272
mp 7205 942 942
intro 7274
intro 7275
mp 7212 942 7276
intro 7277
dne 7278
mp 7205 7273 7279
intro 7280
mp 7213 7281 942
mp 7228 942 7282
intro 7283
gen 7284
mp 7215 7217 7285
intro 7286
dne 7287
subst 7200 208 5 7201 7288
mp 7197 942 7289
intro 7290
gen 7291
mp 211 7194 7292
intro 7293
dne 7294
intro 7295
gen 7296
gen 7297
mp 371 7192 7298
intro 7299
= 341 183
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 339 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 351 7310
all 7311
= 7206 0
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 7205 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
ind 351
+ 58 0
= 7324 0
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
imp 334 7329
imp 7330 89
spec 7320 0 942
spec 334 1 942
mp 334 942 7333
* 208 0
+ 7335 0
= 7336 0
spec 7326 0 942
* 6 0
+ 7339 0
= 7340 1
mul0 208
law 7342
add0 7335
law 7344
subst 7341 7335 0 7343 7345
mp 7337 7338 7346
intro 7347
mp 7328 7334 7348
intro 7349
mp 7331 7332 7350
intro 7351
mp 7322 7323 7352
+ 624 5
= 7354 262
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 3822 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
mp 345 942 942
intro 7365
intro 7366
mp 347 942 7367
intro 7368
dne 7369
* 616 1
+ 7371 5
= 7372 272
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
imp 7232 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
= 6 262
imp 7383 89
s 183
+ 7385 1
= 7386 272
imp 7387 89
all 7388
imp 7389 89
+ 624 183
= 7391 262
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
imp 7390 7396
imp 7397 89
spec 7380 6 942
= 184 272
imp 7400 89
all 7401
imp 7402 89
= 183 1
imp 7404 89
s 262
+ 7406 1
= 7407 5
imp 7408 89
all 7409
imp 7410 89
imp 7405 7411
imp 1806 7412
spec 225 6 942
spec 7413 262 7414
mp 7403 7415 942
mp 7384 7416 942
mp 7390 942 7417
+ 340 6
= 7419 183
spec 7393 1 942
+ 621 183
= 7422 1
s 341
+ 621 17
s 7425
= 7426 208
refl 7424
law 7428
subst 7427 341 17 942 7429
addS 340 5
law 7431
subst 7423 7424 183 7430 7432
mp 7420 7421 7433
intro 7434
mp 7395 7418 7435
intro 7436
mp 7398 7399 7437
intro 7438
mp 7382 942 7439
intro 7440
+ 624 0
= 7442 262
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 4682 7447
imp 7448 89
spec 7380 0 942
spec 334 127 942
mp 4682 942 7451
* 262 208
+ 7453 0
= 7454 183
spec 7444 208 942
+ 5184 0
= 7457 1
+ 340 262
= 5027 1
+ 64 1
+ 64 183
= 7461 7462
= 1 272
= 1 183
refl 6
law 7466
subst 7465 6 262 942 7467
refl 262
law 7469
subst 7464 262 6 7468 7470
+ 58 6
refl 7472
law 7473
subst 7463 6 262 7471 7474
subst 7460 7419 183 7433 7475
mulS 262 1
law 7477
add0 7453
law 7479
subst 7458 7453 7459 7478 7480
subst 7458 7459 183 7476 7481
mp 7455 7456 7482
intro 7483
mp 7446 7452 7484
intro 7485
mp 7449 7450 7486
intro 7487
mp 7382 942 7488
intro 7489
mp 7384 7441 7490
intro 7491
dne 7492
mp 7382 942 7493
intro 7494
gen 7495
mp 344 7370 7496
intro 7497
dne 7498
intro 7499
mp 339 942 942
intro 7501
intro 7502
mp 347 942 7503
intro 7504
dne 7505
mp 339 7500 7506
mp 7364 942 7507
intro 7508
gen 7509
mp 350 942 7510
intro 7511
dne 7512
intro 7513
gen 7514
mp 7312 7353 7515
gen 7516
mp 353 7300 7517
intro 7518
gen 5389
mp 335 7519 7520
intro 7521
spec 213 1 942
mp 207 7523 2939
intro 7524
gen 7525
mp 330 7522 7526
intro 7527
mp 102 942 3425
spec 92 1 942
mp 92 942 7530
intro 942
intro 7532
gen 7533
mp 321 7531 7534
intro 7535
mp 324 7529 7536
intro 7537
gen 7538
mp 328 7528 7539
intro 7540
spec 228 0 2807
mp 312 7542 942
mp 112 7543 1982
intro 7544
gen 7545
mp 314 7541 7546
intro 7547
= 4165 17
imp 7549 89
all 7550
imp 7551 89
= 143 161
imp 7553 89
all 7554
imp 7555 89
= 162 5
imp 7557 89
all 7558
imp 7559 89
imp 7560 1262
imp 7556 7561
imp 123 6847
imp 6775 7563
all 7564
spec 140 17 942
spec 7565 70 7566
spec 7562 5 7567
= 143 519
imp 7569 89
all 7570
imp 7571 89
imp 294 7572
spec 300 17 942
spec 7573 1 7574
mp 294 7575 1989
mp 1972 7568 7576
imp 5771 7560
spec 125 70 942
spec 7578 5 7579
mp 302 7580 942
mp 7552 7577 7581
intro 7582
= 163 379
subst 7584 1 0 942 3053
subst 5771 4205 0 4221 7585
subst 656 70 0 7586 5784
mp 397 942 7587
intro 7588
mp 207 7583 7589
mp 132 942 7590
intro 7591
gen 7592
mp 304 942 7593
intro 7594
dne 7595
intro 7596
intro 7597
gen 7598
gen 7599
mp 309 7548 7600
intro 7601
+ 2964 1
= 7603 69
imp 7604 89
all 7605
imp 7606 89
= 25 2964
imp 7608 89
all 7609
imp 7610 89
* 127 51
= 128 7612
imp 7613 89
all 7614
imp 7615 89
+ 7612 1
= 7617 5
imp 7618 89
all 7619
imp 7620 89
imp 7621 136
imp 7616 7622
* 5 51
spec 1892 7624 1893
spec 7623 59 7625
= 5 7624
spec 1946 7624 1947
= 1 2964
spec 53 5 942
refl 7624
law 7631
subst 7629 7624 5 7630 7632
mp 7627 7628 7633
mp 7611 7626 7634
= 7617 163
imp 7636 89
all 7637
imp 7638 89
imp 294 7639
imp 1940 7640
= 143 142
imp 7642 89
all 7643
imp 7644 89
= 162 519
imp 7646 89
all 7647
imp 7648 89
imp 123 7649
imp 7645 7650
all 7651
= 963 163
imp 7653 89
all 7654
imp 7655 89
imp 123 7656
imp 4722 7657
all 7658
all 7659
spec 172 5 942
spec 7660 5 7661
spec 7652 51 7662
spec 7641 1 7663
mp 1936 7664 3725
mp 294 7665 942
mp 7607 7635 7666
intro 7667
gen 7668
gen 7669
mp 301 7602 7670
intro 7671
+ 272 17
+ 7673 1
= 7674 150
imp 7675 89
all 7676
imp 7677 89
= 279 7673
imp 7679 89
all 7680
imp 7681 89
+ 485 127
s 7683
+ 7684 1
+ 616 127
= 7685 7686
imp 7687 89
all 7688
imp 7689 89
+ 7686 1
= 7691 5
imp 7692 89
all 7693
imp 7694 89
= 7685 5
imp 7696 89
all 7697
imp 7698 89
imp 7695 7699
imp 7690 7700
+ 771 142
s 7702
+ 7703 1
= 7704 17
imp 7705 89
all 7706
imp 7707 89
= 7704 5
imp 7709 89
all 7710
imp 7711 89
imp 123 7712
imp 7708 7713
all 7714
+ 262 5
s 150
spec 140 7717 942
spec 7715 7716 7718
spec 7701 25 7719
= 7717 7716
= 278 1
imp 7722 7699
spec 125 7717 942
spec 7723 7716 7724
= 1 7673
s 143
= 273 7727
spec 11 127 942
spec 7728 5 7729
refl 7716
law 7731
subst 7726 7716 7717 7730 7732
mp 7721 7725 7733
mp 7682 7720 7734
= 1292 142
imp 7736 89
all 7737
imp 7738 89
= 7691 6627
imp 7740 89
all 7741
imp 7742 89
imp 136 7743
imp 7739 7744
= 4816 485
imp 7746 89
all 7747
imp 7748 89
+ 1275 17
+ 7750 1
= 7751 1764
imp 7752 89
all 7753
imp 7754 89
imp 123 7755
imp 7749 7756
all 7757
= 4830 127
imp 7759 89
all 7760
imp 7761 89
+ 4829 17
+ 7763 1
= 7764 150
imp 7765 89
all 7766
imp 7767 89
imp 123 7768
imp 7762 7769
all 7770
all 7771
spec 159 262 942
spec 7772 17 7773
spec 7758 5 7774
spec 7745 1 7775
mp 277 7776 942
mp 123 7777 942
mp 7678 7735 7778
intro 7779
intro 7780
gen 7781
gen 7782
gen 7783
gen 7784
mp 289 7672 7785
intro 7786
imp 733 89
imp 6953 357
spec 254 5 942
spec 7789 17 7790
= 257 163
imp 7792 89
all 7793
imp 7794 89
spec 196 70 942
= 358 163
imp 7797 89
all 7798
imp 7799 89
s 161
+ 7801 1
= 7802 588
imp 7803 89
all 7804
imp 7805 89
= 7802 5
imp 7807 89
all 7808
imp 7809 89
imp 1964 7810
imp 7806 7811
s 3456
+ 7813 1
= 7814 17
imp 7815 89
all 7816
imp 7817 89
= 7814 5
imp 7819 89
all 7820
imp 7821 89
imp 123 7822
imp 7818 7823
all 7824
s 70
spec 140 7826 942
spec 7825 59 7827
spec 7812 70 7828
mp 261 7829 942
= 128 142
imp 7831 89
all 7832
imp 7833 89
= 589 519
imp 7835 89
all 7836
imp 7837 89
imp 123 7838
imp 7834 7839
= 143 485
imp 7841 89
all 7842
imp 7843 89
= 162 486
imp 7845 89
all 7846
imp 7847 89
imp 123 7848
imp 7844 7849
all 7850
spec 7660 17 7661
spec 7851 1 7852
spec 7840 1 7853
mp 733 7854 942
spec 107 1 942
mp 107 7855 7856
mp 7800 7830 7857
mp 7795 7796 7858
intro 7859
mp 7788 7791 7860
intro 7861
gen 7862
gen 7863
gen 7864
mp 271 7787 7865
intro 7866
imp 1561 89
spec 225 1 942
spec 224 5 7869
mp 219 7870 6957
spec 1946 1 1947
subst 1561 1 5 942 1563
mp 119 7872 7873
mp 123 942 7874
intro 7875
mp 7868 7871 7876
intro 7877
gen 7878
gen 7879
mp 255 7867 7880
intro 7881
+ 17 51
+ 7883 1
+ 5 51
= 7884 7885
imp 7886 89
all 7887
imp 7888 89
= 6756 18
imp 7890 89
all 7891
imp 7892 89
imp 7893 1889
all 7894
spec 181 5 942
spec 7895 1 7896
spec 179 51 7897
= 184 7885
imp 7899 89
all 7900
imp 7901 89
= 7884 183
imp 7903 89
all 7904
imp 7905 89
+ 127 51
+ 7907 1
= 7908 262
imp 7909 89
all 7910
imp 7911 89
= 7908 5
imp 7913 89
all 7914
imp 7915 89
imp 1806 7916
imp 7912 7917
+ 1 51
+ 2124 1
= 7920 17
imp 7921 89
all 7922
imp 7923 89
= 7920 5
imp 7925 89
all 7926
imp 7927 89
imp 123 7928
imp 7924 7929
all 7930
spec 140 7885 942
spec 7931 6 7932
spec 7918 7919 7933
= 7885 6
= 7883 1
imp 7936 7916
spec 125 7885 942
spec 7937 6 7938
spec 4346 51 4347
= 1 7883
s 5786
+ 17 0
s 7943
= 7944 208
refl 7942
law 7946
subst 7945 5786 5 5788 7947
addS 5 0
law 7949
subst 7936 7942 6 7948 7950
refl 7885
law 7952
subst 7941 7885 6 7951 7953
subst 7404 7885 2112 7940 7954
subst 7465 6 2112 7955 7467
subst 7936 2112 6 7956 7940
mp 7935 7939 7957
mp 7906 7934 7958
= 7 7885
imp 7960 89
all 7961
imp 7962 89
imp 201 1806
imp 4739 7964
spec 1918 208 1919
spec 7965 7919 7966
mp 188 7967 942
= 208 7919
= 6 1
imp 7970 201
spec 125 208 942
spec 7971 7919 7972
= 1 7885
spec 15 1 942
spec 14 51 7975
refl 7919
law 7977
subst 7974 7919 290 7976 7978
= 7885 1
s 2358
= 7942 208
add0 1
law 7983
refl 7981
law 7985
subst 7982 2358 1 7984 7986
addS 1 0
law 7988
subst 7980 7981 208 7987 7989
subst 7974 7919 208 7990 7978
subst 7970 7919 290 7976 7991
subst 7970 290 7919 7979 7992
mp 7969 7973 7993
mp 7963 7968 7994
mp 7902 7959 7995
mp 7889 7898 7996
intro 7997
gen 7998
gen 7999
mp 248 7882 8000
intro 8001
imp 132 89
= 236 235
= 235 3452
imp 8005 3870
imp 7834 8006
= 3452 236
imp 8008 655
imp 1889 8009
all 8010
spec 241 5 942
spec 8011 17 8012
spec 8007 1 8013
imp 1262 89
imp 8015 3805
spec 221 17 942
spec 8016 5 8017
mp 8003 8018 942
mp 733 8014 8019
* 127 6
= 1 8021
refl 235
law 8023
subst 8022 235 236 942 8024
mp 8004 8020 8025
subst 398 5 17 8026 1950
mp 37 942 8027
intro 8028
= 3452 235
= 127 17
imp 8030 8031
imp 147 8032
* 142 208
= 8034 236
imp 8035 4492
imp 6775 8036
all 8037
spec 241 17 942
spec 8038 5 8039
spec 8033 1 8040
mp 132 8041 942
mp 237 8042 942
mp 37 942 8043
intro 8044
mp 8003 8029 8045
intro 8046
dne 8047
intro 8048
gen 8049
gen 8050
gen 8051
mp 245 8002 8052
intro 8053
* 1 6
= 8055 0
= 142 143
= 1 2132
refl 4216
law 8059
subst 8058 4216 127 4218 8060
subst 8057 0 1 2769 8061
subst 6867 128 17 942 8062
intro 8063
= 7461 0
+ 865 1
= 8066 0
imp 8067 206
spec 233 64 942
spec 8068 1 8069
+ 865 5
= 8071 1
* 5 183
= 1 8073
mulS 1 5
law 8075
refl 8055
law 8077
subst 8074 8055 7461 8076 8078
subst 8072 8055 0 942 8079
mp 8065 8070 8080
mp 206 8064 8081
intro 8082
+ 8021 8055
+ 8021 0
= 8084 8085
+ 1 8073
= 8087 2358
= 8073 0
imp 8088 8089
* 17 262
+ 1 8091
= 8092 13
= 8091 5
imp 8093 8094
all 8095
spec 46 8055 942
spec 8096 0 8097
spec 8090 8021 8098
* 142 183
+ 8100 8073
= 8101 1
* 128 6
* 6627 183
= 8104 1
* 17 6
* 127 183
= 8107 1
+ 8100 0
= 1 8109
add0 8021
law 8111
refl 8085
law 8113
subst 8110 8085 8021 8112 8114
= 1 8100
refl 8021
law 8117
subst 8116 8021 8106 942 8118
subst 8108 8021 8085 8115 8119
* 1 183
= 8104 8121
refl 8103
law 8123
subst 8122 128 17 942 8124
subst 8105 8106 8085 8120 8125
+ 955 127
+ 64 8127
+ 1 8128
= 1 8104
* 6281 2112
+ 5 142
+ 51 17
* 8132 8133
= 8134 1
+ 1 64
+ 8136 8127
+ 5 865
+ 8138 1
+ 5 8066
= 8139 8140
spec 22 64 1654
spec 8141 8127 8142
* 1 2112
* 127 2112
+ 8144 8145
* 5 8133
* 142 8133
+ 8147 8148
= 8149 1
+ 8136 8145
+ 8138 8148
= 8152 8139
= 8148 1
+ 127 955
spec 5869 955 5870
+ 7612 163
+ 2996 161
= 8158 1
+ 127 163
+ 142 161
= 8161 143
refl 8160
law 8163
subst 8162 163 955 3495 8164
+ 1 161
= 8158 8166
spec 53 127 942
refl 8157
law 8169
subst 8167 7612 127 8168 8170
subst 8159 8160 8155 8165 8171
* 142 290
+ 2996 521
= 8173 8174
* 485 8
+ 486 488
= 8176 8177
all 8178
spec 74 127 942
spec 8179 51 8180
spec 8175 5 8181
subst 8154 8157 8155 8172 8182
subst 8154 8155 8127 8156 8183
refl 8151
law 8185
subst 8153 8145 8127 8184 8186
+ 1 8148
= 8149 8188
= 8147 1
+ 52 64
+ 7624 865
+ 1 865
= 8192 8193
spec 53 1 942
refl 8191
law 8196
subst 8194 52 1 8195 8197
* 5 290
+ 7624 59
= 8199 8200
spec 74 1 942
spec 73 51 8202
spec 8201 5 8203
subst 8190 8191 8136 8198 8204
refl 8146
law 8206
subst 8189 8144 8136 8205 8207
subst 8150 8151 8137 8187 8208
* 8132 1
+ 59 521
= 8210 8211
spec 80 1 942
spec 79 127 8213
spec 8212 2112 8214
subst 8135 8146 8137 8209 8215
subst 8135 8137 8129 8143 8216
* 6281 6
* 8132 183
= 8219 8210
refl 8218
law 8221
subst 8220 6 2112 7955 8222
spec 5869 1 5870
subst 8122 128 6281 8224 8124
subst 8105 8218 8131 8223 8225
subst 8105 8131 8129 8217 8226
subst 8130 8103 8129 8227 8124
+ 8127 8136
+ 790 142
+ 8230 8138
= 8231 1
+ 64 127
+ 1 8233
+ 955 8234
+ 865 142
+ 5 8236
+ 790 8237
= 8238 1
+ 955 8233
+ 1 8240
+ 790 8236
+ 5 8242
= 8243 8
+ 790 8066
+ 790 1
+ 865 8246
= 8245 8247
+ 3158 8
+ 3158 1
+ 5 8250
= 8249 8251
all 8252
spec 34 955 942
spec 8253 64 8254
spec 8248 127 8255
refl 8241
law 8257
subst 8244 8240 8128 8256 8258
+ 790 8
+ 5 8246
= 8260 8261
spec 8253 1 8254
spec 8262 8233 8263
subst 8239 8241 8129 8259 8264
+ 127 8136
+ 955 8266
+ 142 8138
+ 790 8268
= 8269 8246
= 8268 1
+ 127 64
+ 1 8272
+ 142 865
+ 5 8274
= 8275 8
spec 5869 64 5870
refl 8273
law 8278
subst 8276 8272 8233 8277 8279
+ 142 8
+ 5 143
= 8281 8282
+ 485 8
+ 5 1219
= 8284 8285
all 8286
spec 34 127 942
spec 8287 1 8288
spec 8283 64 8289
subst 8271 8273 8234 8280 8290
refl 8267
law 8292
subst 8270 8266 8234 8291 8293
+ 8230 1
+ 790 143
= 8295 8296
+ 3158 5
+ 8298 1
= 8299 8249
all 8300
spec 23 955 942
spec 8301 127 8302
spec 8297 8136 8303
subst 8232 8267 8235 8294 8304
subst 8232 8235 8129 8265 8305
+ 8127 8055
+ 8230 8073
= 8308 8295
= 8073 1
= 8073 59
subst 8311 6 2112 7955 8078
subst 8310 8144 8136 8205 8312
refl 8307
law 8314
subst 8309 8055 8136 8313 8315
= 8101 8087
= 8100 1
= 8100 521
subst 8319 6 2112 7955 8118
subst 8318 8145 8127 8184 8320
refl 8084
law 8322
subst 8317 8021 8127 8321 8323
subst 8102 8307 8229 8316 8324
subst 8102 8229 8129 8306 8325
subst 8102 8129 8103 8228 8326
subst 8102 8103 8085 8126 8327
mp 8086 8099 8328
mp 8056 8083 8329
mp 8031 942 8330
intro 8331
gen 8332
mp 131 942 8333
intro 8334
dne 8335
intro 8336
intro 8337
gen 8338
gen 8339
gen 8340
mp 242 8054 8341
intro 8342
+ 5 208
= 8344 0
= 208 0
imp 8345 8346
imp 232 8347
all 8348
= 2358 0
imp 8350 5347
ind 232
mp 8351 8352 5363
= 9 0
nz 8
law 8355
s 18
= 8357 1
+ 17 6
= 1 8359
addS 5 1
law 8361
refl 8344
law 8363
subst 8360 8344 9 8362 8364
subst 8358 8344 0 942 8365
mp 8354 8356 8366
intro 8367
dne 8368
intro 8369
intro 8370
gen 8371
mp 8349 8353 8372
gen 8373
mp 234 8343 8374
intro 8375
= 184 17
imp 8377 89
all 8378
imp 8379 89
spec 196 5 942
spec 1918 1 1919
spec 1808 5 8382
imp 657 1806
imp 136 8384
spec 225 5 942
spec 8385 1 8386
mp 123 8387 942
mp 202 8388 942
mp 201 8383 8389
mp 219 8390 942
mp 8380 8381 8391
intro 8392
dne 8393
intro 8394
intro 8395
gen 8396
gen 8397
mp 230 8376 8398
intro 8399
mp 207 7523 942
spec 275 1 942
+ 272 5
= 8403 1
= 1 148
refl 150
law 8406
subst 8405 150 17 942 8407
subst 373 17 150 8408 2877
= 8403 143
+ 51 6281
+ 127 208
+ 142 6
= 1 8413
= 8413 1
+ 127 290
+ 142 2112
= 8417 1
+ 51 128
+ 51 6627
= 8420 290
refl 8419
law 8422
subst 8421 128 6281 8224 8423
+ 142 290
+ 51 143
= 8425 8426
spec 8287 51 8288
spec 8427 1 8428
subst 8418 8419 8411 8424 8429
= 8413 143
refl 8412
law 8432
subst 8431 208 290 7992 8433
subst 8415 8416 8411 8430 8434
subst 8414 8412 8411 8435 8433
+ 51 127
+ 8437 1
+ 2087 5
= 8439 1
+ 2087 1
= 8441 8426
+ 2112 1
= 8443 1633
all 8444
spec 23 51 942
spec 8445 127 8446
spec 8442 1 8447
subst 8440 8419 8411 8424 8448
= 8403 13
= 272 1
spec 5869 51 5870
= 1 2124
= 2124 1
s 4216
= 2133 208
refl 8455
law 8457
subst 8456 4216 127 4218 8458
addS 127 0
law 8460
subst 8454 8455 262 8459 8461
refl 7907
law 8463
subst 8453 7907 262 8462 8464
subst 8451 7907 8437 8452 8465
refl 263
law 8467
subst 8450 262 8437 8466 8468
subst 8404 8438 8411 8449 8469
subst 8404 8411 8412 8436 8470
subst 8410 208 5 7201 8471
subst 8404 150 17 8409 8472
mp 264 8402 8473
intro 8474
mp 277 942 8475
intro 8476
gen 8477
mp 211 8401 8478
intro 8479
dne 8480
mp 267 942 8481
intro 8482
= 127 128
= 1 4216
add0 17
law 8486
refl 7943
law 8488
subst 8485 7943 17 8487 8489
subst 8484 0 1 2769 8490
subst 4474 25 5 942 8491
mp 37 942 8492
intro 8493
dne 8494
mp 267 942 8495
intro 8496
mp 207 8483 8497
intro 8498
dne 8499
mp 267 942 8500
intro 8501
gen 8502
mp 122 942 8503
intro 8504
dne 8505
intro 8506
intro 8507
gen 8508
gen 8509
mp 226 8400 8510
intro 8511
imp 201 89
= 8 183
imp 8514 89
all 8515
imp 8516 89
imp 8513 8517
all 8518
imp 221 8519
all 8520
imp 112 89
imp 8522 312
all 8523
ind 221
mp 112 942 1982
intro 8526
dne 8527
intro 8528
gen 8529
mp 8524 8525 8530
= 8 272
imp 8532 89
all 8533
imp 8534 89
spec 189 17 1818
spec 8016 1 942
imp 1262 1258
spec 190 17 942
spec 8538 1 8539
mp 136 8540 942
subst 1915 208 5 7201 8541
mp 267 942 8542
intro 8543
mp 6953 8537 8544
mp 2806 8536 8545
subst 8535 208 5 7201 8546
mp 3734 942 8547
intro 8548
gen 8549
mp 211 8401 8550
intro 8551
dne 8552
mp 8517 942 8553
intro 8554
= 8 262
imp 8556 89
all 8557
imp 8558 89
spec 112 6 942
subst 8559 0 1 2769 8560
mp 8517 942 8561
intro 8562
mp 207 8555 8563
intro 8564
dne 8565
intro 8566
gen 8567
intro 8568
gen 8569
mp 8521 8531 8570
mp 222 8512 8571
intro 8572
imp 8346 89
= 6 208
imp 8575 89
all 8576
imp 8577 89
imp 8574 8578
imp 213 8579
all 8580
imp 5347 89
= 0 208
imp 8583 89
all 8584
imp 8585 89
imp 8582 8586
ind 213
mp 5347 942 1985
intro 8589
dne 8590
intro 8591
mp 8587 8588 8592
= 208 208
spec 8576 1 942
refl 208
law 8596
mp 8594 8595 8597
intro 8598
intro 8599
intro 8600
gen 8601
mp 8581 8593 8602
mp 214 8573 8603
intro 8604
mp 201 8383 942
spec 125 1 942
spec 124 5 8607
subst 398 5 1 942 1950
mp 1561 8608 8609
mp 219 8606 8610
mp 8380 8381 8611
intro 8612
intro 8613
gen 8614
gen 8615
mp 205 8605 8616
intro 8617
nz 1
law 8619
= 8344 5786
+ 1 6
= 8622 2358
= 6 0
imp 8623 8624
+ 1 183
= 8626 13
= 183 5
imp 8627 8628
all 8629
spec 46 208 942
spec 8630 0 8631
spec 8625 5 8632
= 8359 1
+ 183 5
= 8635 1
= 1 7943
refl 5786
law 8638
subst 8637 5786 5 5788 8639
subst 8636 5 5786 8640 942
+ 51 13
= 1 8635
+ 8133 5
= 8644 1
+ 51 18
= 8646 290
refl 1633
law 8648
subst 8647 8 13 6724 8649
+ 8133 1
+ 51 25
= 8651 8652
spec 8445 5 8446
spec 8653 1 8654
subst 8645 1633 8642 8650 8655
= 8635 13
refl 7
law 8658
subst 8657 6 2112 7955 8659
subst 8636 8443 8642 8656 8660
subst 8643 7 8642 8661 8659
+ 17 2112
= 8663 1
+ 17 290
= 8665 8652
+ 127 8
+ 5 128
= 8667 8668
all 8669
spec 34 5 942
spec 8670 51 8671
spec 8666 1 8672
subst 8664 1633 8642 8650 8673
= 8359 25
subst 8675 208 290 7992 8364
subst 8634 1632 8642 8674 8676
subst 8634 8642 7 8662 8677
subst 8634 7 5786 8641 8678
mp 8621 8633 8679
mp 8346 8620 8680
mp 89 942 8681
intro 8682
gen 8683
mp 194 942 8684
intro 8685
dne 8686
intro 8687
gen 8688
mp 197 8618 8689
intro 8690
spec 4737 1 942
= 7716 208
= 1 150
refl 25
law 8695
subst 8694 25 5 942 8696
subst 398 5 25 8697 1950
= 7716 1
+ 51 42
s 25
= 1 7717
= 7717 1
+ 42 51
+ 6246 51
= 8705 1
+ 1 8133
spec 1634 17 1636
+ 1 7883
+ 5 7907
= 8710 8
spec 6282 51 6283
refl 8709
law 8713
subst 8711 7883 8133 8712 8714
+ 6246 1
= 8716 8668
spec 22 17 1654
spec 8717 51 8718
subst 8706 8709 8707 8715 8719
subst 8706 8707 8700 8708 8720
s 42
= 1 8705
+ 42 0
s 8724
+ 6246 0
s 8726
= 8727 208
add0 42
law 8729
refl 8725
law 8731
subst 8728 8724 42 8730 8732
addS 42 0
law 8734
subst 8706 8725 8722 8733 8735
refl 8704
law 8737
subst 8723 8704 8722 8736 8738
= 7717 208
refl 8701
law 8741
subst 8740 25 42 6284 8742
subst 8703 8722 8704 8739 8743
subst 8703 8704 8700 8721 8744
subst 8702 8701 8700 8745 8742
+ 8437 5
= 8747 1
+ 51 150
= 8749 290
refl 8652
law 8751
subst 8750 25 42 6284 8752
= 8438 8419
spec 8445 17 8446
spec 8754 1 8755
subst 8748 8652 8700 8753 8756
= 7716 13
= 262 1
= 1 7907
= 7907 1
= 8455 208
refl 7944
law 8763
subst 8762 7943 17 8487 8764
addS 17 0
law 8766
subst 8761 7944 183 8765 8767
refl 7883
law 8769
subst 8760 7883 183 8768 8770
subst 8759 7883 8133 8712 8771
refl 184
law 8773
subst 8758 183 8133 8772 8774
subst 8699 8651 8700 8757 8775
subst 8699 8700 8701 8746 8776
subst 8693 25 5 8698 8777
mp 185 8692 8778
intro 8779
mp 4739 942 8780
intro 8781
gen 8782
mp 122 942 8783
intro 8784
dne 8785
intro 8786
gen 8787
gen 8788
mp 191 8691 8789
intro 8790
spec 145 1 942
+ 128 5
= 8793 18
= 6756 128
= 6627 127
imp 8795 8796
= 1002 8
= 1001 5
imp 8798 8799
all 8800
spec 40 128 942
spec 8801 17 8802
spec 8797 5 8803
+ 6627 17
= 8805 1
+ 1 6246
+ 148 5
= 1 8808
= 8808 1
+ 6546 5
= 8811 1
+ 5 6281
spec 8670 1 8671
spec 32 127 8814
+ 17 6627
= 8816 25
refl 8668
law 8818
subst 8817 128 6281 8224 8819
+ 6546 1
+ 17 143
= 8821 8822
= 174 8667
all 8824
spec 23 5 942
spec 8825 127 8826
spec 8823 1 8827
subst 8812 8668 8813 8820 8828
subst 8812 8813 8807 8815 8829
= 8808 13
refl 174
law 8832
subst 8831 150 6246 6571 8833
subst 8810 8716 8807 8830 8834
subst 8809 174 8807 8835 8833
+ 6281 5
+ 8132 17
= 8838 1
+ 1 150
+ 5 148
= 8841 8
refl 8840
law 8843
subst 8842 150 6246 6571 8844
+ 8132 1
= 8846 8282
spec 22 127 1654
spec 8847 5 8848
subst 8839 8840 8807 8845 8849
= 8805 42
refl 8793
law 8852
subst 8851 128 6281 8224 8853
subst 8806 8837 8807 8850 8854
subst 8806 8807 174 8836 8855
subst 8806 174 18 942 8856
mp 8794 8804 8857
mp 129 8792 8858
intro 8859
mp 147 942 8860
intro 8861
gen 8862
mp 177 942 8863
intro 8864
dne 8865
intro 8866
gen 8867
gen 8868
gen 8869
mp 182 8791 8870
intro 8871
+ 3456 1
= 8873 161
imp 8874 89
all 8875
imp 8876 89
* 771 142
+ 8878 1
= 8879 3456
imp 8880 89
all 8881
imp 8882 89
+ 955 521
+ 3456 8884
= 8885 161
spec 8881 8884 942
+ 790 64
+ 8878 8888
= 8889 2352
= 1 1237
refl 1764
law 8892
subst 8891 1764 142 942 8893
subst 2024 142 1764 8894 4865
* 1237 5
+ 790 8896
+ 8878 8897
* 1237 1
= 8898 8899
= 1 6627
refl 128
law 8902
subst 8901 128 17 942 8903
subst 373 17 128 8904 2877
= 8898 1
+ 955 3158
+ 1679 8907
+ 64 8908
* 1764 128
* 1237 6627
= 1 8911
= 8911 1
+ 5 485
* 8914 6281
+ 17 771
* 8916 8132
= 8917 1
+ 64 955
+ 1679 3158
+ 8919 8920
+ 865 790
+ 5999 3168
+ 8922 8923
= 8924 1
+ 955 8920
+ 64 8926
+ 790 8923
+ 865 8928
= 8929 8066
+ 5999 1
+ 790 8931
+ 5999 8246
= 8932 8933
spec 8253 1679 8254
spec 8934 3158 8935
refl 8927
law 8937
subst 8930 8926 8908 8936 8938
+ 8922 1
= 8940 8247
+ 795 5
+ 8942 1
+ 795 8
= 8943 8944
all 8945
spec 23 64 942
spec 8946 955 8947
spec 8941 8920 8948
subst 8925 8927 8909 8939 8949
* 5 6281
* 485 6281
+ 8951 8952
* 17 8132
* 771 8132
+ 8954 8955
= 8956 1
+ 8919 8952
+ 8922 8955
= 8959 8940
= 8955 1
+ 488 3456
+ 997 8878
= 8963 1
+ 1679 3456
+ 5999 8878
= 8966 8931
= 2021 5887
spec 66 485 942
spec 8968 127 8969
refl 8965
law 8971
subst 8967 3456 3158 8970 8972
+ 1 8878
= 8963 8974
spec 8968 1 8969
refl 8962
law 8977
subst 8975 488 1679 8976 8978
subst 8964 8965 8920 8973 8979
* 771 8
+ 997 2021
= 8981 8982
spec 7005 1 7006
spec 8983 127 8984
subst 8961 8962 8920 8980 8985
refl 8958
law 8987
subst 8960 8952 8920 8986 8988
+ 1 8955
= 8956 8990
= 8954 1
+ 59 955
+ 69 790
+ 1 790
= 8994 8995
refl 8993
law 8997
subst 8996 59 64 1999 8998
* 127 8
+ 163 379
= 9000 9001
all 9002
spec 74 5 942
spec 9003 1 9004
spec 72 127 9005
subst 8992 8993 8919 8999 9006
refl 8953
law 9008
subst 8991 8951 8919 9007 9009
subst 8957 8958 8921 8989 9010
* 8916 1
+ 70 2021
= 9012 9013
* 150 1
+ 379 59
= 9015 9016
all 9017
spec 80 5 942
spec 9018 485 9019
spec 9014 6281 9020
subst 8918 8953 8921 9011 9021
subst 8918 8921 8909 8950 9022
* 8914 128
* 8916 6627
= 9025 9012
refl 9024
law 9027
subst 9026 128 6281 8224 9028
* 1 6627
= 8911 9030
spec 6353 5 6354
refl 8910
law 9033
subst 9031 1764 8914 9032 9034
subst 8913 9024 8915 9029 9035
subst 8913 8915 8909 9023 9036
subst 8912 8910 8909 9037 9034
+ 1679 955
+ 64 9039
+ 3158 9040
+ 5999 790
+ 865 9042
+ 3168 9043
= 9044 1
+ 3158 9039
+ 64 9046
+ 3168 9042
+ 865 9048
= 9049 8066
= 9048 1
+ 3158 955
+ 1679 9052
+ 3168 790
+ 5999 9054
= 9055 8931
+ 3168 1
+ 1 3168
= 9057 9058
spec 15 3158 942
spec 9059 955 9060
refl 9053
law 9062
subst 9056 9052 8907 9061 9063
+ 3168 8931
+ 5999 9057
= 9065 9066
+ 3273 8
+ 3273 1
+ 5 9069
= 9068 9070
all 9071
spec 34 3158 942
spec 9072 1679 9073
spec 9067 955 9074
subst 9051 9053 8908 9064 9075
refl 9047
law 9077
subst 9050 9046 8908 9076 9078
+ 3168 8066
+ 865 9057
= 9080 9081
spec 9072 64 9073
spec 9082 9039 9083
subst 9045 9047 8909 9079 9084
* 1764 1
+ 955 9086
+ 3158 9087
+ 3168 8897
= 9089 9057
= 8897 1
+ 64 1679
+ 955 9092
+ 865 5999
+ 790 9094
= 9095 1
+ 955 1679
+ 64 9097
+ 790 5999
+ 865 9099
= 9100 8066
= 8246 8995
spec 15 955 942
spec 9102 1679 9103
refl 9098
law 9105
subst 9101 9097 9039 9104 9106
spec 8248 1679 8255
subst 9096 9098 9040 9107 9108
= 8897 8246
= 8896 1
* 8914 1
* 8916 5
= 9113 1
+ 59 488
+ 69 997
= 9116 1
+ 64 488
+ 865 997
= 9119 8066
refl 9118
law 9121
subst 9120 488 1679 8976 9122
= 9116 6974
refl 9115
law 9125
subst 9124 59 64 1999 9126
subst 9117 9118 9092 9123 9127
spec 9014 1 9020
subst 9114 9115 9092 9128 9129
= 8896 64
refl 9086
law 9132
subst 9131 1764 8914 9032 9133
subst 9111 9112 9092 9130 9134
refl 9087
law 9136
subst 9110 9086 9092 9135 9137
subst 9091 9093 9040 9109 9138
refl 9088
law 9140
subst 9090 9087 9040 9139 9141
+ 1 8897
= 8898 9143
+ 3456 9087
refl 9145
law 9146
subst 9144 3456 3158 8970 9147
subst 8906 9088 9041 9142 9148
subst 8906 9041 8909 9085 9149
subst 8906 8909 8910 9038 9150
subst 8900 128 17 8905 9151
subst 8890 1764 142 8895 9152
mp 8886 8887 9153
intro 9154
mp 8883 942 9155
intro 9156
gen 9157
mp 131 942 9158
intro 9159
dne 9160
mp 8877 942 9161
intro 9162
gen 9163
mp 146 942 9164
intro 9165
dne 9166
intro 9167
intro 9168
gen 9169
gen 9170
gen 9171
gen 9172
mp 173 8872 9173
intro 9174
+ 7683 1
= 9176 148
imp 9177 89
all 9178
imp 9179 89
+ 7702 1
= 9181 7683
imp 9182 89
all 9183
imp 9184 89
+ 7683 8
= 9186 148
spec 9183 8 942
+ 7702 18
= 9189 6281
= 9189 1238
= 9189 1
+ 127 485
+ 5 9193
+ 1 9194
+ 1764 128
+ 1237 6627
= 1 9197
= 9197 1
+ 8914 6281
+ 8916 8132
= 9201 1
+ 1 9193
+ 5 9203
spec 32 9193 8814
+ 485 6281
+ 5 9206
+ 771 8132
+ 17 9208
= 9209 25
= 9208 1
+ 1 7683
+ 5 7702
= 9213 8
spec 6353 127 6354
refl 9212
law 9216
subst 9214 7683 9193 9215 9217
+ 947 8
+ 5 1841
= 9219 9220
all 9221
spec 34 485 942
spec 9222 1 9223
spec 6237 127 9224
subst 9211 9212 9203 9218 9225
refl 9207
law 9227
subst 9210 9206 9203 9226 9228
+ 8916 1
+ 17 1232
= 9230 9231
spec 8825 485 8826
spec 9232 6281 9233
subst 9202 9207 9204 9229 9234
subst 9202 9204 9195 9205 9235
+ 8914 128
+ 8916 6627
= 9238 9230
refl 9237
law 9240
subst 9239 128 6281 8224 9241
+ 1 6627
= 9197 9243
refl 9196
law 9245
subst 9244 1764 8914 9032 9246
subst 9199 9237 9200 9242 9247
subst 9199 9200 9195 9236 9248
subst 9198 9196 9195 9249 9246
+ 9193 13
+ 142 771
+ 9252 6702
= 9253 1
+ 1 8914
+ 127 9255
+ 5 8916
+ 142 9257
= 9258 1
+ 127 8914
+ 1 9260
+ 142 8916
+ 5 9262
= 9263 8
+ 142 25
= 9265 8822
spec 8287 5 8288
spec 9266 485 9267
refl 9261
law 9269
subst 9264 9260 9194 9268 9270
spec 8283 8914 8289
subst 9259 9261 9195 9271 9272
+ 485 13
+ 127 9274
+ 771 6702
+ 142 9276
= 9277 143
= 9276 1
+ 1 1764
+ 5 1237
= 9281 8
refl 9280
law 9283
subst 9282 1764 8914 9032 9284
spec 6237 5 9224
subst 9279 9280 9255 9285 9286
refl 9275
law 9288
subst 9278 9274 9255 9287 9289
+ 9252 1
+ 142 1232
= 9291 9292
= 6767 8284
all 9294
spec 23 127 942
spec 9295 485 9296
spec 9293 13 9297
subst 9254 9275 9256 9290 9298
subst 9254 9256 9195 9273 9299
+ 9193 8
+ 9252 18
= 9302 9291
refl 9301
law 9304
subst 9303 8 13 6724 9305
+ 1 18
= 9189 9307
refl 9186
law 9309
subst 9308 7683 9193 9215 9310
subst 9192 9301 9251 9306 9311
subst 9192 9251 9195 9300 9312
subst 9192 9195 9196 9250 9313
subst 9191 128 17 8905 9314
subst 9190 1764 142 8895 9315
mp 9187 9188 9316
intro 9317
mp 9185 942 9318
intro 9319
gen 9320
mp 131 942 9321
intro 9322
dne 9323
mp 9180 942 9324
intro 9325
gen 9326
mp 146 942 9327
intro 9328
dne 9329
intro 9330
intro 9331
gen 9332
gen 9333
gen 9334
gen 9335
mp 160 9175 9336
intro 9337
= 8281 17
spec 4720 8 942
+ 485 18
= 9341 1
= 9341 13
= 1 1001
refl 6627
law 9345
subst 9344 6627 127 942 9346
refl 127
law 9348
subst 2015 127 6627 9347 9349
+ 1 8132
+ 1001 5
= 1 9352
= 9352 1
+ 17 485
+ 9355 5
= 9356 1
+ 5 4852
spec 32 142 8814
+ 17 1764
= 9360 25
spec 2126 1 2127
refl 8282
law 9363
subst 9361 143 4852 9362 9364
+ 9355 1
+ 17 1219
= 9366 9367
spec 8825 142 8826
spec 9368 1 9369
subst 9357 8282 9358 9365 9370
subst 9357 9358 9351 9359 9371
= 9352 13
spec 2126 5 2127
refl 6756
law 9375
subst 9373 6627 8132 9374 9376
subst 9354 8846 9351 9372 9377
subst 9353 6756 9351 9378 9376
+ 142 13
+ 485 6702
= 9381 1
+ 5 1001
= 9383 8
refl 9243
law 9385
subst 9384 6627 8132 9374 9386
spec 6238 1 6239
spec 8286 5 9388
subst 9382 9243 9351 9387 9389
= 9341 1219
refl 8281
law 9392
subst 9391 8 13 6724 9393
subst 9342 9380 9351 9390 9394
subst 9342 9351 6756 9379 9395
subst 9343 6627 127 9350 9396
subst 9342 128 17 8905 9397
mp 9339 9340 9398
intro 9399
mp 4722 942 9400
intro 9401
gen 9402
mp 131 942 9403
intro 9404
dne 9405
mp 1889 942 9406
intro 9407
gen 9408
mp 131 942 9409
intro 9410
dne 9411
intro 9412
intro 9413
gen 9414
gen 9415
gen 9416
mp 141 9338 9417
intro 9418
= 5786 1
spec 121 0 942
= 7943 1
subst 9422 5 1 942 5788
mp 9420 9421 9423
intro 9424
intro 9425
gen 9426
gen 9427
mp 126 9419 9428
intro 9429
= 7919 208
spec 115 51 942
= 1 6
subst 9433 208 290 7992 8597
subst 7980 290 208 9434 7976
mp 9431 9432 9435
intro 9436
gen 9437
mp 118 9430 9438
intro 9439
spec 110 1 942
mp 3 9441 4424
intro 9442
gen 9443
mp 113 9440 9444
intro 9445
= 2358 1
spec 105 0 942
mp 9447 9448 7984
intro 9449
gen 9450
mp 108 9446 9451
intro 9452
* 1 0
= 9454 0
spec 100 0 942
mul0 1
law 9457
mp 9455 9456 9458
intro 9459
gen 9460
mp 103 9453 9461
intro 9462
spec 95 1 942
spec 56 1 942
mp 56 9464 9465
intro 9466
gen 9467
mp 98 9463 9468
intro 9469
spec 90 51 942
mp 53 9471 8195
intro 9472
gen 9473
mp 93 9470 9474
intro 9475
* 69 208
* 17 236
= 9477 9478
imp 84 9479
all 9480
* 59 0
* 5 9454
= 9482 9483
ind 84
* 69 0
= 9486 1
= 4205 70
= 1 5349
refl 9454
law 9490
subst 9489 9454 0 9458 9491
refl 5349
law 9493
subst 9488 0 9454 9492 9494
= 1 4205
mul0 5
law 9497
subst 9496 5349 0 9498 9494
subst 1976 5349 9483 9495 9499
mul0 59
law 9501
subst 9487 0 9483 9500 9502
mp 9484 9485 9503
* 588 6
= 9505 1
+ 82 69
* 588 5
+ 9508 588
= 9509 1
+ 83 69
* 127 69
+ 9512 588
= 9513 1
+ 59 5
* 17 9515
+ 69 17
* 127 9517
= 9518 379
= 1 8106
mulS 5 1
law 9521
refl 236
law 9523
subst 9520 236 9515 9522 9524
refl 9516
law 9526
subst 9519 9515 236 9525 9527
= 1 9518
* 127 358
+ 9512 379
= 9530 9531
* 142 8
+ 519 521
= 9533 9534
all 9535
spec 74 17 942
spec 9536 59 9537
spec 9532 5 9538
subst 9529 9516 9511 9539 9527
subst 9514 9516 9478 9528 9540
+ 1 588
= 9509 9542
refl 9507
law 9544
subst 9543 82 83 942 9545
subst 9510 9511 9478 9541 9546
mulS 69 1
law 9548
subst 9506 9507 9478 9547 9549
intro 9550
gen 9551
mp 9481 9504 9552
gen 9553
gen 9554
mp 87 9476 9555
intro 9556
* 888 5
= 9558 1
* 1 18
* 5 888
= 9561 1
+ 1996 64
+ 955 865
= 9564 1
+ 70 64
+ 163 865
= 9567 4165
spec 66 1 942
spec 65 5 9569
refl 9566
law 9571
subst 9568 64 59 9570 9572
= 9564 8193
spec 65 17 9569
refl 9563
law 9576
subst 9574 1996 70 9575 9577
subst 9565 9566 77 9573 9578
* 5 128
+ 955 59
= 9580 9581
spec 73 17 8202
spec 9582 5 9583
subst 9562 9563 77 9579 9584
* 888 1
* 1 888
= 9586 9587
spec 66 18 942
spec 9588 1 9589
subst 9559 9560 77 9585 9590
gen 9591
gen 9592
gen 9593
mp 81 9557 9594
intro 9595
* 17 8344
+ 69 235
= 9597 9598
imp 72 9599
all 9600
* 5 2358
+ 59 5349
= 9602 9603
ind 72
* 17 5786
= 9606 1
+ 59 0
+ 69 0
= 9609 358
refl 9608
law 9611
subst 9610 0 5349 9499 9612
= 1 9609
add0 59
law 9615
subst 9614 9608 59 9616 9612
subst 1992 9608 9603 9613 9617
= 9606 70
refl 9602
law 9620
subst 9619 2358 1 7984 9621
subst 9607 59 9603 9618 9622
mp 9604 9605 9623
* 127 8359
= 9625 1
* 17 9
* 127 8357
= 9628 1
+ 68 17
* 127 18
+ 9631 127
= 9632 1
+ 71 17
+ 588 163
+ 9635 127
= 9636 1
+ 70 17
+ 69 9638
+ 163 127
+ 588 9640
= 9641 589
mulS 17 1
law 9643
subst 8022 235 9638 9644 8024
refl 9639
law 9646
subst 9642 9638 235 9645 9647
+ 9635 1
+ 588 4165
= 9649 9650
+ 4477 1
+ 640 8
= 9652 9653
all 9654
spec 23 69 942
spec 9655 70 9656
spec 9651 17 9657
subst 9637 9639 9598 9648 9658
= 9632 6281
refl 9630
law 9661
subst 9660 68 71 942 9662
subst 9633 9634 9598 9659 9663
mulS 17 8
law 9665
subst 9629 9630 9598 9664 9666
= 9625 379
refl 9597
law 9669
subst 9668 8344 9 8362 9670
subst 9626 9627 9598 9667 9671
intro 9672
gen 9673
mp 9601 9624 9674
gen 9675
gen 9676
mp 75 9596 9677
intro 9678
* 208 5
= 236 9680
imp 65 9681
all 9682
= 9454 48
ind 65
= 5349 1
= 1 4426
spec 49 1 942
refl 48
law 9689
subst 9687 48 0 9688 9690
subst 9686 0 48 9691 9458
mp 9684 9685 9692
= 8106 1
= 9517 1
+ 64 5
* 6 17
= 1 9697
spec 62 1 942
spec 61 5 9699
refl 9680
law 9701
subst 9698 9680 9696 9700 9702
= 9517 42
refl 9515
law 9705
subst 9704 59 64 942 9706
subst 9695 9696 9680 9703 9707
subst 9694 9515 9680 9708 9522
intro 9709
gen 9710
mp 9683 9693 9711
gen 9712
mp 67 9679 9713
intro 9714
* 6 208
+ 236 208
= 9716 9717
imp 61 9718
all 9719
+ 9454 0
= 7335 9721
ind 61
= 7339 1
+ 5349 0
= 1 9725
add0 9454
law 9727
refl 9721
law 9729
subst 9726 9721 9454 9728 9730
subst 1976 9454 9721 9731 9492
subst 9724 0 9721 9732 7343
mp 9722 9723 9733
* 183 6
= 9735 1
+ 4752 183
= 9737 1
+ 60 6
+ 69 5
+ 9740 183
= 9741 1
+ 60 5
s 9743
+ 9740 17
s 9745
= 9746 1
+ 9515 1
s 9748
+ 9517 5
s 9750
= 9751 1
+ 9515 208
+ 9517 6
= 9754 8622
refl 9753
law 9756
subst 9755 9515 236 9525 9757
= 1 9754
addS 9515 1
law 9760
subst 9759 9753 9749 9761 9757
subst 9752 9753 9717 9758 9762
= 9746 208
+ 9740 1
+ 358 5
= 9765 9766
+ 4415 1
+ 589 5
= 9768 9769
all 9770
spec 29 59 942
spec 9771 1 9772
spec 9767 5 9773
refl 9744
law 9775
subst 9764 9743 9748 9774 9776
subst 9747 9749 9717 9763 9777
addS 60 5
law 9779
subst 9742 9744 9717 9778 9780
= 9737 8626
subst 9782 58 60 942 7474
subst 9738 9739 9717 9781 9783
mulS 6 1
law 9785
subst 9736 7472 9717 9784 9786
intro 9787
gen 9788
mp 9720 9734 9789
gen 9790
mp 63 9715 9791
intro 9792
* 51 208
= 9794 208
imp 56 9795
all 9796
* 51 0
= 9798 0
ind 56
mul0 51
law 9801
mp 9799 9800 9802
* 51 6
= 9804 1
+ 55 51
* 51 5
+ 9807 51
= 9808 1
+ 55 0
s 9810
+ 9807 0
s 9812
= 9813 1
s 55
s 9807
= 9816 208
refl 9815
law 9818
subst 9817 55 1 942 9819
= 9813 208
add0 55
law 9822
refl 9811
law 9824
subst 9821 9810 55 9823 9825
subst 9814 9815 208 9820 9826
addS 55 0
law 9828
subst 9809 9811 208 9827 9829
mulS 51 1
law 9831
subst 9805 9806 208 9830 9832
intro 9833
gen 9834
mp 9797 9803 9835
mp 57 9793 9836
intro 9837
= 7624 1
+ 9454 1
+ 5349 5
= 9841 1
= 9841 13
refl 9840
law 9844
subst 9843 9454 0 9458 9845
subst 9842 2 1 4424 9846
mulS 1 0
law 9848
subst 9839 9840 1 9847 9849
gen 9850
mp 54 9838 9851
intro 9852
* 0 208
= 9854 0
imp 49 9855
all 9856
* 0 0
= 9858 0
ind 49
mul0 0
law 9861
mp 9859 9860 9862
* 0 6
= 9864 1
+ 48 0
+ 4426 0
= 9867 1
add0 48
law 9869
subst 9868 48 0 942 9870
mulS 0 1
law 9872
subst 9865 9866 0 9871 9873
intro 9874
gen 9875
mp 9857 9863 9876
mp 50 9853 9877
intro 9878
= 128 25
imp 9880 8031
= 143 8
imp 9882 4492
all 9883
spec 40 17 942
spec 9884 5 9885
spec 9881 1 9886
= 150 1
= 6246 1
spec 14 5 7975
subst 9889 13 8 9890 942
subst 9888 42 8 9891 6284
mp 36 9887 9892
intro 9893
gen 9894
gen 9895
gen 9896
mp 47 9879 9897
intro 9898
+ 17 208
= 9900 8344
imp 9901 37
imp 38 9902
all 9903
= 5786 2358
imp 9905 119
ind 38
subst 9422 2358 1 7984 942
subst 656 5786 1 9908 8640
intro 9909
mp 9906 9907 9910
= 8701 9
inj 25 8
law 9913
+ 127 6
= 9915 1
subst 9916 8344 9 8362 942
= 1 9915
addS 17 1
law 9919
refl 9900
law 9921
subst 9918 9900 8701 9920 9922
subst 8703 9900 9 9917 9923
mp 9912 9914 9924
mp 36 942 9925
intro 9926
intro 9927
gen 9928
mp 9904 9911 9929
gen 9930
gen 9931
mp 41 9899 9932
intro 9933
+ 127 18
= 9935 1
+ 888 5
= 9937 1
+ 6702 1
+ 6820 1
+ 17 128
= 9940 9941
spec 8825 17 8826
spec 9942 1 9943
= 9937 13
spec 6282 5 6283
refl 19
law 9947
subst 9945 18 6702 9946 9948
subst 9938 9939 31 9944 9949
= 1 9937
+ 127 25
= 889 9952
= 6756 8281
all 9954
spec 23 17 942
spec 9955 5 9956
spec 9953 1 9957
subst 9951 19 20 9958 9948
subst 9936 19 31 9950 9959
gen 9960
gen 9961
gen 9962
mp 35 9934 9963
intro 9964
+ 17 13
+ 150 17
= 1 9967
spec 9955 1 9956
spec 8824 5 9969
refl 26
law 9971
subst 9968 26 9966 9970 9972
= 9935 128
refl 20
law 9975
subst 9974 8 13 6724 9976
subst 9936 9966 26 9973 9977
subst 9938 20 26 9978 9958
gen 9979
gen 9980
gen 9981
mp 30 9965 9982
intro 9983
+ 18 208
+ 17 8344
= 9985 9986
imp 21 9987
all 9988
+ 8 0
+ 5 2358
= 9990 9991
ind 21
+ 18 0
= 9994 1
= 18 25
= 1 5786
refl 2358
law 9998
subst 9997 2358 1 7984 9999
refl 8
law 10001
subst 9996 1 2358 10000 10002
add0 8
law 10004
subst 9995 8 9991 10003 10005
mp 9992 9993 10006
+ 888 6
= 10008 1
s 19
s 9937
= 10011 1
s 20
s 9935
= 10014 1
+ 17 9
+ 127 8357
= 10017 128
refl 10016
law 10019
subst 10018 9 8344 8365 10020
= 1 10017
addS 17 8
law 10023
subst 10022 10016 10013 10024 10020
subst 10015 10016 9986 10021 10025
= 10011 208
refl 10010
law 10028
subst 10027 19 20 942 10029
subst 10012 10013 9986 10026 10030
addS 18 1
law 10032
subst 10009 10010 9986 10031 10033
intro 10034
gen 10035
mp 9989 10007 10036
gen 10037
gen 10038
mp 24 9984 10039
intro 10040
+ 208 5
= 8344 10042
imp 14 10043
all 10044
= 2358 2
ind 14
= 1 6757
refl 2
law 10049
subst 10048 2 1 4424 10050
subst 9420 1 2 10051 7984
mp 10046 10047 10052
s 13
+ 6 17
= 1 10055
spec 11 1 942
spec 10 5 10057
refl 10042
law 10059
subst 10056 10042 10054 10058 10060
= 8357 208
refl 9
law 10063
subst 10062 8 13 942 10064
subst 8358 10054 10042 10061 10065
subst 8634 9 10042 10066 8362
intro 10067
gen 10068
mp 10045 10053 10069
gen 10070
mp 16 10041 10071
intro 10072
+ 6 208
s 8344
= 10074 10075
imp 10 10076
all 10077
+ 208 0
= 10079 7981
ind 10
+ 6 0
= 10082 1
subst 8575 1 2358 10000 8597
add0 208
law 10085
subst 10083 208 7981 10084 10086
mp 10080 10081 10087
+ 183 6
= 10089 1
s 7
s 8635
= 10092 1
s 9
s 8357
= 10095 208
refl 10094
law 10097
subst 10096 9 8344 8365 10098
= 10092 208
refl 10091
law 10101
subst 10100 7 9 942 10102
subst 10093 10094 10075 10099 10103
addS 6 1
law 10105
subst 10090 10091 10075 10104 10106
intro 10107
gen 10108
mp 10078 10088 10109
gen 10110
mp 12 10073 10111
intro 10112
+ 0 208
= 10114 208
imp 3 10115
all 10116
+ 0 0
= 10118 0
ind 3
add0 0
law 10121
mp 10119 10120 10122
+ 0 6
= 10124 1
s 2
s 6757
= 10127 208
refl 10126
law 10129
subst 10128 2 1 942 10130
addS 0 1
law 10132
subst 10125 10126 208 10131 10133
intro 10134
gen 10135
mp 10117 10123 10136
mp 4 10113 10137"
run_cmd RatApproxPA.PeanisMeta.Checked.install ``target ``certificate `RatApproxReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ RatApproxPA.Peanis.Derives .pa [] target :=
  (RatApproxPA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : RatApproxPA.Peanis.Env) : RatApproxPA.Peanis.Holds ρ target :=
  RatApproxPA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ RatApproxPA.Peanis.Derives .pa [] .bot := RatApproxPA.Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (n5 = (Nat.succ 0))))) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → (((∀ n5 : Nat, ((((Nat.succ (n4 * n3)) + n5) = n1) → False)) → False) → ((((((n0 * n3) + n4) = (n2 * n1)) → ((∀ n5 : Nat, ((((n2 + n3) + n5) = (n0 + n1)) → False)) → False)) → (((((((n2 * n1) + n4) = (n0 * n3)) → ((∀ n5 : Nat, ((((n2 + n3) + n5) = (n0 + n1)) → False)) → False)) → (((n4 = ((n0 * n3) + (n2 * n1))) → ((∀ n5 : Nat, ((((n2 + n3) + n5) = (n0 + n1)) → False)) → False)) → False)) → False) → False)) → False))))))))))) :=
  RatApproxPA.Peanis.export_negative verified RatApproxPA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (n5 = (Nat.succ 0))))) → ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (((Nat.succ (n4 * n3)) + n5) = n1)) → (((((n0 * n3) + n4) = (n2 * n1)) → (∃ n5 : Nat, (((n2 + n3) + n5) = (n0 + n1)))) ∧ (((((n2 * n1) + n4) = (n0 * n3)) → (∃ n5 : Nat, (((n2 + n3) + n5) = (n0 + n1)))) ∧ ((n4 = ((n0 * n3) + (n2 * n1))) → (∃ n5 : Nat, (((n2 + n3) + n5) = (n0 + n1)))))))))))))))) :=
  RatApproxPA.Peanis.export_correct verified RatApproxPA.Peanis.emptyEnv em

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
end RatApproxReplay
