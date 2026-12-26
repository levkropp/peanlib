-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact FermatPrimeDvdReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace FermatPrimeDvdPA.Peanis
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

end FermatPrimeDvdPA.Peanis



namespace FermatPrimeDvdPA.Peanis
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

end FermatPrimeDvdPA.Peanis



namespace FermatPrimeDvdPA.Peanis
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

end FermatPrimeDvdPA.Peanis



namespace FermatPrimeDvdPA.Peanis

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

end FermatPrimeDvdPA.Peanis



namespace FermatPrimeDvdPA.Peanis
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

end FermatPrimeDvdPA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace FermatPrimeDvdPA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``FermatPrimeDvdPA.Peanis.Term.var
  | "z" => some ``FermatPrimeDvdPA.Peanis.Term.zero
  | "s" => some ``FermatPrimeDvdPA.Peanis.Term.succ
  | "+" => some ``FermatPrimeDvdPA.Peanis.Term.add
  | "*" => some ``FermatPrimeDvdPA.Peanis.Term.mul
  | "bot" => some ``FermatPrimeDvdPA.Peanis.Form.bot
  | "=" => some ``FermatPrimeDvdPA.Peanis.Form.eq
  | "in" => some ``FermatPrimeDvdPA.Peanis.Form.mem
  | "imp" => some ``FermatPrimeDvdPA.Peanis.Form.imp
  | "all" => some ``FermatPrimeDvdPA.Peanis.Form.allN
  | "allS" => some ``FermatPrimeDvdPA.Peanis.Form.allS
  | "refl" => some ``FermatPrimeDvdPA.Peanis.Law.refl
  | "inj" => some ``FermatPrimeDvdPA.Peanis.Law.injective
  | "nz" => some ``FermatPrimeDvdPA.Peanis.Law.nonzero
  | "add0" => some ``FermatPrimeDvdPA.Peanis.Law.addZero
  | "addS" => some ``FermatPrimeDvdPA.Peanis.Law.addSucc
  | "mul0" => some ``FermatPrimeDvdPA.Peanis.Law.mulZero
  | "mulS" => some ``FermatPrimeDvdPA.Peanis.Law.mulSucc
  | "?" => some ``FermatPrimeDvdPA.Peanis.Proof.hole
  | "hyp" => some ``FermatPrimeDvdPA.Peanis.Proof.hyp
  | "law" => some ``FermatPrimeDvdPA.Peanis.Proof.law
  | "intro" => some ``FermatPrimeDvdPA.Peanis.Proof.intro
  | "mp" => some ``FermatPrimeDvdPA.Peanis.Proof.app
  | "dne" => some ``FermatPrimeDvdPA.Peanis.Proof.dne
  | "gen" => some ``FermatPrimeDvdPA.Peanis.Proof.genN
  | "genS" => some ``FermatPrimeDvdPA.Peanis.Proof.genS
  | "spec" => some ``FermatPrimeDvdPA.Peanis.Proof.specN
  | "specS" => some ``FermatPrimeDvdPA.Peanis.Proof.specS
  | "subst" => some ``FermatPrimeDvdPA.Peanis.Proof.subst
  | "ind" => some ``FermatPrimeDvdPA.Peanis.Proof.ind
  | "comp" => some ``FermatPrimeDvdPA.Peanis.Proof.comp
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

elab "fermat_prime_dvd_pa_table% " table:str : term => readTable constructorName table.getString

end FermatPrimeDvdPA.Peanis.Export



namespace FermatPrimeDvdPA.PeanisMeta.Direct
open FermatPrimeDvdPA.Peanis Lean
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
  | term (t : FermatPrimeDvdPA.Peanis.Term)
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

def termM : FermatPrimeDvdPA.Peanis.Term → M Expr
  | .var n => do aM ``FermatPrimeDvdPA.Peanis.Term.var #[← natM n]
  | .zero => cM ``FermatPrimeDvdPA.Peanis.Term.zero
  | .succ x => do aM ``FermatPrimeDvdPA.Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``FermatPrimeDvdPA.Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``FermatPrimeDvdPA.Peanis.Term.mul #[← termM x,← termM y]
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

end FermatPrimeDvdPA.PeanisMeta.Direct

open FermatPrimeDvdPA.Peanis Lean
namespace FermatPrimeDvdPA.PeanisMeta.Checked
open FermatPrimeDvdPA.PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (FermatPrimeDvdPA.Peanis.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : FermatPrimeDvdPA.Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : FermatPrimeDvdPA.Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end FermatPrimeDvdPA.PeanisMeta.Checked

namespace FermatPrimeDvdPA.PeanisMeta.Checked
open FermatPrimeDvdPA.Peanis Lean Direct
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
end FermatPrimeDvdPA.PeanisMeta.Checked



namespace FermatPrimeDvdReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : FermatPrimeDvdPA.Peanis.Form :=
  fermat_prime_dvd_pa_table% "z
s 0
s 1
v n0
+ 2 3
v n15
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n16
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
* 5 3
v n13
= 27 28
imp 29 7
all 30
imp 31 7
v n12
= 27 33
imp 34 7
all 35
imp 36 7
* 1 11
s 38
= 4 39
imp 40 7
all 41
imp 42 7
v n2
* 3 39
+ 45 1
= 44 46
imp 47 7
all 48
imp 49 7
imp 50 7
imp 43 51
imp 52 7
s 44
+ 54 3
v n18
= 55 56
imp 57 7
all 58
imp 59 7
s 11
+ 61 3
v n3
* 54 63
s 64
= 62 65
imp 66 7
all 67
imp 68 7
v n4
* 3 65
+ 71 11
= 70 72
imp 73 7
all 74
imp 75 7
imp 76 7
imp 69 77
imp 78 7
v n17
* 11 80
s 81
+ 82 3
s 54
* 84 63
s 85
= 83 86
imp 87 7
all 88
imp 89 7
* 3 86
+ 91 81
= 70 92
imp 93 7
all 94
imp 95 7
imp 96 7
imp 90 97
imp 98 7
imp 79 99
imp 60 100
all 101
all 102
s 33
+ 104 3
s 13
* 106 11
s 107
= 105 108
imp 109 7
all 110
imp 111 7
* 3 108
+ 113 33
= 44 114
imp 115 7
all 116
imp 117 7
imp 118 7
imp 112 119
imp 120 7
imp 121 7
imp 103 122
imp 123 7
imp 124 7
imp 53 125
imp 126 7
imp 127 7
all 128
imp 129 7
imp 130 7
all 131
imp 132 7
* 11 13
s 134
+ 135 3
= 136 86
imp 137 7
all 138
imp 139 7
+ 91 134
= 70 141
imp 142 7
all 143
imp 144 7
imp 145 7
imp 140 146
imp 147 7
imp 79 148
imp 60 149
all 150
all 151
v n11
s 153
+ 154 3
= 155 108
imp 156 7
all 157
imp 158 7
+ 113 153
= 44 160
imp 161 7
all 162
imp 163 7
imp 164 7
imp 159 165
imp 166 7
imp 167 7
imp 152 168
imp 169 7
imp 170 7
imp 53 171
imp 172 7
imp 173 7
all 174
imp 175 7
imp 176 7
all 177
imp 178 7
* 11 5
s 180
+ 181 3
= 182 86
imp 183 7
all 184
imp 185 7
+ 91 180
= 70 187
imp 188 7
all 189
imp 190 7
imp 191 7
imp 186 192
imp 193 7
imp 79 194
imp 60 195
all 196
all 197
v n10
s 199
+ 200 3
= 201 108
imp 202 7
all 203
imp 204 7
+ 113 199
= 44 206
imp 207 7
all 208
imp 209 7
imp 210 7
imp 205 211
imp 212 7
imp 213 7
imp 198 214
imp 215 7
imp 216 7
imp 53 217
imp 218 7
imp 219 7
all 220
imp 221 7
imp 222 7
all 223
imp 224 7
= 2 0
v n6
= 227 28
imp 226 228
+ 1 3
= 230 2
imp 231 7
all 232
imp 233 7
v n7
s 235
+ 236 3
= 237 2
imp 238 7
all 239
imp 240 7
* 2 3
+ 242 235
v n14
= 243 244
imp 245 7
all 246
imp 247 7
imp 248 7
imp 241 249
imp 250 7
imp 234 251
imp 252 7
imp 229 253
imp 254 7
v n5
+ 256 70
v n9
= 257 258
* 256 70
= 260 0
= 227 0
= 70 0
imp 262 263
imp 264 7
imp 261 265
imp 266 7
imp 267 7
imp 259 268
imp 269 7
+ 63 44
v n8
= 271 272
* 63 44
= 274 0
= 44 0
imp 262 276
imp 277 7
imp 275 278
imp 279 7
imp 280 7
imp 273 281
imp 282 7
+ 11 3
= 284 235
= 12 0
= 3 0
imp 262 287
imp 288 7
imp 286 289
imp 290 7
imp 291 7
imp 285 292
imp 293 7
+ 256 63
+ 295 11
+ 70 44
+ 297 3
= 296 298
= 27 153
imp 300 7
all 301
imp 302 7
imp 299 303
imp 294 304
imp 283 305
imp 270 306
imp 255 307
imp 225 308
imp 179 309
imp 133 310
imp 37 311
imp 32 312
imp 26 313
all 314
all 315
all 316
all 317
all 318
all 319
all 320
all 321
all 322
all 323
all 324
all 325
all 326
all 327
all 328"
noncomputable def certificate : FermatPrimeDvdPA.Peanis.Proof :=
  fermat_prime_dvd_pa_table% "z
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
* 127 1
= 246 17
imp 247 89
all 248
imp 249 89
= 70 5
imp 251 89
all 252
imp 253 89
= 246 5
imp 255 89
all 256
imp 257 89
imp 254 258
imp 250 259
all 260
all 261
all 262
s 51
+ 264 1
* 51 5
s 266
= 265 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 51
= 17 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
= 184 0
imp 281 89
all 282
imp 283 89
* 183 127
s 285
= 7 286
imp 287 89
all 288
imp 289 89
* 1 286
+ 291 5
= 142 292
imp 293 89
all 294
imp 295 89
imp 296 89
imp 290 297
imp 298 89
v n5
* 5 300
s 301
+ 302 1
s 183
* 304 127
s 305
= 303 306
imp 307 89
all 308
imp 309 89
* 1 306
+ 311 301
= 142 312
imp 313 89
all 314
imp 315 89
imp 316 89
imp 310 317
imp 318 89
imp 299 319
imp 284 320
all 321
all 322
imp 280 89
imp 323 324
imp 325 89
imp 326 89
imp 280 327
imp 328 89
imp 329 89
all 330
imp 331 89
imp 332 89
all 333
imp 334 89
all 335
+ 51 1
= 337 6
imp 338 89
all 339
imp 340 89
all 341
= 337 17
imp 343 89
all 344
imp 345 89
= 337 5
imp 347 89
all 348
imp 349 89
= 337 69
imp 351 89
all 352
imp 353 89
imp 350 354
imp 346 355
all 356
all 357
= 246 69
imp 359 89
all 360
imp 361 89
imp 250 362
all 363
all 364
all 365
imp 188 123
all 367
all 368
= 25 69
imp 370 89
all 371
imp 372 89
imp 350 373
all 374
all 375
= 8 127
imp 377 89
all 378
imp 379 89
= 59 17
imp 381 89
all 382
imp 383 89
imp 380 384
imp 350 385
all 386
imp 136 89
imp 387 388
imp 389 89
imp 390 89
imp 350 391
imp 392 89
imp 393 89
all 394
imp 395 89
all 396
all 397
s 127
= 7 399
imp 400 89
all 401
imp 402 89
* 399 1
+ 404 5
= 405 17
imp 406 89
all 407
imp 408 89
imp 409 89
imp 403 410
imp 411 89
imp 412 89
all 413
imp 414 89
all 415
all 416
* 286 1
+ 418 5
= 419 142
imp 420 89
all 421
imp 422 89
imp 423 89
imp 290 424
imp 425 89
imp 426 299
all 427
all 428
all 429
all 430
imp 299 89
all 432
imp 433 89
all 434
all 435
all 436
imp 350 212
all 438
* 5 5
* 5 440
s 441
= 58 442
imp 443 89
all 444
imp 445 89
imp 350 446
all 447
* 127 17
* 449 59
* 163 70
= 450 451
all 452
all 453
all 454
all 455
= 337 142
imp 457 89
all 458
imp 459 89
= 8 142
imp 461 89
all 462
imp 463 89
= 59 300
imp 465 89
all 466
imp 467 89
imp 464 468
imp 350 469
all 470
= 25 127
imp 472 89
all 473
imp 474 89
= 7 17
imp 476 89
all 477
imp 478 89
* 183 300
s 480
* 481 5
* 399 300
s 483
* 484 1
s 485
= 482 486
imp 487 89
all 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 479 493
imp 475 494
imp 471 495
imp 460 496
all 497
all 498
all 499
all 500
s 70
* 5 502
+ 503 1
* 17 504
s 505
s 69
* 507 502
= 506 508
all 509
all 510
all 511
= 59 127
imp 513 89
all 514
imp 515 89
imp 219 516
imp 350 517
all 518
= 7 127
imp 520 89
all 521
imp 522 89
* 6 142
s 524
* 525 1
* 399 142
s 527
* 528 17
s 529
= 526 530
imp 531 89
all 532
imp 533 89
imp 523 534
all 535
imp 536 89
all 537
imp 538 89
imp 519 539
imp 346 540
all 541
all 542
s 404
+ 449 5
* 544 545
+ 17 546
* 1 545
+ 548 17
* 549 399
+ 550 5
= 547 551
all 552
all 553
all 554
all 555
= 184 528
imp 557 89
all 558
imp 559 89
* 1 528
+ 561 17
= 300 562
imp 563 89
all 564
imp 565 89
imp 566 89
imp 560 567
imp 568 89
* 528 1
= 570 5
imp 571 89
all 572
imp 573 89
+ 300 5
= 575 562
imp 576 89
all 577
imp 578 89
imp 579 89
imp 560 580
imp 581 89
imp 574 582
imp 569 583
all 584
all 585
all 586
all 587
all 588
= 337 127
imp 590 89
all 591
imp 592 89
= 59 142
imp 594 89
all 595
imp 596 89
imp 380 597
imp 350 598
all 599
= 5 562
imp 601 89
all 602
imp 603 89
imp 604 89
imp 560 605
imp 606 89
= 184 300
imp 608 89
all 609
imp 610 89
v n6
* 183 612
s 613
= 7 614
imp 615 89
all 616
imp 617 89
v n7
* 1 614
+ 620 5
= 619 621
imp 622 89
all 623
imp 624 89
imp 625 89
imp 618 626
imp 627 89
= 127 621
imp 629 89
all 630
imp 631 89
imp 632 89
imp 618 633
imp 634 89
imp 628 635
imp 611 636
all 637
all 638
imp 639 89
imp 607 640
imp 641 89
imp 642 89
all 643
imp 644 89
imp 380 645
imp 600 646
imp 593 647
all 648
all 649
all 650
all 651
imp 299 464
all 653
all 654
all 655
all 656
imp 215 479
all 658
all 659
s 142
+ 661 1
s 300
= 662 663
imp 664 89
all 665
imp 666 89
* 661 5
+ 668 127
= 669 300
* 661 1
+ 671 17
= 672 300
imp 673 219
imp 670 674
imp 667 675
all 676
all 677
all 678
all 679
all 680
all 681
= 184 399
imp 683 89
all 684
imp 685 89
+ 404 17
= 687 142
imp 688 89
all 689
imp 690 89
imp 691 89
imp 686 692
imp 693 89
= 405 142
imp 695 89
all 696
imp 697 89
imp 698 89
imp 403 699
imp 700 89
imp 701 119
imp 694 702
all 703
all 704
all 705
all 706
imp 299 426
all 708
all 709
all 710
all 711
= 7 528
imp 713 89
all 714
imp 715 89
+ 561 5
= 300 717
imp 718 89
all 719
imp 720 89
imp 721 89
imp 716 722
imp 723 89
imp 724 119
imp 569 725
all 726
all 727
all 728
all 729
all 730
= 143 5
imp 732 89
all 733
imp 734 89
* 183 142
s 736
= 7 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 5
= 127 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
imp 628 750
imp 611 751
all 752
all 753
imp 754 89
all 755
imp 756 89
imp 735 757
imp 387 758
imp 350 759
all 760
all 761
all 762
all 763
+ 399 1
s 668
= 765 766
imp 767 89
all 768
imp 769 89
* 1 766
+ 771 127
= 17 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 770 777
imp 778 89
= 184 612
imp 780 89
all 781
imp 782 89
* 183 619
s 784
= 7 785
imp 786 89
all 787
imp 788 89
v n8
* 1 785
+ 791 5
= 790 792
imp 793 89
all 794
imp 795 89
imp 796 89
imp 789 797
imp 798 89
imp 799 299
imp 783 800
all 801
all 802
imp 803 89
imp 779 804
imp 805 89
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
all 812
all 813
all 814
all 815
* 183 790
s 817
= 7 818
imp 819 89
all 820
imp 821 89
v n9
* 1 818
+ 824 5
= 823 825
imp 826 89
all 827
imp 828 89
imp 829 89
imp 822 830
imp 831 89
imp 832 628
imp 611 833
all 834
all 835
= 184 127
imp 837 89
all 838
imp 839 89
= 300 743
imp 841 89
all 842
imp 843 89
imp 844 89
imp 741 845
imp 846 89
imp 847 628
imp 840 848
imp 836 849
all 850
all 851
all 852
all 853
all 854
all 855
all 856
* 5 619
s 858
+ 859 1
= 860 306
imp 861 89
all 862
imp 863 89
+ 311 858
= 142 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 864 870
imp 871 89
imp 299 872
imp 783 873
all 874
all 875
imp 779 89
imp 876 877
imp 878 89
imp 879 89
imp 280 880
imp 881 89
imp 882 89
all 883
imp 884 89
imp 885 89
all 886
imp 887 89
s 612
= 184 889
imp 890 89
all 891
imp 892 89
imp 893 873
all 894
all 895
* 127 300
s 897
+ 898 1
s 661
* 900 5
s 901
= 899 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 897
= 17 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 89
imp 896 916
imp 917 89
imp 918 89
imp 280 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 888 927
all 928
all 929
all 930
imp 888 89
all 932
imp 933 89
all 934
all 935
* 5 612
s 937
+ 938 1
= 939 306
imp 940 89
all 941
imp 942 89
+ 311 937
= 142 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 943 949
imp 950 89
imp 299 951
imp 284 952
all 953
all 954
= 765 267
imp 956 89
all 957
imp 958 89
+ 272 127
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
imp 280 971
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
= 765 902
imp 984 89
all 985
imp 986 89
+ 907 127
= 17 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 987 993
imp 994 89
imp 995 89
imp 896 996
imp 997 89
imp 998 89
imp 280 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
= 184 619
imp 1008 89
all 1009
imp 1010 89
* 5 790
s 1012
+ 1013 1
= 1014 306
imp 1015 89
all 1016
imp 1017 89
+ 311 1012
= 142 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 1018 1024
imp 1025 89
imp 299 1026
imp 1011 1027
all 1028
all 1029
* 663 5
s 1031
= 765 1032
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
imp 280 1049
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
= 662 1032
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
imp 280 1085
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
* 5 823
s 1100
+ 1101 1
= 1102 306
imp 1103 89
all 1104
imp 1105 89
+ 311 1100
= 142 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1106 1112
imp 1113 89
imp 299 1114
imp 783 1115
all 1116
all 1117
imp 1118 877
imp 1119 89
imp 1120 89
imp 280 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
+ 790 612
= 184 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 1115
all 1135
all 1136
* 300 127
s 1138
+ 1139 1
+ 612 142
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
imp 280 1161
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
imp 888 1172
all 1173
all 1174
all 1175
= 184 790
imp 1177 89
all 1178
imp 1179 89
imp 1180 1115
all 1181
all 1182
* 889 5
s 1184
= 662 1185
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
imp 280 1202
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
imp 280 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 254
imp 1210 1225
imp 147 1226
all 1227
all 1228
all 1229
all 1230
all 1231
= 184 51
imp 1233 89
all 1234
imp 1235 89
imp 1236 320
all 1237
all 1238
* 264 5
s 1240
= 765 1241
imp 1242 89
all 1243
imp 1244 89
* 1 1241
+ 1246 127
= 17 1247
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 1245 1252
imp 1253 89
imp 1254 89
imp 1239 1255
imp 1256 89
imp 1257 89
imp 280 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
all 1266
= 5 17
imp 1268 207
imp 1269 89
imp 1270 89
= 5 0
= 1 17
imp 1273 89
imp 1272 1274
imp 1275 89
imp 1271 1276
imp 99 1277
imp 216 1278
all 1279
all 1280
all 1281
= 127 0
imp 1283 206
imp 1284 89
imp 99 1285
imp 1286 89
imp 1287 89
imp 216 1288
imp 1289 89
* 300 1
= 1291 127
imp 1292 89
all 1293
imp 1294 89
= 1291 17
imp 1296 89
all 1297
imp 1298 89
= 1291 5
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1299 1304
imp 1305 89
imp 1295 1306
imp 1290 1307
all 1308
all 1309
all 1310
all 1311
all 1312
imp 231 89
all 1314
imp 1315 89
imp 1316 206
all 1317
= 246 18
imp 1319 89
all 1320
imp 1321 89
imp 1322 258
imp 250 1323
all 1324
all 1325
all 1326
imp 258 1322
imp 250 1328
all 1329
all 1330
all 1331
* 823 1
= 1333 612
imp 1334 89
all 1335
imp 1336 89
= 1333 300
imp 1338 89
all 1339
imp 1340 89
= 1333 142
imp 1342 89
all 1343
imp 1344 89
= 1333 127
imp 1346 89
all 1347
imp 1348 89
= 8 612
= 619 0
imp 1351 206
imp 1352 89
imp 99 1353
imp 1354 89
imp 1355 89
imp 1350 1356
imp 1357 89
+ 300 127
+ 1359 5
= 1360 149
= 1333 619
imp 1362 89
all 1363
imp 1364 89
imp 1361 1365
imp 1358 1366
imp 1349 1367
imp 1345 1368
imp 1341 1369
imp 1337 1370
all 1371
all 1372
all 1373
all 1374
all 1375
all 1376
all 1377
all 1378
all 1379
= 265 5
imp 1381 89
all 1382
imp 1383 89
imp 980 89
= 1 5
imp 1385 1386
imp 384 1387
all 1388
imp 1389 89
imp 1384 1390
imp 1391 89
imp 1392 1385
all 1393
imp 207 123
imp 254 1395
all 1396
all 1397
= 48 5
imp 1399 89
all 1400
imp 1401 89
imp 1402 206
all 1403
imp 384 119
imp 254 1405
all 1406
all 1407
= 59 51
imp 1409 89
all 1410
imp 1411 89
imp 1412 980
all 1413
imp 384 384
imp 102 1415
all 1416
imp 1417 89
imp 92 1418
imp 1419 89
imp 1420 89
imp 102 1421
imp 1422 89
all 1423
+ 69 1
= 1425 127
imp 1426 89
imp 523 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 350 1435
all 1436
all 1437
= 17 0
= 1 127
imp 1439 1440
+ 246 5
= 1442 142
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 523 1447
imp 1448 89
imp 593 1449
imp 1450 89
imp 1441 1451
imp 1452 89
imp 1429 1453
all 1454
all 1455
all 1456
all 1457
imp 1272 1273
+ 70 5
= 1460 127
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 479 1465
imp 1466 89
imp 346 1467
imp 1468 89
imp 1459 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
all 1474
all 1475
imp 516 384
imp 597 1477
all 1478
imp 1479 89
imp 384 1480
imp 1481 89
imp 1482 89
imp 516 1483
imp 1484 89
imp 597 384
imp 516 1486
all 1487
imp 1488 89
imp 516 1489
imp 1490 89
imp 1491 89
imp 384 1492
imp 1493 89
imp 1485 1494
all 1495
all 1496
all 1497
imp 1322 250
imp 258 1499
all 1500
all 1501
all 1502
+ 17 163
+ 0 246
= 1504 1505
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 254
all 1513
all 1514
* 300 5
+ 142 1516
+ 127 1291
= 1517 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
+ 127 1516
+ 17 1291
= 1526 1527
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
= 1517 1527
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 1534 1541
imp 1525 1542
all 1543
all 1544
all 1545
all 1546
* 142 5
+ 127 1548
* 142 1
+ 17 1550
= 1549 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
+ 17 1548
+ 127 1550
= 1559 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1558 1567
all 1568
all 1569
all 1570
= 1550 127
imp 1572 89
all 1573
imp 1574 89
imp 1558 1534
imp 1575 1576
all 1577
all 1578
all 1579
all 1580
imp 254 1512
all 1582
all 1583
imp 468 384
imp 597 1585
all 1586
imp 1587 89
imp 597 1588
imp 1589 89
imp 1590 89
imp 516 1591
imp 1592 89
imp 516 1585
all 1594
imp 1595 89
imp 597 1596
imp 1597 89
imp 1598 89
imp 384 1599
imp 1600 89
imp 1593 1601
imp 1525 1602
all 1603
all 1604
all 1605
all 1606
imp 1439 1272
= 7 142
imp 1609 89
all 1610
imp 1611 89
+ 449 1
= 1613 142
imp 1614 89
imp 1612 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 593 1620
imp 1621 89
imp 1608 1622
imp 1623 89
imp 1429 1624
all 1625
all 1626
all 1627
all 1628
imp 1272 206
imp 346 1432
imp 1631 89
imp 1630 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
all 1637
all 1638
= 765 300
imp 1640 89
all 1641
imp 1642 89
* 142 127
+ 1644 17
= 1645 300
imp 1646 89
imp 1643 1647
imp 1648 89
= 7 300
imp 1650 89
all 1651
imp 1652 89
+ 1548 1
= 1654 300
imp 1655 89
imp 1653 1656
imp 1657 89
= 127 5
= 17 1
imp 1660 89
imp 1659 1661
imp 1662 89
imp 1658 1663
imp 1649 1664
all 1665
all 1666
all 1667
all 1668
all 1669
all 1670
imp 1453 1429
imp 1624 1672
imp 593 1673
all 1674
all 1675
all 1676
all 1677
imp 1453 1426
imp 1624 1679
all 1680
all 1681
all 1682
all 1683
+ 142 246
= 1504 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1471 1692
all 1693
all 1694
all 1695
imp 1283 1268
= 184 142
imp 1698 89
all 1699
imp 1700 89
+ 1550 17
= 1702 127
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1701 1707
imp 1708 89
imp 460 1709
imp 1710 89
imp 1697 1711
imp 1712 89
imp 468 1486
all 1714
imp 1715 89
imp 516 1716
imp 1717 89
imp 1718 89
imp 597 1719
imp 1720 89
imp 1601 1721
imp 1713 1722
all 1723
all 1724
all 1725
all 1726
imp 1485 89
all 1728
imp 1729 89
imp 475 1730
all 1731
all 1732
all 1733
all 1730
all 1735
* 449 1
= 1737 163
imp 1738 89
all 1739
imp 1740 89
imp 254 1741
all 1742
all 1743
all 1744
imp 1439 89
imp 1741 254
imp 1746 1747
all 1748
all 1749
all 1750
= 246 300
imp 1752 89
all 1753
imp 1754 89
= 246 142
imp 1756 89
all 1757
imp 1758 89
= 59 612
imp 1760 89
all 1761
imp 1762 89
imp 468 597
imp 1763 1764
all 1765
imp 1766 89
imp 1759 1767
imp 1768 89
imp 1769 89
imp 1755 1770
imp 1771 89
* 17 300
= 59 1773
imp 1774 89
all 1775
imp 1776 89
* 17 142
= 59 1778
imp 1779 89
all 1780
imp 1781 89
* 17 127
= 59 1783
imp 1784 89
all 1785
imp 1786 89
imp 1782 1787
imp 1777 1788
imp 1772 1789
all 1790
all 1791
all 1792
all 1793
all 1794
imp 119 254
all 1796
all 1797
imp 384 980
imp 516 1799
all 1800
= 55 17
imp 1802 89
all 1803
imp 1804 89
imp 384 1412
imp 516 1806
all 1807
imp 1808 89
imp 97 1809
imp 1810 89
imp 1811 89
imp 1805 1812
imp 1813 89
imp 1801 1814
all 1815
all 1816
imp 516 980
imp 384 1818
all 1819
= 59 449
imp 1821 89
all 1822
imp 1823 89
imp 1824 516
imp 516 1824
imp 1826 89
imp 1825 1827
imp 1828 89
imp 1820 1829
all 1830
all 1831
all 1832
imp 597 980
imp 384 1834
all 1835
imp 1824 384
imp 384 1824
imp 1838 89
imp 1837 1839
imp 1840 89
imp 1836 1841
all 1842
all 1843
all 1844
= 265 127
imp 1846 89
all 1847
imp 1848 89
imp 1385 1440
imp 597 1850
all 1851
imp 1852 89
imp 1849 1853
imp 1854 89
imp 250 89
imp 1856 258
imp 362 1857
imp 1857 362
imp 1859 89
imp 1858 1860
imp 1861 89
imp 1855 1862
all 1863
all 1864
all 1865
= 265 17
imp 1867 89
all 1868
imp 1869 89
imp 1385 1273
imp 516 1871
all 1872
imp 1873 89
imp 1870 1874
imp 1875 89
= 1550 5
imp 1877 89
all 1878
imp 1879 89
imp 1880 1575
imp 888 1881
all 1882
all 1883
imp 1876 1884
all 1885
all 1886
= 5 127
imp 1439 1888
+ 246 17
= 1890 142
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 840 1895
imp 1896 89
imp 593 1897
imp 1898 89
imp 1889 1899
imp 1900 89
imp 1453 119
imp 1901 1902
all 1903
all 1904
all 1905
all 1906
= 1460 0
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
imp 479 1912
imp 1913 89
imp 346 1914
imp 1915 89
imp 1630 1916
imp 1917 89
imp 1918 206
all 1919
all 1920
v n13
= 1922 0
imp 1923 89
v n15
* 1925 1
v n11
= 1926 1927
imp 1928 89
all 1929
imp 1930 89
hyp
v n10
= 1926 1933
imp 1934 89
all 1935
imp 1936 89
= 1926 823
imp 1938 89
all 1939
imp 1940 89
= 1926 612
imp 1942 89
all 1943
imp 1944 89
= 1926 300
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 1945 1950
imp 1951 89
= 1926 142
imp 1953 89
all 1954
imp 1955 89
= 1926 127
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
imp 1956 1961
imp 1962 89
= 1926 790
imp 1964 89
all 1965
imp 1966 89
v n18
= 184 1968
imp 1969 89
all 1970
imp 1971 89
* 5 1925
s 1973
+ 1974 1
= 1975 306
imp 1976 89
all 1977
imp 1978 89
+ 311 1973
= 142 1980
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 1979 1985
imp 1986 89
imp 299 1987
imp 1972 1988
all 1989
all 1990
s 1933
+ 1992 1
v n16
s 1994
* 1995 5
s 1996
= 1993 1997
imp 1998 89
all 1999
imp 2000 89
* 1 1997
+ 2002 1933
= 17 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2001 2008
imp 2009 89
imp 2010 89
imp 1991 2011
imp 2012 89
imp 2013 89
imp 280 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
v n19
= 184 2023
imp 2024 89
all 2025
imp 2026 89
* 5 1994
s 2028
+ 2029 1
= 2030 306
imp 2031 89
all 2032
imp 2033 89
+ 311 2028
= 142 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 2034 2040
imp 2041 89
imp 299 2042
imp 2027 2043
all 2044
all 2045
v n17
s 2047
* 2048 5
s 2049
= 765 2050
imp 2051 89
all 2052
imp 2053 89
* 1 2050
+ 2055 127
= 17 2056
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
imp 2054 2061
imp 2062 89
imp 2063 89
imp 2046 2064
imp 2065 89
imp 2066 89
imp 280 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
* 1994 1
= 2076 5
imp 2077 89
all 2078
imp 2079 89
v n12
= 2076 2081
imp 2082 89
all 2083
imp 2084 89
imp 2080 2085
imp 2075 2086
* 5 2047
s 2088
+ 2089 1
= 2090 306
imp 2091 89
all 2092
imp 2093 89
+ 311 2088
= 142 2095
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 2094 2100
imp 2101 89
imp 299 2102
imp 783 2103
all 2104
all 2105
imp 2106 877
imp 2107 89
imp 2108 89
imp 280 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
* 2047 1
= 2118 5
imp 2119 89
all 2120
imp 2121 89
= 2118 1922
imp 2123 89
all 2124
imp 2125 89
imp 2122 2126
imp 2117 2127
all 2128
= 265 1925
imp 2130 89
all 2131
imp 2132 89
= 59 1994
imp 2134 89
all 2135
imp 2136 89
= 1 1925
imp 1385 2138
imp 2137 2139
all 2140
imp 2141 89
imp 2133 2142
imp 2143 89
= 265 1994
imp 2145 89
all 2146
imp 2147 89
= 59 2047
imp 2149 89
all 2150
imp 2151 89
= 1 1994
imp 1385 2153
imp 2152 2154
all 2155
imp 2156 89
imp 2148 2157
imp 2158 89
* 1968 1
= 2160 5
imp 2161 89
all 2162
imp 2163 89
= 2160 127
imp 2165 89
all 2166
imp 2167 89
imp 2164 2168
imp 888 2169
all 2170
all 2171
imp 2159 2172
v n14
spec 1886 2174 1932
spec 2173 1933 2175
mp 2144 2176 1932
spec 2129 1922 2177
spec 2087 619 2178
mp 2022 2179 1932
mp 1967 2180 1932
intro 2181
= 8 619
= 612 0
imp 2184 206
imp 2185 89
imp 99 2186
imp 2187 89
imp 2188 89
imp 2183 2189
imp 2190 89
= 2076 619
imp 2192 89
all 2193
imp 2194 89
= 2076 612
imp 2196 89
all 2197
imp 2198 89
= 2076 300
imp 2200 89
all 2201
imp 2202 89
= 2076 142
imp 2204 89
all 2205
imp 2206 89
= 25 790
= 70 0
imp 2209 1353
imp 2210 89
imp 2211 89
imp 2208 2212
imp 2213 89
+ 1141 17
+ 1359 1
= 2215 2216
= 2076 823
imp 2218 89
all 2219
imp 2220 89
imp 2217 2221
imp 2214 2222
imp 2207 2223
imp 2203 2224
imp 2199 2225
imp 2195 2226
= 2118 790
imp 2228 89
all 2229
imp 2230 89
= 2118 619
imp 2232 89
all 2233
imp 2234 89
= 2118 612
imp 2236 89
all 2237
imp 2238 89
= 2118 300
imp 2240 89
all 2241
imp 2242 89
= 8 823
= 790 0
imp 2245 206
imp 2246 89
imp 99 2247
imp 2248 89
imp 2249 89
imp 2244 2250
imp 2251 89
+ 619 300
+ 2253 5
+ 1141 1
= 2254 2255
= 2118 1933
imp 2257 89
all 2258
imp 2259 89
imp 2256 2260
imp 2252 2261
imp 2243 2262
imp 2239 2263
imp 2235 2264
imp 2231 2265
all 2266
= 2160 823
imp 2268 89
all 2269
imp 2270 89
= 2160 790
imp 2272 89
all 2273
imp 2274 89
= 2160 619
imp 2276 89
all 2277
imp 2278 89
= 8 1933
= 823 0
imp 2281 206
imp 2282 89
imp 99 2283
imp 2284 89
imp 2285 89
imp 2280 2286
imp 2287 89
+ 1130 5
+ 619 17
+ 2290 1
= 2289 2291
= 2160 1927
imp 2293 89
all 2294
imp 2295 89
imp 2292 2296
imp 2288 2297
imp 2168 2298
imp 2279 2299
imp 2275 2300
imp 2271 2301
all 2302
all 2303
* 2023 1
= 2305 1933
imp 2306 89
all 2307
imp 2308 89
= 2305 823
imp 2310 89
all 2311
imp 2312 89
= 2305 142
imp 2314 89
all 2315
imp 2316 89
= 2305 127
imp 2318 89
all 2319
imp 2320 89
= 8 1927
= 1933 0
imp 2323 206
imp 2324 89
imp 99 2325
imp 2326 89
imp 2327 89
imp 2322 2328
imp 2329 89
+ 823 127
+ 2331 5
+ 790 17
+ 2333 1
= 2332 2334
= 2305 2081
imp 2336 89
all 2337
imp 2338 89
imp 2335 2339
imp 2330 2340
imp 2321 2341
imp 2317 2342
imp 2313 2343
imp 2309 2344
all 2345
all 2346
all 2347
v n20
* 2349 1
= 2350 1927
imp 2351 89
all 2352
imp 2353 89
= 2350 300
imp 2355 89
all 2356
imp 2357 89
= 2350 142
imp 2359 89
all 2360
imp 2361 89
= 2350 127
imp 2363 89
all 2364
imp 2365 89
= 8 2081
= 1927 0
imp 2368 206
imp 2369 89
imp 99 2370
imp 2371 89
imp 2372 89
imp 2367 2373
imp 2374 89
+ 1933 127
+ 2376 5
= 2377 149
= 2350 1922
imp 2379 89
all 2380
imp 2381 89
imp 2378 2382
imp 2375 2383
imp 2366 2384
imp 2362 2385
imp 2358 2386
imp 2354 2387
all 2388
all 2389
all 2390
all 2391
v n21
* 2393 1
= 2394 612
imp 2395 89
all 2396
imp 2397 89
= 2394 300
imp 2399 89
all 2400
imp 2401 89
= 2394 142
imp 2403 89
all 2404
imp 2405 89
= 2394 127
imp 2407 89
all 2408
imp 2409 89
= 8 1922
= 2081 0
imp 2412 206
imp 2413 89
imp 99 2414
imp 2415 89
imp 2416 89
imp 2411 2417
imp 2418 89
= 2394 2174
imp 2420 89
all 2421
imp 2422 89
imp 1361 2423
imp 2419 2424
imp 2410 2425
imp 2406 2426
imp 2402 2427
imp 2398 2428
all 2429
all 2430
all 2431
all 2432
all 2433
v n22
* 2435 1
= 2436 612
imp 2437 89
all 2438
imp 2439 89
= 2436 300
imp 2441 89
all 2442
imp 2443 89
= 2436 142
imp 2445 89
all 2446
imp 2447 89
= 2436 127
imp 2449 89
all 2450
imp 2451 89
imp 1923 206
imp 2453 89
imp 99 2454
imp 2455 89
imp 2456 89
imp 1350 2457
imp 2458 89
= 2436 619
imp 2460 89
all 2461
imp 2462 89
imp 1361 2463
imp 2459 2464
imp 2452 2465
imp 2448 2466
imp 2444 2467
imp 2440 2468
all 2469
all 2470
all 2471
all 2472
all 2473
all 2474
v n23
* 2476 1
= 2477 612
imp 2478 89
all 2479
imp 2480 89
= 2477 300
imp 2482 89
all 2483
imp 2484 89
= 2477 142
imp 2486 89
all 2487
imp 2488 89
= 2477 127
imp 2490 89
all 2491
imp 2492 89
= 2477 619
imp 2494 89
all 2495
imp 2496 89
imp 1361 2497
imp 1358 2498
imp 2493 2499
imp 2489 2500
imp 2485 2501
imp 2481 2502
all 2503
all 2504
all 2505
all 2506
all 2507
all 2508
all 2509
spec 1379 2174 1932
spec 2510 612 2511
spec 2475 619 2512
spec 2434 300 2513
spec 2392 142 2514
spec 2348 127 2515
spec 2304 17 2516
spec 2267 5 2517
spec 2227 1 2518
mp 1945 2519 1932
mp 1949 2520 1932
mp 1956 2521 1932
mp 1960 2522 1932
mp 2191 2523 1932
mp 1361 2524 1932
mp 1967 2182 2525
intro 2526
mp 1960 1932 1932
intro 2528
intro 2529
mp 1962 1932 2530
intro 2531
dne 2532
mp 1960 2527 2533
intro 2534
mp 1956 1932 1932
intro 2536
intro 2537
mp 1962 1932 2538
intro 2539
dne 2540
mp 1956 2535 2541
intro 2542
+ 127 17
= 2544 790
= 449 0
imp 2184 1439
imp 2547 89
imp 2546 2548
imp 2549 89
imp 2550 89
imp 2545 2551
imp 2552 89
= 143 823
= 1550 0
imp 2555 1353
imp 2556 89
imp 2557 89
imp 2554 2558
imp 2559 89
= 2076 1933
imp 2561 89
all 2562
imp 2563 89
imp 2080 89
imp 2203 2565
imp 2566 89
imp 2564 2567
imp 2560 2568
imp 2280 2250
imp 2570 89
= 2118 1927
imp 2572 89
all 2573
imp 2574 89
= 2118 17
imp 2576 89
all 2577
imp 2578 89
imp 2122 89
imp 2579 2580
imp 2581 89
imp 2575 2582
imp 2571 2583
all 2584
imp 216 2286
imp 2586 89
= 2160 17
imp 2588 89
all 2589
imp 2590 89
imp 2164 89
imp 2591 2592
imp 2593 89
imp 2168 2594
imp 2587 2595
all 2596
all 2597
= 2305 17
imp 2599 89
all 2600
imp 2601 89
= 2305 5
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2602 2607
imp 2608 89
imp 2321 2609
imp 1290 2610
all 2611
all 2612
all 2613
spec 1312 2174 1932
spec 2614 612 2615
spec 2598 790 2616
spec 2585 127 2617
spec 2569 17 2618
mp 2553 2619 1932
mp 1941 2620 1932
mp 1963 2543 2621
intro 2622
mp 1949 1932 1932
intro 2624
intro 2625
mp 1951 1932 2626
intro 2627
dne 2628
mp 1949 2623 2629
intro 2630
mp 1945 1932 1932
intro 2632
intro 2633
mp 1951 1932 2634
intro 2635
dne 2636
mp 1945 2631 2637
intro 2638
+ 300 142
= 2640 823
* 300 142
= 2642 0
= 142 0
imp 2184 2644
imp 2645 89
imp 2643 2646
imp 2647 89
imp 2648 89
imp 2641 2649
imp 2650 89
+ 612 1
= 2652 1933
* 612 1
= 2654 0
imp 2655 1353
imp 2656 89
imp 2657 89
imp 2653 2658
imp 2659 89
= 2076 1927
imp 2661 89
all 2662
imp 2663 89
imp 2195 2565
imp 2665 89
imp 2664 2666
imp 2660 2667
imp 2322 2250
imp 2669 89
= 2118 2081
imp 2671 89
all 2672
imp 2673 89
imp 2674 2582
imp 2670 2675
all 2676
spec 2598 823 2616
spec 2677 300 2678
spec 2668 142 2679
mp 2651 2680 1932
mp 1937 2681 1932
mp 1952 2639 2682
intro 2683
* 2081 1
= 2685 823
imp 2686 89
all 2687
imp 2688 89
= 1926 2081
imp 2690 89
all 2691
imp 2692 89
= 2076 1922
imp 2694 89
all 2695
imp 2696 89
* 1922 1
= 2698 5
imp 2699 89
all 2700
imp 2701 89
imp 2702 2080
imp 2697 2703
imp 254 2122
imp 2579 2705
all 2706
spec 262 2174 1932
spec 2707 1927 2708
spec 2704 790 2709
mp 2693 2710 1932
imp 1972 2043
all 2712
all 2713
s 1927
+ 2715 1
= 2716 1997
imp 2717 89
all 2718
imp 2719 89
+ 2002 1927
= 17 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2720 2726
imp 2727 89
imp 2728 89
imp 2714 2729
imp 2730 89
imp 2731 89
imp 280 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 1236 2043
all 2741
all 2742
s 2174
+ 2744 1
= 2745 1241
imp 2746 89
all 2747
imp 2748 89
+ 1246 2174
= 17 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2749 2755
imp 2756 89
imp 2757 89
imp 2743 2758
imp 2759 89
imp 2760 89
imp 280 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
= 337 2174
imp 2770 89
all 2771
imp 2772 89
= 337 1925
imp 2774 89
all 2775
imp 2776 89
imp 1236 2103
all 2778
all 2779
s 1925
+ 2781 1
= 2782 1241
imp 2783 89
all 2784
imp 2785 89
+ 1246 1925
= 17 2787
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 2786 2792
imp 2793 89
imp 2794 89
imp 2780 2795
imp 2796 89
imp 2797 89
imp 280 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2027 2103
all 2807
all 2808
imp 2809 2064
imp 2810 89
imp 2811 89
imp 280 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 2702
imp 2806 2821
imp 2777 2822
= 337 1994
imp 2824 89
all 2825
imp 2826 89
* 5 1968
s 2828
+ 2829 1
= 2830 306
imp 2831 89
all 2832
imp 2833 89
+ 311 2828
= 142 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
imp 2834 2840
imp 2841 89
imp 299 2842
imp 1236 2843
all 2844
all 2845
= 662 1241
imp 2847 89
all 2848
imp 2849 89
+ 1246 142
= 17 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2850 2856
imp 2857 89
imp 2858 89
imp 2846 2859
imp 2860 89
imp 2861 89
imp 280 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
= 184 2349
imp 2871 89
all 2872
imp 2873 89
imp 2874 2843
all 2875
all 2876
s 1968
* 2878 5
s 2879
= 765 2880
imp 2881 89
all 2882
imp 2883 89
* 1 2880
+ 2885 127
= 17 2886
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
imp 2884 2891
imp 2892 89
imp 2893 89
imp 2877 2894
imp 2895 89
imp 2896 89
imp 280 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 254
imp 2870 2906
imp 2827 2907
all 2908
* 5 2023
s 2910
+ 2911 1
= 2912 306
imp 2913 89
all 2914
imp 2915 89
+ 311 2910
= 142 2917
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 2916 2922
imp 2923 89
imp 299 2924
imp 1236 2925
all 2926
all 2927
imp 2928 2859
imp 2929 89
imp 2930 89
imp 280 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 1011 2925
all 2940
all 2941
imp 2942 1046
imp 2943 89
imp 2944 89
imp 280 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 254
imp 2939 2954
imp 593 2955
all 2956
all 2957
* 5 2349
s 2959
+ 2960 1
= 2961 306
imp 2962 89
all 2963
imp 2964 89
+ 311 2959
= 142 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2965 2971
imp 2972 89
imp 299 2973
imp 1180 2974
all 2975
all 2976
imp 2977 1199
imp 2978 89
imp 2979 89
imp 280 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 1011 2974
all 2989
all 2990
imp 2991 1046
imp 2992 89
imp 2993 89
imp 280 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 254
imp 2988 3003
imp 147 3004
all 3005
all 3006
all 3007
spec 1231 1927 1932
spec 3008 51 3009
spec 2958 1922 3010
spec 2909 1927 3011
spec 2823 790 3012
= 0 1922
imp 3014 89
= 2 2174
imp 3016 89
all 3017
imp 3018 89
= 0 1
imp 3020 89
imp 3021 350
imp 112 3022
spec 225 0 1932
spec 3023 1922 3024
spec 112 1922 1932
mp 3019 3025 3026
refl 0
law 3028
subst 206 0 1922 1932 3029
mp 1923 1932 3030
intro 3031
mp 3015 3027 3032
mp 2773 3013 3033
spec 1266 1927 1932
mp 2769 3034 3035
mp 2740 3036 1932
mp 2689 2711 3037
mp 1941 2684 3038
intro 3039
= 2698 1933
imp 3041 89
all 3042
imp 3043 89
= 1926 1922
imp 3045 89
all 3046
imp 3047 89
= 2076 2174
imp 3049 89
all 3050
imp 3051 89
* 2174 1
= 3053 5
imp 3054 89
all 3055
imp 3056 89
imp 3057 2080
imp 3052 3058
spec 2707 2081 2708
spec 3059 823 3060
mp 3048 3061 1932
imp 1972 2103
all 3063
all 3064
s 2081
+ 3066 1
= 3067 1997
imp 3068 89
all 3069
imp 3070 89
+ 2002 2081
= 17 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 3071 3077
imp 3078 89
imp 3079 89
imp 3065 3080
imp 3081 89
imp 3082 89
imp 280 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
+ 1995 1
= 3092 1241
imp 3093 89
all 3094
imp 3095 89
+ 1246 1994
= 17 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3096 3102
imp 3103 89
imp 3104 89
imp 2846 3105
imp 3106 89
imp 3107 89
imp 280 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 2027 2843
all 3117
all 3118
imp 3119 2064
imp 3120 89
imp 3121 89
imp 280 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 3057
imp 3116 3131
imp 2777 3132
imp 2874 2925
all 3134
all 3135
imp 3136 2894
imp 3137 89
imp 3138 89
imp 280 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3147 254
imp 2939 3148
imp 2827 3149
all 3150
imp 1236 2974
all 3152
all 3153
imp 3154 2859
imp 3155 89
imp 3156 89
imp 280 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 3003
imp 593 3166
all 3167
all 3168
* 5 2393
s 3170
+ 3171 1
= 3172 306
imp 3173 89
all 3174
imp 3175 89
+ 311 3170
= 142 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3176 3182
imp 3183 89
imp 299 3184
imp 1180 3185
all 3186
all 3187
imp 3188 1199
imp 3189 89
imp 3190 89
imp 280 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 1011 3185
all 3200
all 3201
imp 3202 1046
imp 3203 89
imp 3204 89
imp 280 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 254
imp 3199 3214
imp 147 3215
all 3216
all 3217
all 3218
spec 1231 2081 1932
spec 3219 51 3220
spec 3169 1922 3221
spec 3151 2081 3222
spec 3133 823 3223
mp 2773 3224 3033
spec 1266 2081 1932
mp 2806 3225 3226
mp 3091 3227 1932
mp 3044 3062 3228
mp 1937 3040 3229
mp 1931 1932 3230
intro 3231
= 823 51
= 790 51
= 619 51
= 300 51
= 127 51
= 5 51
s 264
= 0 3239
= 337 3239
imp 3241 89
all 3242
imp 3243 89
imp 350 3021
spec 204 0 1932
spec 3245 3239 3246
+ 51 264
= 3248 3239
spec 3242 264 1932
= 3248 1
+ 51 51
+ 51 3252
= 1 3239
= 3239 1
+ 3252 51
+ 3252 1
+ 51 337
= 3257 3258
+ 51 5
+ 3260 1
+ 51 8
= 3261 3262
all 3263
spec 23 51 1932
spec 3264 51 3265
spec 3259 51 3266
s 3252
= 1 3256
= 3256 1
+ 3252 0
s 3271
= 3272 208
add0 3252
law 3274
refl 3272
law 3276
subst 3273 3271 3252 3275 3277
addS 3252 0
law 3279
subst 3270 3272 3268 3278 3280
refl 3256
law 3282
subst 3269 3256 3268 3281 3283
= 3239 208
= 1 3252
= 3252 1
+ 51 0
s 3288
= 3289 208
add0 51
law 3291
refl 3289
law 3293
subst 3290 3288 51 3292 3294
addS 51 0
law 3296
subst 3287 3289 264 3295 3297
refl 3252
law 3299
subst 3286 3252 264 3298 3300
refl 3239
law 3302
subst 3285 264 3252 3301 3303
subst 3255 3268 3256 3284 3304
subst 3255 3256 3253 3267 3305
subst 3254 3239 3253 3306 3303
= 3248 337
refl 3248
law 3309
subst 3308 264 3252 3301 3310
subst 3251 3253 3239 3307 3311
mp 3249 3250 3312
intro 3313
mp 3244 3247 3314
= 2215 1
+ 1 127
+ 3317 5
= 3318 0
= 1 300
refl 142
law 3321
subst 3320 142 0 1932 3322
+ 2 5
= 3324 0
refl 17
law 3326
subst 1440 17 0 1932 3327
+ 0 0
+ 3329 1
= 3330 0
refl 1
law 3332
subst 1386 1 0 1932 3333
+ 3329 0
= 3335 1
add0 0
law 3337
+ 1 0
= 3335 3339
refl 3335
law 3341
subst 3340 3329 0 3338 3342
subst 3336 3329 0 3338 3343
subst 3331 0 1 3334 3344
subst 3325 0 17 3328 3345
subst 3319 0 142 3323 3346
subst 3316 149 0 3347 1932
= 1 2215
+ 1 142
+ 3350 17
= 3351 3239
= 1 612
refl 300
law 3354
subst 3353 300 51 1932 3355
+ 337 17
= 3357 3239
= 1 142
refl 127
law 3360
subst 3359 127 51 1932 3361
= 3257 3239
refl 5
law 3364
subst 1273 5 51 1932 3365
subst 3270 3253 3239 3307 3267
subst 3363 51 5 3366 3367
subst 3358 51 127 3362 3368
subst 3352 51 300 3356 3369
refl 1360
law 3371
subst 3349 1360 3239 3370 3372
subst 3255 1360 0 3348 3373
subst 3254 3239 0 3374 3303
mp 3240 3315 3375
intro 3376
dne 3377
intro 3378
= 18 1
subst 3380 619 51 1932 1932
= 1 18
= 25 17
add0 5
law 3384
subst 3383 0 1 3334 3385
refl 8
law 3387
subst 3382 8 5 3386 3388
subst 1660 8 51 3381 3389
mp 3238 3379 3390
intro 3391
mp 2184 1932 1932
mp 206 3392 3393
intro 3394
mp 2185 1932 1932
intro 3396
intro 3397
mp 2187 1932 3398
intro 3399
dne 3400
mp 2185 3395 3401
intro 3402
mp 99 1932 1932
intro 3404
intro 3405
mp 2187 1932 3406
intro 3407
dne 3408
mp 99 3403 3409
intro 3410
mp 2188 1932 1932
intro 3412
intro 3413
mp 2190 1932 3414
intro 3415
dne 3416
mp 2188 3411 3417
intro 3418
mp 2183 1932 1932
intro 3420
intro 3421
mp 2190 1932 3422
intro 3423
dne 3424
mp 2183 3419 3425
intro 3426
mp 2191 3427 1932
intro 3428
= 142 1
+ 142 127
= 3431 1
subst 3432 790 51 1932 1932
= 1 3431
= 143 142
add0 127
law 3436
subst 3435 0 17 3328 3437
refl 2544
law 3439
subst 3434 2544 127 3438 3440
subst 3430 2544 51 3433 3441
mp 3237 3429 3442
intro 3443
mp 1439 3444 3393
intro 3445
mp 2547 1932 1932
intro 3447
intro 3448
mp 2549 1932 3449
intro 3450
dne 3451
mp 2547 3446 3452
intro 3453
mp 2546 1932 1932
intro 3455
intro 3456
mp 2549 1932 3457
intro 3458
dne 3459
mp 2546 3454 3460
intro 3461
mp 2550 1932 1932
intro 3463
intro 3464
mp 2552 1932 3465
intro 3466
dne 3467
mp 2550 3462 3468
intro 3469
mp 2545 1932 1932
intro 3471
intro 3472
mp 2552 1932 3473
intro 3474
dne 3475
mp 2545 3470 3476
intro 3477
mp 2553 3478 1932
intro 3479
= 612 1
+ 612 300
= 3482 1
subst 3483 823 51 1932 1932
= 1 3482
= 2652 612
add0 300
law 3487
subst 3486 0 142 3323 3488
refl 2640
law 3490
subst 3485 2640 300 3489 3491
subst 3481 2640 51 3484 3492
mp 3236 3480 3493
intro 3494
mp 2644 3495 3393
intro 3496
mp 2645 1932 1932
intro 3498
intro 3499
mp 2647 1932 3500
intro 3501
dne 3502
mp 2645 3497 3503
intro 3504
mp 2643 1932 1932
intro 3506
intro 3507
mp 2647 1932 3508
intro 3509
dne 3510
mp 2643 3505 3511
intro 3512
mp 2648 1932 1932
intro 3514
intro 3515
mp 2650 1932 3516
intro 3517
dne 3518
mp 2648 3513 3519
intro 3520
mp 2641 1932 1932
intro 3522
intro 3523
mp 2650 1932 3524
intro 3525
dne 3526
mp 2641 3521 3527
intro 3528
mp 2651 3529 1932
intro 3530
= 264 0
imp 3532 2184
= 337 264
imp 3534 89
all 3535
imp 3536 89
s 619
+ 3538 1
= 3539 264
imp 3540 89
all 3541
imp 3542 89
* 264 1
+ 3544 619
= 3545 0
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 3543 3550
imp 3551 89
imp 3537 3552
imp 3553 89
imp 3533 3554
imp 3555 89
imp 3532 206
= 7 264
imp 3558 89
all 3559
imp 3560 89
+ 3544 5
= 3562 0
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
imp 3561 3567
imp 3568 89
imp 3537 3569
imp 3570 89
imp 3557 3571
imp 3572 89
imp 3573 206
spec 1920 264 1932
spec 3574 612 3575
= 619 1
imp 3532 3577
s 790
+ 3579 1
= 3580 264
imp 3581 89
all 3582
imp 3583 89
+ 3544 790
= 3585 5
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 3584 3590
imp 3591 89
imp 3537 3592
imp 3593 89
imp 3578 3594
imp 3595 89
subst 3596 1922 0 1932 1932
mp 3556 3576 3597
mp 2184 3531 3598
intro 3599
imp 284 1988
all 3601
all 3602
= 1993 267
imp 3604 89
all 3605
imp 3606 89
+ 272 1933
= 17 3608
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
imp 3607 3613
imp 3614 89
imp 3615 89
imp 3603 3616
imp 3617 89
imp 3618 89
imp 280 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 284 2043
all 3628
all 3629
imp 3630 968
imp 3631 89
imp 3632 89
imp 280 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 980
spec 982 1933 1932
spec 3642 619 3643
imp 611 2043
all 3645
all 3646
* 399 5
s 3648
= 2716 3649
imp 3650 89
all 3651
imp 3652 89
* 1 3649
+ 3654 1927
= 17 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3653 3660
imp 3661 89
imp 3662 89
imp 3647 3663
imp 3664 89
imp 3665 89
imp 280 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
subst 3674 1922 0 1932 1932
mp 3627 3644 3675
mp 3235 3600 3676
intro 3677
= 2716 267
imp 3679 89
all 3680
imp 3681 89
+ 272 1927
= 17 3683
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 3682 3688
imp 3689 89
imp 3690 89
imp 3630 3691
imp 3692 89
imp 3693 89
imp 280 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 284 2103
all 3703
all 3704
imp 3705 968
imp 3706 89
imp 3707 89
imp 280 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 980
spec 982 1927 1932
spec 3717 790 3718
imp 611 2103
all 3720
all 3721
= 3067 3649
imp 3723 89
all 3724
imp 3725 89
+ 3654 2081
= 17 3727
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
imp 3726 3732
imp 3733 89
imp 3734 89
imp 3722 3735
imp 3736 89
imp 3737 89
imp 280 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
subst 3746 1922 0 1932 1932
mp 3702 3719 3747
mp 3234 3678 3748
intro 3749
= 3067 267
imp 3751 89
all 3752
imp 3753 89
+ 272 2081
= 17 3755
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 3754 3760
imp 3761 89
imp 3762 89
imp 3705 3763
imp 3764 89
imp 3765 89
imp 280 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 284 2843
all 3775
all 3776
imp 3777 968
imp 3778 89
imp 3779 89
imp 280 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 980
spec 982 2081 1932
spec 3789 823 3790
imp 611 2843
all 3792
all 3793
s 1922
+ 3795 1
= 3796 3649
imp 3797 89
all 3798
imp 3799 89
+ 3654 1922
= 17 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 3800 3806
imp 3807 89
imp 3808 89
imp 3794 3809
imp 3810 89
imp 3811 89
imp 280 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
subst 3820 1922 0 1932 1932
mp 3774 3791 3821
mp 3233 3750 3822
mp 1931 1932 3823
intro 3824
mp 1924 3232 3825
intro 3826
dne 3827
intro 3828
intro 3829
intro 3830
intro 3831
intro 3832
intro 3833
intro 3834
intro 3835
intro 3836
intro 3837
intro 3838
gen 3839
gen 3840
gen 3841
gen 3842
gen 3843
gen 3844
gen 3845
gen 3846
gen 3847
gen 3848
gen 3849
gen 3850
gen 3851
gen 3852
gen 3853
intro 3854
= 0 0
imp 1272 3856
+ 70 0
= 3858 0
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 346 3863
imp 3864 89
imp 346 3865
imp 3866 89
imp 3857 3867
imp 3868 89
= 1890 0
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 840 3874
imp 3875 89
imp 593 3876
imp 3877 89
imp 1608 3878
imp 3879 89
imp 1439 206
= 1442 0
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 523 3886
imp 3887 89
imp 593 3888
imp 3889 89
imp 3881 3890
imp 3891 89
imp 3892 119
imp 3880 3893
imp 1283 1272
= 1702 0
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 1701 3900
imp 3901 89
imp 460 3902
imp 3903 89
imp 3895 3904
imp 3905 89
+ 1550 5
= 3907 0
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 1612 3912
imp 3913 89
imp 460 3914
imp 3915 89
imp 1284 3916
imp 3917 89
imp 3918 119
imp 3906 3919
all 3920
all 3894
all 3922
spec 1906 0 1932
spec 3923 5 3924
spec 3921 1 3925
spec 3894 0 3926
mp 1918 3927 1932
intro 3029
mp 3857 1932 3929
mp 346 1932 1932
* 5 0
+ 3932 0
= 3933 0
spec 3860 0 1932
* 17 0
+ 3936 0
= 3937 1
= 3937 3339
mul0 5
law 3940
refl 3933
law 3942
subst 3939 3932 0 3941 3943
subst 3938 3329 0 3338 3944
mp 3934 3935 3945
intro 3946
mp 3862 3931 3947
intro 3948
intro 3949
mp 3866 3930 3950
intro 3951
mp 3869 3928 3952
intro 3953
gen 3954
gen 3955
mp 1921 3855 3956
intro 3957
= 765 142
imp 3959 89
all 3960
imp 3961 89
imp 3962 1892
imp 3963 89
= 1702 300
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
imp 1701 3969
imp 3970 89
= 127 17
imp 1643 3966
imp 3973 89
imp 3972 89
imp 119 3975
= 662 300
imp 3977 89
all 3978
imp 3979 89
+ 1548 127
= 3981 300
imp 3982 89
imp 3980 3983
imp 3984 89
+ 663 1
= 3986 612
imp 3987 89
all 3988
imp 3989 89
* 300 17
+ 3991 142
= 3992 612
imp 3993 89
imp 3990 3994
imp 3995 89
= 7 612
imp 3997 89
all 3998
imp 3999 89
+ 1516 1
= 4001 612
imp 4002 89
imp 4000 4003
imp 4004 89
imp 3430 89
imp 37 4006
imp 4007 89
imp 4005 4008
imp 3996 4009
+ 889 1
= 4011 619
imp 4012 89
all 4013
imp 4014 89
* 612 127
+ 4016 300
= 4017 619
imp 4018 89
imp 4015 4019
imp 4020 89
= 7 619
imp 4022 89
all 4023
imp 4024 89
* 612 5
+ 4026 1
= 4027 619
imp 4028 89
imp 4025 4029
imp 4030 89
= 300 1
imp 4032 89
imp 1659 4033
imp 4034 89
imp 4031 4035
imp 4021 4036
all 4037
= 765 790
imp 4039 89
all 4040
imp 4041 89
* 619 142
+ 4043 17
= 4044 790
imp 4045 89
imp 4042 4046
imp 4047 89
= 7 790
imp 4049 89
all 4050
imp 4051 89
* 619 5
+ 4053 1
= 4054 790
imp 4055 89
imp 4052 4056
imp 4057 89
= 142 5
imp 4059 1661
imp 4060 89
imp 4058 4061
imp 4048 4062
all 4063
all 4064
= 765 823
imp 4066 89
all 4067
imp 4068 89
* 790 127
+ 4070 17
= 4071 823
imp 4072 89
imp 4069 4073
imp 4074 89
= 7 823
imp 4076 89
all 4077
imp 4078 89
* 790 5
+ 4080 1
= 4081 823
imp 4082 89
imp 4079 4083
imp 4084 89
imp 4085 1663
imp 4075 4086
all 4087
all 4088
all 4089
= 1645 1933
imp 4091 89
imp 1643 4092
imp 4093 89
= 1654 1933
imp 4095 89
imp 1653 4096
imp 4097 89
imp 4098 1663
imp 4094 4099
all 4100
all 4101
all 4102
all 4103
spec 1670 300 1932
spec 4104 142 4105
spec 4090 5 4106
spec 4065 127 4107
spec 4038 1 4108
spec 4010 17 4109
mp 3985 4110 1932
mp 3974 4111 1932
mp 3972 1932 1932
intro 4113
intro 4114
mp 3976 4112 4115
intro 4116
dne 4117
intro 4118
mp 1643 1932 1932
mp 3965 4120 1932
intro 4121
mp 3974 4119 4122
mp 3972 1932 4123
intro 4124
gen 4125
mp 3967 1932 4126
intro 4127
dne 4128
intro 4129
mp 3968 1932 1932
intro 4131
intro 4132
mp 3970 1932 4133
intro 4134
dne 4135
mp 3968 4130 4136
intro 4137
mp 1701 1932 1932
intro 4139
intro 4140
mp 3970 1932 4141
intro 4142
dne 4143
mp 1701 4138 4144
intro 4145
= 5 142
imp 1283 4147
imp 460 3971
imp 4149 89
imp 4148 4150
mp 4149 1932 1932
intro 4152
intro 4153
mp 4151 1932 4154
intro 4155
dne 4156
= 0 127
imp 4158 89
= 2 142
imp 4160 89
all 4161
imp 4162 89
spec 3023 127 3024
spec 112 127 1932
mp 4163 4164 4165
subst 206 0 127 1932 3029
mp 1283 1932 4167
intro 4168
mp 4159 4166 4169
mp 460 4157 4170
mp 3971 4146 4171
intro 4172
mp 3962 1932 1932
mp 1891 4174 1932
intro 4175
mp 3964 4173 4176
mp 37 1932 4177
intro 4178
gen 4179
mp 1893 1932 4180
intro 4181
dne 4182
intro 4183
mp 1894 1932 1932
intro 4185
intro 4186
mp 1896 1932 4187
intro 4188
dne 4189
mp 1894 4184 4190
intro 4191
mp 840 1932 1932
intro 4193
intro 4194
mp 1896 1932 4195
intro 4196
dne 4197
mp 840 4192 4198
intro 4199
mp 1898 1932 1932
intro 4201
intro 4202
mp 1900 1932 4203
intro 4204
dne 4205
= 0 17
imp 4207 89
= 2 127
imp 4209 89
all 4210
imp 4211 89
spec 3023 17 3024
spec 112 17 1932
mp 4212 4213 4214
subst 206 0 17 1932 3029
mp 1439 1932 4216
intro 4217
mp 4208 4215 4218
mp 593 4206 4219
mp 1897 4200 4220
mp 119 1932 4221
intro 4222
mp 1441 1932 1932
intro 4224
intro 4225
mp 1452 1932 4226
intro 4227
dne 4228
mp 1439 4229 1932
subst 1386 1 127 4230 3333
mp 1889 1932 1932
intro 4232
intro 4233
mp 1900 1932 4234
intro 4235
dne 4236
mp 1439 4237 1932
subst 1660 127 1 4231 4238
mp 119 1932 4239
intro 4240
mp 1746 4223 4241
intro 4242
dne 4243
intro 4244
intro 4245
gen 4246
gen 4247
gen 4248
gen 4249
mp 1907 3958 4250
intro 4251
imp 1007 1881
all 4253
imp 1883 4254
all 4255
imp 258 250
imp 979 4257
all 4258
ind 1883
= 17 51
spec 1393 17 1932
mp 1855 4262 1932
= 246 51
imp 4264 89
all 4265
imp 4266 89
spec 1413 17 1932
subst 1386 1 51 1932 3333
refl 51
law 4270
subst 980 51 1 4269 4271
subst 1880 1 51 4272 1932
mp 4267 4268 4273
mp 4261 4263 4274
intro 4275
dne 4276
intro 4277
imp 284 873
all 4279
all 4280
imp 4281 968
imp 4282 89
imp 4283 89
imp 280 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 980
spec 982 5 1932
spec 4293 1 4294
mp 979 4295 1932
mp 980 4278 4296
intro 4297
intro 4298
gen 4299
mp 4259 4260 4300
= 184 3538
imp 4302 89
all 4303
imp 4304 89
imp 4305 1027
all 4306
all 4307
s 663
* 4309 5
s 4310
= 765 4311
imp 4312 89
all 4313
imp 4314 89
* 1 4311
+ 4316 127
= 17 4317
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 4315 4322
imp 4323 89
imp 4324 89
imp 4308 4325
imp 4326 89
imp 4327 89
imp 280 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
= 765 1185
imp 4337 89
all 4338
imp 4339 89
+ 1190 127
= 17 4341
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
imp 4340 4346
imp 4347 89
imp 4348 89
imp 1183 4349
imp 4350 89
imp 4351 89
imp 280 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
* 1 142
= 5 4361
imp 4362 89
imp 4360 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4336 4368
imp 893 1115
all 4370
all 4371
imp 4372 996
imp 4373 89
imp 4374 89
imp 280 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
* 5 1933
s 4384
+ 4385 1
= 4386 306
imp 4387 89
all 4388
imp 4389 89
+ 311 4384
= 142 4391
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
imp 4390 4396
imp 4397 89
imp 299 4398
imp 1011 4399
all 4400
all 4401
imp 4402 1046
imp 4403 89
imp 4404 89
imp 280 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
* 1 300
= 5 4414
imp 4415 89
imp 4413 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4383 4421
all 4422
spec 1068 17 1932
spec 4423 5 4424
spec 4369 1 4425
mp 1007 4426 1932
= 1291 142
imp 4428 89
all 4429
imp 4430 89
* 5 142
= 1291 4432
imp 4433 89
all 4434
imp 4435 89
imp 1304 4431
mp 1304 1932 1932
mp 4431 1932 4438
intro 4439
= 2654 5
imp 4441 89
all 4442
imp 4443 89
= 2654 300
imp 4445 89
all 4446
imp 4447 89
imp 4444 4448
imp 4360 4449
spec 4450 1 1932
mp 1057 4451 1932
mp 1303 4452 1932
mp 4431 1932 4453
intro 4454
mp 1304 4440 4455
intro 4456
dne 4457
intro 4458
imp 4436 4437
imp 4437 4436
imp 4461 89
imp 4460 4462
= 265 300
imp 4464 89
all 4465
imp 4466 89
imp 1385 3320
imp 1763 4468
all 4469
imp 4470 89
imp 4467 4471
imp 4472 89
= 265 612
imp 4474 89
all 4475
imp 4476 89
= 59 619
imp 4478 89
all 4479
imp 4480 89
imp 1385 3353
imp 4481 4482
all 4483
imp 4484 89
imp 4477 4485
imp 4486 89
= 2654 69
imp 4488 89
all 4489
imp 4490 89
= 2654 17
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 4496 4444
imp 4491 4497
imp 4497 4491
imp 4499 89
imp 4498 4500
imp 4501 89
imp 4487 4502
= 265 619
imp 4504 89
all 4505
imp 4506 89
= 59 790
imp 4508 89
all 4509
imp 4510 89
= 1 619
imp 1385 4512
imp 4511 4513
all 4514
imp 4515 89
imp 4507 4516
imp 4517 89
* 619 1
= 4519 69
imp 4520 89
all 4521
imp 4522 89
= 4519 17
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
= 4519 5
imp 4529 89
all 4530
imp 4531 89
imp 4528 4532
imp 4523 4533
imp 4533 4523
imp 4535 89
imp 4534 4536
imp 4537 89
imp 4518 4538
all 4539
spec 1865 142 1932
spec 4540 1 4541
spec 4503 127 4542
mp 4473 4543 1932
mp 4460 1932 1932
intro 4545
intro 4546
mp 4463 4544 4547
intro 4548
dne 4549
mp 4436 4550 1932
mp 4437 4459 4551
intro 4552
= 1 4432
subst 1273 5 1058 1932 3365
refl 1058
law 4556
subst 4554 1058 5 4555 4557
subst 4444 5 1058 4558 1932
mp 4436 4553 4559
intro 4560
mp 1059 1932 1932
intro 4562
intro 4563
mp 1061 1932 4564
intro 4565
dne 4566
mp 1059 4561 4567
intro 4568
mp 1057 1932 1932
intro 4570
intro 4571
mp 1061 1932 4572
intro 4573
dne 4574
mp 1057 4569 4575
intro 4576
mp 1062 4577 1932
mp 4431 1932 4578
intro 4579
gen 4580
mp 1064 4427 4581
intro 4582
dne 4583
intro 4584
intro 4585
gen 4586
intro 4587
gen 4588
mp 4256 4301 4589
intro 4590
gen 4591
gen 4592
mp 1887 4252 4593
intro 4594
imp 362 258
imp 258 362
imp 4597 89
imp 4596 4598
imp 597 1818
all 4600
imp 468 980
imp 384 4602
all 4603
= 59 161
imp 4605 89
all 4606
imp 4607 89
imp 4608 384
imp 384 4608
imp 4610 89
imp 4609 4611
imp 4612 89
imp 4604 4613
all 4614
spec 1844 5 1932
spec 4615 1 4616
spec 1842 17 4617
imp 1385 3359
imp 468 4619
= 265 142
imp 4621 89
all 4622
imp 4623 89
all 4620
imp 4625 89
imp 4624 4626
mp 4625 1932 1932
intro 4628
intro 4629
mp 4627 1932 4630
intro 4631
dne 4632
spec 4620 1 4633
mp 597 4634 1932
mp 1385 4635 1932
subst 597 1 127 4636 1932
mp 1575 1932 4637
intro 4638
dne 4639
intro 4640
intro 4641
gen 4642
mp 4601 4618 4643
mp 4596 1932 1932
intro 4645
intro 4646
mp 4599 4644 4647
intro 4648
dne 4649
mp 362 4650 1932
intro 4651
intro 4652
mp 1858 1932 4653
= 1 69
* 1 17
= 70 4656
spec 66 5 1932
spec 4657 1 4658
refl 59
law 4660
subst 4655 59 64 4659 4661
= 1550 17
imp 4663 89
all 4664
imp 4665 89
= 1550 69
imp 4667 89
all 4668
imp 4669 89
imp 4666 4670
= 1291 69
imp 4672 89
all 4673
imp 4674 89
imp 1299 4675
all 4676
spec 365 17 1932
spec 4677 1 4678
spec 4671 5 4679
mp 1856 1932 1932
mp 258 4680 4681
subst 1880 64 59 4662 4682
mp 362 1932 4683
intro 4684
= 1550 163
imp 4686 89
all 4687
imp 4688 89
imp 1575 4689
spec 4677 5 4678
spec 4690 1 4691
mp 250 4692 1932
mp 362 1932 4693
intro 4694
mp 1856 4685 4695
intro 4696
dne 4697
intro 4698
mp 1859 4654 4699
intro 4700
intro 4701
gen 4702
gen 4703
gen 4704
mp 1866 4595 4705
intro 4706
imp 1787 384
imp 384 1787
imp 4709 89
imp 4708 4710
* 127 142
= 59 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 516
imp 516 4716
imp 4718 89
imp 4717 4719
imp 4720 89
imp 4604 4721
imp 4608 597
imp 597 4608
imp 4724 89
imp 4723 4725
imp 4726 89
imp 1820 4727
all 4728
spec 1832 5 1932
spec 4729 17 4730
spec 4722 1 4731
mp 1836 4732 1932
mp 4708 1932 1932
intro 4734
intro 4735
mp 4711 4733 4736
intro 4737
dne 4738
* 5 17
= 246 1058
spec 66 17 1932
spec 4741 5 4742
subst 254 69 4740 4743 1932
mp 1787 4739 4744
intro 4745
mp 1837 1932 4746
= 1 449
refl 69
law 4749
subst 4748 69 4740 4743 4750
= 70 127
imp 4752 89
all 4753
imp 4754 89
= 70 163
imp 4756 89
all 4757
imp 4758 89
imp 4755 4759
spec 365 1 1932
spec 364 5 4761
spec 4760 17 4762
mp 384 4763 1932
subst 254 4740 69 4751 4764
intro 4765
mp 1838 4747 4766
intro 4767
intro 4768
gen 4769
gen 4770
gen 4771
mp 1845 4707 4772
intro 4773
* 17 51
spec 53 17 1932
= 59 163
imp 4777 89
all 4778
imp 4779 89
imp 516 1412
imp 384 4781
all 4782
imp 4783 89
imp 1805 4784
imp 4785 89
imp 4786 89
imp 97 4787
imp 4788 89
= 55 127
imp 4790 89
all 4791
imp 4792 89
imp 597 1412
imp 516 4794
all 4795
imp 4796 89
imp 4793 4797
imp 4798 89
imp 4799 89
imp 1805 4800
imp 4801 89
= 59 1644
imp 4803 89
all 4804
imp 4805 89
* 142 51
= 59 4807
imp 4808 89
all 4809
imp 4810 89
imp 4806 4811
imp 4608 4812
imp 4802 4813
= 55 142
imp 4815 89
all 4816
imp 4817 89
imp 468 1412
imp 597 4819
all 4820
imp 4821 89
imp 4818 4822
imp 4823 89
imp 4824 89
imp 4793 4825
imp 4826 89
= 59 4775
imp 4828 89
all 4829
imp 4830 89
imp 1782 4831
imp 1787 4832
imp 4827 4833
all 4834
imp 1763 597
imp 468 4836
all 4837
imp 4838 89
imp 1755 4839
imp 4840 89
imp 4841 89
imp 1759 4842
imp 4843 89
imp 1777 1787
imp 1782 4845
imp 4844 4846
all 4847
all 4848
spec 1794 1 1932
spec 1793 5 4850
spec 4849 51 4851
spec 4835 17 4852
spec 4814 1 4853
spec 1816 1 1932
spec 1815 5 4855
mp 1820 4856 1932
mp 4789 4854 4857
= 4656 70
spec 4778 17 1932
= 1 163
spec 4741 1 4742
refl 70
law 4863
subst 4861 70 4656 4862 4864
mp 4859 4860 4865
intro 4866
mp 4780 4858 4867
mp 1824 4868 1932
subst 254 4775 17 4776 4869
intro 4870
mp 1825 1932 4871
= 70 142
imp 4873 89
all 4874
imp 4875 89
= 70 1548
imp 4877 89
all 4878
imp 4879 89
imp 4876 4880
spec 364 17 4761
spec 4881 5 4882
mp 516 4883 1932
intro 4884
mp 1826 4872 4885
intro 4886
intro 4887
gen 4888
gen 4889
gen 4890
mp 1833 4774 4891
intro 4892
spec 97 5 1932
mp 1805 1932 4894
spec 97 1 1932
mp 97 1932 4896
spec 1797 1 1932
spec 1796 51 4898
spec 4600 1 1932
mp 516 4900 1932
mp 384 4901 1932
mp 980 4899 4902
intro 4903
intro 4904
gen 4905
mp 1808 4897 4906
intro 4907
mp 1811 4895 4908
intro 4909
intro 4910
gen 4911
gen 4912
mp 1817 4893 4913
intro 4914
spec 92 5 1932
subst 258 5 1 1932 4916
intro 4917
gen 4918
gen 4919
mp 1798 4915 4920
intro 4921
imp 1272 89
* 127 612
= 59 4924
imp 4925 89
all 4926
imp 4927 89
= 59 897
imp 4929 89
all 4930
imp 4931 89
* 142 619
= 59 4933
imp 4934 89
all 4935
imp 4936 89
* 142 612
= 59 4938
imp 4939 89
all 4940
imp 4941 89
imp 4942 384
imp 4937 4943
all 4944
imp 4945 89
imp 4932 4946
imp 4947 89
imp 4948 89
imp 4928 4949
imp 4950 89
imp 4951 89
all 4952
* 300 790
= 59 4954
imp 4955 89
all 4956
imp 4957 89
imp 4958 1477
all 4959
imp 4960 89
imp 384 4961
imp 4962 89
imp 4963 89
imp 4937 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
* 5 127
spec 1735 4432 1932
spec 4969 4970 4971
= 70 4712
imp 4973 89
all 4974
imp 4975 89
= 246 897
imp 4977 89
all 4978
imp 4979 89
= 246 4924
imp 4981 89
all 4982
imp 4983 89
mp 4948 1932 1932
intro 4985
intro 4986
mp 4950 1932 4987
intro 4988
dne 4989
mp 4945 1932 1932
intro 4991
intro 4992
mp 4947 4990 4993
intro 4994
dne 4995
spec 4944 17 4996
= 1773 1773
spec 4982 300 1932
refl 1773
law 5000
mp 4998 4999 5001
intro 5002
mp 4984 4997 5003
= 1778 1778
spec 4978 142 1932
refl 1778
law 5007
mp 5005 5006 5008
intro 5009
mp 4980 5004 5010
* 142 300
= 246 5012
imp 5013 89
all 5014
imp 5015 89
= 70 5012
imp 5017 89
all 5018
imp 5019 89
imp 258 1880
imp 1575 5021
imp 254 1303
imp 1299 5023
all 5024
spec 262 17 1932
spec 5025 5 5026
spec 5022 4712 5027
= 246 4938
imp 5029 89
all 5030
imp 5031 89
= 246 4933
imp 5033 89
all 5034
imp 5035 89
* 300 619
= 59 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 516
imp 4958 5042
= 70 4938
imp 5044 89
all 5045
imp 5046 89
all 5043
imp 5048 89
imp 5047 5049
= 70 4933
imp 5051 89
all 5052
imp 5053 89
imp 5050 89
imp 5055 89
imp 5054 5056
mp 5055 1932 1932
intro 5058
intro 5059
mp 5057 1932 5060
intro 5061
dne 5062
mp 5048 1932 1932
intro 5064
intro 5065
mp 5050 5063 5066
intro 5067
dne 5068
spec 5043 17 5069
mp 5036 5070 1932
mp 5032 5071 1932
mp 250 5028 5072
* 300 612
= 59 5074
imp 5075 89
all 5076
imp 5077 89
* 3991 1
= 5079 1516
imp 5080 89
all 5081
imp 5082 89
imp 254 5083
* 612 17
* 5085 1
= 5086 4026
imp 5087 89
all 5088
imp 5089 89
imp 254 5090
all 5091
spec 1744 127 1932
spec 5092 1 5093
spec 5084 142 5094
imp 4481 1763
imp 4511 5096
= 1291 612
imp 5098 89
all 5099
imp 5100 89
all 5097
imp 5102 89
imp 5101 5103
= 1291 619
imp 5105 89
all 5106
imp 5107 89
imp 5104 89
imp 5109 89
imp 5108 5110
mp 5109 1932 1932
intro 5112
intro 5113
mp 5111 1932 5114
intro 5115
dne 5116
mp 5102 1932 1932
intro 5118
intro 5119
mp 5104 5117 5120
intro 5121
dne 5122
spec 5097 1 5123
* 1548 1
= 5125 4933
imp 5126 89
all 5127
imp 5128 89
imp 1283 89
imp 2644 89
imp 5083 254
imp 5131 5132
= 300 0
imp 5134 89
imp 5090 254
imp 5135 5136
all 5137
spec 1750 127 1932
spec 5138 1 5139
spec 5133 612 5140
mp 5130 5141 1932
= 1 1548
refl 246
law 5144
subst 5143 246 5 1932 5145
mp 5054 1932 1932
intro 5147
intro 5148
mp 5057 1932 5149
intro 5150
dne 5151
subst 4958 5 246 5146 5152
mp 5129 5142 5153
mp 4481 5124 5154
= 5125 4938
imp 5156 89
all 5157
imp 5158 89
spec 5133 300 5140
mp 5130 5160 1932
mp 5047 1932 1932
intro 5162
intro 5163
mp 5050 5063 5164
intro 5165
dne 5166
subst 5041 5 246 5146 5167
mp 5159 5161 5168
mp 1763 5155 5169
mp 468 5095 5170
subst 5078 246 5 1932 5171
mp 5020 5073 5172
mp 5016 1932 5173
intro 5174
gen 5175
mp 257 5011 5176
intro 5177
dne 5178
mp 4976 1932 5179
intro 5180
gen 5181
mp 4953 4972 5182
intro 5183
dne 5184
mp 1787 1932 5185
intro 5186
= 1 1783
= 1058 0
subst 1273 5 0 1932 3365
spec 49 17 1932
subst 5189 0 5 5190 5191
refl 4740
law 5193
subst 5188 4740 0 5192 5194
spec 102 1 1932
subst 254 0 4740 5195 5196
mp 1787 1932 5197
intro 5198
mp 4923 5187 5199
intro 5200
dne 5201
intro 5202
intro 5203
intro 5204
gen 5205
gen 5206
gen 5207
gen 5208
gen 5209
mp 1795 4922 5210
intro 5211
spec 248 1 1932
= 142 208
imp 5214 89
all 5215
spec 213 127 1932
mp 5130 5217 1932
= 163 17
* 163 208
= 5220 235
* 161 208
* 127 208
= 5222 5223
= 161 127
imp 5224 5225
* 1138 208
= 5227 236
= 1138 5
imp 5228 5229
all 5230
spec 244 163 1932
spec 5231 17 5232
spec 5226 1 5233
* 161 1
= 5235 246
* 161 300
= 5237 1
* 1644 5
* 2642 17
= 5240 1
= 1291 4414
spec 66 142 1932
spec 5242 17 5243
subst 5241 161 1778 5244 1932
* 5 4712
= 1 5240
* 4712 5
* 5012 17
= 5249 1
* 127 4432
* 142 1773
= 5252 1
* 4970 142
* 1778 1
* 17 1550
= 5255 5256
* 163 1
* 127 59
= 5258 5259
all 5260
spec 86 5 1932
spec 5261 127 5262
spec 5257 142 5263
* 163 142
= 5237 4414
= 1550 4361
spec 66 127 1932
spec 5267 5 5268
refl 5265
law 5270
subst 5266 163 4970 5269 5271
= 1 5237
* 142 70
= 5235 5274
* 1516 1
* 300 59
= 5276 5277
all 5278
spec 86 127 1932
spec 5279 5 5280
spec 5275 142 5281
subst 5273 5265 5251 5282 5271
subst 5253 5265 5254 5272 5283
subst 5253 5254 5246 5264 5284
* 127 1548
* 142 3991
= 5287 1550
spec 5242 5 5243
refl 5286
law 5290
subst 5288 1548 4432 5289 5291
* 5012 1
* 142 1291
= 5293 5294
spec 5279 142 5280
spec 5295 5 5296
subst 5250 5286 5251 5292 5297
subst 5250 5251 5246 5285 5298
= 5240 4656
spec 5242 127 5243
refl 5239
law 5302
subst 5300 1644 4712 5301 5303
subst 5241 5248 5246 5299 5304
subst 5247 5239 5246 5305 5303
subst 5238 5254 5246 5264 5272
subst 5238 5246 5239 5306 5307
subst 5238 5239 1778 5245 5308
subst 5236 142 208 1932 5309
mp 5221 5234 5310
mp 5219 1932 5311
intro 5312
gen 5313
mp 5216 5218 5314
intro 5315
dne 5316
mp 251 5213 5317
intro 5318
mp 250 1932 5319
intro 5320
gen 5321
mp 1740 1932 5322
intro 5323
dne 5324
intro 5325
intro 5326
gen 5327
gen 5328
gen 5329
mp 1751 5212 5330
intro 5331
* 1644 1
= 5333 161
imp 5334 89
all 5335
imp 5336 89
spec 5335 1 1932
= 5239 1
* 127 70
* 142 163
= 5341 1550
refl 5340
law 5343
subst 5342 70 5 1932 5344
* 1 1783
= 1 5341
= 5341 1
* 127 4656
* 142 4970
= 5350 1
* 1 449
* 5 1644
= 5353 59
spec 5267 17 5268
refl 5352
law 5356
subst 5354 449 1783 5355 5357
* 1058 17
* 4432 1
* 5 1550
= 5360 5361
spec 86 1 1932
spec 85 127 5363
spec 5362 17 5364
* 246 17
* 1548 127
= 5367 1058
spec 5267 1 5268
refl 5366
law 5370
subst 5368 246 1058 5369 5371
= 1 5367
* 142 59
= 5125 5374
spec 5279 1 5280
spec 5375 17 5376
subst 5373 5366 5349 5377 5371
subst 5351 5366 5359 5372 5378
subst 5351 5359 5352 5365 5379
subst 5351 5352 5346 5358 5380
subst 5342 70 4656 4862 5344
subst 5348 5349 5346 5381 5382
subst 5347 5340 5346 5383 5344
* 1783 1
= 5248 1
* 17 1058
= 5251 1
* 4656 127
* 4970 1
* 5 246
= 5390 5391
spec 85 17 5363
spec 5392 127 5393
* 70 127
= 5265 4361
refl 5395
law 5397
subst 5396 70 4656 4862 5398
= 1 5265
all 5375
spec 86 17 1932
spec 5401 1 5402
spec 5260 127 5403
subst 5400 5395 5387 5404 5398
subst 5388 5395 5389 5399 5405
subst 5388 5389 5346 5394 5406
* 17 246
= 5286 246
refl 5408
law 5410
subst 5409 246 1058 5369 5411
* 4712 1
* 127 1550
= 5413 5414
spec 5401 127 5402
spec 5415 1 5416
subst 5386 5408 5387 5412 5417
subst 5386 5387 5346 5407 5418
= 5239 64
refl 1737
law 5421
subst 5420 449 1783 5355 5422
subst 5339 5385 5346 5419 5423
subst 5339 5346 5340 5384 5424
subst 5339 5340 163 5345 5425
mp 1738 5338 5426
intro 5427
mp 5337 1932 5428
intro 5429
gen 5430
mp 253 1932 5431
intro 5432
dne 5433
intro 5434
gen 5435
gen 5436
gen 5437
mp 1745 5332 5438
intro 5439
imp 3383 89
all 5441
imp 5442 89
= 128 127
imp 5444 89
all 5445
imp 5446 89
imp 468 1477
all 5448
imp 5449 89
imp 384 5450
imp 5451 89
imp 5452 89
imp 597 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5447 5458
= 25 142
imp 5460 89
all 5461
imp 5462 89
imp 5463 1730
all 5464
spec 1733 5 1932
spec 5465 5 5466
spec 5459 1 5467
spec 107 5 1932
mp 5443 5468 5469
gen 5470
gen 5471
mp 1736 5440 5472
intro 5473
= 25 399
imp 5475 89
all 5476
imp 5477 89
imp 5478 1730
all 5479
all 5480
imp 1733 5481
all 5482
= 25 0
imp 5484 89
all 5485
imp 5486 89
imp 5487 1730
all 5488
all 5489
ind 1733
imp 516 1415
all 5492
imp 5493 89
imp 92 5494
imp 5495 89
imp 5496 89
imp 384 5497
imp 5498 89
spec 1728 1 1932
= 70 17
imp 5501 89
all 5502
imp 5503 89
imp 516 516
imp 384 5505
all 5506
imp 5507 89
imp 5504 5508
imp 5509 89
imp 5510 89
imp 254 5511
imp 5512 89
spec 1317 5 1932
mp 5487 5514 1932
subst 1273 5 0 5515 3365
spec 1423 1 1932
subst 5513 0 5 5516 5517
mp 5499 5500 5518
intro 5519
intro 5520
gen 5521
gen 5522
mp 5490 5491 5523
imp 1439 1386
= 1442 17
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
imp 523 5530
imp 5531 89
imp 593 5532
imp 5533 89
imp 5525 5534
imp 5535 89
imp 5536 89
all 5537
spec 1475 1 1932
spec 1474 5 5539
imp 1721 89
all 5541
imp 5542 89
imp 1601 89
all 5544
= 25 300
imp 5546 89
all 5547
imp 5548 89
imp 5549 1730
= 25 612
imp 5551 89
all 5552
imp 5553 89
imp 5554 1730
all 5555
spec 5556 1 1932
spec 5550 17 5557
= 7 661
imp 5559 89
all 5560
imp 5561 89
spec 368 1 1932
spec 367 127 5563
= 128 661
imp 5565 89
all 5566
imp 5567 89
imp 735 201
imp 1701 5569
= 765 17
imp 5571 89
all 5572
imp 5573 89
= 765 5
imp 5575 89
all 5576
imp 5577 89
imp 123 5578
imp 5574 5579
all 5580
spec 140 208 1932
spec 5581 17 5582
spec 5570 399 5583
mp 5533 1932 1932
intro 5585
intro 5586
mp 5535 1932 5587
intro 5588
dne 5589
mp 593 5590 4219
mp 523 1932 1932
intro 5592
intro 5593
mp 5531 5591 5594
intro 5595
dne 5596
mp 523 5584 5597
mp 5568 5598 1932
mp 5562 5564 5599
mp 464 5558 5600
imp 1763 1585
all 5602
imp 5603 89
imp 597 5604
imp 5605 89
imp 5606 89
imp 468 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
spec 5610 1 1932
= 17 127
imp 2644 5614
= 337 300
imp 5616 89
all 5617
imp 5618 89
+ 1291 127
= 5620 142
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 1643 5625
imp 5626 89
imp 5619 5627
imp 5628 89
imp 5615 5629
imp 5630 89
imp 1763 384
imp 597 5632
all 5633
imp 5634 89
imp 468 5635
imp 5636 89
imp 5637 89
imp 516 5638
imp 5639 89
imp 5640 5609
imp 5631 5641
imp 5134 4147
= 337 612
imp 5644 89
all 5645
imp 5646 89
+ 2654 17
= 5648 300
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 783 5653
imp 5654 89
imp 5647 5655
imp 5656 89
imp 5643 5657
imp 5658 89
imp 4481 384
imp 516 5660
all 5661
imp 5662 89
imp 1763 5663
imp 5664 89
imp 5665 89
imp 384 5666
imp 5667 89
imp 4481 5632
all 5669
imp 5670 89
imp 468 5671
imp 5672 89
imp 5673 89
imp 1763 5674
imp 5675 89
imp 5668 5676
imp 5659 5677
all 5678
imp 2184 1268
= 337 619
imp 5681 89
all 5682
imp 5683 89
+ 4519 17
= 5685 127
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 1011 5690
imp 5691 89
imp 5684 5692
imp 5693 89
imp 5680 5694
imp 5695 89
imp 4511 384
imp 516 5697
all 5698
imp 5699 89
imp 4481 5700
imp 5701 89
imp 5702 89
imp 384 5703
imp 5704 89
imp 4511 1486
all 5706
imp 5707 89
imp 516 5708
imp 5709 89
imp 5710 89
imp 4481 5711
imp 5712 89
imp 5705 5713
imp 5696 5714
all 5715
all 5716
spec 1726 127 1932
spec 5717 17 5718
spec 5679 5 5719
spec 5642 1 5720
mp 1713 5721 1932
mp 1601 5722 1932
mp 1721 5613 5723
intro 5724
mp 5612 1932 5725
intro 5726
gen 5727
mp 5545 5601 5728
intro 5729
dne 5730
mp 5543 1932 5731
intro 5732
gen 5733
mp 5538 5540 5734
intro 5735
dne 5736
mp 1730 1932 5737
intro 5738
subst 5513 0 5 5190 5517
mp 5499 5500 5740
intro 5741
mp 1730 1932 5742
intro 5743
mp 4923 5739 5744
intro 5745
dne 5746
intro 5747
gen 5748
gen 5749
intro 5750
gen 5751
mp 5483 5524 5752
mp 1734 5474 5753
intro 5754
imp 468 5632
all 5756
imp 5757 89
imp 468 5758
imp 5759 89
imp 5760 89
imp 597 5761
imp 5762 89
imp 5763 5609
imp 1763 1477
all 5765
imp 5766 89
imp 384 5767
imp 5768 89
imp 5769 89
imp 468 5770
imp 5771 89
imp 516 5632
all 5773
imp 5774 89
imp 468 5775
imp 5776 89
imp 5777 89
imp 384 5778
imp 5779 89
imp 5772 5780
all 5781
spec 1497 17 1932
spec 5782 127 5783
spec 5764 1 5784
+ 142 1291
= 1526 5786
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
+ 142 4026
+ 300 2654
= 5794 5795
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5640 5763
imp 5802 5803
+ 300 4053
+ 127 4519
= 5805 5806
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 468 5660
all 5814
imp 5815 89
imp 1763 5816
imp 5817 89
imp 5818 89
imp 597 5819
imp 5820 89
imp 5821 5668
imp 5813 5822
all 5823
+ 142 4080
* 790 1
+ 127 5826
= 5825 5827
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 597 5697
all 5835
imp 5836 89
imp 4481 5837
imp 5838 89
imp 5839 89
imp 516 5840
imp 5841 89
imp 5842 5705
imp 5834 5843
all 5844
all 5845
spec 1606 127 1932
spec 5846 5 5847
spec 5824 17 5848
spec 5804 1 5849
imp 2644 1440
+ 1291 5
= 5852 142
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 1653 5857
imp 5858 89
imp 5619 5859
imp 5860 89
imp 5851 5861
imp 5862 89
+ 17 4026
= 5864 5795
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5863 5871
imp 1272 3359
= 1460 300
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
imp 479 5878
imp 5879 89
imp 346 5880
imp 5881 89
imp 5873 5882
imp 5883 89
+ 612 246
= 1504 5885
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5884 5892
all 5893
spec 1695 17 1932
spec 5894 127 5895
spec 5872 5 5896
mp 1713 5897 1932
mp 5793 5850 5898
mp 1601 5899 1932
mp 1593 5785 5900
intro 5901
intro 5902
gen 5903
gen 5904
gen 5905
gen 5906
mp 1727 5755 5907
intro 5908
+ 163 1
= 5910 142
imp 5911 89
imp 1612 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 593 5917
imp 5918 89
imp 3881 5919
imp 5920 89
imp 5921 89
all 5922
= 1425 300
imp 5924 89
imp 523 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 346 5930
imp 5931 89
imp 1630 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
spec 1638 17 1932
spec 5937 5 5938
+ 300 1550
= 1549 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
spec 5945 1 1932
+ 5 70
+ 127 3936
= 5949 5950
spec 1687 0 1932
= 1504 1
+ 163 17
= 5954 1
* 127 0
+ 142 5956
= 1 5957
= 5957 1
+ 127 0
= 5957 143
mul0 17
law 5962
refl 5950
law 5964
subst 5961 3936 0 5963 5965
subst 5959 5960 127 3437 5966
subst 5958 5950 127 5967 5965
= 162 300
imp 5969 89
imp 1653 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 460 5975
imp 5976 89
imp 3895 5977
imp 5978 89
imp 1283 3359
= 3907 300
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
imp 1612 5985
imp 5986 89
imp 460 5987
imp 5988 89
imp 5980 5989
imp 5990 89
imp 5991 5911
imp 5979 5992
imp 2644 1272
+ 3991 1
= 5995 612
imp 5996 89
imp 4000 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 5619 6002
imp 6003 89
imp 5994 6004
imp 6005 89
imp 2644 3320
= 5852 612
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 1653 6012
imp 6013 89
imp 5619 6014
imp 6015 89
imp 6007 6016
imp 6017 89
imp 6018 1655
imp 6006 6019
all 6020
= 1613 619
imp 6022 89
imp 1612 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 593 6028
imp 6029 89
imp 1608 6030
imp 6031 89
imp 1439 3353
= 1442 619
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 523 6038
imp 6039 89
imp 593 6040
imp 6041 89
imp 6033 6042
imp 6043 89
= 1425 612
imp 6044 6045
imp 6032 6046
all 6047
all 6048
spec 1683 127 1932
spec 6049 17 6050
spec 6021 1 6051
spec 5993 5 6052
mp 5921 6053 1932
mp 1901 6054 1932
subst 5955 127 5950 5968 6055
+ 4656 5
= 1 5954
= 5954 42
refl 1460
law 6060
subst 6059 70 4656 4862 6061
subst 6058 1460 6057 6062 6061
+ 5 4656
= 25 42
spec 15 5 1932
spec 6065 4656 6066
= 1504 25
refl 5949
law 6069
subst 6068 70 4656 4862 6070
subst 5953 6064 6057 6067 6071
subst 5953 6057 1460 6063 6072
subst 5953 1460 5950 6056 6073
mp 5951 5952 6074
intro 6075
mp 1689 5948 6076
intro 6077
mp 5947 1932 6078
intro 6079
gen 6080
mp 5923 5939 6081
intro 6082
dne 6083
intro 6084
gen 6085
gen 6086
gen 6087
mp 1696 5909 6088
intro 6089
imp 1283 1439
+ 1644 1
= 6092 300
imp 6093 89
imp 1653 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 460 6099
imp 6100 89
imp 6091 6101
imp 6102 89
imp 5991 1617
imp 6103 6104
imp 460 6105
imp 6018 1658
imp 6006 6107
imp 5619 6108
all 6109
imp 6045 89
imp 523 6111
imp 6112 89
imp 6044 6113
imp 6032 6114
imp 593 6115
all 6116
all 6117
spec 1677 127 1932
spec 6118 17 6119
spec 6110 5 6120
spec 6106 1 6121
mp 593 6122 4219
mp 1624 6123 1932
mp 1453 6124 1932
mp 1426 1932 1932
intro 6126
intro 6127
mp 1428 6125 6128
intro 6129
dne 6130
mp 1426 1932 6131
intro 6132
= 545 1
spec 3 1 1932
= 545 13
= 449 1
* 0 5
spec 49 5 1932
= 449 4656
subst 6140 17 0 1932 4750
subst 6137 6138 0 6139 6141
refl 1425
law 6143
subst 6136 69 0 6142 6144
subst 6134 2 1 6135 6145
subst 6134 1 127 4230 6146
mp 1426 1932 6147
intro 6148
mp 1746 6133 6149
intro 6150
dne 6151
intro 6152
intro 6153
gen 6154
gen 6155
gen 6156
gen 6157
mp 1684 6090 6158
intro 6159
mp 1621 1932 1932
intro 6161
intro 6162
mp 1623 1932 6163
intro 6164
dne 6165
mp 593 6166 1932
= 545 142
imp 6168 89
imp 1701 6169
imp 6170 89
+ 2642 1
= 6172 612
imp 6173 89
imp 4000 6174
imp 6175 89
= 127 1
imp 1268 89
imp 6177 6178
+ 1644 5
= 6180 300
imp 6181 89
imp 611 6182
imp 6183 89
= 765 612
imp 6185 89
all 6186
imp 6187 89
+ 2642 17
= 6189 612
imp 6190 89
imp 6188 6191
imp 6192 89
imp 4005 4061
imp 6193 6194
= 662 619
imp 6196 89
all 6197
imp 6198 89
* 612 300
+ 6200 127
= 6201 619
imp 6202 89
imp 6199 6203
imp 6204 89
= 300 5
imp 6177 89
imp 6206 6207
imp 6208 89
imp 4031 6209
imp 6205 6210
all 6211
* 619 612
+ 6213 17
= 6214 790
imp 6215 89
imp 4042 6216
imp 6217 89
= 612 5
imp 6219 1661
imp 6220 89
imp 4058 6221
imp 6218 6222
all 6223
all 6224
spec 4090 127 4106
spec 6225 5 6226
spec 6212 1 6227
spec 6195 17 6228
mp 6184 6229 1932
mp 3974 6230 1932
mp 1268 1932 1932
intro 6232
intro 6233
mp 6179 6231 6234
intro 6235
dne 6236
subst 6176 5 17 6237 1932
intro 6238
mp 3974 6239 4122
mp 1649 1932 6240
intro 6241
gen 6242
mp 3967 1932 6243
intro 6244
dne 6245
intro 6246
mp 3968 6247 4136
intro 6248
mp 1701 6249 4144
intro 6250
mp 460 4157 1932
mp 3971 6251 6252
intro 6253
mp 1614 1932 1932
intro 6255
intro 6256
mp 1616 1932 6257
intro 6258
dne 6259
mp 1614 6254 6260
intro 6261
mp 1612 1932 1932
intro 6263
intro 6264
mp 1616 1932 6265
intro 6266
dne 6267
mp 1612 6262 6268
intro 6269
mp 1617 6270 1932
mp 6171 1932 6271
intro 6272
gen 6273
mp 1619 6167 6274
intro 6275
dne 6276
intro 6277
intro 6278
intro 6279
gen 6280
gen 6281
gen 6282
gen 6283
mp 1678 6160 6284
intro 6285
= 300 208
imp 6287 89
all 6288
spec 438 142 1932
= 337 399
imp 6291 89
all 6292
imp 6293 89
= 337 661
imp 6295 89
all 6296
imp 6297 89
= 662 5
imp 6299 89
all 6300
imp 6301 89
imp 6302 350
imp 6298 6303
imp 123 350
imp 346 6305
all 6306
spec 140 51 1932
spec 6307 183 6308
spec 6304 142 6309
imp 112 341
spec 190 0 1932
spec 6311 17 6312
mp 4212 6313 4214
mp 6294 6310 6314
intro 4120
intro 6316
mp 1648 1932 6317
intro 6318
dne 6319
mp 1643 6315 6320
mp 5619 6290 6321
= 142 17
imp 1659 89
imp 6323 6324
imp 6325 89
= 662 6
imp 6327 89
all 6328
imp 6329 89
* 208 142
+ 6331 127
= 6332 612
imp 6333 89
imp 6330 6334
imp 6335 89
* 208 17
+ 6337 5
= 6338 612
imp 6339 89
imp 188 6340
imp 6341 89
= 128 300
imp 6343 89
all 6344
imp 6345 89
+ 300 1
= 6347 127
imp 6348 89
all 6349
imp 6350 89
= 2652 5
imp 6352 89
all 6353
imp 6354 89
imp 1350 89
all 6356
imp 6357 89
imp 6358 4032
imp 6355 6359
spec 229 142 1932
spec 6360 17 6361
= 765 183
imp 6363 89
all 6364
imp 6365 89
* 6 127
+ 6367 17
= 6368 619
+ 58 142
= 6370 619
imp 6371 464
imp 6369 6372
imp 6366 6373
= 662 399
imp 6375 89
all 6376
imp 6377 89
* 183 5
+ 6379 127
= 6380 790
* 183 1
+ 6382 300
= 6383 790
imp 6384 219
imp 6381 6385
imp 6378 6386
all 6387
= 3986 661
imp 6389 89
all 6390
imp 6391 89
+ 3648 142
= 6393 823
= 687 823
imp 6395 219
imp 6394 6396
imp 6392 6397
all 6398
all 6399
= 669 1933
= 672 1933
imp 6402 219
imp 6401 6403
imp 667 6404
all 6405
all 6406
all 6407
= 669 1927
= 672 1927
imp 6410 219
imp 6409 6411
imp 667 6412
all 6413
all 6414
all 6415
all 6416
spec 681 612 1932
spec 6417 1 6418
spec 6408 5 6419
spec 6400 127 6420
spec 6388 17 6421
spec 6374 142 6422
mp 188 6423 1932
mp 6339 6424 1932
mp 6333 6425 1932
mp 6351 6362 6426
= 3986 183
imp 6428 89
all 6429
imp 6430 89
* 6 300
+ 6432 142
= 6433 619
+ 58 17
= 6435 619
imp 6436 6358
imp 6434 6437
imp 6431 6438
= 4011 399
imp 6440 89
all 6441
imp 6442 89
+ 6379 300
= 6444 790
+ 6382 127
= 6446 790
imp 6447 219
imp 6445 6448
imp 6443 6449
all 6450
= 3539 661
imp 6452 89
all 6453
imp 6454 89
+ 3648 612
= 6456 823
imp 6457 6396
imp 6455 6458
all 6459
all 6460
spec 6408 127 6419
spec 6461 5 6462
spec 6451 142 6463
spec 6439 17 6464
mp 6330 6465 1932
mp 6333 6466 1932
mp 6339 6467 1932
mp 6346 6427 6468
mp 6323 1932 6469
+ 6331 5
= 6332 6471
= 3350 42
imp 6473 6323
+ 1 300
= 6475 13
imp 6476 6206
all 6477
spec 46 127 1932
spec 6478 5 6479
spec 6474 6331 6480
= 6433 1
= 6368 6435
subst 3320 142 17 6469 3322
refl 6338
law 6485
subst 6483 17 142 6484 6486
= 1 6368
subst 6488 6338 612 1932 6486
subst 3577 6338 6471 6487 6489
subst 6482 612 6471 6490 1932
mp 6472 6481 6491
mp 1659 6470 6492
intro 6493
intro 6494
mp 6339 1932 1932
intro 6496
intro 6497
mp 6341 1932 6498
intro 6499
dne 6500
mp 6339 6495 6501
intro 6502
mp 188 1932 1932
intro 6504
intro 6505
mp 6341 1932 6506
intro 6507
dne 6508
mp 188 6503 6509
intro 6510
+ 1058 17
= 6512 619
imp 6513 89
imp 5578 6514
imp 6515 89
subst 6516 300 208 1932 1932
mp 6342 6511 6517
intro 6518
mp 6333 1932 1932
intro 6520
intro 6521
mp 6335 1932 6522
intro 6523
dne 6524
mp 6333 6519 6525
intro 6526
mp 6330 1932 1932
intro 6528
intro 6529
mp 6335 1932 6530
intro 6531
dne 6532
mp 6330 6527 6533
intro 6534
= 3986 5
imp 6536 89
all 6537
imp 6538 89
+ 4414 142
= 6540 619
imp 6541 89
imp 6539 6542
imp 6543 89
subst 6544 300 208 1932 1932
mp 6336 6535 6545
mp 6326 1932 6546
intro 6547
gen 6548
mp 6289 6322 6549
intro 6550
dne 6551
intro 6552
intro 6553
gen 6554
gen 6555
gen 6556
gen 6557
gen 6558
gen 6559
mp 1671 6286 6560
intro 6561
= 1425 142
imp 6563 89
imp 523 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 350 6572
spec 1437 5 1932
spec 6573 1 6574
spec 3023 1 3024
spec 112 1 1932
mp 112 6576 6577
subst 206 0 1 1932 3029
mp 206 1932 6579
intro 6580
mp 3021 6578 6581
mp 350 6575 6582
imp 5923 89
imp 1658 89
all 6585
imp 6586 89
imp 460 6587
imp 6588 89
imp 1284 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
spec 6592 5 1932
imp 1617 6103
imp 1658 6006
all 6597
imp 6113 6032
all 6599
all 6600
spec 1628 127 1932
spec 6601 17 6602
spec 6598 5 6603
spec 6596 1 6604
mp 1429 6605 1932
mp 1624 6595 6606
intro 6607
mp 6594 1932 6608
intro 6609
gen 6610
mp 1431 1932 6611
intro 6612
dne 6613
mp 6584 1932 6614
intro 6615
gen 6616
mp 1434 6583 6617
intro 6618
dne 6619
mp 1637 1932 6620
intro 6621
imp 206 3856
+ 3932 1
= 6624 17
imp 6625 89
imp 479 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 350 6631
imp 6632 89
imp 6623 6633
imp 6634 89
spec 1635 0 1932
mp 6623 1932 3929
spec 3245 1 3246
mp 350 6638 1932
mp 3020 6639 3334
intro 6640
dne 6641
intro 6642
mp 6632 6637 6643
intro 6644
mp 6635 6636 6645
intro 6646
mp 1637 1932 6647
intro 6648
mp 207 6622 6649
intro 6650
dne 6651
gen 6652
gen 6653
mp 1639 6562 6654
intro 6655
spec 3245 17 3246
= 337 183
imp 6658 89
all 6659
imp 6660 89
imp 201 350
imp 6661 6662
spec 6307 208 6308
spec 6663 17 6664
spec 6311 1 6312
mp 112 6666 6577
mp 341 6665 6667
mp 1428 1932 5594
intro 6669
dne 6670
mp 523 6668 6671
mp 593 6657 6672
mp 4207 6673 3328
intro 6674
dne 6675
intro 6676
mp 1608 1932 6677
spec 1618 1 1932
mp 1429 6679 1932
intro 6680
intro 6681
mp 1621 6678 6682
intro 6683
intro 6684
gen 6685
gen 6686
gen 6687
gen 6688
mp 1629 6656 6689
intro 6690
+ 127 69
+ 0 70
= 6692 6693
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
spec 1514 1 1932
spec 1513 5 6701
+ 142 69
= 6703 6693
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
+ 142 70
= 6692 6711
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
+ 142 163
+ 300 246
= 6719 6720
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
+ 300 163
+ 17 246
= 6728 6729
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
= 6719 6729
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6736 6743
imp 6727 6744
+ 300 1548
= 6746 1560
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
= 6746 1551
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 1558 6760
imp 6753 6761
all 6762
spec 1546 1 1932
spec 1545 5 6764
spec 6763 17 6765
spec 6745 0 6766
+ 127 70
= 6703 6768
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
= 1504 6720
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6736 6782
spec 1570 1 1932
spec 1569 17 6784
spec 6783 5 6785
= 70 300
imp 6787 89
all 6788
imp 6789 89
+ 300 4026
+ 17 2654
= 6791 6792
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 6799 6736
imp 6790 6800
= 246 612
imp 6802 89
all 6803
imp 6804 89
+ 127 4053
+ 17 4519
= 6806 6807
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 1558
imp 6805 6815
all 6816
spec 1580 1 1932
spec 1579 127 6818
spec 6817 17 6819
spec 6801 5 6820
mp 1590 1932 1932
intro 6822
intro 6823
mp 1592 1932 6824
intro 6825
dne 6826
mp 597 1932 1932
intro 6828
intro 6829
mp 1589 6827 6830
intro 6831
dne 6832
mp 597 6821 6833
mp 1525 6834 1932
mp 6775 6786 6835
mp 6718 6767 6836
spec 1583 1 1932
spec 1582 17 6838
mp 516 1932 1932
intro 6840
intro 6841
mp 1592 1932 6842
intro 6843
dne 6844
mp 516 6839 6845
mp 6710 6837 6846
mp 6700 6702 6847
mp 384 1932 6848
mp 597 1932 6833
imp 1763 516
imp 468 6851
all 6852
imp 6853 89
imp 6790 6854
imp 6855 89
imp 6856 89
imp 4876 6857
mp 6856 1932 1932
intro 6859
intro 6860
mp 6858 1932 6861
intro 6862
dne 6863
mp 6853 1932 1932
intro 6865
intro 6866
mp 6855 6864 6867
intro 6868
dne 6869
spec 6852 1 6870
+ 300 69
= 6872 6693
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
spec 1513 127 6701
= 6872 6711
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
+ 612 163
= 6888 6720
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
= 6888 6729
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 6736 6902
imp 6895 6903
+ 619 1548
= 6905 1560
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
= 6905 1551
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 1558 6919
imp 6912 6920
all 6921
spec 1545 127 6764
spec 6922 17 6923
spec 6904 0 6924
+ 300 70
= 6703 6926
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
spec 6783 127 6785
= 70 612
imp 6935 89
all 6936
imp 6937 89
= 5805 6807
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 6736
imp 6938 6946
= 246 619
imp 6948 89
all 6949
imp 6950 89
+ 127 4080
+ 17 5826
= 6952 6953
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 1558
imp 6951 6961
all 6962
spec 1579 142 6818
spec 6963 17 6964
spec 6947 127 6965
mp 468 6966 1932
+ 142 2654
= 6791 6968
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
+ 612 4053
= 6976 6807
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
+ 17 4053
+ 612 4519
= 6984 6985
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6983 6992
+ 17 4080
= 6994 5827
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 6960 7001
all 7002
spec 1570 142 1932
spec 7003 127 7004
spec 6993 17 7005
mp 6975 7006 1932
mp 5802 6967 7007
mp 6933 6934 7008
mp 6887 6925 7009
mp 516 6839 1932
mp 6710 7010 7011
mp 6879 6880 7012
mp 597 6871 7013
mp 468 7014 1932
intro 7015
intro 7016
gen 7017
mp 1595 6850 7018
intro 7019
mp 1598 6849 7020
intro 7021
intro 7022
intro 7023
gen 7024
gen 7025
gen 7026
gen 7027
mp 1607 6691 7028
intro 7029
+ 0 1550
= 1549 7031
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
+ 17 5956
= 7039 1505
imp 7040 89
all 7041
imp 7042 89
spec 7036 0 1932
+ 5 3936
= 7045 6693
spec 7041 1 1932
= 7039 1
= 163 1
+ 0 163
= 1 7050
= 7050 1
+ 0 4656
spec 3 4656 1932
= 7050 2
refl 6693
law 7056
subst 7055 70 4656 4862 7057
subst 7052 7053 4656 7054 7058
subst 7051 6693 4656 7059 7057
subst 7049 4656 6693 7060 4862
subst 4861 70 5 1932 4864
subst 1660 70 6693 7061 7062
+ 5 0
= 7039 25
refl 7045
law 7066
subst 7065 3936 0 5963 7067
subst 7048 7064 5 3385 7068
subst 7048 5 6693 7063 7069
mp 7046 7047 7070
intro 7071
mp 7043 7044 7072
intro 7073
mp 7038 1932 7074
intro 7075
gen 7076
mp 253 1932 7077
intro 7078
dne 7079
intro 7080
gen 7081
gen 7082
mp 1584 7030 7083
intro 7084
+ 127 2654
= 5794 7086
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
+ 142 4519
= 5805 7094
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
+ 612 4080
+ 300 5826
= 7102 7103
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
* 619 449
+ 300 7111
= 7112 7094
imp 7113 89
all 7114
imp 7115 89
spec 7108 69 1932
* 612 69
+ 142 7118
* 612 70
+ 127 7120
= 7119 7121
spec 7114 70 1932
= 7112 1
* 5085 5
+ 142 7125
* 619 127
* 7127 17
+ 300 7128
= 7129 1
+ 300 5085
= 7131 1
= 5794 1
+ 127 5086
* 7127 5
+ 142 7135
= 7136 1
* 17 612
* 1 7138
+ 7139 127
* 619 163
+ 142 7141
= 1 7142
= 7142 1
+ 127 7139
= 143 3350
spec 15 127 1932
spec 7146 7139 7147
= 7142 143
= 7141 1
* 612 4656
* 619 4970
= 7152 1
* 1 5085
* 5 7127
= 7155 59
* 1 619
= 4519 7157
spec 66 612 1932
spec 7158 17 7159
refl 7154
law 7161
subst 7156 5085 7138 7160 7162
* 1 612
* 7164 17
* 858 1
* 5 4519
= 7166 7167
spec 85 612 5363
spec 7168 17 7169
* 2654 17
* 4053 127
= 7172 1058
spec 7158 1 7159
refl 7171
law 7175
subst 7173 2654 7164 7174 7176
= 1 7172
* 4053 1
* 619 59
= 7179 7180
* 4080 1
* 790 59
= 7182 7183
all 7184
spec 86 612 1932
spec 7185 1 7186
spec 7181 17 7187
subst 7178 7171 7151 7188 7176
subst 7153 7171 7165 7177 7189
subst 7153 7165 7154 7170 7190
subst 7153 7154 7139 7163 7191
= 7141 4519
refl 7120
law 7194
subst 7193 70 4656 4862 7195
subst 7150 7151 7139 7192 7196
refl 7121
law 7198
subst 7149 7120 7139 7197 7199
subst 7144 7145 7140 7148 7200
subst 7143 7121 7140 7201 7199
= 7136 143
= 7135 1
* 7138 1
* 127 619
* 7206 5
= 7207 1
* 17 7164
* 127 858
= 7210 1
* 4656 612
spec 5392 612 5393
* 70 612
* 163 619
= 7215 7157
refl 7214
law 7217
subst 7216 70 4656 4862 7218
= 1 7215
spec 5260 612 5403
subst 7220 7214 7209 7221 7218
subst 7211 7214 7212 7219 7222
subst 7211 7212 7139 7213 7223
* 17 2654
* 127 4053
= 7226 246
refl 7225
law 7228
subst 7227 2654 7164 7174 7229
* 7206 1
* 127 4519
= 7231 7232
spec 5401 612 5402
spec 7233 1 7234
subst 7208 7225 7209 7230 7235
subst 7208 7209 7139 7224 7236
= 7135 64
refl 5086
law 7239
subst 7238 5085 7138 7160 7240
subst 7204 7205 7139 7237 7241
refl 7134
law 7243
subst 7203 5086 7139 7242 7244
subst 7137 7145 7140 7148 7245
subst 7137 7140 7121 7202 7246
+ 142 64
= 5794 7248
= 1 7127
refl 5085
law 7251
subst 7250 5085 300 1932 7252
refl 1518
law 7254
subst 7249 300 5085 7253 7255
subst 7133 7134 7121 7247 7256
subst 7132 1518 7121 7257 1932
+ 300 4656
= 7129 7259
refl 7126
law 7261
subst 7260 5085 300 1932 7262
subst 7130 1517 7121 7258 7263
* 5 7138
+ 7265 142
= 1 7129
+ 142 7265
= 6347 6475
spec 15 142 1932
spec 7269 7265 7270
= 7129 6347
= 7128 1
* 7138 5
* 7206 17
= 7275 1
* 17 937
* 17 619
* 127 7278
= 7279 1
* 4740 612
= 5385 5408
spec 5261 17 5262
spec 7282 612 7283
* 69 612
* 449 619
= 7286 7157
refl 7285
law 7288
subst 7287 69 4740 4743 7289
= 1 7286
= 1737 5340
spec 5401 5 5402
spec 7292 612 7293
subst 7291 7285 7277 7294 7289
subst 7280 7285 7281 7290 7295
subst 7280 7281 7265 7284 7296
* 17 4026
* 619 17
* 127 7299
= 7300 246
spec 7158 5 7159
refl 7298
law 7303
subst 7301 4026 937 7302 7304
spec 7233 5 7234
subst 7276 7298 7277 7305 7306
subst 7276 7277 7265 7297 7307
= 7128 4656
refl 7125
law 7310
subst 7309 5085 7138 7160 7311
subst 7273 7274 7265 7308 7312
subst 7272 7125 7265 7313 7262
subst 7130 7268 7266 7271 7314
subst 7267 7126 7266 7315 7262
= 7112 6347
= 7111 1
* 612 4740
* 619 1783
= 7320 1
* 5 5085
* 17 7127
= 7323 70
refl 7322
law 7325
subst 7324 5085 7138 7160 7326
* 937 17
* 7278 1
* 17 4519
= 7329 7330
spec 5261 612 5262
spec 7331 17 7332
* 4026 17
* 7299 127
= 7335 1058
refl 7334
law 7337
subst 7336 4026 937 7302 7338
= 1 7335
* 7299 1
* 619 70
= 7341 7342
spec 7185 5 7186
spec 7343 17 7344
subst 7340 7334 7319 7345 7338
subst 7321 7334 7328 7339 7346
subst 7321 7328 7322 7333 7347
subst 7321 7322 7265 7327 7348
= 7111 4519
refl 7118
law 7351
subst 7350 69 4740 4743 7352
subst 7318 7319 7265 7349 7353
refl 7119
law 7355
subst 7317 7118 7265 7354 7356
subst 7124 7268 7266 7271 7357
subst 7124 7266 7126 7316 7358
subst 7124 7126 7121 7264 7359
mp 7122 7123 7360
intro 7361
mp 7116 7117 7362
intro 7363
mp 7110 1932 7364
intro 7365
gen 7366
mp 1521 1932 7367
intro 7368
dne 7369
mp 7101 1932 7370
intro 7371
gen 7372
mp 1524 1932 7373
intro 7374
dne 7375
mp 7093 1932 7376
intro 7377
gen 7378
mp 1574 1932 7379
intro 7380
dne 7381
intro 7382
intro 7383
gen 7384
gen 7385
gen 7386
gen 7387
mp 1581 7085 7388
intro 7389
spec 5800 1 1932
= 1551 1549
spec 5788 5 1932
+ 142 3991
= 1 7394
refl 1549
law 7396
subst 7395 1549 1551 1932 7397
mp 7392 7393 7398
intro 7399
mp 5790 7391 7400
intro 7401
mp 5802 1932 7402
intro 7403
gen 7404
mp 1554 1932 7405
intro 7406
dne 7407
mp 5793 1932 7408
intro 7409
gen 7410
mp 1557 1932 7411
intro 7412
dne 7413
intro 7414
gen 7415
gen 7416
gen 7417
mp 1571 7390 7418
intro 7419
= 6791 7086
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
= 6976 7094
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
+ 619 4080
= 7435 7103
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
* 823 5
+ 790 7443
+ 612 1333
= 7444 7445
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
* 790 148
+ 619 7453
= 7454 7103
imp 7455 89
all 7456
imp 7457 89
spec 7450 150 1932
* 619 150
+ 612 7460
* 619 25
+ 142 7462
= 7461 7463
spec 7456 25 1932
= 7454 1
+ 612 7127
+ 7467 4053
* 790 142
+ 619 7469
* 790 17
+ 7470 7471
= 7472 1
+ 300 7299
+ 7474 4053
+ 612 4070
+ 7476 7471
= 7477 1
+ 5805 7299
+ 612 7471
+ 7480 4070
= 7481 1
+ 7094 7299
+ 300 4080
+ 7484 4070
= 7485 1
+ 7278 142
+ 7157 7487
* 790 150
+ 300 7489
= 1 7490
= 7490 1
+ 7157 7278
+ 142 7493
* 127 790
+ 1012 7495
+ 300 7496
= 7497 1
+ 142 7278
+ 7157 7499
+ 300 7495
+ 1012 7501
+ 1012 1
= 7502 7503
spec 7269 7278 7270
refl 7500
law 7506
subst 7504 7499 7487 7505 7507
+ 300 7503
+ 1012 6347
= 7509 7510
+ 612 8
+ 5 2652
= 7512 7513
all 7514
spec 34 142 1932
spec 7515 7157 7516
spec 7511 7278 7517
subst 7498 7500 7488 7508 7518
= 7490 6347
= 7489 1
* 619 42
+ 5 127
* 790 7523
= 7524 1
+ 4519 7299
+ 4080 4070
= 7527 1
+ 7157 7299
+ 1012 4070
= 7530 7503
* 1 790
= 5826 7532
spec 66 619 1932
spec 7533 17 7534
refl 7529
law 7536
subst 7531 7299 7278 7535 7537
+ 1 4070
= 7527 7539
spec 7533 1 7534
refl 7526
law 7542
subst 7540 4519 7157 7541 7543
subst 7528 7529 7493 7538 7544
* 790 8
+ 4080 5826
= 7546 7547
* 823 8
+ 7443 1333
= 7549 7550
all 7551
spec 74 619 1932
spec 7552 1 7553
spec 7548 17 7554
subst 7525 7526 7493 7545 7555
= 7489 5826
= 128 3317
spec 15 17 1932
spec 7558 1 7559
refl 7462
law 7561
subst 7557 25 42 7560 7562
subst 7521 7522 7493 7556 7563
refl 7463
law 7565
subst 7520 7462 7493 7564 7566
subst 7492 7494 7488 7519 7567
subst 7491 7463 7488 7568 7566
+ 7157 142
+ 7570 7278
+ 1012 300
+ 7572 7495
= 7573 1
+ 7572 1
= 7575 7510
* 17 823
+ 7577 5
+ 7578 1
+ 7577 8
= 7579 7580
all 7581
spec 23 7157 1932
spec 7582 142 7583
spec 7576 7278 7584
subst 7574 7500 7488 7508 7585
+ 7570 7299
+ 7572 4070
= 7588 7575
refl 7587
law 7590
subst 7589 7299 7278 7535 7591
= 7485 7539
= 7484 1
+ 142 7157
spec 7269 7157 7270
= 7484 6347
refl 7094
law 7598
subst 7597 4519 7157 7541 7599
subst 7594 7595 7570 7596 7600
refl 7483
law 7602
subst 7593 7094 7570 7601 7603
subst 7486 7587 7571 7592 7604
subst 7486 7571 7488 7586 7605
subst 7486 7488 7463 7569 7606
= 7481 7539
refl 7479
law 7609
subst 7608 5805 7094 1932 7610
subst 7482 7483 7463 7607 7611
+ 7278 300
+ 858 7613
= 1 7481
+ 858 300
+ 7616 7278
* 17 790
+ 7618 612
+ 7619 7495
= 7620 1
+ 300 7278
+ 858 7622
+ 612 7495
+ 7618 7624
+ 7618 1
= 7625 7626
+ 1 612
= 2652 7628
spec 15 300 1932
spec 7629 7278 7630
refl 7623
law 7632
subst 7627 7622 7613 7631 7633
+ 7619 1
+ 7618 2652
= 7635 7636
* 127 823
+ 7638 5
+ 7639 1
+ 7638 8
= 7640 7641
all 7642
spec 23 858 1932
spec 7643 300 7644
spec 7637 7278 7645
subst 7621 7623 7614 7634 7646
+ 7616 7299
+ 7619 4070
= 7649 7635
refl 7648
law 7651
subst 7650 7299 7278 7535 7652
= 7480 1
+ 300 858
spec 7629 858 7630
= 7480 2652
spec 7533 5 7534
refl 5805
law 7659
subst 7657 4053 858 7658 7660
subst 7654 7655 7616 7656 7661
subst 7608 5805 7616 7662 7610
subst 7482 7648 7617 7653 7663
subst 7482 7617 7614 7647 7664
subst 7615 7479 7614 7665 7610
+ 7613 858
+ 7495 612
+ 7668 7618
= 7669 1
+ 7278 7616
+ 7495 7626
+ 7495 1
+ 7618 7673
= 7672 7674
* 142 823
+ 7676 8
+ 7676 1
+ 5 7678
= 7677 7679
all 7680
spec 34 7278 1932
spec 7681 858 7682
spec 7675 300 7683
+ 7278 7655
+ 612 7618
+ 7495 7686
= 7687 7673
refl 7685
law 7689
subst 7688 7655 7616 7656 7690
+ 7668 1
+ 7495 2652
= 7692 7693
+ 7676 5
+ 7695 1
= 7696 7677
all 7697
spec 23 7278 1932
spec 7698 300 7699
spec 7694 858 7700
subst 7670 7685 7671 7691 7701
subst 7670 7671 7614 7684 7702
+ 7613 4053
+ 7668 7471
= 7705 7692
refl 7704
law 7707
subst 7706 4053 858 7658 7708
+ 1 7471
= 7477 7710
= 7476 1
= 7476 2652
refl 7474
law 7714
subst 7713 7299 7278 7535 7715
subst 7712 7622 7613 7631 7716
refl 7475
law 7718
subst 7711 7474 7613 7717 7719
subst 7478 7704 7667 7709 7720
subst 7478 7667 7614 7703 7721
subst 7478 7614 7479 7666 7722
subst 7478 7479 7463 7612 7723
= 7472 7710
refl 7468
law 7726
subst 7725 7467 7474 1932 7727
subst 7473 7475 7463 7724 7728
+ 7206 612
+ 858 7730
= 1 7472
+ 7730 858
* 142 790
+ 7734 619
+ 7735 7618
= 7736 1
+ 858 612
+ 7206 7738
+ 7734 7626
+ 7734 1
+ 7618 7741
= 7740 7742
* 300 823
+ 7744 8
+ 7744 1
+ 5 7746
= 7745 7747
all 7748
spec 34 7206 1932
spec 7749 858 7750
spec 7743 612 7751
+ 612 858
+ 7206 7753
+ 619 7618
+ 7734 7755
= 7756 7741
+ 619 1
+ 1 619
= 7758 7759
spec 15 612 1932
spec 7760 858 7761
refl 7754
law 7763
subst 7757 7753 7738 7762 7764
+ 7735 1
+ 7734 7758
= 7766 7767
+ 7744 5
+ 7769 1
= 7770 7745
all 7771
spec 23 7206 1932
spec 7772 612 7773
spec 7768 858 7774
subst 7737 7754 7739 7765 7775
subst 7737 7739 7731 7752 7776
+ 7730 4053
+ 7735 7471
= 7779 7766
refl 7778
law 7781
subst 7780 4053 858 7658 7782
= 7470 1
+ 612 7206
spec 7760 7206 7761
= 7470 7758
spec 7533 127 7534
refl 7467
law 7789
subst 7787 7127 7206 7788 7790
subst 7784 7785 7730 7786 7791
subst 7725 7467 7730 7792 7727
subst 7473 7778 7733 7783 7793
subst 7473 7733 7731 7777 7794
subst 7732 7468 7731 7795 7727
+ 858 7206
+ 612 7797
+ 7618 7734
+ 619 7799
= 7800 1
+ 858 7785
+ 619 7734
+ 7618 7803
= 7804 7626
refl 7802
law 7806
subst 7805 7785 7730 7786 7807
+ 619 7626
+ 7618 7758
= 7809 7810
+ 790 8
+ 790 1
+ 5 7813
= 7812 7814
all 7815
spec 34 612 1932
spec 7816 858 7817
spec 7811 7206 7818
subst 7801 7802 7731 7808 7819
= 7454 7758
= 7453 1
* 619 7523
+ 17 142
* 790 7824
= 7825 1
+ 4053 7127
+ 7471 7469
= 7828 1
+ 858 7127
+ 7618 7469
= 7831 7626
refl 7830
law 7833
subst 7832 7127 7206 7788 7834
+ 1 7469
= 7828 7836
refl 7827
law 7838
subst 7837 4053 858 7658 7839
subst 7829 7830 7797 7835 7840
* 790 25
+ 7471 5826
= 7842 7843
spec 7552 5 7553
spec 7844 127 7845
subst 7826 7827 7797 7841 7846
= 7453 5826
spec 7146 5 7147
refl 7460
law 7850
subst 7848 150 7523 7849 7851
subst 7822 7823 7797 7847 7852
refl 7461
law 7854
subst 7821 7460 7797 7853 7855
subst 7466 7798 7731 7820 7856
subst 7466 7731 7468 7796 7857
subst 7466 7468 7463 7729 7858
mp 7464 7465 7859
intro 7860
mp 7458 7459 7861
intro 7862
mp 7452 1932 7863
intro 7864
gen 7865
mp 7097 1932 7866
intro 7867
dne 7868
mp 7442 1932 7869
intro 7870
gen 7871
mp 7100 1932 7872
intro 7873
dne 7874
mp 7434 1932 7875
intro 7876
gen 7877
mp 1521 1932 7878
intro 7879
dne 7880
mp 7427 1932 7881
intro 7882
gen 7883
mp 1524 1932 7884
intro 7885
dne 7886
intro 7887
intro 7888
gen 7889
gen 7890
gen 7891
gen 7892
mp 1547 7420 7893
intro 7894
+ 127 161
= 1550 7896
imp 7897 89
all 7898
imp 7899 89
= 1550 161
imp 7901 89
all 7902
imp 7903 89
+ 142 5
= 1291 7905
imp 7906 89
all 7907
imp 7908 89
imp 7909 4431
imp 1303 7910
= 2654 18
imp 7912 89
all 7913
imp 7914 89
imp 7915 4495
imp 4444 7916
all 7917
spec 1502 127 1932
spec 7918 17 7919
spec 7911 163 7920
= 163 163
spec 7902 5 1932
refl 163
law 7924
mp 7922 7923 7925
intro 7926
mp 7904 7921 7927
= 246 1504
spec 7898 1 1932
= 1548 1
= 1 7896
refl 1504
law 7933
subst 7932 1504 1505 1932 7934
+ 0 1548
= 1 7936
= 7936 1
+ 0 1058
spec 3 1058 1932
= 7936 2
refl 1505
law 7942
subst 7941 246 1058 5369 7943
subst 7938 7939 1058 7940 7944
subst 7937 1505 1058 7945 7943
subst 7931 1058 1505 7946 5369
subst 7931 1505 1504 7935 7947
mp 7929 7930 7948
intro 7949
mp 7900 7928 7950
mp 1575 1932 7951
intro 7952
gen 7953
mp 1508 1932 7954
intro 7955
dne 7956
mp 250 1932 7957
intro 7958
gen 7959
mp 1511 1932 7960
intro 7961
dne 7962
intro 7963
gen 7964
gen 7965
mp 1515 7895 7966
intro 7967
+ 5 17
= 246 7969
imp 7970 89
all 7971
imp 7972 89
= 1550 18
imp 7974 89
all 7975
imp 7976 89
imp 7977 1880
imp 4666 7978
= 1291 18
imp 7980 89
all 7981
imp 7982 89
imp 7983 1303
imp 1299 7984
all 7985
spec 1326 17 1932
spec 7986 1 7987
spec 7979 5 7988
mp 258 7989 1932
spec 6065 1 6066
subst 1880 8 13 7991 1932
mp 7973 7990 7992
intro 7993
intro 7994
gen 7995
gen 7996
gen 7997
mp 1503 7968 7998
intro 7999
mp 1482 1932 1932
intro 8001
intro 8002
mp 1484 1932 8003
intro 8004
dne 8005
mp 384 1932 1932
intro 8007
intro 8008
mp 1481 8006 8009
intro 8010
dne 8011
mp 384 1932 8012
mp 1484 1932 6842
intro 8014
dne 8015
mp 516 1932 8016
imp 597 516
imp 468 8018
all 8019
imp 8020 89
imp 4755 8021
imp 8022 89
imp 8023 89
imp 4876 8024
mp 8023 1932 1932
intro 8026
intro 8027
mp 8025 1932 8028
intro 8029
dne 8030
mp 8020 1932 1932
intro 8032
intro 8033
mp 8022 8031 8034
intro 8035
dne 8036
spec 8019 1 8037
mp 597 8038 1932
mp 516 8039 1932
intro 8040
intro 8041
gen 8042
mp 1488 8017 8043
intro 8044
mp 1491 8013 8045
intro 8046
intro 8047
gen 8048
gen 8049
gen 8050
mp 1498 8000 8051
intro 8052
imp 1453 89
all 8054
imp 8055 89
imp 5991 89
all 8057
imp 8058 89
spec 8057 1 1932
imp 1617 5991
imp 1658 6018
all 8062
imp 6113 6044
all 8064
all 8065
spec 1457 127 1932
spec 8066 17 8067
spec 8063 5 8068
spec 8061 1 8069
mp 1429 8070 1932
mp 1453 8060 8071
intro 8072
mp 8059 1932 8073
intro 8074
gen 8075
mp 1431 1932 8076
intro 8077
dne 8078
mp 8056 1932 8079
intro 8080
gen 8081
mp 1434 6583 8082
intro 8083
dne 8084
mp 1474 1932 8085
intro 8086
= 5 5
imp 206 8088
+ 59 17
= 8090 17
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
imp 201 8095
imp 8096 89
imp 350 8097
imp 8098 89
imp 8089 8099
imp 8100 89
spec 1472 5 1932
intro 3365
mp 8089 1932 8103
mp 8098 8104 6643
intro 8105
mp 8101 8102 8106
intro 8107
mp 1474 1932 8108
intro 8109
mp 207 8087 8110
intro 8111
dne 8112
gen 8113
gen 8114
mp 1476 8053 8115
intro 8116
mp 1441 1932 6677
mp 523 1932 6671
spec 1444 5 1932
mp 1428 1932 6128
intro 8121
dne 8122
mp 1426 8120 8123
intro 8124
mp 1446 8119 8125
intro 8126
intro 8127
mp 1450 8118 8128
intro 8129
intro 8130
gen 8131
gen 8132
gen 8133
gen 8134
mp 1458 8117 8135
intro 8136
spec 438 1 1932
mp 350 8138 1932
imp 5917 89
all 8140
imp 8141 89
imp 5930 89
all 8143
imp 8144 89
subst 1273 5 208 1932 3365
= 7 183
imp 8147 89
all 8148
imp 8149 89
+ 6382 5
= 8151 142
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
imp 8150 8156
imp 8157 89
imp 8158 89
all 8159
spec 416 1 1932
spec 415 17 8161
+ 3648 1
= 8163 300
imp 8164 89
imp 5562 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
= 7 663
imp 8174 89
all 8175
imp 8176 89
+ 668 1
= 8178 612
imp 8179 89
imp 8177 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
spec 8186 1 1932
imp 686 8153
imp 8190 89
spec 8168 5 1932
mp 686 1932 1932
mp 8152 8193 1932
intro 8194
mp 8191 8192 8195
intro 8196
mp 8170 8189 8197
intro 8198
mp 8188 1932 8199
intro 8200
gen 8201
mp 8154 1932 8202
intro 8203
dne 8204
intro 8205
mp 8155 1932 1932
intro 8207
intro 8208
mp 8157 1932 8209
intro 8210
dne 8211
mp 8155 8206 8212
intro 8213
mp 8150 1932 1932
intro 8215
intro 8216
mp 8157 1932 8217
intro 8218
dne 8219
mp 8150 8214 8220
intro 8221
mp 8158 8222 1932
mp 8173 1932 8223
intro 8224
gen 8225
mp 8160 8162 8226
intro 8227
dne 8228
subst 8145 208 5 8146 8229
mp 8142 1932 8230
intro 8231
gen 8232
mp 211 8139 8233
intro 8234
dne 8235
intro 8236
gen 8237
gen 8238
mp 1438 8137 8239
intro 8240
mp 102 1932 5196
spec 92 1 1932
mp 92 1932 8243
intro 1932
intro 8245
gen 8246
mp 1417 8244 8247
intro 8248
mp 1420 8242 8249
intro 8250
gen 8251
mp 1424 8241 8252
intro 8253
spec 1407 1 1932
spec 1406 51 8255
mp 1412 8256 1932
mp 97 8257 4896
intro 8258
gen 8259
mp 1414 8254 8260
intro 8261
imp 380 1660
imp 136 8263
spec 229 5 1932
spec 8264 1 8265
imp 207 136
imp 258 8267
spec 1397 5 1932
spec 8268 1 8269
mp 254 8270 1932
mp 207 8271 1932
mp 123 8266 8272
spec 1397 1 1932
spec 1396 5 8274
mp 384 8275 1932
mp 4923 8276 1932
mp 219 8273 8277
mp 119 1932 8278
intro 8279
subst 119 0 5 5190 1932
intro 8281
= 48 17
imp 8283 89
all 8284
imp 8285 89
spec 1403 5 1932
subst 516 1 0 1932 1932
mp 8286 8287 8288
mp 1272 8282 8289
subst 1386 1 5 8290 3333
mp 119 1932 8291
intro 8292
mp 207 8280 8293
intro 8294
dne 8295
mp 119 1932 8296
intro 8297
subst 1660 0 1 3334 1932
intro 8299
spec 1403 1 1932
subst 384 5 0 1932 1932
mp 1402 8301 8302
mp 206 8300 8303
mp 119 1932 8304
intro 8305
mp 4923 8298 8306
intro 8307
dne 8308
intro 8309
intro 8310
gen 8311
gen 8312
mp 1408 8262 8313
intro 8314
spec 49 1 1932
= 1 6138
refl 48
law 8318
subst 8317 48 5 1932 8319
subst 1660 48 0 8316 8320
mp 1272 1932 8321
intro 8322
gen 8323
mp 1401 1932 8324
intro 8325
dne 8326
intro 8327
gen 8328
mp 1404 8315 8329
intro 8330
= 5910 17
imp 8332 89
all 8333
imp 8334 89
= 128 163
imp 8336 89
all 8337
imp 8338 89
= 143 161
imp 8340 89
all 8341
imp 8342 89
= 162 5
imp 8344 89
all 8345
imp 8346 89
imp 8347 735
imp 8343 8348
= 6347 17
imp 8350 89
all 8351
imp 8352 89
= 6347 5
imp 8354 89
all 8355
imp 8356 89
imp 123 8357
imp 8353 8358
all 8359
spec 140 17 1932
spec 8360 70 8361
spec 8349 5 8362
= 143 1548
imp 8364 89
all 8365
imp 8366 89
imp 350 8367
spec 375 17 1932
spec 8368 1 8369
mp 350 8370 6582
mp 8339 8363 8371
imp 7049 8347
spec 125 70 1932
spec 8373 5 8374
mp 251 8375 1932
mp 8335 8372 8376
intro 8377
= 163 246
subst 8379 1 0 1932 4864
subst 7049 3936 0 5963 8380
subst 1660 70 0 8381 7062
mp 1272 1932 8382
intro 8383
mp 207 8378 8384
mp 132 1932 8385
intro 8386
gen 8387
mp 253 1932 8388
intro 8389
dne 8390
intro 8391
intro 8392
gen 8393
gen 8394
mp 1398 8331 8395
intro 8396
= 51 1
imp 8398 89
imp 1384 8399
spec 204 51 1932
spec 8400 1 8401
mp 1384 1932 1932
intro 8403
intro 8404
mp 1391 1932 8405
intro 8406
dne 8407
mp 1384 8402 8408
mp 8398 8409 4269
intro 8410
intro 8411
gen 8412
mp 1394 8397 8413
intro 8414
= 5 612
imp 8416 207
imp 8417 89
imp 8418 89
imp 3353 89
imp 1272 8420
imp 8421 89
imp 8419 8422
+ 1359 619
= 1333 8424
imp 8425 89
all 8426
imp 8427 89
= 1333 1359
imp 8429 89
all 8430
imp 8431 89
* 1933 1
= 8433 1141
imp 8434 89
all 8435
imp 8436 89
+ 1141 5
= 8433 8438
imp 8439 89
all 8440
imp 8441 89
= 8433 5
imp 8443 89
all 8444
imp 8445 89
imp 8442 8446
imp 8437 8447
* 1927 1
= 8449 17
imp 8450 89
all 8451
imp 8452 89
= 8449 18
imp 8454 89
all 8455
imp 8456 89
= 8449 5
imp 8458 89
all 8459
imp 8460 89
imp 8457 8461
imp 8453 8462
all 8463
spec 1326 790 1932
spec 8464 148 8465
spec 8448 612 8466
= 8433 612
imp 8468 89
all 8469
imp 8470 89
+ 612 5
= 8433 8472
imp 8473 89
all 8474
imp 8475 89
imp 8446 8476
imp 8471 8477
imp 8461 8457
imp 8453 8479
all 8480
spec 1331 790 1932
spec 8481 142 8482
spec 8478 17 8483
mp 1341 8484 1932
mp 1349 8485 1932
mp 8432 8467 8486
+ 148 612
= 1 8424
= 1 1141
= 1141 1
= 2216 8424
subst 1386 1 612 1932 3333
refl 8488
law 8494
subst 8492 612 1 8493 8495
subst 3316 149 8488 8496 1932
= 2255 1141
+ 1141 0
= 8499 1
+ 127 300
spec 7629 127 7630
refl 1359
law 8503
subst 8490 1359 8501 8502 8504
+ 8501 0
add0 8501
law 8507
= 8499 3339
+ 1359 0
refl 8510
law 8511
subst 8509 1359 8501 8502 8512
subst 8500 8506 8501 8508 8513
subst 8500 8501 1359 8505 8514
subst 8498 0 5 5190 8515
subst 3349 1360 1359 8516 3372
subst 8491 1360 8488 8497 8517
subst 8490 1359 8488 8518 8504
subst 8489 8488 1359 8519 8495
= 8433 619
imp 8521 89
all 8522
imp 8523 89
+ 619 5
= 8433 8525
imp 8526 89
all 8527
imp 8528 89
imp 8446 8529
imp 8524 8530
spec 8481 300 8482
spec 8531 127 8532
mp 1337 8533 1932
mp 1345 8534 1932
subst 8446 1359 8488 8520 8535
mp 8428 8487 8536
intro 8537
mp 3353 1932 1932
intro 8539
intro 8540
mp 8421 1932 8541
intro 8542
dne 8543
mp 3353 8538 8544
intro 8545
mp 1272 1932 1932
intro 8547
intro 8548
mp 8421 1932 8549
intro 8550
dne 8551
mp 1272 8546 8552
intro 8553
mp 8419 1932 1932
mp 8422 8554 8555
mp 1365 1932 8556
intro 8557
+ 1141 619
= 1333 8559
imp 8560 89
all 8561
imp 8562 89
= 1333 1141
imp 8564 89
all 8565
imp 8566 89
= 8433 2253
imp 8568 89
all 8569
imp 8570 89
= 8433 2254
imp 8572 89
all 8573
imp 8574 89
imp 8575 8446
imp 8571 8576
spec 8464 1359 8465
spec 8577 612 8578
mp 8567 8579 8535
+ 1359 612
= 1 8559
= 8559 1
= 2216 1359
= 8510 1
= 1 1359
spec 7269 17 7270
refl 148
law 8588
subst 8586 148 7824 8587 8589
+ 7824 0
add0 7824
law 8592
= 8510 3339
+ 148 0
refl 8595
law 8596
subst 8594 148 7824 8587 8597
subst 8585 8591 7824 8593 8598
subst 8585 7824 148 8590 8599
subst 8584 0 1 3334 8600
subst 3316 149 148 8601 1932
= 2255 8559
subst 1273 5 612 1932 3365
refl 8581
law 8605
subst 8603 612 5 8604 8606
subst 3349 1360 8581 8607 3372
subst 8583 1360 148 8602 8608
subst 8582 8581 148 8609 8606
subst 8446 148 8581 8610 8486
mp 8563 8580 8611
intro 8612
mp 206 1932 1932
intro 8614
intro 8615
mp 8417 1932 8616
intro 8617
dne 8618
mp 206 8613 8619
intro 8620
mp 8416 1932 1932
intro 8622
intro 8623
mp 8417 1932 8624
intro 8625
dne 8626
mp 8416 8621 8627
intro 8628
mp 8418 8629 1932
mp 1365 1932 8630
intro 8631
mp 8419 8558 8632
intro 8633
dne 8634
intro 8635
= 25 619
= 17 619
imp 8638 207
imp 8639 89
imp 8640 89
imp 4512 89
imp 1439 8642
imp 8643 89
imp 8641 8644
imp 2209 8645
imp 8637 8646
= 8 790
= 5 790
imp 8649 207
imp 8650 89
imp 8651 89
= 1 790
imp 8653 89
imp 1272 8654
imp 8655 89
imp 8652 8656
imp 99 8657
imp 8648 8658
all 8659
spec 1281 612 1932
spec 8660 5 8661
spec 8647 1 8662
mp 1350 8663 1932
mp 99 8664 1932
mp 8423 8636 8665
intro 8666
mp 1352 1932 1932
intro 8668
intro 8669
mp 1354 1932 8670
intro 8671
dne 8672
mp 1352 8667 8673
intro 8674
mp 1354 1932 3406
intro 8676
dne 8677
mp 99 8675 8678
intro 8679
mp 1355 1932 1932
intro 8681
intro 8682
mp 1357 1932 8683
intro 8684
dne 8685
mp 1355 8680 8686
intro 8687
mp 1350 1932 1932
intro 8689
intro 8690
mp 1357 1932 8691
intro 8692
dne 8693
mp 1350 8688 8694
intro 8695
mp 1358 8696 1932
intro 8697
intro 8698
intro 8699
intro 8700
intro 8701
intro 8702
gen 8703
gen 8704
gen 8705
gen 8706
gen 8707
gen 8708
gen 8709
gen 8710
gen 8711
mp 1380 8415 8712
intro 8713
= 1550 2544
imp 8715 89
all 8716
imp 8717 89
= 1291 3431
imp 8719 89
all 8720
imp 8721 89
* 142 8
= 8723 2544
spec 8720 8 1932
* 300 18
= 8726 1
+ 1548 1550
+ 3991 1516
= 8729 1
= 1517 143
refl 1560
law 8732
subst 8731 1550 17 1932 8733
+ 1 1516
= 8729 8735
refl 8728
law 8737
subst 8736 1548 127 1932 8738
subst 8730 1560 2544 8734 8739
* 300 25
+ 3991 1291
= 8741 8742
* 612 8
+ 4026 2654
= 8744 8745
all 8746
spec 74 142 1932
spec 8747 5 8748
spec 8743 1 8749
subst 8727 8728 2544 8740 8750
mp 8724 8725 8751
intro 8752
mp 8722 1932 8753
intro 8754
gen 8755
mp 4665 1932 8756
intro 8757
dne 8758
mp 8718 1932 8759
intro 8760
gen 8761
mp 249 1932 8762
intro 8763
dne 8764
intro 8765
intro 8766
gen 8767
gen 8768
gen 8769
mp 1332 8714 8770
intro 8771
+ 3431 1
= 8773 142
imp 8774 89
all 8775
imp 8776 89
spec 102 142 1932
subst 4444 0 17 3328 8778
intro 8779
= 128 0
imp 8781 89
all 8782
imp 8783 89
spec 1317 17 1932
+ 127 142
+ 8786 1
+ 0 142
= 8787 8788
imp 8789 89
all 8790
imp 8791 89
+ 7905 1
+ 0 5
= 8793 8794
imp 8795 89
all 8796
imp 8797 89
= 143 0
imp 8799 89
all 8800
imp 8801 89
imp 8798 8802
+ 575 1
= 8804 18
imp 8805 89
all 8806
imp 8807 89
imp 8808 8353
all 8809
spec 181 17 1932
spec 8810 0 8811
spec 8803 127 8812
= 8773 8788
imp 8814 89
all 8815
imp 8816 89
= 8787 3431
imp 8818 89
all 8819
imp 8820 89
+ 142 300
+ 8822 1
= 8823 2640
imp 8824 89
all 8825
imp 8826 89
+ 2640 1
= 8828 5
imp 8829 89
all 8830
imp 8831 89
= 8823 5
imp 8833 89
all 8834
imp 8835 89
imp 8832 8836
imp 8827 8837
+ 0 127
+ 300 612
+ 8840 1
= 8841 17
imp 8842 89
all 8843
imp 8844 89
= 8841 5
imp 8846 89
all 8847
imp 8848 89
imp 123 8849
imp 8845 8850
all 8851
+ 17 127
spec 140 8853 1932
spec 8852 2544 8854
spec 8838 8839 8855
= 8853 2544
= 8786 1
imp 8858 8836
spec 125 8853 1932
spec 8859 2544 8860
spec 7146 17 7147
subst 3434 2544 8853 8862 3440
mp 8857 8861 8863
mp 8821 8856 8864
= 143 8788
imp 8866 89
all 8867
imp 8868 89
= 8828 300
imp 8870 89
all 8871
imp 8872 89
imp 8357 8832
imp 8873 8874
+ 3482 1
= 8876 17
imp 8877 89
all 8878
imp 8879 89
= 8876 5
imp 8881 89
all 8882
imp 8883 89
imp 123 8884
imp 8880 8885
all 8886
spec 140 2544 1932
spec 8887 127 8888
spec 8875 8839 8889
mp 8777 8890 1932
= 127 8839
imp 3430 8357
spec 125 127 1932
spec 8893 8839 8894
= 1 8788
spec 3 127 1932
refl 8839
law 8898
subst 8896 8839 127 8897 8899
mp 8892 8895 8900
mp 8869 8891 8901
mp 8817 8865 8902
mp 8792 8813 8903
mp 8784 8785 8904
mp 1439 8780 8905
intro 8906
= 4001 142
imp 8908 89
all 8909
imp 8910 89
= 8773 1516
imp 8912 89
all 8913
imp 8914 89
= 8828 5085
imp 8916 89
all 8917
imp 8918 89
+ 5085 1
= 8920 5
imp 8921 89
all 8922
imp 8923 89
imp 8924 8832
imp 8919 8925
spec 8887 1550 8888
spec 8926 127 8927
= 2544 1550
imp 3432 8832
spec 125 2544 1932
spec 8930 1550 8931
= 1 1516
refl 1550
law 8934
subst 8933 1550 2544 1932 8935
mp 8929 8932 8936
mp 8915 8928 8937
= 5995 142
imp 8939 89
all 8940
imp 8941 89
= 4001 3991
imp 8943 89
all 8944
imp 8945 89
= 8920 4016
imp 8947 89
all 8948
imp 8949 89
+ 4016 1
= 8951 5
imp 8952 89
all 8953
imp 8954 89
imp 8955 8924
imp 8950 8956
+ 7127 1
= 8958 17
imp 8959 89
all 8960
imp 8961 89
= 8958 5
imp 8963 89
all 8964
imp 8965 89
imp 123 8966
imp 8962 8967
all 8968
spec 140 1550 1932
spec 8969 1548 8970
spec 8957 127 8971
= 6347 300
imp 8973 89
all 8974
imp 8975 89
imp 3486 89
all 8977
imp 8978 89
= 8920 4026
imp 8980 89
all 8981
imp 8982 89
imp 123 8983
imp 8979 8984
= 7758 619
imp 8986 89
all 8987
imp 8988 89
+ 7299 1
= 8990 4053
imp 8991 89
all 8992
imp 8993 89
imp 123 8994
imp 8989 8995
all 8996
= 7813 127
imp 8998 89
all 8999
imp 9000 89
+ 7471 1
= 9002 163
imp 9003 89
all 9004
imp 9005 89
imp 123 9006
imp 9001 9007
all 9008
all 9009
spec 172 142 1932
spec 9010 142 9011
spec 8997 1 9012
spec 8985 5 9013
spec 107 142 1932
mp 8976 9014 9015
imp 388 380
spec 221 5 1932
spec 9017 1 9018
mp 215 9019 1932
mp 219 9016 9020
mp 8946 8972 9021
= 1548 127
= 3991 1
imp 9024 8955
spec 125 1548 1932
spec 9025 127 9026
mp 9023 9027 1932
mp 8942 9022 9028
mp 8911 8938 9029
mp 8777 8907 9030
mp 1295 1932 9031
intro 9032
= 2654 142
imp 9034 89
all 9035
imp 9036 89
spec 9035 1 1932
= 5786 3431
+ 1 4026
= 9040 3350
= 4026 142
imp 9041 9042
+ 1 7299
= 9044 13
= 7299 5
imp 9045 9046
all 9047
spec 46 1291 1932
spec 9048 127 9049
spec 9043 142 9050
= 6791 1
+ 4016 4026
= 9053 1
* 612 150
= 9055 1
= 9055 2654
refl 8741
law 9058
subst 9057 25 5 1932 9059
subst 9056 1516 3431 1932 9060
= 1 9055
* 612 128
+ 4016 2654
= 9063 9064
* 619 8
+ 4053 4519
= 9066 9067
all 9068
spec 74 300 1932
spec 9069 17 9070
spec 9065 1 9071
subst 9062 8741 8742 9072 9059
subst 9054 8741 3431 9061 9073
= 6791 9040
= 1 4016
refl 3991
law 9077
subst 9076 3991 142 1932 9078
refl 5786
law 9080
subst 9075 142 3991 9079 9081
subst 9052 8742 3431 9074 9082
mp 9039 9051 9083
mp 1292 9038 9084
intro 9085
mp 9037 1932 9086
intro 9087
gen 9088
mp 122 1932 9089
intro 9090
dne 9091
mp 1295 1932 9092
intro 9093
mp 215 9033 9094
intro 9095
dne 9096
mp 1295 1932 9097
intro 9098
gen 9099
mp 8717 1932 9100
intro 9101
dne 9102
mp 4666 1932 9103
intro 9104
gen 9105
mp 249 1932 9106
intro 9107
dne 9108
intro 9109
intro 9110
gen 9111
gen 9112
gen 9113
mp 1327 8772 9114
intro 9115
spec 229 1 1932
spec 228 0 9117
mp 1316 9118 1932
mp 112 9119 6577
intro 9120
gen 9121
mp 1318 9116 9122
intro 9123
subst 4444 0 5 5190 8778
mp 1299 1932 9125
subst 1386 1 17 1932 3333
subst 4444 17 1 9127 1932
mp 1303 9126 9128
intro 9129
intro 9130
mp 1273 1932 1932
intro 9132
intro 9133
mp 1275 1932 9134
intro 9135
dne 9136
mp 1273 9131 9137
intro 9138
mp 1275 1932 8549
intro 9140
dne 9141
mp 1272 9139 9142
intro 9143
mp 1271 1932 1932
mp 1276 9144 9145
mp 1306 1932 9146
intro 9147
subst 1273 5 17 1932 3365
subst 4444 17 5 9149 1932
mp 1299 1932 9150
subst 4444 0 1 3334 8778
mp 1303 9151 9152
intro 9153
intro 9154
mp 1269 1932 8616
intro 9156
dne 9157
mp 206 9155 9158
intro 9159
mp 1269 1932 6234
intro 9161
dne 9162
mp 1268 9160 9163
intro 9164
mp 1270 9165 1932
mp 1306 1932 9166
intro 9167
mp 1271 9148 9168
intro 9169
dne 9170
intro 9171
imp 5614 207
imp 9173 89
imp 9174 89
imp 1440 89
imp 1439 9176
imp 9177 89
imp 9175 9178
imp 2209 9179
imp 472 9180
imp 4147 207
imp 9182 89
imp 9183 89
imp 3359 89
imp 1272 9185
imp 9186 89
imp 9184 9187
imp 99 9188
imp 461 9189
all 9190
spec 1281 17 1932
spec 9191 5 9192
spec 9181 1 9193
mp 216 9194 1932
mp 99 9195 1932
mp 1277 9172 9196
intro 9197
mp 1284 1932 1932
intro 9199
intro 9200
mp 1286 1932 9201
intro 9202
dne 9203
mp 1284 9198 9204
intro 9205
mp 1286 1932 3406
intro 9207
dne 9208
mp 99 9206 9209
intro 9210
mp 1287 1932 1932
intro 9212
intro 9213
mp 1289 1932 9214
intro 9215
dne 9216
mp 1287 9211 9217
intro 9218
mp 216 1932 1932
intro 9220
intro 9221
mp 1289 1932 9222
intro 9223
dne 9224
mp 216 9219 9225
intro 9226
mp 1290 9227 1932
intro 9228
intro 9229
gen 9230
gen 9231
gen 9232
gen 9233
gen 9234
mp 1313 9124 9235
intro 9236
= 17 25
+ 17 0
= 1 9239
refl 7064
law 9241
subst 9240 7064 5 3385 9242
subst 9238 0 1 3334 9243
subst 1660 8 17 1932 9244
mp 1268 1932 9245
mp 206 9246 1932
intro 9247
mp 1270 1932 9248
intro 9249
dne 9250
intro 9251
= 0 59
spec 3245 59 3246
= 337 163
imp 9255 89
all 9256
imp 9257 89
imp 350 9258
imp 593 9259
spec 357 5 1932
spec 9260 1 9261
= 0 5
imp 9263 89
= 2 17
imp 9265 89
all 9266
imp 9267 89
spec 3023 5 3024
spec 112 5 1932
mp 9268 9269 9270
subst 206 0 5 1932 3029
mp 1272 1932 9272
intro 9273
mp 9264 9271 9274
mp 346 9262 9275
mp 350 9276 6582
mp 354 9254 9277
subst 4655 59 0 1932 4661
mp 9253 9278 9279
intro 9280
dne 9281
mp 206 9252 9282
mp 1276 1932 9283
intro 9284
= 5 13
= 1 8794
refl 2
law 9288
subst 9287 2 1 6135 9289
subst 9286 0 5 5190 9290
subst 119 8 17 1932 9291
mp 1273 8547 9292
intro 9293
mp 1276 1932 9294
intro 9295
mp 4923 9285 9296
intro 9297
dne 9298
intro 9299
intro 9300
intro 9301
gen 9302
gen 9303
gen 9304
mp 1282 9237 9305
intro 9306
imp 1236 952
all 9308
all 9309
imp 9310 1255
imp 9311 89
imp 9312 89
imp 280 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
spec 56 1 1932
s 4712
+ 9323 1
= 9324 1241
imp 9325 89
all 9326
imp 9327 89
+ 1246 4712
= 17 9329
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
imp 9328 9334
imp 9335 89
imp 9336 89
imp 9310 9337
imp 9338 89
imp 9339 89
imp 280 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 979 9348
spec 930 1 1932
spec 929 0 9350
spec 9349 51 9351
spec 335 1 1932
mp 335 9352 9353
subst 9321 55 1 9322 9354
gen 9355
mp 1267 9307 9356
intro 9357
* 5 1927
s 9359
+ 9360 1
= 9361 306
imp 9362 89
all 9363
imp 9364 89
+ 311 9359
= 142 9366
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
imp 9365 9371
imp 9372 89
imp 299 9373
imp 783 9374
all 9375
all 9376
imp 9377 877
imp 9378 89
imp 9379 89
imp 280 9380
imp 9381 89
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
imp 9388 89
all 9389
* 5 2081
s 9391
+ 9392 1
= 9393 306
imp 9394 89
all 9395
imp 9396 89
+ 311 9391
= 142 9398
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
imp 9397 9403
imp 9404 89
imp 299 9405
imp 783 9406
all 9407
all 9408
imp 9409 877
imp 9410 89
imp 9411 89
imp 280 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
spec 935 300 1932
spec 9423 1 9424
= 184 823
imp 9426 89
all 9427
imp 9428 89
imp 9429 9374
all 9430
all 9431
* 3538 5
s 9433
= 3986 9434
imp 9435 89
all 9436
imp 9437 89
* 1 9434
+ 9439 300
= 17 9440
imp 9441 89
all 9442
imp 9443 89
imp 9444 89
imp 9438 9445
imp 9446 89
imp 9447 89
imp 9432 9448
imp 9449 89
imp 9450 89
imp 280 9451
imp 9452 89
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
s 4016
+ 9460 1
= 9461 9434
imp 9462 89
all 9463
imp 9464 89
+ 9439 4016
= 17 9466
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
imp 9465 9471
imp 9472 89
imp 9473 89
imp 9432 9474
imp 9475 89
imp 9476 89
imp 280 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
= 184 1933
imp 9486 89
all 9487
imp 9488 89
imp 9489 9406
all 9490
all 9491
s 4043
+ 9493 1
* 3579 5
s 9495
= 9494 9496
imp 9497 89
all 9498
imp 9499 89
* 1 9496
+ 9501 4043
= 17 9502
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
imp 9500 9507
imp 9508 89
imp 9509 89
imp 9492 9510
imp 9511 89
imp 9512 89
imp 280 9513
imp 9514 89
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
= 765 9496
imp 9522 89
all 9523
imp 9524 89
+ 9501 127
= 17 9526
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
imp 9525 9531
imp 9532 89
imp 9533 89
imp 9492 9534
imp 9535 89
imp 9536 89
imp 280 9537
imp 9538 89
imp 9539 89
all 9540
imp 9541 89
imp 9542 89
all 9543
imp 9544 89
imp 9545 7931
imp 9521 9546
= 184 1927
imp 9548 89
all 9549
imp 9550 89
* 5 1922
s 9552
+ 9553 1
= 9554 306
imp 9555 89
all 9556
imp 9557 89
+ 311 9552
= 142 9559
imp 9560 89
all 9561
imp 9562 89
imp 9563 89
imp 9558 9564
imp 9565 89
imp 299 9566
imp 9551 9567
all 9568
all 9569
s 823
* 9571 5
s 9572
= 662 9573
imp 9574 89
all 9575
imp 9576 89
* 1 9573
+ 9578 142
= 17 9579
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
imp 9577 9584
imp 9585 89
imp 9586 89
imp 9570 9587
imp 9588 89
imp 9589 89
imp 280 9590
imp 9591 89
imp 9592 89
all 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
= 765 9573
imp 9599 89
all 9600
imp 9601 89
+ 9578 127
= 17 9603
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
imp 9602 9608
imp 9609 89
imp 9610 89
imp 9570 9611
imp 9612 89
imp 9613 89
imp 280 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
imp 9622 119
imp 9598 9623
all 9624
* 5 2174
s 9626
+ 9627 1
= 9628 306
imp 9629 89
all 9630
imp 9631 89
+ 311 9626
= 142 9633
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
imp 9632 9638
imp 9639 89
imp 299 9640
imp 1011 9641
all 9642
all 9643
imp 9644 1082
imp 9645 89
imp 9646 89
imp 280 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
all 9653
imp 9654 89
imp 9644 1046
imp 9656 89
imp 9657 89
imp 280 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
imp 9666 119
imp 9655 9667
all 9668
all 9669
spec 1098 612 1932
spec 9670 142 9671
spec 9625 246 9672
spec 9547 17 9673
imp 611 9406
all 9675
all 9676
= 9494 3649
imp 9678 89
all 9679
imp 9680 89
+ 3654 4043
= 17 9682
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
imp 9681 9687
imp 9688 89
imp 9689 89
imp 9677 9690
imp 9691 89
imp 9692 89
imp 280 9693
imp 9694 89
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
all 9699
imp 9700 89
imp 1011 9406
all 9702
all 9703
imp 9704 1046
imp 9705 89
imp 9706 89
imp 280 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
+ 1927 619
= 184 9716
imp 9717 89
all 9718
imp 9719 89
imp 9720 9406
all 9721
all 9722
s 7127
+ 9724 1
+ 823 300
s 9726
* 9727 5
s 9728
= 9725 9729
imp 9730 89
all 9731
imp 9732 89
* 1 9729
+ 9734 7127
= 17 9735
imp 9736 89
all 9737
imp 9738 89
imp 9739 89
imp 9733 9740
imp 9741 89
imp 9742 89
imp 9723 9743
imp 9744 89
imp 9745 89
imp 280 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9715 9754
imp 783 9567
all 9756
all 9757
imp 9758 877
imp 9759 89
imp 9760 89
imp 280 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
+ 2081 612
= 184 9770
imp 9771 89
all 9772
imp 9773 89
imp 9774 9567
all 9775
all 9776
s 4070
+ 9778 1
+ 1933 142
s 9780
* 9781 5
s 9782
= 9779 9783
imp 9784 89
all 9785
imp 9786 89
* 1 9783
+ 9788 4070
= 17 9789
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
imp 9787 9794
imp 9795 89
imp 9796 89
imp 9777 9797
imp 9798 89
imp 9799 89
imp 280 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 9769 9808
all 9809
imp 9489 9374
all 9811
all 9812
= 4011 9496
imp 9814 89
all 9815
imp 9816 89
+ 9501 612
= 17 9818
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
imp 9817 9823
imp 9824 89
imp 9825 89
imp 9813 9826
imp 9827 89
imp 9828 89
imp 280 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
imp 9551 9406
all 9838
all 9839
imp 9840 9611
imp 9841 89
imp 9842 89
imp 280 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 783 9641
all 9852
all 9853
imp 9854 877
imp 9855 89
imp 9856 89
imp 280 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
+ 1922 612
= 184 9866
imp 9867 89
all 9868
imp 9869 89
imp 9870 9641
all 9871
all 9872
+ 1927 142
s 9874
* 9875 5
s 9876
= 1140 9877
imp 9878 89
all 9879
imp 9880 89
* 1 9877
+ 9882 1138
= 17 9883
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
imp 9881 9888
imp 9889 89
imp 9890 89
imp 9873 9891
imp 9892 89
imp 9893 89
imp 280 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
imp 9865 9902
all 9903
all 9904
imp 9851 9905
imp 783 1988
all 9907
all 9908
imp 9909 877
imp 9910 89
imp 9911 89
imp 280 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
all 9918
imp 9919 89
imp 1134 1988
all 9921
all 9922
imp 9923 1158
imp 9924 89
imp 9925 89
imp 280 9926
imp 9927 89
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
all 9932
imp 9933 89
imp 9920 9934
all 9935
all 9936
imp 9769 9937
all 9938
spec 1175 612 1932
spec 9939 300 9940
spec 9906 127 9941
mp 9837 9942 1932
spec 9810 5 9943
spec 9755 1 9944
mp 9388 9945 1932
subst 9701 575 142 1932 9946
mp 9485 9674 9947
mp 9459 9948 1932
= 246 246
= 1550 1548
imp 9951 89
spec 9952 1 1932
mp 9950 9953 5145
intro 9954
subst 1303 246 17 9949 9955
mp 1575 1932 9956
intro 9957
gen 9958
mp 9390 9425 9959
intro 9960
dne 9961
mp 250 1932 9962
intro 9963
gen 9964
mp 146 1932 9965
intro 9966
dne 9967
intro 9968
intro 9969
intro 9970
gen 9971
gen 9972
gen 9973
gen 9974
gen 9975
mp 1232 9358 9976
intro 9977
+ 790 889
= 184 9979
imp 9980 89
all 9981
imp 9982 89
imp 9983 1115
all 9984
all 9985
+ 612 661
s 9987
* 9988 5
s 9989
= 1140 9990
imp 9991 89
all 9992
imp 9993 89
* 1 9990
+ 9995 1138
= 17 9996
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
imp 9994 10001
imp 10002 89
imp 10003 89
imp 9986 10004
imp 10005 89
imp 10006 89
imp 280 10007
imp 10008 89
imp 10009 89
all 10010
imp 10011 89
imp 10012 89
all 10013
imp 10014 89
imp 4383 10015
all 10016
imp 1171 10017
all 10018
imp 284 1027
all 10020
all 10021
imp 10022 968
imp 10023 89
imp 10024 89
imp 280 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
+ 619 0
= 184 10034
imp 10035 89
all 10036
imp 10037 89
imp 10038 1027
all 10039
all 10040
s 1644
+ 10042 1
+ 300 0
s 10044
* 10045 5
s 10046
= 10043 10047
imp 10048 89
all 10049
imp 10050 89
* 1 10047
+ 10052 1644
= 17 10053
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
imp 10051 10058
imp 10059 89
imp 10060 89
imp 10041 10061
imp 10062 89
imp 10063 89
imp 280 10064
imp 10065 89
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 10033 10072
all 10073
ind 1171
+ 790 0
= 184 10076
imp 10077 89
all 10078
imp 10079 89
imp 10080 1115
all 10081
all 10082
+ 612 0
s 10084
* 10085 5
s 10086
= 765 10087
imp 10088 89
all 10089
imp 10090 89
* 1 10087
+ 10092 127
= 17 10093
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
imp 10091 10098
imp 10099 89
imp 10100 89
imp 10083 10101
imp 10102 89
imp 10103 89
imp 280 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
imp 284 1115
all 10113
all 10114
imp 10115 968
imp 10116 89
imp 10117 89
imp 280 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
imp 10126 980
spec 982 127 1932
spec 10127 1 10128
mp 10033 10129 1932
subst 1386 1 51 10130 3333
spec 53 5 1932
subst 5501 51 1 10131 10132
subst 4655 59 5 10133 4661
imp 611 1115
all 10135
all 10136
= 3986 3649
imp 10138 89
all 10139
imp 10140 89
+ 3654 300
= 17 10142
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
imp 10141 10147
imp 10148 89
imp 10149 89
imp 10137 10150
imp 10151 89
imp 10152 89
imp 280 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
all 10159
imp 10160 89
= 1 5960
add0 17
law 10163
refl 9239
law 10165
subst 10162 9239 17 10164 10166
subst 10161 17 9239 10167 1932
subst 10112 5 59 10134 10168
intro 10169
gen 10170
mp 10074 10075 10171
imp 4305 4399
all 10173
all 10174
imp 10175 4325
imp 10176 89
imp 10177 89
imp 280 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
all 10184
imp 10185 89
imp 1180 9374
all 10187
all 10188
imp 10189 4349
imp 10190 89
imp 10191 89
imp 280 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
= 5 7164
imp 10201 89
imp 10200 10202
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
imp 10186 10207
imp 893 9374
all 10209
all 10210
imp 10211 996
imp 10212 89
imp 10213 89
imp 280 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
= 5 7157
imp 10223 89
imp 9715 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
imp 10222 10229
all 10230
spec 1068 142 1932
spec 10231 5 10232
spec 10208 1 10233
mp 4383 10234 1932
+ 823 3538
= 184 10236
imp 10237 89
all 10238
imp 10239 89
imp 10240 4399
all 10241
all 10242
* 612 142
s 10244
+ 10245 1
+ 619 663
s 10247
* 10248 5
s 10249
= 10246 10250
imp 10251 89
all 10252
imp 10253 89
* 1 10250
+ 10255 10244
= 17 10256
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
imp 10254 10261
imp 10262 89
imp 10263 89
imp 10243 10264
imp 10265 89
imp 10266 89
imp 280 10267
imp 10268 89
imp 10269 89
all 10270
imp 10271 89
imp 10272 89
all 10273
imp 10274 89
+ 1933 3579
= 184 10276
imp 10277 89
all 10278
imp 10279 89
imp 10280 9374
all 10281
all 10282
s 9979
* 10284 5
s 10285
= 765 10286
imp 10287 89
all 10288
imp 10289 89
* 1 10286
+ 10291 127
= 17 10292
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
imp 10290 10297
imp 10298 89
imp 10299 89
imp 10283 10300
imp 10301 89
imp 10302 89
imp 280 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
* 246 300
* 1548 612
= 10313 1
* 127 4414
* 142 937
= 10316 1550
subst 1273 5 4414 1932 3365
refl 10315
law 10319
subst 10317 4414 5 10318 10320
* 1 897
= 1 10316
= 10316 1
* 1058 300
spec 5362 300 5364
= 10313 7164
refl 10312
law 10328
subst 10327 246 1058 5369 10329
= 1 10313
spec 5375 300 5376
subst 10331 10312 10315 10332 10329
subst 10324 10312 10325 10330 10333
subst 10324 10325 10322 10326 10334
subst 10323 10315 10322 10335 10320
subst 10314 10325 10322 10326 10330
subst 10314 10322 10315 10336 10337
subst 10314 10315 163 10321 10338
imp 611 9374
all 10340
all 10341
* 4043 823
s 10343
+ 10344 1
= 10345 3649
imp 10346 89
all 10347
imp 10348 89
+ 3654 10343
= 17 10350
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
imp 10349 10355
imp 10356 89
imp 10357 89
imp 10342 10358
imp 10359 89
imp 10360 89
imp 280 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
s 148
+ 142 183
s 1359
= 10372 1
+ 51 7824
+ 300 399
= 1 10375
= 10375 1
+ 51 17
+ 142 10378
+ 51 127
+ 300 10380
= 10381 1
+ 51 148
+ 51 1359
= 10384 337
refl 10383
law 10386
subst 10385 148 7824 8587 10387
+ 300 337
+ 51 6347
= 10389 10390
spec 7515 51 7516
spec 10391 17 10392
subst 10382 10383 10374 10388 10393
= 10375 6347
= 399 1
+ 17 51
spec 7558 51 7559
+ 127 51
= 1 10399
= 10399 1
s 9239
s 5960
= 10403 208
refl 10402
law 10405
subst 10404 9239 17 10164 10406
addS 17 0
law 10408
subst 10401 10402 183 10407 10409
refl 10397
law 10411
subst 10400 10397 183 10410 10412
subst 10396 10397 10378 10398 10413
refl 10371
law 10415
subst 10395 183 10378 10414 10416
subst 10377 10379 10374 10394 10417
subst 10376 10371 10374 10418 10416
+ 7824 51
+ 8501 51
= 10421 1
+ 51 142
+ 17 10423
+ 127 337
+ 51 128
= 10425 10426
+ 142 8
+ 5 143
= 10428 10429
all 10430
spec 34 17 1932
spec 10431 51 10432
spec 10427 142 10433
+ 142 51
+ 17 10435
+ 300 51
+ 127 10437
= 10438 128
spec 7269 51 7270
refl 10436
law 10441
subst 10439 10435 10423 10440 10442
+ 8501 1
+ 127 6347
= 10444 10445
= 8793 10428
all 10447
spec 23 17 1932
spec 10448 142 10449
spec 10446 51 10450
subst 10422 10436 10424 10443 10451
subst 10422 10424 10374 10434 10452
s 7824
= 1 10421
s 8591
s 8506
= 10457 208
refl 10456
law 10459
subst 10458 8591 7824 8593 10460
addS 7824 0
law 10462
subst 10422 10456 10454 10461 10463
refl 10420
law 10465
subst 10455 10420 10454 10464 10466
= 10372 208
refl 10370
law 10469
subst 10468 148 7824 8587 10470
subst 10373 10454 10420 10467 10471
subst 10373 10420 10374 10453 10472
subst 10373 10374 10371 10419 10473
+ 823 619
= 184 10475
imp 10476 89
all 10477
imp 10478 89
imp 10479 4399
all 10480
all 10481
s 2253
* 10483 5
s 10484
= 9461 10485
imp 10486 89
all 10487
imp 10488 89
* 1 10485
+ 10490 4016
= 17 10491
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
imp 10489 10496
imp 10497 89
imp 10498 89
imp 10482 10499
imp 10500 89
imp 10501 89
imp 280 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
+ 1933 790
= 184 10511
imp 10512 89
all 10513
imp 10514 89
imp 10515 9374
all 10516
all 10517
s 1130
* 10519 5
s 10520
= 765 10521
imp 10522 89
all 10523
imp 10524 89
* 1 10521
+ 10526 127
= 17 10527
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
imp 10525 10532
imp 10533 89
imp 10534 89
imp 10518 10535
imp 10536 89
imp 10537 89
imp 280 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
s 10511
= 184 10547
imp 10548 89
all 10549
imp 10550 89
imp 10551 9374
all 10552
all 10553
s 7638
+ 10555 1
s 10519
* 10557 5
s 10558
= 10556 10559
imp 10560 89
all 10561
imp 10562 89
* 1 10559
+ 10564 7638
= 17 10565
imp 10566 89
all 10567
imp 10568 89
imp 10569 89
imp 10563 10570
imp 10571 89
imp 10572 89
imp 10554 10573
imp 10574 89
imp 10575 89
imp 280 10576
imp 10577 89
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
imp 10546 10584
imp 893 9406
all 10586
all 10587
* 127 1933
s 10589
+ 10590 1
= 10591 902
imp 10592 89
all 10593
imp 10594 89
+ 907 10589
= 17 10596
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
imp 10595 10601
imp 10602 89
imp 10603 89
imp 10588 10604
imp 10605 89
imp 10606 89
imp 280 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 9420 10615
all 10616
spec 930 300 1932
spec 10617 148 10618
spec 10585 246 10619
= 9725 10521
imp 10621 89
all 10622
imp 10623 89
+ 10526 7127
= 17 10625
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
imp 10624 10630
imp 10631 89
imp 10632 89
imp 10518 10633
imp 10634 89
imp 10635 89
imp 280 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 10200 10644
spec 10645 1 1932
mp 4413 10646 1932
mp 10510 10620 10647
subst 10369 10370 10371 10474 10648
subst 10311 10312 163 10339 10649
intro 10650
mp 4415 1932 1932
intro 10652
intro 10653
mp 4417 1932 10654
intro 10655
dne 10656
mp 4415 10651 10657
intro 10658
mp 4413 1932 1932
intro 10660
intro 10661
mp 4417 1932 10662
intro 10663
dne 10664
mp 4413 10659 10665
intro 10666
mp 4418 10667 1932
mp 10275 1932 10668
intro 10669
gen 10670
mp 4420 10235 10671
intro 10672
dne 10673
intro 10674
gen 10675
intro 10676
gen 10677
mp 10019 10172 10678
intro 10679
gen 10680
gen 10681
gen 10682
mp 1176 9978 10683
intro 10684
= 662 4311
imp 10686 89
all 10687
imp 10688 89
+ 4316 142
= 17 10690
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
imp 10689 10695
imp 10696 89
imp 10697 89
imp 4308 10698
imp 10699 89
imp 10700 89
imp 280 10701
imp 10702 89
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
all 10707
imp 10708 89
imp 4336 119
imp 10709 10710
all 10711
all 10712
imp 1097 10713
all 10714
= 662 267
imp 10716 89
all 10717
imp 10718 89
+ 272 142
= 17 10720
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
imp 10719 10725
imp 10726 89
imp 10727 89
imp 4281 10728
imp 10729 89
imp 10730 89
imp 280 10731
imp 10732 89
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
imp 4292 119
imp 10739 10740
all 10741
all 10742
ind 1097
imp 10033 980
spec 982 17 1932
spec 10745 1 10746
mp 4292 10747 1932
subst 1386 1 51 10748 3333
spec 10745 5 10746
mp 10739 10750 1932
subst 1660 51 1 10749 10751
intro 10752
intro 10753
gen 10754
gen 10755
mp 10743 10744 10756
= 17 4361
imp 10758 89
imp 4360 10759
imp 10760 89
imp 10761 89
all 10762
= 184 3579
imp 10764 89
all 10765
imp 10766 89
imp 10767 1115
all 10768
all 10769
s 889
* 10771 5
s 10772
= 765 10773
imp 10774 89
all 10775
imp 10776 89
* 1 10773
+ 10778 127
= 17 10779
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
imp 10777 10784
imp 10785 89
imp 10786 89
imp 10770 10787
imp 10788 89
imp 10789 89
imp 280 10790
imp 10791 89
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
all 10796
imp 10797 89
imp 9429 4399
all 10799
all 10800
= 765 9434
imp 10802 89
all 10803
imp 10804 89
+ 9439 127
= 17 10806
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 10805 10811
imp 10812 89
imp 10813 89
imp 10801 10814
imp 10815 89
imp 10816 89
imp 280 10817
imp 10818 89
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 10825 4416
imp 10826 89
imp 10827 89
all 10828
imp 10829 89
imp 10798 10830
imp 893 4399
all 10832
all 10833
imp 10834 996
imp 10835 89
imp 10836 89
imp 280 10837
imp 10838 89
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
all 10843
imp 10844 89
imp 1011 9374
all 10846
all 10847
imp 10848 1046
imp 10849 89
imp 10850 89
imp 280 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
imp 10859 10202
imp 10860 89
imp 10861 89
all 10862
imp 10863 89
imp 10845 10864
all 10865
spec 1068 127 1932
spec 10866 17 10867
spec 10831 5 10868
mp 10709 10869 1932
= 17 4414
imp 10871 89
imp 10825 10872
imp 10873 89
imp 10874 89
all 10875
= 662 10773
imp 10877 89
all 10878
imp 10879 89
+ 10778 142
= 17 10881
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
imp 10880 10886
imp 10887 89
imp 10888 89
imp 10770 10889
imp 10890 89
imp 10891 89
imp 280 10892
imp 10893 89
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
= 184 9571
imp 10901 89
all 10902
imp 10903 89
imp 10904 4399
all 10905
all 10906
s 3538
* 10908 5
s 10909
= 765 10910
imp 10911 89
all 10912
imp 10913 89
* 1 10910
+ 10915 127
= 17 10916
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
imp 10914 10921
imp 10922 89
imp 10923 89
imp 10907 10924
imp 10925 89
imp 10926 89
imp 280 10927
imp 10928 89
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
imp 9813 9534
imp 10936 89
imp 10937 89
imp 280 10938
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
imp 10946 10202
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
imp 10935 10951
spec 10231 127 10232
spec 10952 5 10953
mp 10900 10954 1932
= 7138 1
mp 10871 1932 1932
intro 10957
intro 10958
mp 10873 1932 10959
intro 10960
dne 10961
subst 1440 17 4414 10962 3327
= 7138 7164
= 662 9434
imp 10965 89
all 10966
imp 10967 89
+ 9439 142
= 17 10969
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
imp 10968 10974
imp 10975 89
imp 10976 89
imp 10801 10977
imp 10978 89
imp 10979 89
imp 280 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
= 3986 9496
imp 10989 89
all 10990
imp 10991 89
+ 9501 300
= 17 10993
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
imp 10992 10998
imp 10999 89
imp 11000 89
imp 9813 11001
imp 11002 89
imp 11003 89
imp 280 11004
imp 11005 89
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
imp 10946 1660
imp 11012 11013
imp 9840 9587
imp 11015 89
imp 11016 89
imp 280 11017
imp 11018 89
imp 11019 89
all 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
imp 9851 119
imp 11025 11026
all 11027
spec 11028 5 1932
spec 11014 1 11029
= 127 301
imp 11031 89
imp 10988 11032
mp 10988 1932 1932
intro 11034
intro 11035
mp 11033 1932 11036
intro 11037
dne 11038
mp 10988 11030 11039
mp 10825 1932 1932
intro 11041
intro 11042
mp 10873 1932 11043
intro 11044
dne 11045
mp 10825 11040 11046
refl 301
law 11048
subst 10964 5 1 11047 11049
subst 10956 4414 17 10963 11050
mp 11031 1932 1932
intro 11052
intro 11053
mp 11033 1932 11054
intro 11055
dne 11056
subst 3430 301 17 11051 11057
mp 3972 1932 11058
intro 11059
gen 11060
mp 10876 10955 11061
intro 11062
dne 11063
mp 37 1932 11064
intro 11065
gen 11066
mp 10763 10870 11067
intro 11068
dne 11069
intro 11070
intro 11071
gen 11072
gen 11073
intro 11074
gen 11075
mp 10715 10757 11076
gen 11077
mp 1099 10685 11078
intro 11079
imp 10763 89
= 127 4414
imp 11082 89
imp 10825 11083
imp 11084 89
imp 11085 89
all 11086
imp 11087 89
* 663 17
s 11089
= 7 11090
imp 11091 89
all 11092
imp 11093 89
* 1 11090
+ 11095 5
= 127 11096
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
imp 11094 11101
imp 11102 89
imp 11103 89
all 11104
= 300 292
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
imp 290 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
all 11115
spec 436 5 1932
spec 11116 1 11117
spec 434 127 11118
= 142 7164
imp 11120 89
imp 10946 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
spec 11124 1 1932
= 142 273
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
imp 271 11132
imp 11133 89
= 612 292
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
imp 290 11139
imp 11140 89
= 612 1107
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
imp 1106 11146
imp 11147 89
imp 11141 11148
imp 1180 11149
all 11150
all 11151
= 184 1185
imp 11153 89
all 11154
imp 11155 89
+ 1190 17
= 142 11157
imp 11158 89
all 11159
imp 11160 89
imp 11161 89
imp 11156 11162
imp 11163 89
imp 11164 89
imp 11152 11165
imp 11166 89
imp 11167 89
imp 11134 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
spec 10823 17 1932
* 51 17
s 11175
= 265 11176
imp 11177 89
all 11178
imp 11179 89
* 1 11176
+ 11181 51
= 127 11182
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
imp 11180 11187
imp 11188 89
* 304 142
s 11190
= 1014 11191
imp 11192 89
all 11193
imp 11194 89
* 1 11191
+ 11196 1012
= 300 11197
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
imp 11195 11202
imp 11203 89
imp 847 11204
imp 1011 11205
all 11206
all 11207
imp 11208 11104
imp 11209 89
imp 11210 89
imp 11189 11211
imp 11212 89
spec 11171 5 1932
mp 11189 1932 1932
= 765 3579
imp 11216 89
all 11217
imp 11218 89
= 7 484
imp 11220 89
all 11221
imp 11222 89
* 1 484
+ 11224 5
= 612 11225
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
imp 11223 11230
imp 11231 89
s 399
* 11233 300
s 11234
= 1102 11235
imp 11236 89
all 11237
imp 11238 89
* 1 11235
+ 11240 1100
= 612 11241
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
imp 11239 11246
imp 11247 89
imp 11232 11248
imp 11219 11249
* 304 612
s 11251
= 4386 11252
imp 11253 89
all 11254
imp 11255 89
* 1 11252
+ 11257 4384
= 619 11258
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
imp 11256 11263
imp 11264 89
imp 628 11265
imp 10904 11266
all 11267
spec 11268 5 1932
spec 11250 1 11269
= 7758 3538
imp 11271 89
all 11272
imp 11273 89
= 7813 5
imp 11275 89
all 11276
imp 11277 89
imp 11278 5578
imp 4042 11279
= 662 17
imp 11281 89
all 11282
imp 11283 89
imp 123 6302
imp 11284 11285
all 11286
spec 140 6 1932
spec 11287 612 11288
spec 11280 889 11289
mp 1011 11290 1932
spec 117 612 1932
mp 11274 11291 11292
mp 4305 11270 11293
mp 847 11294 1932
intro 11295
intro 11296
gen 11297
gen 11298
mp 11208 1932 11299
mp 11103 11300 1932
intro 11301
mp 11210 11215 11302
intro 11303
mp 11213 11214 11304
intro 11305
mp 11173 11174 11306
intro 11307
mp 10825 1932 11308
* 4309 17
s 11310
= 939 11311
imp 11312 89
all 11313
imp 11314 89
* 1 11311
+ 11316 937
= 127 11317
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
imp 11315 11322
imp 11323 89
= 662 11311
imp 11325 89
all 11326
imp 11327 89
+ 11316 142
= 127 11329
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
imp 11328 11334
imp 11335 89
* 10771 127
s 11337
= 3986 11338
imp 11339 89
all 11340
imp 11341 89
* 1 11338
+ 11343 300
= 142 11344
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
imp 11342 11349
imp 11350 89
= 7 11338
imp 11352 89
all 11353
imp 11354 89
+ 11343 5
= 142 11356
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
imp 11355 11361
imp 11362 89
imp 11363 3430
imp 11351 11364
* 10908 142
s 11366
= 184 11367
imp 11368 89
all 11369
imp 11370 89
* 1 11367
+ 11372 17
= 300 11373
imp 11374 89
all 11375
imp 11376 89
imp 11377 89
imp 11371 11378
imp 11379 89
= 7 11367
imp 11381 89
all 11382
imp 11383 89
+ 11372 5
= 300 11385
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
imp 11384 11390
imp 11391 89
imp 11392 119
imp 11380 11393
all 11394
= 184 484
imp 11396 89
all 11397
imp 11398 89
+ 11224 17
= 612 11400
imp 11401 89
all 11402
imp 11403 89
imp 11404 89
imp 11399 11405
imp 11406 89
imp 11232 119
imp 11407 11408
all 11409
all 11410
= 619 562
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 560 11416
imp 11417 89
= 619 717
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
imp 716 11423
imp 11424 89
imp 11425 119
imp 11418 11426
all 11427
all 11428
all 11429
spec 730 17 1932
spec 11430 5 11431
spec 11411 661 11432
spec 11395 127 11433
spec 11365 4414 11434
mp 11336 11435 1932
= 3986 663
imp 11437 89
all 11438
imp 11439 89
= 4011 889
imp 11441 89
all 11442
imp 11443 89
* 889 127
s 11445
= 7 11446
imp 11447 89
all 11448
imp 11449 89
* 1 11446
+ 11451 5
= 142 11452
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
imp 11450 11457
imp 11458 89
= 860 11338
imp 11460 89
all 11461
imp 11462 89
+ 11343 858
= 142 11464
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
imp 11463 11469
imp 11470 89
imp 11459 11471
imp 11444 11472
imp 4305 11205
all 11474
spec 11475 142 1932
spec 11473 1 11476
spec 107 661 1932
mp 11440 11477 11478
mp 11103 11479 1932
mp 11324 11436 11480
mp 11082 11309 11481
intro 11482
mp 11085 11127 11483
intro 11484
mp 11126 1932 11485
intro 11486
gen 11487
mp 11105 11119 11488
intro 11489
dne 11490
intro 11491
mp 995 1932 1932
intro 11493
intro 11494
mp 997 1932 11495
intro 11496
dne 11497
mp 995 11492 11498
intro 11499
mp 896 1932 1932
intro 11501
intro 11502
mp 997 1932 11503
intro 11504
dne 11505
mp 896 11500 11506
intro 11507
mp 998 1932 1932
intro 11509
intro 11510
mp 1000 1932 11511
intro 11512
dne 11513
mp 998 11508 11514
intro 11515
mp 280 1932 1932
intro 11517
intro 11518
mp 1000 1932 11519
intro 11520
dne 11521
mp 280 11516 11522
intro 11523
mp 1001 11524 1932
mp 11088 1932 11525
intro 11526
gen 11527
mp 1003 1932 11528
intro 11529
dne 11530
mp 11081 1932 11531
intro 11532
gen 11533
mp 1006 1932 11534
intro 11535
dne 11536
intro 11537
gen 11538
gen 11539
gen 11540
mp 1069 11080 11541
intro 11542
= 662 11176
imp 11544 89
all 11545
imp 11546 89
+ 11181 142
= 127 11548
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
imp 11547 11553
imp 11554 89
= 7 11176
imp 11556 89
all 11557
imp 11558 89
+ 11181 5
= 127 11560
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 11559 11565
imp 11566 89
imp 11567 6177
imp 11555 11568
* 51 127
s 11570
= 184 11571
imp 11572 89
all 11573
imp 11574 89
* 1 11571
+ 11576 17
= 142 11577
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
imp 11575 11582
imp 11583 89
= 7 11571
imp 11585 89
all 11586
imp 11587 89
+ 11576 5
= 142 11589
imp 11590 89
all 11591
imp 11592 89
imp 11593 89
imp 11588 11594
imp 11595 89
imp 11596 119
imp 11584 11597
all 11598
= 612 562
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
imp 560 11604
imp 11605 89
= 612 717
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
imp 716 11611
imp 11612 89
imp 11613 119
imp 11606 11614
all 11615
all 11616
all 11617
spec 730 5 1932
spec 11618 1 11619
spec 728 0 11620
spec 11599 17 11621
spec 11569 51 11622
mp 967 11623 1932
mp 280 11624 1932
intro 11625
mp 967 1932 1932
intro 11627
intro 11628
mp 969 1932 11629
intro 11630
dne 11631
mp 967 11626 11632
intro 11633
mp 955 1932 1932
intro 11635
intro 11636
mp 969 1932 11637
intro 11638
dne 11639
mp 955 11634 11640
intro 11641
mp 970 1932 1932
intro 11643
intro 11644
mp 972 1932 11645
intro 11646
dne 11647
mp 970 11642 11648
intro 11649
mp 972 1932 11519
intro 11651
dne 11652
mp 280 11650 11653
intro 11654
mp 973 11655 1932
mp 4261 1932 11656
intro 11657
gen 11658
mp 975 1932 11659
intro 11660
dne 11661
mp 3238 1932 11662
intro 11663
gen 11664
mp 978 1932 11665
intro 11666
dne 11667
intro 11668
gen 11669
gen 11670
mp 983 11543 11671
intro 11672
imp 1007 89
all 11674
imp 11675 89
imp 934 11676
all 11677
imp 979 89
all 11679
imp 11680 89
ind 934
spec 11679 51 1932
mp 335 11683 9353
intro 11684
mp 11681 11682 11685
imp 4336 89
all 11687
imp 11688 89
spec 11687 4656 1932
s 4924
+ 11691 1
= 11692 4311
imp 11693 89
all 11694
imp 11695 89
+ 4316 4924
= 17 11697
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
imp 11696 11702
imp 11703 89
imp 11704 89
imp 4308 11705
imp 11706 89
imp 11707 89
imp 280 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 1057 11716
s 7206
+ 11718 1
= 11719 902
imp 11720 89
all 11721
imp 11722 89
+ 907 7206
= 17 11724
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
imp 11723 11729
imp 11730 89
imp 11731 89
imp 4372 11732
imp 11733 89
imp 11734 89
imp 280 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
imp 1129 11743
all 11744
spec 930 17 1932
spec 11745 5 11746
spec 11717 1 11747
mp 888 11748 1932
mp 927 11690 11749
intro 11750
mp 11689 1932 11751
intro 11752
gen 11753
mp 933 1932 11754
intro 11755
dne 11756
intro 11757
gen 11758
mp 11678 11686 11759
gen 11760
mp 936 11673 11761
intro 11762
s 4938
+ 11764 1
= 11765 4311
imp 11766 89
all 11767
imp 11768 89
+ 4316 4938
= 17 11770
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
imp 11769 11775
imp 11776 89
imp 11777 89
imp 4308 11778
imp 11779 89
imp 11780 89
imp 280 11781
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
all 11787
imp 11788 89
s 5037
+ 11790 1
= 11791 10773
imp 11792 89
all 11793
imp 11794 89
+ 10778 5037
= 17 11796
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
imp 11795 11801
imp 11802 89
imp 11803 89
imp 10770 11804
imp 11805 89
imp 11806 89
imp 280 11807
imp 11808 89
imp 11809 89
all 11810
imp 11811 89
imp 11812 89
all 11813
imp 11814 89
= 7 481
imp 11816 89
all 11817
imp 11818 89
* 1 481
+ 11820 5
= 612 11821
imp 11822 89
all 11823
imp 11824 89
imp 11825 89
imp 11819 11826
imp 11827 89
imp 11828 299
imp 10767 11829
all 11830
all 11831
imp 11832 89
imp 11803 11833
imp 11834 89
imp 11835 89
all 11836
imp 11837 89
imp 11838 89
all 11839
imp 628 299
imp 10904 11841
all 11842
all 11843
imp 11844 89
imp 10923 11845
imp 11846 89
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
= 823 792
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
imp 789 11858
imp 11859 89
imp 11860 299
imp 783 11861
all 11862
all 11863
imp 11864 89
imp 779 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
all 11873
all 11874
spec 815 5 1932
spec 11875 1 11876
spec 813 399 11877
spec 11853 1778 11878
* 612 790
s 11880
+ 11881 1
= 11882 10910
imp 11883 89
all 11884
imp 11885 89
+ 10915 11880
= 17 11887
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
imp 11886 11892
imp 11893 89
imp 11894 89
imp 10907 11895
imp 11896 89
imp 11897 89
imp 280 11898
imp 11899 89
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
= 184 1992
imp 11907 89
all 11908
imp 11909 89
imp 11910 9374
all 11911
all 11912
* 619 823
s 11914
+ 11915 1
s 3579
* 11917 5
s 11918
= 11916 11919
imp 11920 89
all 11921
imp 11922 89
* 1 11919
+ 11924 11914
= 17 11925
imp 11926 89
all 11927
imp 11928 89
imp 11929 89
imp 11923 11930
imp 11931 89
imp 11932 89
imp 11913 11933
imp 11934 89
imp 11935 89
imp 280 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
all 11942
imp 11943 89
= 127 273
imp 11945 89
all 11946
imp 11947 89
imp 11948 89
imp 271 11949
imp 11950 89
= 300 4391
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
imp 4390 11956
imp 11957 89
imp 11112 11958
imp 10904 11959
all 11960
all 11961
= 127 11887
imp 11963 89
all 11964
imp 11965 89
imp 11966 89
imp 11886 11967
imp 11968 89
imp 11969 89
imp 11962 11970
imp 11971 89
imp 11972 89
imp 11951 11973
imp 11974 89
imp 11975 89
all 11976
imp 11977 89
spec 11942 5 1932
spec 11976 1 1932
= 265 11571
imp 11981 89
all 11982
imp 11983 89
+ 11576 51
= 142 11985
imp 11986 89
all 11987
imp 11988 89
imp 11989 89
imp 11984 11990
imp 11991 89
= 337 889
imp 11993 89
all 11994
imp 11995 89
= 337 3538
imp 11997 89
all 11998
imp 11999 89
* 51 142
s 12001
= 7 12002
imp 12003 89
all 12004
imp 12005 89
* 1 12002
+ 12007 5
= 300 12008
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
imp 12006 12013
imp 12014 89
imp 12015 11567
imp 12000 12016
spec 11831 0 1932
spec 12017 51 12018
spec 341 300 1932
mp 11996 12019 12020
mp 11992 12021 1932
mp 280 1932 12022
= 5 619
imp 12024 89
* 304 300
s 12026
= 1102 12027
imp 12028 89
all 12029
imp 12030 89
* 1 12027
+ 12032 1100
= 612 12033
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
imp 12031 12038
imp 12039 89
+ 304 1
= 12041 3579
imp 12042 89
all 12043
imp 12044 89
+ 11233 1
= 12046 9571
imp 12047 89
all 12048
imp 12049 89
* 11233 612
s 12051
= 7 12052
imp 12053 89
all 12054
imp 12055 89
* 1 12052
+ 12057 5
= 619 12058
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
imp 12056 12063
imp 12064 89
* 11233 142
s 12066
= 7 12067
imp 12068 89
all 12069
imp 12070 89
* 1 12067
+ 12072 5
= 300 12073
imp 12074 89
all 12075
imp 12076 89
imp 12077 89
imp 12071 12078
imp 12079 89
imp 12065 12080
imp 12050 12081
imp 799 11828
imp 11910 12083
all 12084
spec 12085 6 1932
spec 12082 7532 12086
= 12046 6
imp 12088 89
all 12089
imp 12090 89
imp 5578 12091
spec 190 6 1932
spec 12092 619 12093
mp 1180 12094 1932
mp 12045 12087 12095
* 399 612
s 12097
= 7 12098
imp 12099 89
all 12100
imp 12101 89
* 1 12098
+ 12103 5
= 619 12104
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
imp 12102 12109
imp 12110 89
= 4386 12052
imp 12112 89
all 12113
imp 12114 89
+ 12057 4384
= 619 12116
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
imp 12115 12121
imp 12122 89
imp 12111 12123
imp 4069 12124
* 304 619
s 12126
= 9361 12127
imp 12128 89
all 12129
imp 12130 89
* 1 12127
+ 12132 9359
= 790 12133
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
imp 12131 12138
imp 12139 89
imp 799 12140
imp 9489 12141
all 12142
spec 12143 5 1932
spec 12125 1 12144
mp 1180 12145 1932
all 12085
= 184 2715
imp 12148 89
all 12149
imp 12150 89
imp 12151 833
all 12152
all 12153
= 765 9571
imp 12155 89
all 12156
imp 12157 89
imp 724 12111
imp 12158 12159
imp 12154 12160
= 184 3066
imp 12162 89
all 12163
imp 12164 89
* 183 823
s 12166
= 7 12167
imp 12168 89
all 12169
imp 12170 89
* 1 12167
+ 12172 5
= 1933 12173
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
imp 12171 12178
imp 12179 89
imp 12180 799
imp 12165 12181
all 12182
all 12183
imp 11828 799
imp 11910 12185
imp 12184 12186
all 12187
* 183 1933
s 12189
= 7 12190
imp 12191 89
all 12192
imp 12193 89
* 1 12190
+ 12195 5
= 1927 12196
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
imp 12194 12201
imp 12202 89
imp 12203 832
imp 611 12204
all 12205
all 12206
imp 628 832
imp 840 12208
imp 12207 12209
all 12210
all 12211
* 183 1927
s 12213
= 7 12214
imp 12215 89
all 12216
imp 12217 89
* 1 12214
+ 12219 5
= 2081 12220
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
imp 12218 12225
imp 12226 89
= 1933 621
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
imp 618 12232
imp 12233 89
imp 12227 12234
imp 611 12235
all 12236
all 12237
= 790 743
imp 12239 89
all 12240
imp 12241 89
imp 12242 89
imp 741 12243
imp 12244 89
imp 12245 12180
imp 840 12246
imp 12238 12247
all 12248
all 12249
all 12250
* 183 2081
s 12252
= 7 12253
imp 12254 89
all 12255
imp 12256 89
* 1 12253
+ 12258 5
= 1922 12259
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
imp 12257 12264
imp 12265 89
imp 12266 628
imp 611 12267
all 12268
all 12269
imp 847 12203
imp 840 12271
imp 12270 12272
all 12273
all 12274
all 12275
all 12276
= 2174 825
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
imp 822 12282
imp 12283 89
imp 12284 628
imp 611 12285
all 12286
all 12287
= 2081 621
imp 12289 89
all 12290
imp 12291 89
imp 12292 89
imp 618 12293
imp 12294 89
imp 847 12295
imp 840 12296
imp 12288 12297
all 12298
all 12299
all 12300
all 12301
all 12302
spec 856 300 1932
spec 12303 142 12304
spec 12277 127 12305
spec 12251 17 12306
spec 12212 3538 12307
spec 12188 5 12308
spec 12161 1 12309
mp 12147 12310 1932
mp 10767 12311 1932
mp 299 12312 1932
mp 11828 12146 12313
mp 12040 12096 12314
intro 12315
imp 2208 89
all 12317
imp 12318 89
imp 1661 5578
imp 136 12320
spec 225 5 1932
spec 12321 619 12322
= 765 6
imp 12324 89
all 12325
imp 12326 89
imp 12327 136
spec 368 5 1932
spec 12328 619 12329
mp 10767 12330 1932
mp 12319 12323 12331
mp 12025 12332 1932
mp 1180 12316 12333
mp 1114 1932 12334
intro 12335
* 17 1933
s 12337
+ 12338 1
s 6
* 12340 142
s 12341
= 12339 12342
imp 12343 89
all 12344
imp 12345 89
* 1 12342
+ 12347 12337
= 300 12348
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
imp 12346 12353
imp 12354 89
subst 1273 5 619 1932 3365
s 9571
* 12357 142
s 12358
= 4386 12359
imp 12360 89
all 12361
imp 12362 89
* 1 12359
+ 12364 4384
= 300 12365
imp 12366 89
all 12367
imp 12368 89
imp 12369 89
imp 12363 12370
imp 12371 89
* 3579 127
s 12373
= 7 12374
imp 12375 89
all 12376
imp 12377 89
* 1 12374
+ 12379 5
= 142 12380
imp 12381 89
all 12382
imp 12383 89
imp 12384 89
imp 12378 12385
imp 12386 89
= 3539 12374
imp 12388 89
all 12389
imp 12390 89
+ 12379 619
= 142 12392
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
imp 12391 12397
imp 12398 89
* 9571 142
s 12400
= 3580 12401
imp 12402 89
all 12403
imp 12404 89
* 1 12401
+ 12406 790
= 300 12407
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
imp 12405 12412
imp 12413 89
= 7 12401
imp 12415 89
all 12416
imp 12417 89
+ 12406 5
= 300 12419
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
imp 12418 12424
imp 12425 89
imp 12426 3577
imp 12414 12427
* 1992 300
s 12429
= 184 12430
imp 12431 89
all 12432
imp 12433 89
* 1 12430
+ 12435 17
= 612 12436
imp 12437 89
all 12438
imp 12439 89
imp 12440 89
imp 12434 12441
imp 12442 89
= 7 12430
imp 12444 89
all 12445
imp 12446 89
+ 12435 5
= 612 12448
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
imp 12447 12453
imp 12454 89
imp 12455 119
imp 12443 12456
all 12457
= 184 12098
imp 12459 89
all 12460
imp 12461 89
+ 12103 17
= 619 12463
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
imp 12462 12468
imp 12469 89
imp 12111 119
imp 12470 12471
all 12472
all 12473
= 790 562
imp 12475 89
all 12476
imp 12477 89
imp 12478 89
imp 560 12479
imp 12480 89
= 790 717
imp 12482 89
all 12483
imp 12484 89
imp 12485 89
imp 716 12486
imp 12487 89
imp 12488 119
imp 12481 12489
all 12490
all 12491
all 12492
spec 730 127 1932
spec 12493 17 12494
spec 12474 619 12495
spec 12458 612 12496
spec 12428 1 12497
* 3579 300
s 12499
= 3539 12500
imp 12501 89
all 12502
imp 12503 89
* 1 12500
+ 12505 619
= 612 12506
imp 12507 89
all 12508
imp 12509 89
imp 12510 89
imp 12504 12511
imp 12512 89
= 3580 3579
imp 12514 89
all 12515
imp 12516 89
+ 9571 1
= 12518 9571
imp 12519 89
all 12520
imp 12521 89
* 9571 612
s 12523
= 7 12524
imp 12525 89
all 12526
imp 12527 89
* 1 12524
+ 12529 5
= 619 12530
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
imp 12528 12535
imp 12536 89
imp 12537 12426
imp 12522 12538
spec 12085 619 1932
spec 12539 612 12540
spec 107 3538 1932
mp 12517 12541 12542
mp 12513 12543 1932
mp 12399 12498 12544
= 184 525
imp 12546 89
all 12547
imp 12548 89
* 1 525
+ 12550 17
= 300 12551
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
imp 12549 12556
imp 12557 89
subst 12558 5 619 1932 1932
mp 12387 12545 12559
subst 12372 612 1 12560 1932
subst 12355 619 5 12356 12561
mp 1114 1932 12562
intro 12563
mp 12025 12336 12564
intro 12565
dne 12566
intro 12567
intro 12568
gen 12569
gen 12570
mp 10770 1932 12571
mp 11803 12572 1932
intro 12573
mp 11806 12023 12574
intro 12575
mp 11809 11980 12576
intro 12577
mp 11978 11979 12578
intro 12579
intro 12580
mp 11832 1932 1932
intro 12582
intro 12583
mp 11834 1932 12584
intro 12585
dne 12586
mp 11832 12581 12587
intro 12588
mp 11803 1932 1932
intro 12590
intro 12591
mp 11834 1932 12592
intro 12593
dne 12594
mp 11803 12589 12595
intro 12596
mp 11835 12597 1932
mp 11944 1932 12598
intro 12599
gen 12600
mp 11837 1932 12601
intro 12602
dne 12603
mp 11906 1932 12604
intro 12605
gen 12606
mp 11840 11879 12607
intro 12608
dne 12609
intro 12610
mp 779 1932 1932
intro 12612
intro 12613
mp 878 1932 12614
intro 12615
dne 12616
mp 779 12611 12617
intro 12618
mp 876 1932 1932
intro 12620
intro 12621
mp 878 1932 12622
intro 12623
dne 12624
mp 876 12619 12625
intro 12626
mp 879 1932 1932
intro 12628
intro 12629
mp 881 1932 12630
intro 12631
dne 12632
mp 879 12627 12633
intro 12634
mp 881 1932 11519
intro 12636
dne 12637
mp 280 12635 12638
intro 12639
mp 882 12640 1932
mp 11815 1932 12641
intro 12642
gen 12643
mp 884 1932 12644
intro 12645
dne 12646
mp 11789 1932 12647
intro 12648
gen 12649
mp 887 1932 12650
intro 12651
dne 12652
intro 12653
gen 12654
gen 12655
gen 12656
mp 931 11763 12657
intro 12658
* 399 619
s 12660
= 7 12661
imp 12662 89
all 12663
imp 12664 89
* 1 12661
+ 12666 5
= 790 12667
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
imp 12665 12672
imp 12673 89
imp 12674 89
all 12675
imp 832 89
all 12677
imp 12678 89
= 1933 292
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
imp 290 12684
imp 12685 89
imp 12686 89
all 12687
imp 12688 89
all 12689
spec 436 612 1932
spec 12690 300 12691
spec 12679 5 12692
= 184 12661
imp 12694 89
all 12695
imp 12696 89
+ 12666 17
= 790 12698
imp 12699 89
all 12700
imp 12701 89
imp 12702 89
imp 12697 12703
imp 12704 89
* 661 790
s 12706
= 7 12707
imp 12708 89
all 12709
imp 12710 89
* 1 12707
+ 12712 5
= 823 12713
imp 12714 89
all 12715
imp 12716 89
imp 12717 89
imp 12711 12718
imp 12719 89
* 661 612
s 12721
= 184 12722
imp 12723 89
all 12724
imp 12725 89
* 1 12722
+ 12727 17
= 619 12728
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
imp 12726 12733
imp 12734 89
= 7 12722
imp 12736 89
all 12737
imp 12738 89
+ 12727 5
= 619 12740
imp 12741 89
all 12742
imp 12743 89
imp 12744 89
imp 12739 12745
imp 12746 89
imp 12747 119
imp 12735 12748
* 663 619
s 12750
= 184 12751
imp 12752 89
all 12753
imp 12754 89
* 1 12751
+ 12756 17
= 790 12757
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
imp 12755 12762
imp 12763 89
= 7 12751
imp 12765 89
all 12766
imp 12767 89
+ 12756 5
= 790 12769
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
imp 12768 12774
imp 12775 89
imp 12776 119
imp 12764 12777
all 12778
* 399 790
s 12780
= 184 12781
imp 12782 89
all 12783
imp 12784 89
* 1 12781
+ 12786 17
= 823 12787
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
imp 12785 12792
imp 12793 89
= 7 12781
imp 12795 89
all 12796
imp 12797 89
+ 12786 5
= 823 12799
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
imp 12798 12804
imp 12805 89
imp 12806 119
imp 12794 12807
all 12808
all 12809
= 1933 562
imp 12811 89
all 12812
imp 12813 89
imp 12814 89
imp 560 12815
imp 12816 89
= 1933 717
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
imp 716 12822
imp 12823 89
imp 12824 119
imp 12817 12825
all 12826
all 12827
all 12828
spec 730 300 1932
spec 12829 142 12830
spec 12810 17 12831
spec 12779 1 12832
spec 12749 5 12833
imp 12720 12747
imp 3980 12835
imp 783 12181
all 12837
spec 12838 17 1932
spec 12836 1 12839
mp 3962 12840 1932
mp 12674 12841 1932
mp 11232 12834 12842
mp 11407 12843 1932
subst 12720 1 5 12844 1932
mp 12705 1932 12845
intro 12846
gen 12847
mp 12676 12693 12848
intro 12849
dne 12850
intro 12851
intro 12852
intro 12853
gen 12854
gen 12855
gen 12856
gen 12857
gen 12858
gen 12859
gen 12860
mp 857 12659 12861
intro 12862
imp 464 384
imp 350 12864
all 12865
+ 300 17
+ 12867 1
= 12868 5
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
imp 12866 12873
imp 12874 89
imp 12875 89
imp 350 12876
imp 12877 89
imp 12878 89
all 12879
+ 612 127
+ 12881 1
= 12882 5
imp 12883 89
all 12884
imp 12885 89
imp 12886 89
imp 387 12887
imp 12888 89
imp 12889 89
imp 350 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
spec 397 128 1932
spec 12895 5 12896
imp 832 299
imp 1011 12898
all 12899
all 12900
imp 12901 89
imp 1081 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
all 12908
imp 12909 89
imp 799 750
imp 783 12911
all 12912
all 12913
imp 12914 89
all 12915
= 8 300
imp 12917 89
all 12918
imp 12919 89
imp 12920 384
imp 350 12921
all 12922
imp 832 750
imp 1011 12924
all 12925
all 12926
imp 12927 89
all 12928
imp 12929 89
imp 6355 12930
imp 12923 12931
imp 350 12932
= 7758 5
imp 12934 89
all 12935
imp 12936 89
imp 12180 750
imp 611 12938
all 12939
all 12940
imp 12941 89
all 12942
imp 12943 89
imp 12937 12944
imp 387 12945
imp 350 12946
all 12947
= 1927 621
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
imp 618 12953
imp 12954 89
imp 12955 750
imp 611 12956
all 12957
all 12958
imp 12959 89
all 12960
imp 12961 89
imp 11278 12962
imp 387 12963
imp 350 12964
all 12965
all 12966
spec 763 142 1932
spec 12967 127 12968
spec 12948 17 12969
spec 12933 1 12970
mp 350 12971 1932
mp 12866 12972 1932
= 6347 12867
imp 12974 89
all 12975
imp 12976 89
= 2652 12881
imp 12978 89
all 12979
imp 12980 89
imp 12886 6355
imp 12981 12982
= 7758 17
imp 12984 89
all 12985
imp 12986 89
imp 123 12937
imp 12987 12988
all 12989
spec 140 142 1932
spec 12990 7905 12991
spec 12983 1 12992
= 7905 7905
spec 12975 5 1932
refl 7905
law 12996
mp 12994 12995 12997
intro 12998
mp 12977 12993 12999
mp 12872 13000 1932
mp 8357 12973 13001
= 3986 1185
imp 13003 89
all 13004
imp 13005 89
+ 1190 300
= 17 13007
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
imp 13006 13012
imp 13013 89
imp 12180 299
imp 1180 13015
all 13016
all 13017
imp 13018 89
imp 13014 13019
imp 13020 89
imp 13021 89
all 13022
imp 13023 89
imp 13024 89
all 13025
imp 13026 89
* 663 127
s 13028
= 662 13029
imp 13030 89
all 13031
imp 13032 89
* 1 13029
+ 13034 142
= 5 13035
imp 13036 89
all 13037
imp 13038 89
imp 13039 89
imp 13033 13040
imp 13041 89
= 142 11821
imp 13043 89
all 13044
imp 13045 89
imp 13046 89
imp 11819 13047
imp 13048 89
= 127 11821
imp 13050 89
all 13051
imp 13052 89
imp 13053 89
imp 11819 13054
imp 13055 89
imp 13049 13056
imp 1011 13057
all 13058
all 13059
imp 13060 89
imp 13042 13061
imp 13062 89
imp 13063 89
all 13064
imp 12920 516
imp 350 13066
all 13067
imp 6358 597
imp 350 13069
all 13070
* 889 142
s 13072
= 184 13073
imp 13074 89
all 13075
imp 13076 89
* 1 13073
+ 13078 17
= 5 13079
imp 13080 89
all 13081
imp 13082 89
imp 13083 89
imp 13077 13084
imp 13085 89
= 300 621
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
imp 618 13091
imp 13092 89
imp 13093 635
imp 1180 13094
all 13095
all 13096
imp 13097 89
imp 13086 13098
imp 13099 89
imp 13100 89
all 13101
imp 13102 89
imp 380 13103
imp 13071 13104
imp 593 13105
imp 380 468
imp 350 13107
all 13108
= 5 11400
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
imp 11399 13114
imp 13115 89
= 612 792
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
imp 789 13121
imp 13122 89
= 127 792
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
imp 789 13128
imp 13129 89
imp 13123 13130
imp 611 13131
all 13132
all 13133
imp 13134 89
imp 13116 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
imp 464 13140
imp 13109 13141
imp 460 13142
all 13143
spec 651 1 1932
spec 650 5 13145
spec 13144 127 13146
spec 13106 17 13147
mp 346 13148 1932
mp 13068 13149 1932
= 12882 17
imp 13151 89
all 13152
imp 13153 89
= 128 12881
imp 13155 89
all 13156
imp 13157 89
+ 619 142
= 143 13159
imp 13160 89
all 13161
imp 13162 89
+ 13159 1
= 13164 5
imp 13165 89
all 13166
imp 13167 89
imp 13168 735
imp 13163 13169
spec 8360 12867 8361
spec 13170 5 13171
+ 17 300
= 13173 12867
spec 13156 300 1932
spec 7558 300 7559
mp 13174 13175 13176
intro 13177
mp 13158 13172 13178
mp 13154 13179 1932
mp 132 13150 13180
= 4011 9434
imp 13182 89
all 13183
imp 13184 89
+ 9439 612
= 17 13186
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
imp 13185 13191
imp 13192 89
imp 12203 299
imp 9429 13194
all 13195
all 13196
imp 13197 89
imp 13193 13198
imp 13199 89
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
all 13204
imp 13205 89
spec 13204 1 1932
imp 832 13056
imp 1011 13208
all 13209
all 13210
imp 13211 89
imp 13042 13212
imp 13213 89
spec 13022 17 1932
mp 13042 1932 1932
= 300 12104
imp 13217 89
all 13218
imp 13219 89
imp 13220 89
imp 12102 13221
imp 13222 89
= 142 12104
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
imp 12102 13228
imp 13229 89
imp 13223 13230
imp 4042 13231
= 300 792
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
imp 789 13237
imp 13238 89
imp 13123 13239
imp 9429 13240
all 13241
spec 13242 5 1932
spec 13232 1 13243
mp 1011 13244 1932
* 399 823
s 13246
= 7 13247
imp 13248 89
all 13249
imp 13250 89
* 1 13247
+ 13252 5
= 1933 13253
imp 13254 89
all 13255
imp 13256 89
imp 13257 89
imp 13251 13258
imp 13259 89
imp 13260 13223
imp 4042 13261
imp 12203 13123
imp 9429 13263
all 13264
spec 13265 5 1932
spec 13262 1 13266
mp 1011 13267 1932
mp 832 13268 1932
mp 13049 13245 13269
intro 13270
intro 13271
gen 13272
gen 13273
mp 13211 13216 13274
intro 13275
mp 13214 13215 13276
intro 13277
mp 13024 13207 13278
intro 13279
intro 13280
mp 13060 1932 1932
intro 13282
intro 13283
mp 13062 1932 13284
intro 13285
dne 13286
mp 13060 13281 13287
intro 13288
intro 13216
intro 13290
mp 13062 1932 13291
intro 13292
dne 13293
mp 13042 13289 13294
intro 13295
mp 13063 13296 1932
mp 13206 1932 13297
intro 13298
gen 13299
mp 13065 13181 13300
intro 13301
dne 13302
mp 13027 1932 13303
intro 13304
gen 13305
mp 12916 13002 13306
intro 13307
dne 13308
intro 13309
mp 12872 1932 1932
intro 13311
intro 13312
mp 12874 1932 13313
intro 13314
dne 13315
mp 12872 13310 13316
intro 13317
mp 12866 1932 1932
intro 13319
intro 13320
mp 12874 1932 13321
intro 13322
dne 13323
mp 12866 13318 13324
intro 13325
mp 12875 1932 1932
intro 13327
intro 13328
mp 12877 1932 13329
intro 13330
dne 13331
mp 12875 13326 13332
intro 13333
mp 350 1932 1932
intro 13335
intro 13336
mp 12877 1932 13337
intro 13338
dne 13339
mp 350 13334 13340
intro 13341
mp 12878 13342 1932
mp 12910 1932 13343
intro 13344
gen 13345
mp 12880 12897 13346
intro 13347
dne 13348
gen 13349
gen 13350
gen 13351
gen 13352
mp 816 12863 13353
intro 13354
imp 799 13056
imp 1701 13356
all 13357
all 13358
imp 13359 89
all 13360
imp 13361 89
imp 380 13362
all 13363
spec 13363 5 1932
mp 5443 13365 5469
intro 13366
= 184 661
imp 13368 89
all 13369
imp 13370 89
imp 13371 13356
all 13372
all 13373
imp 13374 89
all 13375
imp 13376 89
imp 523 13377
imp 13363 13378
all 13379
imp 284 751
all 13381
all 13382
imp 13383 89
all 13384
imp 13385 89
imp 9268 13386
ind 13363
= 0 292
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
imp 290 13393
imp 13394 89
imp 11828 13395
imp 284 13396
all 13397
all 13398
spec 13384 0 1932
= 184 17
imp 13401 89
all 13402
imp 13403 89
spec 196 5 1932
= 765 0
imp 13406 89
all 13407
imp 13408 89
imp 112 5578
imp 13409 13410
spec 11287 0 11288
spec 13411 5 13412
mp 284 13413 1932
mp 9268 13414 9270
mp 13404 13405 13415
intro 13416
dne 13417
intro 13418
intro 13419
gen 13420
gen 13421
mp 13399 13400 13422
intro 13423
intro 13424
mp 13387 13388 13425
mp 380 1932 1932
= 184 663
imp 13428 89
all 13429
imp 13430 89
imp 832 635
imp 13431 13432
all 13433
all 13434
imp 13435 89
all 13436
imp 13437 89
imp 12111 89
all 13439
imp 799 89
all 13441
imp 13442 89
= 823 292
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
imp 290 13448
imp 13449 89
imp 13450 89
all 13451
imp 13452 89
all 13453
spec 436 300 1932
spec 13454 142 13455
spec 13443 5 13456
imp 12180 13130
imp 893 13458
all 13459
all 13460
imp 13461 89
all 13462
imp 13463 89
* 661 300
s 13465
= 184 13466
imp 13467 89
all 13468
imp 13469 89
* 1 13466
+ 13471 17
= 5 13472
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
imp 13470 13477
imp 13478 89
imp 13239 13130
imp 783 13480
all 13481
all 13482
imp 13483 89
imp 13479 13484
imp 13485 89
imp 13486 89
all 13487
imp 12920 1763
imp 350 13489
all 13490
* 663 612
s 13492
= 184 13493
imp 13494 89
all 13495
imp 13496 89
* 1 13493
+ 13498 17
= 5 13499
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
imp 13497 13504
imp 13505 89
= 612 825
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
imp 822 13511
imp 13512 89
= 127 825
imp 13514 89
all 13515
imp 13516 89
imp 13517 89
imp 822 13518
imp 13519 89
imp 13513 13520
imp 1011 13521
all 13522
all 13523
imp 13524 89
imp 13506 13525
imp 13526 89
imp 13527 89
all 13528
imp 13529 89
imp 12920 13530
imp 13491 13531
imp 5619 13532
imp 380 4481
imp 350 13534
all 13535
= 5 12698
imp 13537 89
all 13538
imp 13539 89
imp 13540 89
imp 12697 13541
imp 13542 89
= 619 12173
imp 13544 89
all 13545
imp 13546 89
imp 13547 89
imp 12171 13548
imp 13549 89
= 127 12173
imp 13551 89
all 13552
imp 13553 89
imp 13554 89
imp 12171 13555
imp 13556 89
imp 13550 13557
imp 611 13558
all 13559
all 13560
imp 13561 89
imp 13543 13562
imp 13563 89
imp 13564 89
all 13565
imp 13566 89
imp 6358 13567
imp 13536 13568
imp 5647 13569
all 13570
= 790 621
imp 13572 89
all 13573
imp 13574 89
imp 13575 89
imp 618 13576
imp 13577 89
imp 13578 635
imp 611 13579
all 13580
all 13581
imp 13582 89
imp 607 13583
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
imp 380 13588
imp 600 13589
imp 593 13590
all 13591
all 13592
spec 651 5 1932
spec 13593 127 13594
spec 13571 17 13595
spec 13533 1 13596
mp 460 13597 1932
imp 2183 89
all 13599
imp 13600 89
imp 13601 1763
imp 350 13602
spec 13603 1 1932
mp 350 13604 1932
= 143 612
imp 13606 89
all 13607
imp 13608 89
imp 8357 123
imp 5549 13610
spec 140 1 1932
spec 139 127 13612
spec 13611 300 13613
mp 464 13614 1932
mp 13609 13615 1932
mp 6358 13605 13616
intro 13617
intro 13618
gen 13619
mp 471 13598 13620
= 7758 142
imp 13622 89
all 13623
imp 13624 89
imp 11278 123
imp 12319 13626
spec 139 612 13612
spec 13627 127 13628
* 661 619
s 13630
= 7 13631
imp 13632 89
all 13633
imp 13634 89
* 1 13631
+ 13636 5
= 790 13637
imp 13638 89
all 13639
imp 13640 89
imp 13641 89
imp 13635 13642
imp 13643 89
imp 8648 89
all 13645
imp 13646 89
imp 13644 13647
imp 2244 89
all 13649
imp 13650 89
imp 832 13651
all 13652
imp 2280 89
all 13654
imp 13655 89
imp 12686 13656
all 13657
all 13658
spec 656 612 1932
spec 13659 300 13660
spec 13653 17 13661
spec 13648 1 13662
mp 12111 13663 1932
mp 13601 13629 13664
mp 13625 13665 1932
mp 464 13621 13666
imp 12203 13520
imp 4305 13668
all 13669
all 13670
imp 13671 89
all 13672
imp 13673 89
spec 13672 1 1932
= 5 300
imp 13676 89
= 765 619
imp 13678 89
all 13679
imp 13680 89
= 612 12799
imp 13682 89
all 13683
imp 13684 89
imp 13685 89
imp 12798 13686
imp 13687 89
= 142 12799
imp 13689 89
all 13690
imp 13691 89
imp 13692 89
imp 12798 13693
imp 13694 89
imp 13688 13695
imp 13681 13696
= 300 12173
imp 13698 89
all 13699
imp 13700 89
imp 13701 89
imp 12171 13702
imp 13703 89
imp 13550 13704
imp 1180 13705
all 13706
spec 13707 5 1932
spec 13697 1 13708
mp 783 13709 1932
* 399 1933
s 13711
= 7 13712
imp 13713 89
all 13714
imp 13715 89
* 1 13712
+ 13717 5
= 1927 13718
imp 13719 89
all 13720
imp 13721 89
imp 13722 89
imp 13716 13723
imp 13724 89
imp 13725 13688
imp 13681 13726
imp 12227 13550
imp 1180 13728
all 13729
spec 13730 5 1932
spec 13727 1 13731
mp 783 13732 1932
mp 12180 13733 1932
mp 13239 13710 13734
intro 13735
spec 12321 300 12322
spec 12328 300 12329
mp 893 13738 1932
mp 5554 13737 13739
mp 13677 13740 1932
mp 783 13736 13741
mp 13130 1932 13742
intro 13743
* 6 790
s 13745
= 184 13746
imp 13747 89
all 13748
imp 13749 89
* 1 13746
+ 13751 17
= 142 13752
imp 13753 89
all 13754
imp 13755 89
imp 13756 89
imp 13750 13757
imp 13758 89
subst 1273 5 300 1932 3365
* 889 823
s 13761
= 7 13762
imp 13763 89
all 13764
imp 13765 89
* 1 13762
+ 13767 5
= 1933 13768
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
imp 13766 13773
imp 13774 89
* 3538 790
s 13776
= 7 13777
imp 13778 89
all 13779
imp 13780 89
* 1 13777
+ 13782 5
= 142 13783
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
imp 13781 13788
imp 13789 89
= 662 13762
imp 13791 89
all 13792
imp 13793 89
+ 13767 142
= 1933 13795
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
imp 13794 13800
imp 13801 89
* 3538 1933
s 13803
= 3986 13804
imp 13805 89
all 13806
imp 13807 89
* 1 13804
+ 13809 300
= 1927 13810
imp 13811 89
all 13812
imp 13813 89
imp 13814 89
imp 13808 13815
imp 13816 89
= 7 13804
imp 13818 89
all 13819
imp 13820 89
+ 13809 5
= 1927 13822
imp 13823 89
all 13824
imp 13825 89
imp 13826 89
imp 13821 13827
imp 13828 89
imp 13829 3430
imp 13817 13830
* 3579 1927
s 13832
= 184 13833
imp 13834 89
all 13835
imp 13836 89
* 1 13833
+ 13838 17
= 2081 13839
imp 13840 89
all 13841
imp 13842 89
imp 13843 89
imp 13837 13844
imp 13845 89
= 7 13833
imp 13847 89
all 13848
imp 13849 89
+ 13838 5
= 2081 13851
imp 13852 89
all 13853
imp 13854 89
imp 13855 89
imp 13850 13856
imp 13857 89
imp 13858 119
imp 13846 13859
all 13860
* 399 2081
s 13862
= 184 13863
imp 13864 89
all 13865
imp 13866 89
* 1 13863
+ 13868 17
= 1922 13869
imp 13870 89
all 13871
imp 13872 89
imp 13873 89
imp 13867 13874
imp 13875 89
= 7 13863
imp 13877 89
all 13878
imp 13879 89
+ 13868 5
= 1922 13881
imp 13882 89
all 13883
imp 13884 89
imp 13885 89
imp 13880 13886
imp 13887 89
imp 13888 119
imp 13876 13889
all 13890
all 13891
= 2174 562
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
imp 560 13897
imp 13898 89
= 2174 717
imp 13900 89
all 13901
imp 13902 89
imp 13903 89
imp 716 13904
imp 13905 89
imp 13906 119
imp 13899 13907
all 13908
all 13909
all 13910
spec 730 823 1932
spec 13911 790 13912
spec 13892 300 13913
spec 13861 127 13914
spec 13831 1 13915
mp 13802 13916 1932
mp 13775 13917 1932
subst 13790 127 1 13918 1932
intro 13919
* 6 1933
s 13921
= 184 13922
imp 13923 89
all 13924
imp 13925 89
* 1 13922
+ 13927 17
= 1927 13928
imp 13929 89
all 13930
imp 13931 89
imp 13932 89
imp 13926 13933
imp 13934 89
subst 3353 300 5 13760 3355
subst 13935 5 300 13936 1932
mp 13775 13920 13937
subst 13759 300 5 13760 13938
mp 13130 1932 13939
intro 13940
mp 13677 13744 13941
intro 13942
dne 13943
intro 13944
intro 13945
gen 13946
gen 13947
mp 13461 13675 13948
intro 13949
intro 13950
mp 13483 1932 1932
intro 13952
intro 13953
mp 13485 1932 13954
intro 13955
dne 13956
mp 13483 13951 13957
intro 13958
mp 13479 1932 1932
intro 13960
intro 13961
mp 13485 1932 13962
intro 13963
dne 13964
mp 13479 13959 13965
intro 13966
mp 13486 13967 1932
mp 13674 1932 13968
intro 13969
gen 13970
mp 13488 13667 13971
intro 13972
dne 13973
mp 13464 1932 13974
intro 13975
gen 13976
mp 13440 13457 13977
intro 13978
dne 13979
mp 13438 1932 13980
intro 13981
gen 13982
mp 13361 13427 13983
intro 13984
dne 13985
intro 13986
= 25 183
imp 13988 89
all 13989
imp 13990 89
imp 201 123
imp 13991 13992
spec 139 208 13612
spec 13993 17 13994
spec 117 1 1932
mp 117 13995 13996
mp 523 13997 1932
mp 380 13987 13998
intro 13999
intro 14000
gen 14001
mp 13380 13426 14002
mp 13364 13367 14003
intro 14004
intro 14005
intro 14006
gen 14007
gen 14008
gen 14009
gen 14010
mp 764 13355 14011
intro 14012
+ 570 5
= 14014 300
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
imp 716 14019
imp 14020 89
+ 570 17
= 14022 300
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
imp 560 14027
imp 14028 89
= 765 13466
imp 14030 89
all 14031
imp 14032 89
* 13466 1
+ 14034 127
= 14035 612
imp 14036 89
all 14037
imp 14038 89
imp 14039 89
imp 14033 14040
imp 14041 89
= 7 13466
imp 14043 89
all 14044
imp 14045 89
+ 14034 5
= 14047 612
imp 14048 89
all 14049
imp 14050 89
imp 14051 89
imp 14046 14052
imp 14053 89
imp 14054 1660
imp 14042 14055
* 13493 1
+ 14057 17
= 14058 619
imp 14059 89
all 14060
imp 14061 89
imp 14062 89
imp 13497 14063
imp 14064 89
= 7 13493
imp 14066 89
all 14067
imp 14068 89
+ 14057 5
= 14070 619
imp 14071 89
all 14072
imp 14073 89
imp 14074 89
imp 14069 14075
imp 14076 89
imp 14077 119
imp 14065 14078
all 14079
= 687 790
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
imp 686 14085
imp 14086 89
= 405 790
imp 14088 89
all 14089
imp 14090 89
imp 14091 89
imp 403 14092
imp 14093 89
imp 14094 119
imp 14087 14095
all 14096
all 14097
spec 706 142 1932
spec 14098 285 14099
spec 14080 5 14100
spec 14056 1 14101
+ 13471 5
= 612 14103
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
imp 14046 14108
imp 14109 89
imp 14110 14054
* 614 1
+ 14112 5
= 14113 619
imp 14114 89
all 14115
imp 14116 89
imp 14117 89
imp 618 14118
imp 14119 89
imp 628 14120
all 14121
= 790 292
imp 14123 89
all 14124
imp 14125 89
imp 14126 89
imp 290 14127
imp 14128 89
= 419 790
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
imp 290 14134
imp 14135 89
imp 14129 14136
all 14137
all 14138
spec 711 142 1932
spec 14139 127 14140
spec 14122 17 14141
spec 14111 5 14142
mp 569 14143 1932
mp 14029 14102 14144
spec 14111 1 14142
mp 724 14146 1932
mp 14021 14145 14147
intro 14148
intro 14149
gen 14150
gen 14151
gen 14152
gen 14153
gen 14154
mp 731 14013 14155
intro 14156
mp 290 1932 1932
intro 14158
intro 14159
mp 298 1932 14160
intro 14161
dne 14162
mp 290 1932 14163
mp 296 1932 1932
intro 14165
intro 14166
mp 298 1932 14167
intro 14168
dne 14169
spec 14024 1 1932
* 528 5
+ 14172 17
= 14173 1
subst 3320 142 292 1932 3322
= 14173 42
= 570 561
spec 66 286 1932
spec 14177 1 14178
refl 419
law 14180
subst 14176 418 291 14179 14181
subst 14174 292 142 14175 14182
mp 420 14171 14183
intro 14184
mp 14026 1932 14185
intro 14186
gen 14187
mp 295 14170 14188
intro 14189
dne 14190
mp 423 14164 14191
intro 14192
intro 14193
gen 14194
gen 14195
gen 14196
gen 14197
mp 712 14157 14198
intro 14199
imp 673 89
all 14201
+ 668 17
= 669 14203
= 3350 3317
= 142 127
imp 14205 14206
spec 6478 17 6479
spec 14207 668 14208
+ 11089 142
= 14210 1
* 663 1
+ 14212 127
+ 11089 127
= 14213 14214
= 765 663
imp 14216 89
all 14217
imp 14218 89
= 662 889
imp 14220 89
all 14221
imp 14222 89
+ 1031 127
= 14224 612
+ 14212 142
= 14226 612
imp 14227 219
imp 14225 14228
imp 14223 14229
= 3986 3538
imp 14231 89
all 14232
imp 14233 89
+ 1184 142
= 14235 619
* 889 1
+ 14237 300
= 14238 619
imp 14239 219
imp 14236 14240
imp 14234 14241
all 14242
= 4011 3579
imp 14244 89
all 14245
imp 14246 89
+ 9433 300
= 14248 790
* 3538 1
+ 14250 17
= 14251 790
imp 14252 219
imp 14249 14253
imp 14247 14254
all 14255
all 14256
= 662 9571
imp 14258 89
all 14259
imp 14260 89
+ 9495 127
= 14262 823
* 3579 1
+ 14264 17
= 14265 823
imp 14266 219
imp 14263 14267
imp 14261 14268
all 14269
all 14270
all 14271
all 6408
spec 681 300 1932
spec 14273 142 14274
spec 14272 17 14275
spec 14257 127 14276
spec 14243 1 14277
spec 14230 5 14278
mp 14219 14279 1932
mp 673 14280 1932
mp 670 14281 1932
mp 123 8266 14282
= 3986 889
imp 14284 89
all 14285
imp 14286 89
= 14210 612
= 14213 612
imp 14289 380
imp 14288 14290
imp 14287 14291
= 4011 3538
imp 14293 89
all 14294
imp 14295 89
+ 1184 300
= 14297 619
+ 14237 142
= 14299 619
imp 14300 219
imp 14298 14301
imp 14296 14302
all 14303
= 3539 3579
imp 14305 89
all 14306
imp 14307 89
+ 9433 612
= 14309 790
imp 14310 14253
imp 14308 14311
all 14312
all 14313
spec 14272 127 14275
spec 14314 17 14315
spec 14304 5 14316
spec 14292 1 14317
mp 667 14318 1932
mp 670 14319 1932
mp 673 14320 1932
mp 219 14283 14321
subst 1273 5 1 14322 3365
subst 1386 1 5 14323 3333
refl 14203
law 14325
subst 14215 5 1 14324 14326
= 1 14224
refl 672
law 14329
subst 14328 672 300 1932 14330
subst 3481 672 14203 14327 14331
subst 14211 300 14203 14332 1932
mp 14204 14209 14333
mp 3972 1932 14334
intro 14335
gen 14336
mp 14202 1932 14337
intro 14338
dne 14339
mp 37 1932 14340
intro 14341
gen 14342
mp 690 1932 14343
intro 14344
dne 14345
intro 14346
mp 698 1932 1932
intro 14348
intro 14349
mp 700 1932 14350
intro 14351
dne 14352
mp 698 14347 14353
intro 14354
mp 403 1932 1932
intro 14356
intro 14357
mp 700 1932 14358
intro 14359
dne 14360
mp 403 14355 14361
intro 14362
mp 701 14363 1932
intro 14364
mp 691 1932 1932
intro 14366
intro 14367
mp 693 1932 14368
intro 14369
dne 14370
mp 691 14365 14371
intro 14372
intro 8193
intro 14374
mp 693 1932 14375
intro 14376
dne 14377
mp 686 14373 14378
intro 14379
mp 694 14380 1932
intro 14381
intro 14382
gen 14383
gen 14384
gen 14385
gen 14386
mp 707 14200 14387
intro 14388
s 14210
+ 14390 1
= 14391 14210
imp 14392 89
all 14393
imp 14394 89
spec 196 669 1932
+ 14224 1
= 14397 14210
imp 14398 89
all 14399
imp 14400 89
= 14391 14224
imp 14402 89
all 14403
imp 14404 89
+ 11445 300
s 14406
+ 14407 1
* 889 17
+ 14409 142
= 14408 14410
imp 14411 89
all 14412
imp 14413 89
+ 14410 1
= 14415 5
imp 14416 89
all 14417
imp 14418 89
= 14408 5
imp 14420 89
all 14421
imp 14422 89
imp 14419 14423
imp 14414 14424
* 3538 142
+ 14426 612
s 14427
+ 14428 1
= 14429 17
imp 14430 89
all 14431
imp 14432 89
= 14429 5
imp 14434 89
all 14435
imp 14436 89
imp 123 14437
imp 14433 14438
all 14439
s 669
spec 140 14441 1932
spec 14440 672 14442
spec 14425 669 14443
+ 11089 663
+ 14445 1
= 14446 14224
imp 14447 89
all 14448
imp 14449 89
= 14391 14445
imp 14451 89
all 14452
imp 14453 89
+ 11445 889
= 14408 14455
imp 14456 89
all 14457
imp 14458 89
+ 14455 1
= 14460 5
imp 14461 89
all 14462
imp 14463 89
imp 14464 14423
imp 14459 14465
+ 668 661
spec 14440 14467 14442
spec 14466 672 14468
+ 11089 661
+ 14470 1
= 14471 14445
imp 14472 89
all 14473
imp 14474 89
= 14391 14470
imp 14476 89
all 14477
imp 14478 89
+ 11445 663
= 14408 14480
imp 14481 89
all 14482
imp 14483 89
+ 14480 1
= 14485 5
imp 14486 89
all 14487
imp 14488 89
imp 14489 14423
imp 14484 14490
+ 668 399
spec 14440 14492 14442
spec 14491 14467 14493
= 14441 14492
= 14390 1
imp 14496 14423
spec 125 14441 1932
spec 14497 14492 14498
= 1 14470
addS 668 127
law 14501
refl 14492
law 14503
subst 14500 14492 14441 14502 14504
mp 14495 14499 14505
mp 14479 14494 14506
+ 11089 1
= 14508 11089
imp 14509 89
all 14510
imp 14511 89
+ 11445 1
= 14513 11445
imp 14514 89
all 14515
imp 14516 89
+ 11445 5
= 14485 14518
imp 14519 89
all 14520
imp 14521 89
imp 6539 14522
imp 14517 14523
+ 14426 1
= 14525 14426
imp 14526 89
all 14527
imp 14528 89
+ 14426 17
+ 14530 1
+ 14426 5
= 14531 14532
imp 14533 89
all 14534
imp 14535 89
imp 123 14536
imp 14529 14537
all 14538
+ 12499 1
= 14540 127
imp 14541 89
all 14542
imp 14543 89
+ 12499 17
+ 14545 1
= 14546 150
imp 14547 89
all 14548
imp 14549 89
imp 123 14550
imp 14544 14551
all 14552
all 14553
spec 159 668 1932
spec 14554 668 14555
spec 14539 399 14556
spec 14524 661 14557
spec 107 668 1932
mp 14512 14558 14559
mp 667 14560 1932
mp 14475 14507 14561
mp 14454 14469 14562
+ 1031 1
= 14564 14224
imp 14565 89
all 14566
imp 14567 89
= 14446 1031
imp 14569 89
all 14570
imp 14571 89
= 14460 14409
imp 14573 89
all 14574
imp 14575 89
+ 14409 1
= 14577 5
imp 14578 89
all 14579
imp 14580 89
imp 14581 14464
imp 14576 14582
+ 14426 3538
+ 14584 1
= 14585 17
imp 14586 89
all 14587
imp 14588 89
= 14585 5
imp 14590 89
all 14591
imp 14592 89
imp 123 14593
imp 14589 14594
all 14595
spec 140 14467 1932
spec 14596 671 14597
spec 14583 672 14598
* 663 183
+ 14600 1
= 14601 1031
imp 14602 89
all 14603
imp 14604 89
= 14446 14600
imp 14606 89
all 14607
imp 14608 89
* 889 399
= 14460 14610
imp 14611 89
all 14612
imp 14613 89
+ 14610 1
= 14615 5
imp 14616 89
all 14617
imp 14618 89
imp 14619 14464
imp 14614 14620
* 661 6
spec 14596 14622 14597
spec 14621 671 14623
= 14467 14622
= 14445 1
imp 14626 14464
spec 125 14467 1932
spec 14627 14622 14628
= 1 14600
mulS 661 5
law 14631
refl 14622
law 14633
subst 14630 14622 14467 14632 14634
mp 14625 14629 14635
mp 14609 14624 14636
= 14615 1184
imp 14638 89
all 14639
imp 14640 89
imp 5578 14641
imp 11444 14642
= 3539 3538
imp 14644 89
all 14645
imp 14646 89
* 3538 17
+ 14648 1
= 14649 9433
imp 14650 89
all 14651
imp 14652 89
imp 123 14653
imp 14647 14654
all 14655
= 3580 127
imp 14657 89
all 14658
imp 14659 89
* 3579 17
+ 14661 1
= 14662 163
imp 14663 89
all 14664
imp 14665 89
imp 123 14666
imp 14660 14667
all 14668
all 14669
spec 172 661 1932
spec 14670 661 14671
spec 14656 6 14672
spec 14643 1 14673
mp 11440 14674 11478
mp 201 14675 1932
mp 14605 14637 14676
mp 14572 14599 14677
= 672 672
spec 14566 17 1932
mp 14679 14680 14330
intro 14681
mp 14568 14678 14682
mp 14450 14563 14683
mp 14405 14444 14684
= 672 669
= 14224 1
imp 14687 14419
spec 125 672 1932
spec 14688 669 14689
= 1 14210
refl 669
law 14692
subst 14691 669 300 1932 14693
subst 14687 300 669 14694 1932
mp 14686 14690 14695
mp 14401 14685 14696
mp 14395 14396 14697
intro 14698
imp 219 89
spec 659 1 1932
spec 658 5 14701
mp 14700 14702 1932
mp 201 14699 14703
intro 14704
dne 14705
intro 14706
intro 14707
intro 14708
gen 14709
gen 14710
gen 14711
gen 14712
gen 14713
gen 14714
mp 682 14389 14715
intro 14716
imp 1386 89
spec 225 1 1932
spec 224 5 14719
mp 219 14720 9020
imp 1660 136
spec 125 5 1932
spec 14722 1 14723
subst 1386 1 5 1932 3333
mp 119 14724 14725
mp 123 1932 14726
intro 14727
mp 14718 14721 14728
intro 14729
gen 14730
gen 14731
mp 660 14717 14732
intro 14733
+ 5 291
= 14735 142
spec 5547 291 1932
* 5 528
+ 17 14738
= 14739 1
spec 6065 291 6066
subst 14740 292 142 14175 14741
mp 14736 14737 14742
intro 14743
mp 5549 1932 14744
intro 14745
gen 14746
mp 295 14170 14747
intro 14748
dne 14749
intro 14750
gen 14751
gen 14752
gen 14753
gen 14754
mp 657 14734 14755
intro 14756
s 6432
* 14758 1
* 13466 17
s 14760
= 14759 14761
imp 14762 89
all 14763
imp 14764 89
imp 1612 14765
all 14766
imp 14767 89
all 14768
imp 219 468
imp 350 14770
all 14771
* 6 612
s 14773
* 14774 1
* 12098 17
s 14776
= 14775 14777
imp 14778 89
all 14779
imp 14780 89
imp 523 14781
all 14782
imp 14783 89
all 14784
imp 14785 89
imp 14772 14786
imp 460 14787
spec 542 17 1932
spec 14788 5 14789
mp 593 14790 1932
mp 600 14791 1932
+ 13471 127
= 5 14793
imp 14794 89
all 14795
imp 14796 89
imp 14797 89
imp 14033 14798
imp 14799 89
imp 799 13130
imp 783 14801
all 14802
all 14803
imp 14804 89
imp 14800 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
s 14172
* 527 300
+ 14812 17
* 14811 14813
+ 300 14814
= 14815 562
imp 14816 89
all 14817
imp 14818 89
imp 14819 89
imp 560 14820
imp 14821 89
* 13493 127
s 14823
* 13492 619
+ 14825 142
* 14824 14826
+ 619 14827
= 14828 621
imp 14829 89
all 14830
imp 14831 89
imp 14832 89
imp 618 14833
imp 14834 89
imp 628 14835
imp 611 14836
all 14837
all 14838
imp 14839 89
imp 14822 14840
imp 14841 89
s 418
* 285 142
+ 14844 5
* 14843 14845
+ 142 14846
spec 14808 14847 1932
= 25 527
imp 14849 89
all 14850
imp 14851 89
imp 136 12327
spec 190 5 1932
spec 14853 285 14854
= 143 527
imp 14856 89
all 14857
imp 14858 89
imp 8357 136
imp 6346 14860
= 143 17
imp 14862 89
all 14863
imp 14864 89
imp 123 735
imp 14865 14866
all 14867
spec 140 5 1932
spec 14868 127 14869
spec 14861 285 14870
mp 5463 14871 1932
+ 12001 1
= 14873 527
imp 14874 89
all 14875
imp 14876 89
= 143 12001
imp 14878 89
all 14879
imp 14880 89
* 51 300
= 6347 14882
imp 14883 89
all 14884
imp 14885 89
+ 14882 1
= 14887 5
imp 14888 89
all 14889
imp 14890 89
imp 14891 8357
imp 14886 14892
= 2652 17
imp 14894 89
all 14895
imp 14896 89
imp 123 6355
imp 14897 14898
all 14899
spec 140 127 1932
spec 14900 11570 14901
spec 14893 285 14902
= 127 11570
spec 8893 11570 8894
= 1 12001
spec 56 127 1932
refl 11570
law 14908
subst 14906 11570 127 14907 14909
mp 14904 14905 14910
mp 14881 14903 14911
imp 3435 89
all 14913
imp 14914 89
= 14887 668
imp 14916 89
all 14917
imp 14918 89
imp 8357 14919
imp 6298 14920
= 337 663
imp 14922 89
all 14923
imp 14924 89
+ 11175 1
= 14926 1031
imp 14927 89
all 14928
imp 14929 89
imp 123 14930
imp 14925 14931
all 14932
= 14926 163
imp 14934 89
all 14935
imp 14936 89
imp 123 14937
imp 593 14938
all 14939
all 14940
spec 172 51 1932
spec 14941 183 14942
spec 14933 127 14943
spec 14921 127 14944
spec 341 17 1932
mp 6294 14945 14946
spec 107 127 1932
mp 14915 14947 14948
mp 14877 14912 14949
mp 14859 14872 14950
mp 14852 14855 14951
mp 560 1932 14952
* 1 14845
+ 14954 142
* 14955 286
+ 14956 5
= 14847 14957
spec 14817 14955 1932
s 570
* 14960 14813
+ 300 14961
* 1 14813
+ 14963 300
* 14964 528
+ 14965 17
= 14962 14966
s 14034
* 13465 612
+ 14969 5
* 14968 14970
+ 612 14971
* 1 14970
+ 14973 612
* 14974 13466
+ 14975 5
= 14972 14976
all 14977
s 14057
* 13492 17
+ 14980 5
* 14979 14981
+ 17 14982
* 1 14981
+ 14984 17
* 14985 13493
+ 14986 5
= 14983 14987
all 14988
all 14989
spec 555 285 1932
spec 14990 142 14991
spec 14978 5 14992
spec 14967 1 14993
mp 14958 14959 14994
intro 14995
mp 14819 14953 14996
intro 14997
mp 14822 1932 14998
= 14112 14827
imp 15000 89
all 15001
imp 15002 89
* 12661 1
= 15004 5
imp 15005 89
all 15006
imp 15007 89
+ 790 5
= 15009 12698
imp 15010 89
all 15011
imp 15012 89
imp 15013 89
imp 12697 15014
imp 15015 89
imp 15008 15016
imp 12705 15017
+ 14969 127
* 14761 15019
= 184 12707
imp 15021 89
all 15022
imp 15023 89
+ 12712 17
= 823 15025
imp 15026 89
all 15027
imp 15028 89
imp 15029 89
imp 15024 15030
imp 15031 89
* 12707 1
= 15033 5
imp 15034 89
all 15035
imp 15036 89
+ 823 5
= 15038 15025
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
imp 15024 15043
imp 15044 89
imp 15037 15045
imp 15032 15046
all 15047
= 184 13247
imp 15049 89
all 15050
imp 15051 89
+ 13252 17
= 1933 15053
imp 15054 89
all 15055
imp 15056 89
imp 15057 89
imp 15052 15058
imp 15059 89
* 13247 1
= 15061 5
imp 15062 89
all 15063
imp 15064 89
+ 1933 5
= 15066 15053
imp 15067 89
all 15068
imp 15069 89
imp 15070 89
imp 15052 15071
imp 15072 89
imp 15065 15073
imp 15060 15074
all 15075
all 15076
= 1927 562
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
imp 560 15082
imp 15083 89
+ 1927 5
= 15085 562
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
imp 560 15090
imp 15091 89
imp 574 15092
imp 15084 15093
all 15094
all 15095
all 15096
spec 588 612 1932
spec 15097 300 15098
spec 15077 5 15099
spec 15048 1 15100
spec 15018 15020 15101
mp 628 15102 1932
= 14112 14824
imp 15104 89
all 15105
imp 15106 89
* 889 619
s 15108
* 15109 142
s 15110
= 15004 15111
imp 15112 89
all 15113
imp 15114 89
* 15111 5
= 15004 15116
imp 15117 89
all 15118
imp 15119 89
imp 15115 15120
= 15033 17
imp 15122 89
all 15123
imp 15124 89
= 15033 69
imp 15126 89
all 15127
imp 15128 89
imp 15125 15129
all 15130
spec 365 14758 1932
spec 15131 14761 15132
spec 15121 15019 15133
* 6 619
s 15135
* 15136 1
= 15137 15111
imp 15138 89
all 15139
imp 15140 89
imp 4000 15141
spec 15142 5 1932
mp 611 15143 1932
mp 15107 15134 15144
mp 15003 15103 15145
intro 15146
intro 15147
gen 15148
gen 15149
mp 14839 14999 15150
intro 15151
mp 14842 14848 15152
intro 15153
mp 14810 1932 15154
intro 15155
gen 15156
mp 14769 14792 15157
intro 15158
dne 15159
intro 15160
intro 15161
intro 15162
gen 15163
gen 15164
gen 15165
gen 15166
mp 652 14757 15167
intro 15168
mp 560 1932 1932
intro 15170
intro 15171
mp 568 1932 15172
intro 15173
dne 15174
mp 560 1932 15175
mp 566 1932 1932
intro 15177
intro 15178
mp 568 1932 15179
intro 15180
dne 15181
+ 612 17
= 15183 14793
imp 15184 89
all 15185
imp 15186 89
= 14034 17
imp 15188 89
all 15189
+ 619 127
+ 13498 142
= 15191 15192
imp 15193 89
all 15194
imp 15195 89
* 8 13466
+ 15197 127
= 15183 15198
spec 15194 8 1932
* 18 13493
+ 15201 142
= 3317 15202
* 5 13466
+ 15204 127
refl 612
law 15206
subst 4512 612 15205 1932 15207
* 17 13493
+ 15209 142
+ 15210 1
= 15211 15202
* 13493 5
= 1 15213
refl 14034
law 15215
subst 15214 14034 17 1932 15216
subst 1440 17 14034 15217 3327
+ 15210 15213
= 15219 1
* 1 5012
* 5 5012
+ 301 127
+ 15222 15223
+ 5 15224
+ 4414 15225
+ 15221 15226
+ 1 15227
= 1 15202
= 15202 1
+ 15222 301
+ 5 15231
+ 4414 15232
+ 15221 15233
+ 1 15234
+ 15235 127
* 5 5074
* 17 5074
+ 15238 7138
+ 17 15239
+ 937 15240
+ 15237 15241
+ 5 15242
+ 15243 142
= 15244 1
+ 15234 127
+ 1 15246
+ 15242 142
+ 5 15248
= 15249 8
= 15248 1
+ 15233 127
+ 15221 15252
+ 15241 142
+ 15237 15254
+ 15237 1
= 15255 15256
= 15254 1
+ 15232 127
+ 4414 15259
+ 15240 142
+ 937 15261
+ 937 1
= 15262 15263
= 15261 1
+ 15231 127
+ 5 15266
+ 15239 142
+ 17 15268
= 15269 25
+ 15239 1
+ 7138 1
+ 15238 15272
= 15271 15273
* 612 619
* 127 15275
+ 15276 5
+ 15277 1
+ 15276 8
= 15278 15279
all 15280
spec 23 15222 1932
spec 15281 301 15282
spec 15274 127 15283
refl 15267
law 15285
subst 15270 15266 15224 15284 15286
+ 15240 1
+ 17 15271
= 15288 15289
+ 127 8
= 174 15291
all 15292
spec 23 5 1932
spec 15293 15231 15294
spec 15290 127 15295
subst 15265 15267 15225 15287 15296
refl 15260
law 15298
subst 15264 15259 15225 15297 15299
+ 15241 1
+ 937 15288
= 15301 15302
+ 7278 5
+ 15304 1
+ 7278 8
= 15305 15306
all 15307
spec 23 4414 1932
spec 15308 15232 15309
spec 15303 127 15310
subst 15258 15260 15226 15300 15311
refl 15253
law 15313
subst 15257 15252 15226 15312 15314
+ 15242 1
+ 15237 15301
= 15316 15317
* 17 15275
+ 15319 5
+ 15320 1
+ 15319 8
= 15321 15322
all 15323
spec 23 15221 1932
spec 15324 15233 15325
spec 15318 127 15326
subst 15251 15253 15227 15315 15327
refl 15247
law 15329
subst 15250 15246 15227 15328 15330
+ 15243 1
+ 5 15316
= 15332 15333
spec 23 1 1932
spec 22 15234 15335
spec 15334 127 15336
subst 15245 15247 15228 15331 15337
= 15202 3350
= 15201 1
+ 5012 300
+ 51 15341
* 13 15342
+ 5074 612
+ 51 15344
* 7969 15345
= 15346 1
+ 15221 4414
+ 1 15348
+ 15349 15232
+ 15237 937
+ 5 15351
+ 15352 15240
= 15353 1
+ 15348 15232
+ 1 15355
+ 15351 15240
+ 5 15357
= 15358 8
+ 15351 1
+ 15237 15263
= 15360 15361
spec 15324 4414 15325
spec 15362 15232 15363
refl 15356
law 15365
subst 15359 15355 15234 15364 15366
+ 15352 1
+ 5 15360
= 15368 15369
spec 22 15348 15335
spec 15370 15232 15371
subst 15354 15356 15235 15367 15372
* 1 15342
* 5 15342
+ 15374 15375
* 5 15345
* 17 15345
+ 15377 15378
= 15379 1
+ 15349 15375
+ 15352 15378
= 15382 15368
= 15378 1
* 5 51
* 5 15341
+ 15385 15386
* 17 15344
+ 4775 15388
= 15389 1
+ 5 15386
+ 17 15388
= 15392 25
+ 5074 1
* 17 15394
+ 15238 70
= 15395 15396
* 127 8
+ 163 246
= 15398 15399
all 15400
spec 74 5 1932
spec 15401 5012 15402
spec 15397 300 15403
refl 15391
law 15405
subst 15393 15386 15231 15404 15406
+ 1 15388
= 15389 15408
refl 15387
law 15410
subst 15409 15385 5 10132 15411
subst 15390 15391 15232 15407 15412
* 17 337
+ 4775 70
= 15414 15415
spec 15401 51 15402
spec 15416 15341 15417
subst 15384 15387 15232 15413 15418
refl 15381
law 15420
subst 15383 15375 15232 15419 15421
+ 1 15378
= 15379 15423
= 15377 1
* 1 15341
+ 52 15426
* 5 15344
+ 15385 15428
= 15429 1
+ 1 15426
+ 5 15428
= 15432 8
* 5 15394
+ 15237 59
= 15434 15435
spec 74 1 1932
spec 73 5012 15437
spec 15436 300 15438
refl 15431
law 15440
subst 15433 15426 15348 15439 15441
+ 1 15428
= 15429 15443
spec 53 1 1932
refl 15427
law 15446
subst 15444 52 1 15445 15447
subst 15430 15431 15349 15442 15448
* 5 337
+ 15385 59
= 15450 15451
spec 73 51 15437
spec 15452 15341 15453
subst 15425 15427 15349 15449 15454
refl 15376
law 15456
subst 15424 15374 15349 15455 15457
subst 15380 15381 15350 15422 15458
* 7969 1
+ 59 70
= 15460 15461
spec 80 1 1932
spec 79 5 15463
spec 15462 15342 15464
subst 15347 15376 15350 15459 15465
subst 15347 15350 15235 15373 15466
* 13 13466
* 7969 13493
= 15469 15460
= 13493 1
+ 15341 51
+ 15344 51
= 15473 1
+ 51 300
+ 5012 15475
+ 5074 337
+ 51 15394
= 15477 15478
+ 15275 8
+ 15275 1
+ 5 15481
= 15480 15482
all 15483
spec 34 5012 1932
spec 15484 51 15485
spec 15479 300 15486
+ 5012 10437
+ 612 51
+ 5074 15489
= 15490 15394
spec 7629 51 7630
refl 15488
law 15493
subst 15491 10437 15475 15492 15494
+ 15344 1
+ 5074 2652
= 15496 15497
+ 15275 5
+ 15499 1
= 15500 15480
all 15501
spec 23 5012 1932
spec 15502 300 15503
spec 15498 51 15504
subst 15474 15488 15476 15495 15505
subst 15474 15476 15342 15487 15506
s 15341
= 1 15473
+ 15341 0
s 15510
+ 15344 0
s 15512
= 15513 208
add0 15341
law 15515
refl 15511
law 15517
subst 15514 15510 15341 15516 15518
addS 15341 0
law 15520
subst 15474 15511 15508 15519 15521
refl 15472
law 15523
subst 15509 15472 15508 15522 15524
= 13493 208
= 13492 1
* 10423 300
* 15475 612
= 15529 1
+ 300 5012
spec 7629 5012 7630
+ 14882 5012
* 51 612
+ 15534 5074
+ 1 5074
= 15535 15536
spec 56 300 1932
refl 15533
law 15539
subst 15537 14882 300 15538 15540
* 15475 1
+ 55 1291
= 15542 15543
* 3260 1
+ 55 59
= 15545 15546
all 15547
spec 80 51 1932
spec 15548 142 15549
spec 15544 300 15550
subst 15530 15533 15531 15541 15551
subst 15530 15531 15341 15532 15552
= 13492 7164
= 663 1
= 1 10437
= 10437 1
+ 142 0
s 15558
= 10045 208
add0 142
law 15561
refl 15559
law 15563
subst 15560 15558 142 15562 15564
addS 142 0
law 15566
subst 15557 15559 661 15565 15567
refl 10435
law 15569
subst 15556 10435 661 15568 15570
subst 15555 10435 10423 10440 15571
refl 13465
law 15573
subst 15554 661 10423 15572 15574
subst 15527 15528 15341 15553 15575
refl 13466
law 15577
subst 15526 13465 15341 15576 15578
subst 15471 15508 15472 15525 15579
subst 15471 15472 15342 15507 15580
refl 15468
law 15582
subst 15470 13466 15342 15581 15583
= 15201 13498
refl 15197
law 15586
subst 15585 8 13 7991 15587
subst 15340 15468 15343 15584 15588
subst 15340 15343 15235 15467 15589
refl 15198
law 15591
subst 15339 15197 15235 15590 15592
subst 15230 15236 15228 15338 15593
subst 15229 15198 15228 15594 15592
+ 15225 15349
+ 7138 142
+ 15238 15597
+ 17 15598
+ 15599 15352
= 15600 1
+ 4414 15224
+ 15221 15602
+ 1 15603
+ 5 15604
+ 937 15598
+ 15237 15606
+ 5 15607
+ 17 15608
= 15609 1
+ 5 15603
+ 1 15611
+ 17 15607
+ 5 15613
= 15614 8
= 15613 1
+ 5 15602
+ 15221 15617
+ 17 15606
+ 15237 15619
= 15620 15256
+ 17 15263
+ 937 25
= 15622 15623
+ 5 128
= 15291 15625
all 15626
spec 34 5 1932
spec 15627 4414 15628
spec 15624 15224 15629
refl 15618
law 15631
subst 15621 15617 15226 15630 15632
+ 17 15256
+ 15237 25
= 15634 15635
spec 15627 15221 15628
spec 15636 15602 15637
subst 15616 15618 15227 15633 15638
refl 15612
law 15640
subst 15615 15611 15227 15639 15641
spec 15627 1 15628
spec 32 15603 15643
subst 15610 15612 15228 15642 15644
+ 15224 15349
+ 5 15646
+ 15598 15352
+ 17 15648
= 15649 25
= 15648 1
+ 4414 15223
+ 15221 15652
+ 1 15653
+ 15222 15654
+ 937 15597
+ 15237 15656
+ 5 15657
+ 15238 15658
= 15659 1
+ 15222 15653
+ 1 15661
+ 15238 15657
+ 5 15663
= 15664 8
= 15663 1
+ 15222 15652
+ 15221 15667
+ 15238 15656
+ 15237 15669
= 15670 15256
+ 15238 15263
+ 15238 1
+ 937 15673
= 15672 15674
+ 15276 1
+ 5 15676
= 15279 15677
all 15678
spec 34 15222 1932
spec 15679 4414 15680
spec 15675 15223 15681
refl 15668
law 15683
subst 15671 15667 15602 15682 15684
+ 15238 15256
+ 15237 15673
= 15686 15687
spec 15679 15221 15680
spec 15688 15652 15689
subst 15666 15668 15603 15685 15690
refl 15662
law 15692
subst 15665 15661 15603 15691 15693
+ 15238 8
+ 5 15673
= 15695 15696
spec 15679 1 15680
spec 15697 15653 15698
subst 15660 15662 15604 15694 15699
+ 15223 15349
+ 15222 15701
+ 15597 15352
+ 15238 15703
= 15704 15673
= 15703 1
+ 4414 127
+ 15221 15707
+ 1 15708
+ 301 15709
+ 937 142
+ 15237 15711
+ 5 15712
+ 7138 15713
= 15714 1
+ 301 15708
+ 1 15716
+ 7138 15712
+ 5 15718
= 15719 8
= 15718 1
+ 301 15707
+ 15221 15722
+ 7138 15711
+ 15237 15724
= 15725 15256
+ 7138 15263
+ 937 15272
= 15727 15728
+ 7206 8
+ 7206 1
+ 5 15731
= 15730 15732
all 15733
spec 34 301 1932
spec 15734 4414 15735
spec 15729 127 15736
refl 15723
law 15738
subst 15726 15722 15652 15737 15739
+ 7138 15256
+ 15237 15272
= 15741 15742
spec 15734 15221 15735
spec 15743 15707 15744
subst 15721 15723 15653 15740 15745
refl 15717
law 15747
subst 15720 15716 15653 15746 15748
+ 7138 8
+ 5 15272
= 15750 15751
spec 15734 1 15735
spec 15752 15708 15753
subst 15715 15717 15654 15749 15754
+ 127 15349
+ 301 15756
+ 142 15352
+ 7138 15758
= 15759 15272
= 15758 1
+ 127 15348
+ 1 15762
+ 142 15351
+ 5 15764
= 15765 8
= 15764 1
+ 127 4414
+ 15221 15768
+ 142 937
+ 15237 15770
= 15771 15256
spec 7146 4414 7147
refl 15769
law 15774
subst 15772 15768 15707 15773 15775
+ 142 15256
+ 15237 143
= 15777 15778
+ 300 8
+ 5 6347
= 15780 15781
all 15782
spec 34 127 1932
spec 15783 15221 15784
spec 15779 4414 15785
subst 15767 15769 15708 15776 15786
refl 15763
law 15788
subst 15766 15762 15708 15787 15789
spec 15783 1 15784
spec 10430 15348 15791
subst 15761 15763 15709 15790 15792
refl 15757
law 15794
subst 15760 15756 15709 15793 15795
+ 15597 1
+ 7138 143
= 15797 15798
+ 7206 5
+ 15800 1
= 15801 15730
all 15802
spec 23 301 1932
spec 15803 127 15804
spec 15799 15349 15805
subst 15706 15757 15710 15796 15806
subst 15706 15710 15654 15755 15807
refl 15702
law 15809
subst 15705 15701 15654 15808 15810
+ 15598 1
+ 15238 15797
= 15812 15813
spec 15281 15223 15282
spec 15814 15349 15815
subst 15651 15702 15655 15811 15816
subst 15651 15655 15604 15700 15817
refl 15647
law 15819
subst 15650 15646 15604 15818 15820
+ 15599 1
+ 17 15812
= 15822 15823
spec 15293 15224 15294
spec 15824 15349 15825
subst 15601 15647 15605 15821 15826
subst 15601 15605 15228 15645 15827
+ 15225 14034
+ 15599 15213
= 15830 15822
= 15213 1
* 15342 1
* 15345 5
= 15834 1
* 15341 1
+ 55 15836
* 15344 5
+ 266 15838
= 15839 1
+ 1 15836
+ 5 15838
= 15842 8
= 15838 1
+ 5293 1291
* 5074 5
+ 15846 4026
= 15847 1
+ 15221 1291
+ 15237 4026
= 15850 15256
= 2654 7164
spec 66 300 1932
spec 15852 1 15853
refl 15849
law 15855
subst 15851 1291 4414 15854 15856
= 15847 9040
= 15846 1
* 142 4414
* 300 937
= 15861 1
* 4361 300
* 301 1
* 5 1291
= 15864 15865
spec 85 142 5363
spec 15866 300 15867
* 1550 300
* 1516 612
= 15870 7164
spec 5242 1 5243
refl 15869
law 15873
subst 15871 1550 4361 15872 15874
= 1 15870
* 4026 1
* 612 59
= 15877 15878
all 15879
spec 86 142 1932
spec 15880 1 15881
spec 5278 300 15882
subst 15876 15869 15860 15883 15874
subst 15862 15869 15863 15875 15884
subst 15862 15863 15221 15868 15885
* 300 4026
= 15887 1291
refl 5294
law 15889
subst 15888 1291 4414 15854 15890
* 5074 1
* 300 2654
= 15892 15893
spec 15880 300 15881
spec 15894 1 15895
subst 15859 5294 15860 15891 15896
subst 15859 15860 15221 15886 15897
refl 15845
law 15899
subst 15858 5293 15221 15898 15900
subst 15848 15849 15348 15857 15901
* 15344 1
+ 15892 2654
= 15903 15904
* 15499 1
* 15275 1
+ 15907 59
= 15906 15908
all 15909
spec 80 5012 1932
spec 15910 300 15911
spec 15905 1 15912
subst 15844 15845 15348 15902 15913
refl 15841
law 15915
subst 15843 15836 15348 15914 15916
+ 1 15838
= 15839 15918
refl 15837
law 15920
subst 15919 55 1 9322 15921
subst 15840 15841 15349 15917 15922
* 15345 1
+ 55 15903
= 15924 15925
spec 15548 15341 15549
spec 15926 1 15927
subst 15835 15837 15349 15923 15928
= 15213 64
subst 15930 13466 15342 15581 15216
subst 15832 15833 15349 15929 15931
refl 15829
law 15933
subst 15831 14034 15349 15932 15934
+ 1 15213
= 15219 15936
= 15210 1
= 15210 3350
= 15209 1
= 15209 70
refl 15204
law 15942
subst 15941 13466 15342 15581 15943
subst 15940 15375 15232 15419 15944
refl 15205
law 15946
subst 15939 15204 15232 15945 15947
subst 15938 15259 15225 15297 15948
+ 15205 14034
refl 15950
law 15951
subst 15937 15205 15225 15949 15952
subst 15220 15829 15596 15935 15953
subst 15220 15596 15228 15828 15954
subst 15220 15228 15198 15595 15955
subst 15212 14034 17 15218 15956
subst 15203 15205 612 15208 15957
mp 15199 15200 15958
intro 15959
mp 15196 1932 15960
intro 15961
gen 15962
mp 15190 1932 15963
intro 15964
dne 15965
mp 15187 1932 15966
intro 15967
gen 15968
mp 565 15182 15969
intro 15970
dne 15971
mp 579 15176 15972
intro 15973
intro 15974
intro 15975
gen 15976
gen 15977
gen 15978
gen 15979
gen 15980
mp 589 15169 15981
intro 15982
* 766 1645
+ 127 15984
= 15985 1
* 1 4970
* 127 127
* 17 15988
* 1 15989
+ 17 1783
+ 5 15991
+ 15990 15992
+ 5346 15993
+ 15987 15994
+ 64 15995
* 5 1645
+ 15997 127
* 15998 661
+ 15999 17
= 1 16000
= 16000 1
+ 15990 15991
+ 5346 16003
+ 15987 16004
+ 64 16005
+ 16006 5
* 5 1778
* 142 142
* 127 16009
* 5 16010
+ 127 4712
+ 16011 16012
+ 5246 16013
+ 16008 16014
+ 4740 16015
+ 16016 17
= 16017 1
+ 16005 5
+ 64 16019
+ 16015 17
+ 4740 16021
+ 4740 1
= 16022 16023
= 16021 1
+ 16004 5
+ 15987 16026
+ 16014 17
+ 16008 16028
+ 16008 1
= 16029 16030
= 16028 1
+ 16003 5
+ 5346 16033
+ 16013 17
+ 5246 16035
+ 5246 1
= 16036 16037
= 16035 1
+ 15991 5
+ 15990 16040
+ 16012 17
+ 16011 16042
+ 16011 1
= 16043 16044
= 16042 1
+ 5 1783
+ 17 16047
+ 127 25
+ 17 128
= 16049 16050
spec 10431 5 10432
spec 16051 1783 16052
+ 1783 5
+ 17 16054
+ 4712 17
+ 127 16056
= 16057 128
+ 4712 1
+ 1 4712
= 16059 16060
spec 15 1783 1932
spec 16061 5 16062
refl 16055
law 16064
subst 16058 16054 16047 16063 16065
+ 16012 1
+ 127 16059
= 16067 16068
spec 10448 1783 10449
spec 16069 5 16070
subst 16046 16055 16048 16066 16071
subst 16046 16048 15992 16053 16072
refl 16041
law 16074
subst 16045 16040 15992 16073 16075
+ 16013 1
+ 16011 16067
= 16077 16078
* 300 300
* 142 16080
* 17 16081
+ 16082 5
+ 16083 1
+ 16082 8
= 16084 16085
all 16086
spec 23 15990 1932
spec 16087 15991 16088
spec 16079 5 16089
subst 16039 16041 15993 16076 16090
refl 16034
law 16092
subst 16038 16033 15993 16091 16093
+ 16014 1
+ 5246 16077
= 16095 16096
* 17 5012
+ 16098 5
+ 16099 1
+ 16098 8
= 16100 16101
all 16102
spec 23 5346 1932
spec 16103 16003 16104
spec 16097 5 16105
subst 16032 16034 15994 16094 16106
refl 16027
law 16108
subst 16031 16026 15994 16107 16109
+ 16015 1
+ 16008 16095
= 16111 16112
* 17 897
+ 16114 5
+ 16115 1
+ 16114 8
= 16116 16117
all 16118
spec 23 15987 1932
spec 16119 16004 16120
spec 16113 5 16121
subst 16025 16027 15995 16110 16122
refl 16020
law 16124
subst 16024 16019 15995 16123 16125
+ 16016 1
+ 4740 16111
= 16127 16128
+ 16054 1
+ 1783 8
= 16130 16131
all 16132
spec 23 64 1932
spec 16133 16005 16134
spec 16129 5 16135
subst 16018 16020 15996 16126 16136
= 16000 42
= 15999 1
+ 5346 17
+ 64 16140
* 16141 10380
+ 5246 127
+ 4740 16143
* 16144 10423
= 16145 1
+ 64 15987
+ 16147 16004
+ 4740 16008
+ 16149 1
+ 4740 16030
= 16150 16151
spec 16133 15987 16134
spec 16152 16004 16153
* 64 10380
* 16140 10380
+ 16155 16156
* 4740 10423
* 16143 10423
+ 16158 16159
= 16160 1
+ 16147 16156
+ 16149 16159
= 16163 16150
= 16159 1
+ 5346 15990
+ 16166 15991
+ 5246 16011
+ 16168 1
+ 5246 16044
= 16169 16170
spec 16103 15990 16104
spec 16171 15991 16172
* 5346 10380
* 17 10380
+ 16174 16175
* 5246 10423
* 127 10423
+ 16177 16178
= 16179 1
+ 16166 16175
+ 16168 16178
= 16182 16169
= 16178 1
+ 4775 1783
* 127 51
+ 16186 4712
= 16187 16060
refl 16185
law 16189
subst 16188 4775 17 4776 16190
* 127 337
+ 16186 246
= 16192 16193
= 8723 8728
all 16195
spec 74 17 1932
spec 16196 51 16197
spec 16194 127 16198
subst 16184 16185 15991 16191 16199
refl 16181
law 16201
subst 16183 16175 15991 16200 16202
+ 1 16178
= 16179 16204
= 16177 1
* 5346 51
* 5346 127
+ 16207 16208
* 5246 51
* 5246 142
+ 16210 16211
= 16212 1
+ 5346 16208
+ 5246 16211
= 16215 16037
= 16211 1
* 1783 127
* 1 16218
* 4712 142
* 5 16220
= 16221 59
spec 5415 127 5416
refl 16219
law 16224
subst 16222 16218 15989 16223 16225
* 5246 1
* 5 5413
= 16227 16228
spec 85 1783 5363
spec 16229 127 16230
subst 16217 16219 15990 16226 16231
refl 16214
law 16233
subst 16216 16208 15990 16232 16234
+ 1 16211
= 16212 16236
spec 53 5346 1932
refl 16209
law 16239
subst 16237 16207 5346 16238 16240
subst 16213 16214 16166 16235 16241
* 5246 337
+ 16210 16227
= 16243 16244
* 16098 8
* 16098 5
* 16098 1
+ 16247 16248
= 16246 16249
all 16250
spec 74 5346 1932
spec 16251 51 16252
spec 16245 127 16253
subst 16206 16209 16166 16242 16254
refl 16176
law 16256
subst 16205 16174 16166 16255 16257
subst 16180 16181 16167 16203 16258
* 16143 1
+ 16227 246
= 16260 16261
* 16099 1
+ 16248 59
= 16263 16264
all 16265
spec 80 5346 1932
spec 16266 17 16267
spec 16262 10380 16268
subst 16165 16176 16167 16259 16269
subst 16165 16167 16004 16173 16270
refl 16162
law 16272
subst 16164 16156 16004 16271 16273
+ 1 16159
= 16160 16275
= 16158 1
* 64 51
* 64 127
+ 16278 16279
* 4740 51
* 4740 142
+ 16281 16282
= 16283 1
+ 64 16279
+ 4740 16282
= 16286 16023
* 4740 1
* 5 70
= 16288 16289
spec 85 5 5363
spec 16290 127 16291
refl 16285
law 16293
subst 16287 16279 15987 16292 16294
+ 1 16282
= 16283 16296
spec 53 64 1932
refl 16280
law 16299
subst 16297 16278 64 16298 16300
subst 16284 16285 16147 16295 16301
* 4740 337
+ 16281 16288
= 16303 16304
* 1783 8
* 1783 5
+ 16307 5385
= 16306 16308
all 16309
spec 74 64 1932
spec 16310 51 16311
spec 16305 127 16312
subst 16277 16280 16147 16302 16313
refl 16157
law 16315
subst 16276 16155 16147 16314 16316
subst 16161 16162 16148 16274 16317
* 16144 1
+ 16288 16260
= 16319 16320
* 16054 1
+ 5385 59
= 16322 16323
all 16324
spec 80 64 1932
spec 16325 16140 16326
spec 16321 10380 16327
subst 16146 16157 16148 16318 16328
subst 16146 16148 16006 16154 16329
* 16141 399
* 16144 661
= 16332 16319
= 661 1
spec 7146 51 7147
= 1 10435
= 10435 1
= 15559 208
refl 10403
law 16339
subst 16338 5960 127 3437 16340
addS 127 0
law 16342
subst 16337 10403 399 16341 16343
refl 10399
law 16345
subst 16336 10399 399 16344 16346
subst 16334 10399 10380 16335 16347
refl 16331
law 16349
subst 16333 399 10380 16348 16350
* 1 661
= 15999 16352
= 15998 1
+ 64 5346
+ 16355 17
+ 4740 5246
+ 16357 1
+ 4740 16037
= 16358 16359
spec 16133 5346 16134
spec 16360 17 16361
= 15998 3317
= 15997 1
* 1 16047
* 5 25
+ 4740 59
= 16366 16367
spec 73 5 15437
spec 16368 1783 16369
= 15997 59
= 1645 1
= 1645 42
refl 545
law 16374
subst 16373 449 1783 5355 16375
subst 16372 16054 16047 16063 16376
refl 548
law 16378
subst 16371 545 16047 16377 16379
subst 16364 16365 16355 16370 16380
refl 549
law 16382
subst 16363 548 16355 16381 16383
subst 16354 16356 16141 16362 16384
refl 550
law 16386
subst 16353 549 16141 16385 16387
subst 16139 16331 16142 16351 16388
subst 16139 16142 16006 16330 16389
refl 551
law 16391
subst 16138 550 16006 16390 16392
subst 16002 16007 15996 16137 16393
subst 16001 551 15996 16394 16392
+ 15990 16047
+ 5346 16396
+ 15987 16397
+ 64 16398
+ 17 16399
+ 17 4712
+ 16011 16401
+ 5246 16402
+ 16008 16403
+ 4740 16404
+ 127 16405
= 16406 1
+ 17 16398
+ 64 16408
+ 127 16404
+ 4740 16410
= 16411 16023
= 16410 1
+ 17 16397
+ 15987 16414
+ 127 16403
+ 16008 16416
= 16417 16030
= 16416 1
+ 17 16396
+ 5346 16420
+ 127 16402
+ 5246 16422
= 16423 16037
= 16422 1
+ 15990 16048
+ 127 16401
+ 16011 16427
= 16428 16044
refl 16426
law 16430
subst 16429 16048 15992 16053 16431
+ 127 16044
+ 16011 128
= 16433 16434
spec 10431 15990 10432
spec 16435 16047 16436
subst 16425 16426 15993 16432 16437
refl 16421
law 16439
subst 16424 16420 15993 16438 16440
+ 127 16037
+ 5246 128
= 16442 16443
spec 10431 5346 10432
spec 16444 16396 16445
subst 16419 16421 15994 16441 16446
refl 16415
law 16448
subst 16418 16414 15994 16447 16449
+ 127 16030
+ 16008 128
= 16451 16452
spec 10431 15987 10432
spec 16453 16397 16454
subst 16413 16415 15995 16450 16455
refl 16409
law 16457
subst 16412 16408 15995 16456 16458
+ 127 16023
+ 4740 128
= 16460 16461
spec 10431 64 10432
spec 16462 16398 16463
subst 16407 16409 15996 16459 16464
= 15985 128
= 15984 1
+ 1 1058
+ 51 16468
* 16469 16047
+ 5 4432
+ 51 16471
* 16472 16401
= 16473 1
+ 15987 16166
+ 64 16475
+ 16047 16476
+ 16008 16168
+ 4740 16478
+ 16401 16479
= 16480 1
+ 15990 1783
+ 5346 16482
+ 15987 16483
+ 64 16484
+ 5 16485
+ 16011 4712
+ 5246 16487
+ 16008 16488
+ 4740 16489
+ 17 16490
= 16491 1
+ 5 16484
+ 64 16493
+ 17 16489
+ 4740 16495
= 16496 16023
= 16495 1
+ 5 16483
+ 15987 16499
+ 17 16488
+ 16008 16501
= 16502 16030
= 16501 1
+ 5 16482
+ 5346 16505
+ 17 16487
+ 5246 16507
= 16508 16037
+ 17 16044
+ 16011 25
= 16510 16511
spec 15627 15990 15628
spec 16512 1783 16513
refl 16506
law 16515
subst 16509 16505 16396 16514 16516
+ 17 16037
+ 5246 25
= 16518 16519
spec 15627 5346 15628
spec 16520 16482 16521
subst 16504 16506 16397 16517 16522
refl 16500
law 16524
subst 16503 16499 16397 16523 16525
+ 17 16030
+ 16008 25
= 16527 16528
spec 15627 15987 15628
spec 16529 16483 16530
subst 16498 16500 16398 16526 16531
refl 16494
law 16533
subst 16497 16493 16398 16532 16534
+ 17 16023
+ 4740 25
= 16536 16537
spec 15627 64 15628
spec 16538 16484 16539
subst 16492 16494 16399 16535 16540
+ 1783 16476
+ 5 16542
+ 4712 16479
+ 17 16544
= 16545 25
= 16544 1
+ 1783 16475
+ 64 16548
+ 4712 16478
+ 4740 16550
= 16551 16023
= 16550 1
+ 1783 16166
+ 15987 16554
+ 4712 16168
+ 16008 16556
= 16557 16030
= 16556 1
+ 1783 15990
+ 5346 16560
+ 4712 16011
+ 5246 16562
= 16563 16037
spec 16061 15990 16062
refl 16561
law 16566
subst 16564 16560 16482 16565 16567
+ 4712 16037
+ 5246 16059
= 16569 16570
+ 5012 8
+ 5012 1
+ 5 16573
= 16572 16574
all 16575
spec 34 1783 1932
spec 16576 5346 16577
spec 16571 15990 16578
subst 16559 16561 16483 16568 16579
refl 16555
law 16581
subst 16558 16554 16483 16580 16582
+ 4712 16030
+ 16008 16059
= 16584 16585
spec 16576 15987 16577
spec 16586 16166 16587
subst 16553 16555 16484 16583 16588
refl 16549
law 16590
subst 16552 16548 16484 16589 16591
+ 4712 16023
+ 4740 16059
= 16593 16594
spec 16576 64 16577
spec 16595 16475 16596
subst 16547 16549 16485 16592 16597
refl 16543
law 16599
subst 16546 16542 16485 16598 16600
+ 16401 1
+ 17 16059
= 16602 16603
spec 15293 1783 15294
spec 16604 16476 16605
subst 16481 16543 16486 16601 16606
subst 16481 16486 16399 16541 16607
* 51 16047
* 16468 16047
+ 16609 16610
* 51 16401
* 16471 16401
+ 16612 16613
= 16614 1
+ 16047 16610
+ 16401 16613
= 16617 16602
= 16613 1
+ 15987 15990
+ 16355 16620
+ 16008 16011
+ 16357 16622
= 16623 1
+ 5346 16620
+ 64 16625
+ 5246 16622
+ 4740 16627
= 16628 16023
+ 5246 16030
+ 16008 16037
= 16630 16631
+ 16098 1
+ 5 16633
= 16101 16634
all 16635
spec 34 5346 1932
spec 16636 15987 16637
spec 16632 15990 16638
refl 16626
law 16640
subst 16629 16625 16475 16639 16641
spec 16360 16620 16361
subst 16624 16626 16476 16642 16643
* 1058 16047
+ 16365 16645
* 5 16401
* 4432 16401
+ 16647 16648
= 16649 1
+ 16355 16645
+ 16357 16648
= 16652 16358
= 16648 1
* 1058 5
* 1058 1783
+ 16655 16656
* 4432 17
* 4432 4712
+ 16658 16659
= 16660 1
+ 15987 16656
+ 16008 16659
= 16663 16030
= 16659 1
* 127 1783
* 1 16666
* 142 4712
* 5 16668
= 16669 59
= 16668 1
* 449 127
* 1644 142
= 16673 4361
refl 16672
law 16675
subst 16674 449 1783 5355 16676
= 1 16673
* 142 246
= 5333 16679
spec 5279 17 5280
spec 16680 127 16681
subst 16678 16672 16666 16682 16676
subst 16671 16672 16218 16677 16683
subst 16671 16218 15989 16223 16684
refl 16667
law 16686
subst 16670 16666 15989 16685 16687
spec 5362 1783 5364
subst 16665 16667 15990 16688 16689
refl 16662
law 16691
subst 16664 16656 15990 16690 16692
+ 1 16659
= 16660 16694
= 16658 1
* 1 163
* 5 161
= 16698 59
refl 16697
law 16700
subst 16699 163 4970 5269 16701
spec 5362 5 5364
subst 16696 16697 15987 16702 16703
refl 16657
law 16705
subst 16695 16655 15987 16704 16706
subst 16661 16662 16620 16693 16707
* 4432 25
+ 16658 5360
= 16709 16710
* 1773 8
* 1773 5
* 1773 1
+ 16713 16714
= 16712 16715
all 16716
spec 74 1058 1932
spec 16717 5 16718
spec 16711 1783 16719
subst 16654 16657 16620 16708 16720
refl 16651
law 16722
subst 16653 16645 16620 16721 16723
+ 1 16648
= 16649 16725
refl 16646
law 16727
subst 16726 16365 16355 16370 16728
subst 16650 16651 16621 16724 16729
* 16471 1
+ 59 5360
= 16731 16732
spec 79 1058 15463
spec 16733 16047 16734
subst 16619 16646 16621 16730 16735
subst 16619 16621 16476 16644 16736
refl 16616
law 16738
subst 16618 16610 16476 16737 16739
+ 1 16613
= 16614 16741
= 16612 1
* 51 1783
+ 266 16744
* 51 4712
+ 11175 16746
= 16747 1
+ 5 16744
+ 17 16746
= 16750 25
spec 56 1783 1932
refl 16749
law 16753
subst 16751 16744 1783 16752 16754
+ 1 16746
= 16747 16756
spec 56 5 1932
refl 16745
law 16759
subst 16757 266 5 16758 16760
subst 16748 16749 16047 16755 16761
* 51 25
+ 11175 55
= 16763 16764
* 51 8
+ 266 55
= 16766 16767
all 16768
spec 74 51 1932
spec 16769 5 16770
spec 16765 1783 16771
subst 16743 16745 16047 16762 16772
refl 16611
law 16774
subst 16742 16609 16047 16773 16775
subst 16615 16616 16477 16740 16776
* 16472 1
+ 55 16731
= 16778 16779
spec 15548 16468 15549
spec 16780 16047 16781
subst 16474 16611 16477 16777 16782
subst 16474 16477 16399 16608 16783
* 16469 545
* 16472 1645
= 16786 16778
refl 16785
law 16788
subst 16787 545 16047 16377 16789
* 1 1645
= 15984 16791
= 766 1
+ 16468 51
+ 16471 51
= 16795 1
+ 51 1058
+ 1 16797
+ 5 337
= 16799 3262
spec 34 1 1932
spec 33 51 16801
spec 16800 1058 16802
+ 1058 51
+ 1 16804
+ 4432 51
+ 5 16806
= 16807 8
+ 4432 1
+ 1 4432
= 16809 16810
spec 15 1058 1932
spec 16811 51 16812
refl 16805
law 16814
subst 16808 16804 16797 16813 16815
+ 16471 1
+ 5 16809
= 16817 16818
spec 22 1058 15335
spec 16819 51 16820
subst 16796 16805 16798 16816 16821
subst 16796 16798 16469 16803 16822
s 16468
= 1 16795
+ 16468 0
s 16826
+ 16471 0
s 16828
= 16829 208
add0 16468
law 16831
refl 16827
law 16833
subst 16830 16826 16468 16832 16834
addS 16468 0
law 16836
subst 16796 16827 16824 16835 16837
refl 16794
law 16839
subst 16825 16794 16824 16838 16840
= 766 208
= 668 1
* 10380 1
* 10423 5
= 16845 1
+ 55 246
+ 266 1548
= 16848 1
+ 1 246
+ 5 1548
= 16851 8
refl 16850
law 16853
subst 16852 246 1058 5369 16854
+ 1 1548
= 16848 16856
refl 16847
law 16858
subst 16857 55 1 9322 16859
subst 16849 16850 16468 16855 16860
* 10423 1
+ 55 1550
= 16862 16863
spec 15548 127 15549
spec 16864 1 16865
subst 16846 16847 16468 16861 16866
= 668 64
refl 404
law 16869
subst 16868 399 10380 16348 16870
subst 16843 16844 16468 16867 16871
refl 544
law 16873
subst 16842 404 16468 16872 16874
subst 16793 16824 16794 16841 16875
subst 16793 16794 16469 16823 16876
refl 546
law 16878
subst 16792 544 16469 16877 16879
subst 16467 16785 16470 16790 16880
subst 16467 16470 16399 16784 16881
refl 547
law 16883
subst 16466 546 16399 16882 16884
subst 15986 16400 15996 16465 16885
subst 15986 15996 551 16395 16886
gen 16887
gen 16888
gen 16889
gen 16890
mp 556 15983 16891
intro 16892
imp 523 14765
all 16894
imp 16895 89
all 16896
imp 16897 89
imp 219 16898
all 16899
spec 16899 1 1932
spec 107 1 1932
mp 107 16901 16902
intro 16903
imp 403 14765
all 16905
imp 16906 89
all 16907
imp 16908 89
imp 479 16909
imp 16899 16910
all 16911
= 7 0
imp 16913 89
all 16914
imp 16915 89
imp 16916 534
all 16917
imp 16918 89
all 16919
imp 16920 89
imp 112 16921
ind 16899
s 6367
* 16924 1
* 286 0
s 16926
= 16925 16927
imp 16928 89
all 16929
imp 16930 89
imp 16916 16931
all 16932
spec 16919 0 1932
spec 196 1 1932
imp 112 201
imp 284 16936
spec 5581 0 5582
spec 16937 1 16938
mp 16916 16939 1932
mp 112 16940 6577
mp 195 16935 16941
intro 16942
dne 16943
intro 16944
gen 16945
mp 16933 16934 16946
intro 16947
intro 16948
mp 16922 16923 16949
spec 13993 5 13994
mp 117 16951 13996
mp 479 16952 1932
mp 219 1932 16953
* 13493 17
s 16955
= 14775 16956
imp 16957 89
all 16958
imp 16959 89
imp 5562 16960
all 16961
imp 16962 89
all 16963
imp 16964 89
* 484 5
= 16966 14968
imp 16967 89
all 16968
imp 16969 89
imp 16970 89
all 16971
* 614 5
= 16973 14979
imp 16974 89
all 16975
imp 16976 89
imp 16977 89
all 16978
imp 16979 89
imp 1612 16980
imp 14915 16981
imp 13491 16982
imp 5619 16983
imp 6358 4481
imp 350 16985
all 16986
* 785 5
s 15004
= 16988 16989
imp 16990 89
all 16991
imp 16992 89
imp 16993 89
all 16994
imp 16995 89
imp 479 16996
imp 5549 16997
imp 16987 16998
imp 5647 16999
all 17000
imp 464 4511
imp 350 17002
all 17003
* 818 5
* 12781 1
s 17006
= 17005 17007
imp 17008 89
all 17009
imp 17010 89
imp 17011 89
all 17012
imp 17013 89
imp 479 17014
imp 475 17015
imp 17004 17016
imp 5684 17017
all 17018
all 17019
spec 500 127 1932
spec 17020 17 17021
spec 17001 17 17022
spec 16984 5 17023
mp 460 17024 1932
mp 471 17025 1932
spec 107 17 1932
mp 5447 17026 17027
mp 840 17028 1932
* 15109 17
s 17030
= 15137 17031
imp 17032 89
all 17033
imp 17034 89
imp 8177 17035
all 17036
imp 17037 89
all 17038
imp 17039 89
= 7 889
imp 17041 89
all 17042
imp 17043 89
* 13746 1
* 13777 17
s 17046
= 17045 17047
imp 17048 89
all 17049
imp 17050 89
imp 17044 17051
all 17052
imp 17053 89
all 17054
imp 17055 89
* 142 17031
+ 17057 17
* 15109 17058
s 17059
= 15137 17060
imp 17061 89
all 17062
imp 17063 89
imp 8177 17064
all 17065
* 17 14968
+ 17067 1
spec 17054 17068 1932
* 818 1
= 17070 5
imp 17071 89
all 17072
imp 17073 89
s 15213
* 14824 17075
* 127 17075
+ 17077 5
* 13493 17078
s 17079
= 1 17060
* 15109 1
s 17082
* 142 17083
+ 17084 1
* 15109 17085
s 17086
* 15111 17083
= 17087 17088
* 13777 1
s 17090
* 5 17091
+ 17092 1
* 13777 17093
s 17094
* 13777 5
s 17096
* 17097 17091
= 17095 17098
all 17099
spec 511 13493 1932
spec 17100 127 17101
spec 17089 5 17102
refl 17080
law 17104
subst 17081 17080 17076 17103 17105
* 15111 17031
= 15137 17107
imp 17108 89
all 17109
imp 17110 89
* 13777 300
s 17112
= 17070 17113
imp 17114 89
all 17115
imp 17116 89
* 17113 5
= 17070 17118
imp 17119 89
all 17120
imp 17121 89
imp 17117 17122
= 15061 17
imp 17124 89
all 17125
imp 17126 89
= 15061 69
imp 17128 89
all 17129
imp 17130 89
imp 17127 17131
all 17132
* 208 612
s 17134
spec 365 17135 1932
spec 17133 14824 17136
spec 17123 17075 17137
= 17045 17113
imp 17139 89
all 17140
imp 17141 89
imp 4000 17142
spec 17143 1 1932
spec 224 142 14719
spec 367 142 5563
mp 8177 17146 1932
mp 12920 17145 17147
mp 9185 17148 1932
mp 1653 17144 17149
mp 15141 17138 17150
mp 17111 1932 17151
intro 17152
* 13777 127
s 17154
* 17113 17155
= 17045 17156
imp 17157 89
all 17158
imp 17159 89
subst 1386 1 142 1932 3333
* 889 790
s 17162
* 17163 1
= 17164 5
imp 17165 89
all 17166
imp 17167 89
* 17075 14824
= 1 17107
* 15111 1
* 1 15111
= 17171 17172
spec 66 14824 1932
spec 17173 17075 17174
refl 17076
law 17176
subst 17170 17076 17169 17175 17177
* 12751 1
= 17179 17031
imp 17180 89
all 17181
imp 17182 89
= 17164 17155
imp 17184 89
all 17185
imp 17186 89
* 17155 5
= 17164 17188
imp 17189 89
all 17190
imp 17191 89
imp 17187 17192
* 3538 823
s 17194
* 17195 1
= 17196 17
imp 17197 89
all 17198
imp 17199 89
= 17196 69
imp 17201 89
all 17202
imp 17203 89
imp 17200 17204
all 17205
spec 365 12722 1932
spec 17206 17075 17207
spec 17193 14824 17208
* 12722 17
= 17210 17075
spec 17181 17 1932
mp 17211 17212 1932
intro 17213
mp 17183 17209 17214
subst 17168 17169 17076 17178 17215
subst 17160 142 1 17161 17216
mp 17111 1932 17217
intro 17218
mp 9185 17153 17219
intro 17220
dne 17221
subst 17074 17076 17080 17106 17222
intro 17223
gen 17224
mp 17066 17069 17225
intro 17226
mp 17056 1932 17227
intro 17228
gen 17229
mp 16969 1932 17230
intro 17231
dne 17232
mp 17040 1932 17233
intro 17234
gen 17235
mp 16972 17029 17236
intro 17237
dne 17238
mp 16965 1932 17239
intro 17240
gen 17241
mp 16897 16954 17242
intro 17243
dne 17244
intro 17245
intro 17246
gen 17247
mp 16912 16950 17248
mp 16900 16904 17249
intro 17250
intro 17251
gen 17252
gen 17253
mp 543 16893 17254
intro 17255
s 163
* 17 17257
+ 17258 5
* 127 17259
s 17260
= 17261 1
* 17 17
* 5 17263
* 1 17264
+ 4656 4740
+ 17265 17266
+ 51 17267
s 449
* 17269 17257
= 1 17270
= 17270 1
+ 51 4740
+ 51 4656
* 17273 17274
+ 51 1783
+ 51 4970
* 17276 17277
= 17278 1
+ 17265 4740
+ 17274 17280
* 5 15989
+ 17282 1783
+ 17277 17283
= 17284 1
+ 4656 17280
+ 51 17286
+ 4970 17283
+ 51 17288
= 17289 337
+ 17282 1
+ 4970 17291
+ 4970 1
+ 17282 17293
= 17292 17294
+ 1778 8
+ 1778 1
+ 5 17297
= 17296 17298
all 17299
spec 34 4656 1932
spec 17300 17265 17301
spec 17295 4740 17302
refl 17287
law 17304
subst 17290 17286 17267 17303 17305
+ 17277 1
+ 51 17293
= 17307 17308
spec 3264 4656 3265
spec 17309 17280 17310
subst 17285 17287 17268 17306 17311
* 51 17274
* 4740 17274
+ 17313 17314
* 51 17277
* 1783 17277
+ 17316 17317
= 17318 1
+ 17274 17314
+ 17277 17317
= 17321 17307
= 17317 1
+ 4740 17265
+ 1783 1
+ 1 1783
= 17325 17326
spec 15 4740 1932
spec 17327 17265 17328
* 4740 4656
+ 16281 17330
* 1783 51
* 1783 4970
+ 17332 17333
= 17334 1
+ 4740 17330
+ 1783 17333
= 17337 17325
= 17333 1
* 1 17263
* 5 17340
* 5 15988
* 17 17342
= 17343 1
* 64 17263
spec 16290 17263 16291
* 59 17263
* 69 15988
* 1 15988
= 17348 17349
refl 17347
law 17351
subst 17350 59 64 4659 17352
= 1 17348
spec 5261 1 5262
spec 84 17263 17355
subst 17354 17347 17341 17356 17352
subst 17344 17347 17345 17353 17357
subst 17344 17345 17265 17346 17358
* 17 4656
* 5 17360
* 127 4970
* 17 17362
= 17363 70
= 17362 1
* 4656 17
spec 5392 17 5393
* 70 17
* 163 127
= 17369 1058
refl 17368
law 17371
subst 17370 70 4656 4862 17372
= 1 17369
spec 5260 17 5403
subst 17374 17368 17360 17375 17372
subst 17365 17368 17366 17373 17376
subst 17365 17366 17340 17367 17377
refl 17361
law 17379
subst 17364 17360 17340 17378 17380
spec 7282 4656 7283
subst 17339 17361 17341 17381 17382
subst 17339 17341 17265 17359 17383
refl 17336
law 17385
subst 17338 17330 17265 17384 17386
+ 1 17333
= 17334 17388
spec 53 4740 1932
refl 17331
law 17391
subst 17389 16281 4740 17390 17392
subst 17335 17336 17324 17387 17393
* 1783 337
+ 17332 5385
= 17395 17396
* 4712 8
+ 5248 5413
= 17398 17399
all 17400
spec 74 4740 1932
spec 17401 51 17402
spec 17397 4656 17403
subst 17323 17331 17324 17394 17404
subst 17323 17324 17280 17329 17405
refl 17320
law 17407
subst 17322 17314 17280 17406 17408
+ 1 17317
= 17318 17410
= 17316 1
* 51 51
* 51 4656
+ 17413 17414
* 51 4970
+ 17413 17416
= 17417 1
+ 51 17414
+ 51 17416
= 17420 337
spec 56 4656 1932
refl 17419
law 17423
subst 17421 17414 4656 17422 17424
+ 1 17416
= 17417 17426
spec 56 51 1932
refl 17415
law 17429
subst 17427 17413 51 17428 17430
subst 17418 17419 17274 17425 17431
* 51 337
+ 17413 55
= 17433 17434
spec 16769 51 16770
spec 17435 4656 17436
subst 17412 17415 17274 17432 17437
refl 17315
law 17439
subst 17411 17313 17274 17438 17440
subst 17319 17320 17281 17409 17441
* 17276 1
+ 55 5385
= 17443 17444
spec 15548 4740 15549
spec 17445 17274 17446
subst 17279 17315 17281 17442 17447
subst 17279 17281 17268 17312 17448
* 17273 502
* 17276 17257
= 17451 17443
= 17257 1
+ 4656 51
+ 1 4970
= 17293 17455
spec 15 4656 1932
spec 17456 51 17457
s 4656
+ 4970 51
= 1 17460
= 17460 1
+ 4656 0
s 17463
+ 4970 0
s 17465
= 17466 208
add0 4656
law 17468
refl 17464
law 17470
subst 17467 17463 4656 17469 17471
addS 4656 0
law 17473
subst 17462 17464 17459 17472 17474
refl 17454
law 17476
subst 17461 17454 17459 17475 17477
= 17257 208
refl 502
law 17480
subst 17479 70 4656 4862 17481
subst 17453 17459 17454 17478 17482
subst 17453 17454 17274 17458 17483
refl 17450
law 17485
subst 17452 502 17274 17484 17486
* 1 17257
= 17270 17488
= 17269 1
+ 4740 51
spec 17327 51 17328
s 4740
+ 1783 51
= 1 17494
= 17494 1
+ 4740 0
s 17497
+ 1783 0
s 17499
= 17500 208
add0 4740
law 17502
refl 17498
law 17504
subst 17501 17497 4740 17503 17505
addS 4740 0
law 17507
subst 17496 17498 17493 17506 17508
refl 17491
law 17510
subst 17495 17491 17493 17509 17511
= 17269 208
refl 507
law 17514
subst 17513 69 4740 4743 17515
subst 17490 17493 17491 17512 17516
subst 17490 17491 17273 17492 17517
refl 508
law 17519
subst 17489 507 17273 17518 17520
subst 17272 17450 17275 17487 17521
subst 17272 17275 17268 17449 17522
subst 17271 508 17268 17523 17520
+ 17267 51
+ 4970 1783
+ 17282 17526
+ 17527 51
= 17528 1
+ 51 17266
+ 17265 17530
+ 17282 337
+ 51 17291
= 17532 17533
* 17 16010
+ 17535 8
+ 17535 1
+ 5 17537
= 17536 17538
all 17539
spec 34 17265 1932
spec 17540 51 17541
spec 17534 17266 17542
+ 17266 51
+ 17265 17544
+ 17526 51
+ 17282 17546
= 17547 17291
= 17546 1
+ 4656 17273
+ 4970 337
= 17551 17308
spec 17300 51 17301
spec 17552 4740 17553
+ 4656 17491
+ 4970 17494
= 17556 17293
refl 17555
law 17558
subst 17557 17491 17273 17492 17559
+ 17526 1
+ 4970 17325
= 17561 17562
+ 1778 5
+ 17564 1
= 17565 17296
all 17566
spec 23 4656 1932
spec 17567 4740 17568
spec 17563 51 17569
subst 17549 17555 17550 17560 17570
subst 17549 17550 17530 17554 17571
refl 17545
law 17573
subst 17548 17544 17530 17572 17574
+ 17527 1
+ 17282 17561
= 17576 17577
+ 17535 5
+ 17579 1
= 17580 17536
all 17581
spec 23 17265 1932
spec 17582 17266 17583
spec 17578 51 17584
subst 17529 17545 17531 17575 17585
subst 17529 17531 17268 17543 17586
s 17267
= 1 17528
+ 17267 0
s 17590
+ 17527 0
s 17592
= 17593 208
add0 17267
law 17595
refl 17591
law 17597
subst 17594 17590 17267 17596 17598
addS 17267 0
law 17600
subst 17529 17591 17588 17599 17601
refl 17525
law 17603
subst 17589 17525 17588 17602 17604
= 17261 208
= 17260 1
* 1 4740
+ 17608 5
+ 1 17609
* 17 17610
* 5 1783
+ 17612 17
+ 5 17613
* 127 17614
= 17615 1
* 17 17609
+ 70 17617
* 127 17613
+ 163 17619
= 17620 1
+ 4656 17617
+ 4970 17619
= 17623 17293
= 17619 1
* 17 17608
+ 17626 69
* 127 17612
+ 17628 449
= 17629 1
+ 17265 69
+ 17282 449
= 17632 17291
refl 17631
law 17634
subst 17633 69 4740 4743 17635
+ 1 449
= 17629 17637
= 17628 1
* 17 4740
* 1 17640
* 5 16666
= 17642 59
= 16666 1
* 4740 17
spec 7282 17 7283
* 69 17
= 16672 1058
refl 17647
law 17649
subst 17648 69 4740 4743 17650
= 1 16672
spec 7292 17 7293
subst 17652 17647 17640 17653 17650
subst 17644 17647 17645 17651 17654
subst 17644 17645 17264 17646 17655
refl 17641
law 17657
subst 17643 17640 17264 17656 17658
* 4656 4740
spec 5392 4740 5393
* 70 4740
* 163 1783
= 17663 5346
refl 17662
law 17665
subst 17664 70 4656 4862 17666
= 1 17663
spec 5260 4740 5403
subst 17668 17662 17626 17669 17666
subst 17639 17662 17660 17667 17670
subst 17639 17660 17641 17661 17671
subst 17639 17641 17265 17659 17672
refl 17627
law 17674
subst 17638 17626 17265 17673 17675
subst 17630 17631 17280 17636 17676
+ 17612 1
* 127 17678
+ 17628 246
= 17679 17680
spec 16196 17608 16197
spec 17681 5 17682
subst 17625 17627 17280 17677 17683
refl 17622
law 17685
subst 17624 17617 17280 17684 17686
+ 1 17619
= 17620 17688
refl 17618
law 17690
subst 17689 70 4656 4862 17691
subst 17621 17622 17286 17687 17692
spec 16196 1 16197
spec 15400 17609 17694
subst 17616 17618 17286 17693 17695
subst 17616 17286 17267 17303 17696
= 17260 246
= 17259 1
+ 17609 1
+ 17613 5
= 17701 1
+ 17608 13
+ 17612 8
+ 5 17678
= 17704 17705
* 17 4712
+ 17707 8
+ 17707 1
+ 5 17709
= 17708 17710
all 17711
spec 34 17608 1932
spec 17712 1 17713
spec 17706 5 17714
+ 17608 8
+ 17612 18
= 17717 17678
refl 17716
law 17719
subst 17718 8 13 7991 17720
+ 17613 1
+ 17612 25
= 17722 17723
+ 17707 5
+ 17725 1
= 17726 17708
all 17727
spec 23 17608 1932
spec 17728 5 17729
spec 17724 1 17730
subst 17702 17716 17703 17721 17731
subst 17702 17703 17610 17715 17732
= 17259 13
= 17258 1
* 5 17274
* 17 17277
= 17737 1
+ 5 17608
spec 6065 17608 6066
* 5 4656
+ 15385 17741
* 17 4970
+ 4775 17743
= 17744 1
+ 5 17741
+ 17 17743
= 17747 25
= 17743 1
* 64 17
spec 16290 17 16291
* 59 17
* 69 127
= 17753 1058
refl 17752
law 17755
subst 17754 59 64 4659 17756
= 1 17753
spec 84 17 17355
subst 17758 17752 17741 17759 17756
subst 17749 17752 17750 17757 17760
subst 17749 17750 17608 17751 17761
refl 17746
law 17763
subst 17748 17741 17608 17762 17764
+ 1 17743
= 17744 17766
refl 17742
law 17768
subst 17767 15385 5 10132 17769
subst 17745 17746 17739 17765 17770
spec 15416 4656 15417
subst 17738 17742 17739 17771 17772
subst 17738 17739 17609 17740 17773
= 17258 70
refl 503
law 17776
subst 17775 502 17274 17484 17777
subst 17735 17736 17609 17774 17778
refl 504
law 17780
subst 17734 503 17609 17779 17781
subst 17699 17700 17610 17733 17782
refl 505
law 17784
subst 17698 504 17610 17783 17785
subst 17607 17611 17267 17697 17786
refl 506
law 17788
subst 17606 505 17267 17787 17789
subst 17262 17588 17525 17605 17790
subst 17262 17525 17268 17587 17791
subst 17262 17268 508 17524 17792
gen 17793
gen 17794
gen 17795
mp 512 17256 17796
intro 17797
* 12098 5
* 12722 1
s 17800
= 17799 17801
imp 17802 89
all 17803
imp 17804 89
imp 17805 89
all 17806
imp 17807 89
= 58 300
imp 17809 89
all 17810
spec 13490 208 1932
spec 341 1 1932
mp 341 17812 17813
= 128 142
imp 17815 89
all 17816
imp 17817 89
spec 5570 127 5583
+ 208 5
= 17820 17
spec 521 5 1932
+ 6 17
= 17823 1
+ 51 13
+ 183 5
= 1 17826
= 17826 1
+ 10378 5
= 17829 1
+ 51 18
= 17831 337
refl 3262
law 17833
subst 17832 8 13 7991 17834
+ 10378 1
+ 51 25
= 17836 17837
spec 3264 5 3265
spec 17838 1 17839
subst 17830 3262 17825 17835 17840
= 17826 13
= 183 1
+ 5 51
spec 6065 51 6066
= 1 10397
= 10397 1
s 7064
= 10402 208
refl 17848
law 17850
subst 17849 7064 5 3385 17851
addS 5 0
law 17853
subst 17847 17848 6 17852 17854
refl 17844
law 17856
subst 17846 17844 6 17855 17857
subst 17843 17844 3260 17845 17858
refl 7
law 17860
subst 17842 6 3260 17859 17861
subst 17828 3261 17825 17841 17862
subst 17827 7 17825 17863 17861
+ 337 5
spec 3264 1 3265
spec 3263 5 17866
= 17823 42
= 6 1
+ 1 51
spec 15 1 1932
spec 14 51 17871
= 1 17844
= 17844 1
s 3339
= 17848 208
add0 1
law 17877
refl 17875
law 17879
subst 17876 3339 1 17878 17880
addS 1 0
law 17882
subst 17874 17875 208 17881 17883
refl 17870
law 17885
subst 17873 17870 208 17884 17886
subst 17869 17870 337 17872 17887
refl 17820
law 17889
subst 17868 208 337 17888 17890
subst 17824 17865 17825 17867 17891
subst 17824 17825 7 17864 17892
subst 17824 7 17 1932 17893
mp 17821 17822 17894
intro 17895
mp 523 17819 17896
mp 17818 17897 1932
mp 1612 17814 17898
* 13631 5
s 17179
= 17900 17901
imp 17902 89
all 17903
imp 17904 89
imp 17905 89
all 17906
imp 17907 89
* 12098 1
* 12097 12097
* 12097 17910
s 17911
= 17909 17912
imp 17913 89
all 17914
= 337 12097
imp 17916 89
all 17917
imp 17918 89
spec 447 480 1932
= 337 668
imp 17921 89
all 17922
imp 17923 89
imp 350 17924
imp 6298 17925
spec 357 183 1932
spec 17926 300 17927
mp 6294 17928 14946
mp 5647 17929 1932
mp 17919 17920 17930
* 663 790
s 17932
* 17933 5
s 17164
= 17934 17935
imp 17936 89
all 17937
imp 17938 89
imp 17939 89
all 17940
imp 17941 89
* 661 17
* 661 13630
* 17943 17944
+ 17945 5
* 13631 17946
= 17947 17901
imp 17948 89
all 17949
imp 17950 89
* 399 12097
* 3648 17952
+ 17953 1
spec 17940 17954 1932
* 12098 17954
* 12722 17953
s 17957
= 17956 17958
spec 17949 17953 1932
= 17947 1
* 12098 17953
+ 17962 17909
* 13631 17945
+ 17964 17900
= 17965 1
+ 17962 17912
* 13630 13630
* 13630 17968
s 17969
+ 17964 17970
= 17971 1
* 613 17953
s 17973
+ 17962 17974
* 12660 17945
s 17976
+ 17964 17977
= 17978 1
+ 12098 613
* 17980 17953
s 17981
+ 13631 12660
* 17983 17945
s 17984
* 1 17945
s 17986
= 17985 17987
= 1 12751
= 12751 1
+ 399 183
* 17991 612
s 17992
+ 661 399
* 17994 619
s 17995
= 17996 1
+ 12097 613
s 17998
= 1 17983
+ 13631 1
+ 13630 1
s 18002
= 18001 18003
spec 11 12097 1932
spec 18004 613 18005
refl 17980
law 18007
subst 18000 17980 17999 18006 18008
= 17996 208
* 17994 1
+ 671 404
= 18011 18012
+ 663 5
* 18014 1
+ 14212 59
= 18015 18016
all 18017
spec 80 399 1932
spec 18018 183 18019
spec 18013 612 18020
refl 17993
law 18022
subst 18010 17992 17998 18021 18023
subst 17997 17999 17980 18009 18024
s 7157
= 12751 18026
+ 399 17
s 18028
= 1 17994
addS 399 17
law 18031
refl 17991
law 18033
subst 18030 17991 18029 18032 18034
= 663 208
+ 661 127
= 1 18037
refl 18028
law 18039
subst 18038 18028 142 1932 18040
refl 661
law 18042
subst 18036 142 18028 18041 18043
subst 15555 18029 17991 18035 18044
refl 12722
law 18046
subst 18027 661 17991 18045 18047
subst 17990 17993 17980 18025 18048
subst 17989 12722 17980 18049 18047
refl 17982
law 18051
subst 17988 17980 12722 18050 18052
+ 17962 17973
s 18054
+ 17964 17976
s 18056
= 18057 208
= 1 17984
* 17983 1
* 13631 1
* 12660 1
+ 18061 18062
= 18060 18063
+ 17933 5
* 18065 1
* 17933 1
+ 18067 59
= 18066 18068
all 18069
spec 80 12098 1932
spec 18070 613 18071
spec 18064 17953 18072
refl 17981
law 18074
subst 18059 17981 18054 18073 18075
refl 18055
law 18077
subst 18058 18054 17981 18076 18078
addS 17962 17973
law 18080
subst 17979 18055 17982 18079 18081
subst 17979 17982 17958 18053 18082
+ 17964 208
= 17971 18084
= 1 17976
= 17976 1
* 183 3648
* 612 17952
* 18088 18089
* 619 17944
* 1 18091
= 18092 17969
* 399 17943
= 1 18094
= 18094 1
* 399 6379
* 399 17
* 661 18098
= 18099 671
refl 18097
law 18101
subst 18100 6379 612 1932 18102
+ 17612 4970
+ 4740 18104
+ 5 18105
= 1 18099
= 18099 1
+ 5 4740
* 10380 18109
* 10423 15991
= 18111 1
+ 18109 18104
+ 15991 1
+ 17 17325
= 18114 18115
spec 15293 4740 15294
spec 18116 18104 18117
* 51 18109
* 127 18109
+ 18119 18120
* 51 15991
* 142 15991
+ 18122 18123
= 18124 1
+ 18109 18120
+ 15991 18123
= 18127 18114
= 18123 1
+ 4970 17612
+ 1 1778
= 17297 18131
spec 15 4970 1932
spec 18132 17612 18133
* 127 4740
+ 163 18135
* 142 1783
+ 161 18137
= 18138 1
+ 4970 18135
+ 1778 18137
= 18141 17297
= 18137 1
* 5 449
* 17 1644
= 18145 70
refl 18144
law 18147
subst 18146 449 1783 5355 18148
* 4970 17
spec 5257 17 5263
* 163 17
* 161 127
= 18153 1058
refl 18152
law 18155
subst 18154 163 4970 5269 18156
= 1 18153
spec 5275 17 5281
subst 18158 18152 18135 18159 18156
subst 18143 18152 18150 18157 18160
subst 18143 18150 18144 18151 18161
subst 18143 18144 17612 18149 18162
refl 18140
law 18164
subst 18142 18135 17612 18163 18165
+ 1 18137
= 18138 18167
refl 18136
law 18169
subst 18168 163 4970 5269 18170
subst 18139 18140 18130 18166 18171
* 142 25
+ 161 1550
= 18173 18174
* 300 8
+ 1516 1291
= 18176 18177
all 18178
spec 74 127 1932
spec 18179 5 18180
spec 18175 4740 18181
subst 18129 18136 18130 18172 18182
subst 18129 18130 18104 18134 18183
refl 18126
law 18185
subst 18128 18120 18104 18184 18186
+ 1 18123
= 18124 18188
= 18122 1
* 51 4740
+ 266 18191
+ 11175 16744
= 18193 1
+ 5 18191
+ 17 16744
= 18196 25
spec 56 4740 1932
refl 18195
law 18199
subst 18197 18191 4740 18198 18200
+ 1 16744
= 18193 18202
refl 18192
law 18204
subst 18203 266 5 16758 18205
subst 18194 18195 18109 18201 18206
spec 16765 4740 16771
subst 18190 18192 18109 18207 18208
refl 18121
law 18210
subst 18189 18119 18109 18209 18211
subst 18125 18126 18113 18187 18212
spec 16864 18109 16865
subst 18112 18121 18113 18213 18214
subst 18112 18113 18106 18118 18215
* 10380 6379
* 10423 18098
= 18218 16862
= 18098 1
* 10378 5
* 10380 17
= 18222 1
+ 266 69
+ 11175 449
= 18225 1
+ 5 69
+ 17 449
= 18228 25
refl 18227
law 18230
subst 18229 69 4740 4743 18231
= 18225 17637
refl 18224
law 18234
subst 18233 266 5 16758 18235
subst 18226 18227 18109 18232 18236
= 16844 16847
spec 15548 17 15549
spec 18238 5 18239
subst 18223 18224 18109 18237 18240
= 18098 4656
refl 6379
law 18243
subst 18242 183 10378 10414 18244
subst 18220 18221 18109 18241 18245
refl 18217
law 18247
subst 18219 6379 18109 18246 18248
* 1 18098
= 18099 18250
subst 18251 399 10380 16348 18102
subst 18108 18217 18110 18249 18252
subst 18108 18110 18106 18216 18253
subst 18107 18097 18106 18254 18102
+ 5 4970
* 10378 18256
+ 17 1778
* 10380 18258
= 18259 1
+ 4740 17612
+ 18256 18261
+ 1783 17707
+ 18258 18263
= 18264 1
+ 4970 18261
+ 5 18266
+ 1778 18263
+ 17 18268
= 18269 25
= 18268 1
+ 4740 18130
+ 1778 17707
+ 1783 18273
= 18274 17325
refl 18272
law 18276
subst 18275 18130 18104 18134 18277
+ 1778 17325
+ 1783 17297
= 18279 18280
+ 897 8
+ 897 1
+ 5 18283
= 18282 18284
all 18285
spec 34 4970 1932
spec 18286 4740 18287
spec 18281 17612 18288
subst 18271 18272 18105 18278 18289
refl 18267
law 18291
subst 18270 18266 18105 18290 18292
+ 18258 1
+ 17 17297
= 18294 18295
spec 15293 4970 15294
spec 18296 18261 18297
subst 18265 18267 18106 18293 18298
* 51 18256
* 17 18256
+ 18300 18301
* 51 18258
* 127 18258
+ 18303 18304
= 18305 1
+ 18256 18301
+ 18258 18304
= 18308 18294
= 18304 1
+ 69 17743
* 127 1778
+ 449 18312
= 18313 1
+ 4740 17743
+ 1783 18312
= 18316 17325
= 18312 1
* 4740 127
spec 7282 127 7283
* 449 142
= 18321 4361
refl 17753
law 18323
subst 18322 69 4740 4743 18324
= 1 18321
spec 7292 127 7293
subst 18326 17753 17743 18327 18324
subst 18318 17753 18319 18325 18328
subst 18318 18319 17612 18320 18329
refl 18315
law 18331
subst 18317 17743 17612 18330 18332
+ 1 18312
= 18313 18334
refl 18311
law 18336
subst 18335 69 4740 4743 18337
subst 18314 18315 18261 18333 18338
* 127 25
+ 449 246
= 18340 18341
spec 16196 5 16197
spec 18342 4970 18343
subst 18310 18311 18261 18339 18344
refl 18307
law 18346
subst 18309 18301 18261 18345 18347
+ 1 18304
= 18305 18349
= 18303 1
+ 266 17416
* 51 1778
+ 11175 18353
= 18354 1
+ 5 17416
+ 17 18353
= 18357 25
spec 56 4970 1932
refl 18356
law 18360
subst 18358 17416 4970 18359 18361
+ 1 18353
= 18354 18363
refl 18352
law 18365
subst 18364 266 5 16758 18366
subst 18355 18356 18256 18362 18367
spec 16765 4970 16771
subst 18351 18352 18256 18368 18369
refl 18302
law 18371
subst 18350 18300 18256 18370 18372
subst 18306 18307 18262 18348 18373
spec 18238 18256 18239
subst 18260 18302 18262 18374 18375
subst 18260 18262 18106 18299 18376
* 10378 3648
* 10380 17943
= 18379 16844
= 17943 1
* 10380 5
* 10423 17
= 18383 1
+ 266 163
+ 11175 161
= 18386 1
+ 5 163
+ 17 161
= 18389 25
refl 18388
law 18391
subst 18390 163 4970 5269 18392
+ 1 161
= 18386 18394
refl 18385
law 18396
subst 18395 266 5 16758 18397
subst 18387 18388 18256 18393 18398
spec 16864 5 16865
subst 18384 18385 18256 18399 18400
= 17943 4656
refl 3648
law 18403
subst 18402 399 10380 16348 18404
subst 18381 18382 18256 18401 18405
refl 18378
law 18407
subst 18380 3648 18256 18406 18408
* 1 17943
= 18094 18410
refl 18088
law 18412
subst 18411 183 10378 10414 18413
subst 18096 18378 18257 18409 18414
subst 18096 18257 18106 18377 18415
subst 18096 18106 18097 18255 18416
subst 18096 18097 12097 18103 18417
subst 18095 18088 12097 18418 18413
* 13630 1
= 18420 17969
= 1 18091
= 18091 1
* 612 399
* 18424 12097
* 619 661
* 18426 13630
* 1 13630
= 18427 18428
spec 7158 399 7159
refl 18425
law 18431
subst 18429 18424 12097 18430 18432
= 1 18427
* 18426 1
* 619 671
= 18435 18436
spec 7185 399 7186
spec 18437 12097 18438
subst 18434 18425 18089 18439 18432
subst 18423 18425 17910 18433 18440
refl 18089
law 18442
subst 18422 18089 17910 18441 18443
refl 17911
law 18445
subst 18421 17910 18089 18444 18446
subst 18093 12097 18088 18419 18447
* 17943 1
* 12660 18449
* 18094 4519
= 18450 18451
* 12706 59
* 668 5826
= 18453 18454
all 18455
* 11089 59
* 1031 70
= 18457 18458
all 18459
all 18460
spec 455 183 1932
spec 18461 612 18462
spec 18456 3648 18463
spec 18452 17952 18464
subst 18087 18090 17911 18448 18465
refl 17973
law 18467
subst 18086 17973 17911 18466 18468
refl 17967
law 18470
subst 18085 17911 17973 18469 18471
subst 17972 17975 17958 18083 18472
+ 17964 1
= 17965 18474
refl 17963
law 18476
subst 18475 17909 17912 1932 18477
subst 17966 17967 17958 18473 18478
+ 17945 1
* 13631 18480
+ 17964 18061
= 18481 18482
* 17933 8
+ 17934 18067
= 18484 18485
all 18486
spec 74 12098 1932
spec 18487 17953 18488
spec 18483 1 18489
subst 17961 17963 17958 18479 18490
mp 17959 17960 18491
intro 18492
mp 17951 17955 18493
intro 18494
mp 17942 1932 18495
intro 18496
gen 18497
mp 17915 17931 18498
intro 18499
dne 18500
mp 17908 1932 18501
intro 18502
gen 18503
mp 17811 17899 18504
intro 18505
dne 18506
mp 17808 1932 18507
intro 18508
gen 18509
mp 478 1932 18510
intro 18511
dne 18512
intro 18513
intro 18514
intro 18515
intro 18516
gen 18517
gen 18518
gen 18519
gen 18520
mp 501 17798 18521
intro 18522
* 1644 69
= 18524 1
* 127 83
* 127 69
* 142 18527
= 18528 1
* 127 16289
* 161 163
= 1 18531
spec 5275 70 5281
refl 451
law 18534
subst 18532 451 18530 18533 18535
= 18528 1550
= 18527 1
* 17 163
= 1 18539
= 18539 1
= 18539 70
refl 16289
law 18543
subst 18542 70 4656 4862 18544
subst 18541 17741 17608 17762 18545
subst 18540 16289 17608 18546 18544
* 17 64
= 18135 1
* 1 69
= 18144 59
refl 18550
law 18552
subst 18551 69 4740 4743 18553
* 4656 5
spec 5392 5 5393
* 70 5
= 18152 4656
refl 18557
law 18559
subst 18558 70 4656 4862 18560
= 1 18152
spec 5260 5 5403
subst 18562 18557 18548 18563 18560
subst 18549 18557 18555 18561 18564
subst 18549 18555 18550 18556 18565
subst 18549 18550 17608 18554 18566
= 18527 246
refl 83
law 18569
subst 18568 59 64 4659 18570
subst 18538 18548 17608 18567 18571
subst 18538 17608 16289 18547 18572
refl 18526
law 18574
subst 18537 83 16289 18573 18575
subst 18529 18530 451 18536 18576
spec 16680 59 16681
subst 18525 18526 451 18577 18578
gen 18579
gen 18580
gen 18581
gen 18582
mp 456 18523 18583
intro 18584
* 17 17263
s 18586
= 6382 18587
imp 18588 89
all 18589
imp 18590 89
s 59
* 6 18592
= 18593 442
spec 18589 18592 1932
s 64
* 208 18596
* 1 1
* 1 18598
s 18599
= 18597 18600
* 6 5
s 18602
* 12340 18603
= 18604 1
+ 18598 18599
+ 18598 18606
+ 18598 18607
+ 1 18608
+ 1 18609
+ 1 18610
+ 51 18611
+ 51 18612
* 208 208
* 208 18614
s 18615
* 6 6
* 6 18617
s 18618
= 1 18619
= 18619 1
+ 18612 51
+ 440 441
+ 440 18623
+ 440 18624
+ 5 18625
+ 5 18626
+ 5 18627
+ 51 18628
+ 18629 51
= 18630 1
+ 18611 51
+ 51 18632
+ 18628 51
+ 51 18634
= 18635 337
= 18634 1
+ 51 18610
+ 1 18638
spec 16800 18610 16802
+ 18610 51
+ 1 18641
+ 18627 51
+ 5 18643
= 18644 8
= 18643 1
+ 51 18609
+ 1 18647
spec 16800 18609 16802
+ 18609 51
+ 1 18650
+ 18626 51
+ 5 18652
= 18653 8
= 18652 1
+ 51 18608
+ 1 18656
spec 16800 18608 16802
+ 18608 51
+ 1 18659
+ 18625 51
+ 5 18661
= 18662 8
= 18661 1
+ 51 18607
+ 18598 18665
+ 440 337
+ 440 1
+ 51 18668
= 18667 18669
+ 17263 8
+ 17263 1
+ 5 18672
= 18671 18673
all 18674
spec 34 18598 1932
spec 18675 51 18676
spec 18670 18607 18677
+ 18607 51
+ 18598 18679
+ 18624 51
+ 440 18681
= 18682 18668
= 18681 1
+ 51 18606
+ 18598 18685
spec 18670 18606 18677
+ 18606 51
+ 18598 18688
+ 18623 51
+ 440 18690
= 18691 18668
= 18690 1
+ 51 18599
+ 18598 18694
spec 18670 18599 18677
+ 18599 51
+ 18598 18697
+ 441 51
+ 440 18699
= 18700 18668
+ 441 1
+ 1 441
= 18702 18703
spec 15 18599 1932
spec 18704 51 18705
refl 18698
law 18707
subst 18701 18697 18694 18706 18708
+ 18623 1
+ 440 18702
= 18710 18711
+ 17263 5
+ 18713 1
= 18714 18671
all 18715
spec 23 18598 1932
spec 18716 18599 18717
spec 18712 51 18718
subst 18693 18698 18695 18709 18719
subst 18693 18695 18685 18696 18720
refl 18689
law 18722
subst 18692 18688 18685 18721 18723
+ 18624 1
+ 440 18710
= 18725 18726
spec 18716 18606 18717
spec 18727 51 18728
subst 18684 18689 18686 18724 18729
subst 18684 18686 18665 18687 18730
refl 18680
law 18732
subst 18683 18679 18665 18731 18733
+ 18625 1
+ 440 18725
= 18735 18736
spec 18716 18607 18717
spec 18737 51 18738
subst 18664 18680 18666 18734 18739
subst 18664 18666 18656 18678 18740
refl 18660
law 18742
subst 18663 18659 18656 18741 18743
+ 18626 1
+ 5 18735
= 18745 18746
spec 22 18608 15335
spec 18747 51 18748
subst 18655 18660 18657 18744 18749
subst 18655 18657 18647 18658 18750
refl 18651
law 18752
subst 18654 18650 18647 18751 18753
+ 18627 1
+ 5 18745
= 18755 18756
spec 22 18609 15335
spec 18757 51 18758
subst 18646 18651 18648 18754 18759
subst 18646 18648 18638 18649 18760
refl 18642
law 18762
subst 18645 18641 18638 18761 18763
+ 18628 1
+ 5 18755
= 18765 18766
spec 22 18610 15335
spec 18767 51 18768
subst 18637 18642 18639 18764 18769
subst 18637 18639 18612 18640 18770
refl 18633
law 18772
subst 18636 18632 18612 18771 18773
+ 18629 1
+ 51 18765
= 18775 18776
spec 3264 18611 3265
spec 18777 51 18778
subst 18631 18633 18613 18774 18779
s 18612
= 1 18630
+ 18612 0
s 18783
+ 18629 0
s 18785
= 18786 208
add0 18612
law 18788
refl 18784
law 18790
subst 18787 18783 18612 18789 18791
addS 18612 0
law 18793
subst 18631 18784 18781 18792 18794
refl 18622
law 18796
subst 18782 18622 18781 18795 18797
= 18619 208
= 18618 1
+ 1 18598
+ 1 18801
+ 51 18802
* 337 18803
+ 5 440
+ 5 18805
+ 51 18806
* 3260 18807
= 18808 1
+ 1 18607
+ 18803 18810
+ 5 18624
+ 18807 18812
= 18813 1
+ 18802 18810
+ 51 18815
+ 18806 18812
+ 51 18817
= 18818 337
= 18817 1
+ 18801 18810
+ 1 18821
+ 18805 18812
+ 5 18823
= 18824 8
= 18823 1
+ 18598 18810
+ 1 18827
+ 440 18812
+ 5 18829
= 18830 8
+ 440 8
+ 5 18668
= 18832 18833
spec 18675 1 18676
spec 18834 18607 18835
refl 18828
law 18837
subst 18831 18827 18609 18836 18838
+ 18805 1
= 18840 18833
spec 22 18598 15335
spec 18841 18810 18842
subst 18826 18828 18610 18839 18843
refl 18822
law 18845
subst 18825 18821 18610 18844 18846
+ 18806 1
+ 5 18840
= 18848 18849
spec 22 18801 15335
spec 18850 18810 18851
subst 18820 18822 18611 18847 18852
refl 18816
law 18854
subst 18819 18815 18611 18853 18855
+ 18807 1
+ 51 18848
= 18857 18858
spec 3264 18802 3265
spec 18859 18810 18860
subst 18814 18816 18612 18856 18861
* 51 18803
* 1 18803
+ 18863 18864
* 51 18807
* 5 18807
+ 18866 18867
= 18868 1
+ 18803 18864
+ 18807 18867
= 18871 18857
= 18867 1
* 1 18802
+ 52 18874
* 5 18806
+ 15385 18876
= 18877 1
+ 1 18874
+ 5 18876
= 18880 8
= 18876 1
* 1 18801
+ 18598 18883
* 5 18805
+ 440 18885
= 18886 18668
* 5 8
+ 440 59
= 18888 18889
spec 73 1 15437
spec 18890 18598 18891
refl 18884
law 18893
subst 18887 18883 18606 18892 18894
spec 18890 18801 18891
subst 18882 18884 18607 18895 18896
refl 18879
law 18898
subst 18881 18874 18607 18897 18899
+ 1 18876
= 18877 18901
refl 18875
law 18903
subst 18902 52 1 15445 18904
subst 18878 18879 18810 18900 18905
spec 15452 18802 15453
subst 18873 18875 18810 18906 18907
refl 18870
law 18909
subst 18872 18864 18810 18908 18910
+ 1 18867
= 18868 18912
= 18866 1
* 51 18802
+ 17413 18915
* 51 18806
+ 17413 18917
= 18918 1
+ 51 18915
+ 51 18917
= 18921 337
= 18917 1
* 51 18801
+ 55 18924
* 51 18805
+ 266 18926
= 18927 1
+ 1 18924
+ 5 18926
= 18930 8
= 18926 1
* 51 18598
+ 55 18933
* 51 440
+ 266 18935
= 18936 1
+ 1 18933
+ 5 18935
= 18939 8
spec 56 18598 1932
refl 18938
law 18942
subst 18940 18933 18598 18941 18943
+ 1 18935
= 18936 18945
refl 18934
law 18947
subst 18946 55 1 9322 18948
subst 18937 18938 18801 18944 18949
spec 16769 1 16770
spec 16768 18598 18951
subst 18932 18934 18801 18950 18952
refl 18929
law 18954
subst 18931 18924 18801 18953 18955
+ 1 18926
= 18927 18957
refl 18925
law 18959
subst 18958 55 1 9322 18960
subst 18928 18929 18802 18956 18961
spec 16768 18801 18951
subst 18923 18925 18802 18962 18963
refl 18920
law 18965
subst 18922 18915 18802 18964 18966
+ 1 18917
= 18918 18968
refl 18916
law 18970
subst 18969 17413 51 17428 18971
subst 18919 18920 18803 18967 18972
spec 17435 18802 17436
subst 18914 18916 18803 18973 18974
refl 18865
law 18976
subst 18913 18863 18803 18975 18977
subst 18869 18870 18811 18911 18978
spec 15548 1 15549
spec 15547 18803 18980
subst 18809 18865 18811 18979 18981
subst 18809 18811 18612 18862 18982
* 337 18614
* 3260 18617
= 18985 15545
= 18617 1
* 337 337
* 3260 3260
= 18989 1
+ 337 18801
spec 3263 18801 17866
* 1 337
+ 17433 18993
* 51 3260
* 5 3260
+ 18995 18996
= 18997 1
+ 337 18993
+ 3260 18996
= 19000 3261
= 18996 1
+ 52 18598
+ 15385 440
+ 1 440
= 19004 19005
refl 19003
law 19007
subst 19006 52 1 15445 19008
spec 15452 1 15453
subst 19002 19003 18801 19009 19010
refl 18999
law 19012
subst 19001 18993 18801 19011 19013
+ 1 18996
= 18997 19015
= 18995 1
+ 17413 266
= 19018 1
+ 51 55
+ 51 266
= 19021 337
refl 19020
law 19023
subst 19022 55 1 9322 19024
+ 1 266
= 19018 19026
refl 17434
law 19028
subst 19027 17413 51 17428 19029
subst 19019 19020 337 19025 19030
spec 17435 1 17436
subst 19017 17434 337 19031 19032
refl 18994
law 19034
subst 19016 17433 337 19033 19035
subst 18998 18999 18991 19014 19036
spec 15547 337 18980
subst 18990 18994 18991 19037 19038
subst 18990 18991 18803 18992 19039
* 337 208
* 3260 6
= 19042 15545
refl 19041
law 19044
subst 19043 208 337 17888 19045
* 1 6
= 18617 19047
refl 18614
law 19049
subst 19048 208 337 17888 19050
subst 18987 19041 18988 19046 19051
subst 18987 18988 18803 19040 19052
refl 18984
law 19054
subst 18986 18614 18803 19053 19055
* 1 18617
= 18618 19057
refl 18615
law 19059
subst 19058 208 337 17888 19060
subst 18800 18984 18804 19056 19061
subst 18800 18804 18612 18983 19062
refl 18616
law 19064
subst 18799 18615 18612 19063 19065
subst 18621 18781 18622 18798 19066
subst 18621 18622 18613 18780 19067
subst 18620 18616 18613 19068 19065
+ 51 18801
* 3258 19070
+ 51 3260
+ 51 18805
* 19072 19073
= 19074 1
+ 1 18810
+ 51 19076
+ 19070 19077
+ 5 18812
+ 51 19079
+ 19073 19080
= 19081 1
+ 18801 19077
+ 51 19083
+ 18805 19080
+ 51 19085
= 19086 337
= 19085 1
+ 18598 19077
+ 1 19089
+ 440 19080
+ 5 19091
= 19092 8
= 19091 1
+ 18598 19076
+ 51 19095
+ 440 19079
+ 51 19097
= 19098 337
= 19097 1
spec 18834 18810 18835
subst 19100 18828 18610 18839 19101
refl 19096
law 19103
subst 19099 19095 18610 19102 19104
spec 18670 19076 18677
subst 19094 19096 18638 19105 19106
refl 19090
law 19108
subst 19093 19089 18638 19107 19109
spec 18841 19077 18842
subst 19088 19090 18639 19110 19111
subst 19088 18639 18612 18640 19112
refl 19084
law 19114
subst 19087 19083 18612 19113 19115
+ 19073 1
+ 51 18840
= 19117 19118
spec 3264 18801 3265
spec 19119 19077 19120
subst 19082 19084 18613 19116 19121
* 51 19070
* 337 19070
+ 19123 19124
* 51 19073
* 3260 19073
+ 19126 19127
= 19128 1
+ 19070 19124
+ 19073 19127
= 19131 19117
= 19127 1
+ 1 18606
+ 19070 19134
+ 5 18623
+ 19073 19136
= 19137 1
+ 18801 19134
+ 51 19139
+ 18805 19136
+ 51 19141
= 19142 337
= 19141 1
+ 18598 19134
+ 1 19145
+ 440 19136
+ 5 19147
= 19148 8
spec 18834 18606 18835
refl 19146
law 19151
subst 19149 19145 18810 19150 19152
spec 18841 19134 18842
subst 19144 19146 19076 19153 19154
refl 19140
law 19156
subst 19143 19139 19076 19155 19157
spec 19119 19134 19120
subst 19138 19140 19077 19158 19159
* 1 19070
+ 19123 19161
* 5 19073
+ 19126 19163
= 19164 1
+ 19070 19161
+ 19073 19163
= 19167 19117
= 19163 1
+ 52 18883
+ 15385 18885
= 19171 1
+ 1 18883
+ 5 18885
= 19174 8
refl 19173
law 19176
subst 19175 18883 18606 18892 19177
+ 1 18885
= 19171 19179
refl 19170
law 19181
subst 19180 52 1 15445 19182
subst 19172 19173 19134 19178 19183
spec 15452 18801 15453
subst 19169 19170 19134 19184 19185
refl 19166
law 19187
subst 19168 19161 19134 19186 19188
+ 1 19163
= 19164 19190
= 19126 1
+ 17413 18924
+ 17413 18926
= 19194 1
+ 51 18924
+ 51 18926
= 19197 337
refl 19196
law 19199
subst 19198 18924 18801 18953 19200
= 19194 18957
refl 19193
law 19203
subst 19202 17413 51 17428 19204
subst 19195 19196 19070 19201 19205
spec 17435 18801 17436
subst 19192 19193 19070 19206 19207
refl 19162
law 19209
subst 19191 19123 19070 19208 19210
subst 19165 19166 19135 19189 19211
spec 15547 19070 18980
subst 19133 19162 19135 19212 19213
subst 19133 19135 19077 19160 19214
refl 19130
law 19216
subst 19132 19124 19077 19215 19217
+ 1 19127
= 19128 19219
refl 19125
law 19221
subst 19220 19123 19070 19208 19222
subst 19129 19130 19078 19218 19223
* 19072 1
+ 55 15545
= 19225 19226
spec 15548 337 15549
spec 19227 19070 19228
subst 19075 19125 19078 19224 19229
subst 19075 19078 18613 19122 19230
* 208 1
s 19232
* 3258 19233
* 19072 18603
= 19235 19225
= 18603 1
+ 18801 51
+ 18805 51
= 19239 1
+ 51 18598
+ 1 19241
spec 16800 18598 16802
+ 18598 51
+ 1 19244
+ 440 51
+ 5 19246
= 19247 8
= 18668 19005
spec 15 18598 1932
spec 19249 51 19250
refl 19245
law 19252
subst 19248 19244 19241 19251 19253
spec 18841 51 18842
subst 19240 19245 19242 19254 19255
subst 19240 19242 19070 19243 19256
s 18801
= 1 19239
+ 18801 0
s 19260
+ 18805 0
s 19262
= 19263 208
add0 18801
law 19265
refl 19261
law 19267
subst 19264 19260 18801 19266 19268
addS 18801 0
law 19270
subst 19240 19261 19258 19269 19271
refl 19238
law 19273
subst 19259 19238 19258 19272 19274
= 18603 208
= 18602 1
* 337 1
* 3260 5
= 19279 1
+ 55 18598
+ 266 440
= 19282 19005
refl 19281
law 19284
subst 19283 55 1 9322 19285
spec 15547 1 18980
subst 19280 19281 18801 19286 19287
= 18602 64
refl 19232
law 19290
subst 19289 208 337 17888 19291
subst 19277 19278 18801 19288 19292
refl 19233
law 19294
subst 19276 19232 18801 19293 19295
subst 19237 19258 19238 19275 19296
subst 19237 19238 19070 19257 19297
refl 19234
law 19299
subst 19236 19233 19070 19298 19300
* 1 18603
= 18604 19302
s 208
= 12340 1
+ 337 51
+ 3260 51
= 19307 1
+ 51 17870
+ 51 17844
= 19310 337
refl 19309
law 19312
subst 19311 17870 337 17872 19313
spec 3263 51 17866
subst 19308 19309 3258 19314 19315
s 337
= 1 19307
+ 337 0
s 19319
+ 3260 0
s 19321
= 19322 208
add0 337
law 19324
refl 19320
law 19326
subst 19323 19319 337 19325 19327
addS 337 0
law 19329
subst 19308 19320 19317 19328 19330
refl 19306
law 19332
subst 19318 19306 19317 19331 19333
= 12340 208
refl 19304
law 19336
subst 19335 208 337 17888 19337
subst 19305 19317 19306 19334 19338
subst 19305 19306 3258 19316 19339
* 19304 19233
refl 19341
law 19342
subst 19303 19304 3258 19340 19343
subst 18605 19234 19071 19301 19344
subst 18605 19071 18613 19231 19345
subst 18605 18613 18616 19069 19346
subst 18601 208 5 8146 19347
mp 18594 18595 19348
intro 19349
mp 18591 1932 19350
intro 19351
gen 19352
mp 211 8139 19353
intro 19354
dne 19355
intro 19356
gen 19357
mp 448 18585 19358
intro 19359
spec 213 1 1932
mp 207 19361 6641
intro 19362
gen 19363
mp 439 19360 19364
intro 19365
imp 426 89
all 19367
= 14014 17
imp 19369 89
all 19370
imp 19371 89
imp 19372 89
imp 716 19373
imp 19374 89
imp 19375 89
all 19376
imp 19377 89
* 208 5
spec 416 19379 1932
spec 19378 17 19380
imp 724 89
all 19382
imp 19383 89
spec 19382 1 1932
imp 14021 724
* 481 1
+ 19387 5
= 19388 612
imp 19389 89
all 19390
imp 19391 89
imp 19392 89
imp 11819 19393
imp 19394 89
imp 19395 11828
all 19396
= 419 619
imp 19398 89
all 19399
imp 19400 89
imp 19401 89
imp 290 19402
imp 19403 89
= 619 292
imp 19405 89
all 19406
imp 19407 89
imp 19408 89
imp 290 19409
imp 19410 89
imp 19404 19411
all 19412
all 19413
spec 430 127 1932
spec 19414 17 19415
spec 19397 5 19416
spec 19386 1 19417
mp 426 19418 1932
mp 299 19385 19419
intro 19420
mp 19384 1932 19421
intro 19422
gen 19423
mp 19368 19381 19424
intro 19425
dne 19426
gen 19427
gen 19428
gen 19429
mp 437 19366 19430
intro 19431
mp 425 1932 14160
intro 19433
dne 19434
mp 290 1932 19435
mp 423 1932 1932
intro 19437
intro 19438
mp 425 1932 19439
intro 19440
dne 19441
spec 564 1 1932
= 1 14173
subst 19444 419 142 1932 14181
subst 4032 419 292 14182 19445
mp 293 19443 19446
intro 19447
mp 566 1932 19448
intro 19449
gen 19450
mp 422 19442 19451
intro 19452
dne 19453
mp 296 19436 19454
intro 19455
intro 19456
gen 19457
gen 19458
gen 19459
gen 19460
mp 431 19432 19461
intro 19462
= 405 183
imp 19464 89
all 19465
imp 19466 89
imp 19467 89
imp 403 19468
imp 19469 89
imp 19470 89
all 19471
imp 19472 89
imp 415 19473
all 19474
= 8151 0
imp 19476 89
all 19477
imp 19478 89
imp 19479 89
imp 8150 19480
imp 19481 89
imp 19482 89
all 19483
imp 19484 89
ind 415
+ 58 0
= 19487 0
imp 19488 89
all 19489
imp 19490 89
imp 19491 89
imp 341 19492
imp 19493 89
spec 19483 0 1932
mp 341 1932 17813
* 208 0
+ 19497 0
= 19498 0
spec 19489 0 1932
* 6 0
+ 19501 0
= 19502 1
mul0 208
law 19504
add0 19497
law 19506
subst 19503 19497 0 19505 19507
mp 19499 19500 19508
intro 19509
mp 19491 19496 19510
intro 19511
mp 19494 19495 19512
intro 19513
mp 19485 19486 19514
+ 671 5
= 19516 399
imp 19517 89
all 19518
imp 19519 89
imp 19520 89
imp 5562 19521
imp 19522 89
imp 19523 89
all 19524
imp 19525 89
mp 409 1932 1932
intro 19527
intro 19528
mp 411 1932 19529
intro 19530
dne 19531
+ 14212 5
= 19533 661
imp 19534 89
all 19535
imp 19536 89
imp 19537 89
imp 8177 19538
imp 19539 89
imp 19540 89
all 19541
imp 19542 89
= 6 399
imp 19544 89
= 12041 661
imp 19546 89
all 19547
imp 19548 89
+ 671 183
= 19550 399
imp 19551 89
all 19552
imp 19553 89
imp 19554 89
imp 19549 19555
imp 19556 89
spec 19541 6 1932
imp 17843 89
= 12046 5
imp 19560 89
all 19561
imp 19562 89
imp 19559 19563
imp 5578 19564
spec 225 6 1932
spec 19565 399 19566
mp 13371 19567 1932
mp 19545 19568 1932
mp 19549 1932 19569
+ 404 6
= 19571 183
spec 19552 1 1932
+ 668 183
= 19574 1
s 405
s 14203
= 19577 208
refl 19576
law 19579
subst 19578 405 17 1932 19580
addS 404 5
law 19582
subst 19575 19576 183 19581 19583
mp 19572 19573 19584
intro 19585
mp 19554 19570 19586
intro 19587
mp 19557 19558 19588
intro 19589
mp 19543 1932 19590
intro 19591
+ 671 0
= 19593 399
imp 19594 89
all 19595
imp 19596 89
imp 19597 89
imp 6298 19598
imp 19599 89
spec 19541 0 1932
spec 341 127 1932
mp 6298 1932 19602
* 399 208
+ 19604 0
= 19605 183
spec 19595 208 1932
+ 14622 0
= 19608 1
+ 404 399
= 14467 1
+ 64 1
+ 64 183
= 19612 19613
= 1 661
= 1 183
refl 6
law 19617
subst 19616 6 399 1932 19618
refl 399
law 19620
subst 19615 399 6 19619 19621
+ 58 6
refl 19623
law 19624
subst 19614 6 399 19622 19625
subst 19611 19571 183 19584 19626
mulS 399 1
law 19628
add0 19604
law 19630
subst 19609 19604 19610 19629 19631
subst 19609 19610 183 19627 19632
mp 19606 19607 19633
intro 19634
mp 19597 19603 19635
intro 19636
mp 19600 19601 19637
intro 19638
mp 19543 1932 19639
intro 19640
mp 19545 19592 19641
intro 19642
dne 19643
mp 19543 1932 19644
intro 19645
gen 19646
mp 408 19532 19647
intro 19648
dne 19649
intro 19650
mp 411 1932 14358
intro 19652
dne 19653
mp 403 19651 19654
mp 19526 1932 19655
intro 19656
gen 19657
mp 414 1932 19658
intro 19659
dne 19660
intro 19661
gen 19662
mp 19475 19515 19663
gen 19664
mp 417 19463 19665
intro 19666
= 8 399
imp 19668 89
all 19669
imp 19670 89
imp 19671 384
imp 350 19672
all 19673
imp 19674 388
imp 19675 89
imp 19676 89
imp 350 19677
imp 19678 89
imp 19679 89
all 19680
imp 19681 89
imp 396 19682
all 19683
imp 1316 384
imp 350 19685
all 19686
imp 19687 215
imp 19688 89
imp 19689 89
imp 350 19690
imp 19691 89
imp 19692 89
all 19693
imp 19694 89
ind 396
= 59 183
imp 19697 89
all 19698
imp 19699 89
imp 1316 19700
imp 350 19701
all 19702
imp 117 89
imp 19703 19704
imp 19705 89
imp 19706 89
imp 341 19707
imp 19708 89
spec 19693 208 1932
= 337 0
imp 19711 89
all 19712
imp 19713 89
spec 196 0 1932
spec 6307 1 6308
spec 6306 0 19716
mp 350 19717 1932
mp 1316 19718 1932
mp 19714 19715 19719
intro 19720
dne 19721
intro 19722
intro 19723
gen 19724
mp 19703 1932 19725
mp 117 19726 13996
intro 19727
mp 19706 19496 19728
intro 19729
mp 19709 19710 19730
intro 19731
mp 19695 19696 19732
= 8 661
imp 19734 89
all 19735
imp 19736 89
imp 19737 384
imp 350 19738
all 19739
imp 735 89
imp 19740 19741
imp 19742 89
imp 19743 89
imp 350 19744
imp 19745 89
imp 19746 89
all 19747
imp 19748 89
* 5 183
= 337 19750
imp 19751 89
all 19752
imp 19753 89
* 17 399
= 59 19755
imp 19756 89
all 19757
imp 19758 89
imp 19671 19759
imp 350 19760
all 19761
= 128 19750
imp 19763 89
all 19764
imp 19765 89
imp 19766 89
imp 19762 19767
imp 19768 89
imp 19769 89
imp 19754 19770
imp 19771 89
spec 19747 19047 1932
spec 357 1 1932
spec 356 6 19774
mp 350 19775 1932
spec 341 5 1932
mp 6661 19776 19777
mp 19754 1932 19778
imp 19616 89
spec 4760 183 4762
imp 464 516
imp 350 19782
spec 19783 1 1932
mp 350 19784 1932
spec 367 17 5563
spec 224 183 14719
mp 19671 19787 1932
mp 19780 19788 1932
mp 403 19786 19789
mp 380 19785 19790
mp 384 19781 19791
mp 19759 1932 19792
intro 19793
= 64 19750
spec 19757 5 1932
= 4656 19755
subst 1386 1 183 1932 3333
* 1 399
= 404 19799
spec 66 183 1932
spec 19800 5 19801
subst 19797 183 1 19798 19802
mp 19795 19796 19803
intro 19804
mp 19759 1932 19805
intro 19806
mp 19780 19794 19807
intro 19808
dne 19809
intro 19810
intro 19811
gen 19812
mp 19762 1932 19813
= 8 19750
imp 19815 89
all 19816
imp 19817 89
spec 8360 1 8361
spec 14867 19047 19819
mp 136 19820 1932
spec 375 1 1932
spec 374 6 19822
mp 6661 19823 19777
mp 19818 19821 19824
mp 19766 19814 19825
intro 19826
mp 19769 19779 19827
intro 19828
mp 19772 19773 19829
intro 19830
intro 19831
mp 136 1932 1932
intro 19833
intro 19834
mp 389 1932 19835
intro 19836
dne 19837
mp 136 19832 19838
intro 19839
mp 387 1932 1932
intro 19841
intro 19842
mp 389 1932 19843
intro 19844
dne 19845
mp 387 19840 19846
intro 19847
mp 390 1932 1932
intro 19849
intro 19850
mp 392 1932 19851
intro 19852
dne 19853
mp 390 19848 19854
intro 19855
mp 392 1932 13337
intro 19857
dne 19858
mp 350 19856 19859
intro 19860
mp 393 19861 1932
mp 19749 1932 19862
intro 19863
gen 19864
mp 395 1932 19865
intro 19866
dne 19867
intro 19868
gen 19869
mp 19684 19733 19870
gen 19871
mp 398 19667 19872
intro 19873
+ 4775 1
= 19875 69
imp 19876 89
all 19877
imp 19878 89
= 25 4775
imp 19880 89
all 19881
imp 19882 89
= 128 16186
imp 19884 89
all 19885
imp 19886 89
+ 16186 1
= 19888 5
imp 19889 89
all 19890
imp 19891 89
imp 19892 136
imp 19887 19893
spec 14868 15385 14869
spec 19894 59 19895
= 5 15385
spec 14722 15385 14723
= 1 4775
refl 15385
law 19900
subst 19899 15385 5 10132 19901
mp 19897 19898 19902
mp 19883 19896 19903
= 19888 163
imp 19905 89
all 19906
imp 19907 89
imp 350 19908
imp 5447 19909
= 162 1548
imp 19911 89
all 19912
imp 19913 89
imp 123 19914
imp 14915 19915
all 19916
= 5995 163
imp 19918 89
all 19919
imp 19920 89
imp 123 19921
imp 6351 19922
all 19923
all 19924
spec 172 5 1932
spec 19925 5 19926
spec 19917 51 19927
spec 19910 1 19928
mp 5443 19929 5469
mp 350 19930 1932
mp 19879 19904 19931
intro 19932
gen 19933
gen 19934
mp 376 19874 19935
intro 19936
+ 10397 1
= 19938 17844
imp 19939 89
all 19940
imp 19941 89
= 8793 18
imp 19943 89
all 19944
imp 19945 89
imp 19946 14865
all 19947
spec 181 5 1932
spec 19948 1 19949
spec 179 51 19950
= 184 17844
imp 19952 89
all 19953
imp 19954 89
= 19938 183
imp 19956 89
all 19957
imp 19958 89
+ 10399 1
= 19960 399
imp 19961 89
all 19962
imp 19963 89
= 19960 5
imp 19965 89
all 19966
imp 19967 89
imp 5578 19968
imp 19964 19969
+ 10435 1
= 19971 17
imp 19972 89
all 19973
imp 19974 89
= 19971 5
imp 19976 89
all 19977
imp 19978 89
imp 123 19979
imp 19975 19980
all 19981
spec 140 17844 1932
spec 19982 6 19983
spec 19970 17870 19984
= 17844 6
imp 17847 19968
spec 125 17844 1932
spec 19987 6 19988
subst 19616 6 3260 17859 19618
subst 17847 3260 6 19990 17845
mp 19986 19989 19991
mp 19959 19985 19992
= 7 17844
imp 19994 89
all 19995
imp 19996 89
imp 201 5578
imp 6366 19998
spec 11287 208 11288
spec 19999 17870 20000
mp 188 20001 1932
= 208 17870
imp 17869 201
spec 125 208 1932
spec 20004 17870 20005
subst 17873 17870 337 17872 17886
subst 17869 337 17870 20007 17888
mp 20003 20006 20008
mp 19997 20002 20009
mp 19955 19993 20010
mp 19942 19951 20011
intro 20012
gen 20013
gen 20014
mp 369 19937 20015
intro 20016
= 1550 449
imp 20018 89
all 20019
imp 20020 89
* 127 64
= 20022 69
spec 20019 64 1932
* 142 4740
= 20025 1
* 246 5
* 1548 17
= 20028 4656
refl 20027
law 20030
subst 20029 246 17 1932 20031
= 1 20028
spec 5375 5 5376
subst 20033 20027 20022 20034 20031
subst 20026 20027 69 20032 20035
mp 20023 20024 20036
intro 20037
mp 20021 1932 20038
intro 20039
gen 20040
mp 249 1932 20041
intro 20042
dne 20043
intro 20044
gen 20045
gen 20046
gen 20047
mp 366 20017 20048
intro 20049
+ 17413 1
= 20051 69
imp 20052 89
all 20053
imp 20054 89
= 337 17413
imp 20056 89
all 20057
imp 20058 89
= 20051 5
imp 20060 89
all 20061
imp 20062 89
imp 20063 350
imp 20059 20064
spec 6307 17413 6308
spec 20065 59 20066
= 51 17413
imp 8398 350
spec 125 51 1932
spec 20069 17413 20070
= 1 17413
refl 17413
law 20073
subst 20072 17413 51 17428 20074
mp 20068 20071 20075
mp 20059 20067 20076
= 20051 163
imp 20078 89
all 20079
imp 20080 89
imp 350 20081
imp 593 20082
= 14926 1548
imp 20084 89
all 20085
imp 20086 89
imp 123 20087
imp 460 20088
all 20089
spec 14941 5 14942
spec 20090 51 20091
spec 20083 1 20092
mp 346 20093 1932
mp 350 20094 1932
mp 20055 20077 20095
intro 20096
intro 20097
gen 20098
gen 20099
mp 358 20050 20100
intro 20101
gen 6667
mp 342 20102 20103
intro 20104
= 51 273
imp 20106 89
all 20107
imp 20108 89
imp 20109 89
imp 271 20110
imp 20111 89
= 51 292
imp 20113 89
all 20114
imp 20115 89
imp 20116 89
imp 290 20117
imp 20118 89
s 4432
+ 20120 1
= 20121 306
imp 20122 89
all 20123
imp 20124 89
+ 311 4432
= 51 20126
imp 20127 89
all 20128
imp 20129 89
imp 20130 89
imp 20125 20131
imp 20132 89
imp 20119 20133
imp 284 20134
all 20135
all 20136
imp 20112 89
imp 20137 20138
imp 20139 89
imp 20140 89
imp 20112 20141
imp 20142 89
imp 20143 89
all 20144
imp 20145 89
spec 333 51 1932
s 17413
= 265 20148
imp 20149 89
all 20150
imp 20151 89
* 1 20148
+ 20153 51
= 51 20154
imp 20155 89
all 20156
imp 20157 89
imp 20158 89
imp 20152 20159
imp 20160 89
* 183 51
s 20162
= 7 20163
imp 20164 89
all 20165
imp 20166 89
* 1 20163
+ 20168 5
= 51 20169
imp 20170 89
all 20171
imp 20172 89
imp 20173 89
imp 20167 20174
imp 20175 89
s 4970
+ 20177 1
* 304 51
s 20179
= 20178 20180
imp 20181 89
all 20182
imp 20183 89
* 1 20180
+ 20185 4970
= 51 20186
imp 20187 89
all 20188
imp 20189 89
imp 20190 89
imp 20184 20191
imp 20192 89
imp 20176 20193
imp 284 20194
all 20195
all 20196
imp 20161 89
imp 20197 20198
imp 20199 89
imp 20200 89
imp 20161 20201
imp 20202 89
spec 20144 51 1932
+ 264 0
= 20205 20148
spec 20150 0 1932
= 20205 1
= 1 20148
= 20148 1
= 20148 208
refl 20148
law 20212
subst 20211 17413 51 17428 20213
subst 20210 264 3252 3301 20214
subst 20209 20148 3252 20215 20213
= 20205 3339
refl 20205
law 20218
subst 20217 264 3252 3301 20219
subst 20208 3271 3252 3275 20220
subst 20208 3252 20148 20216 20221
mp 20206 20207 20222
intro 20223
mp 20152 1932 20224
* 0 20148
+ 20226 51
= 51 20227
spec 20156 0 1932
= 1 20227
= 20227 1
+ 0 51
spec 3 51 1932
= 20227 17870
= 20226 1
* 0 3252
spec 49 3252 1932
= 20226 48
refl 20226
law 20239
subst 20238 20148 3252 20215 20240
subst 20235 20236 0 20237 20241
refl 20227
law 20243
subst 20234 20226 0 20242 20244
subst 20231 20232 51 20233 20245
subst 20230 20227 51 20246 20244
mp 20228 20229 20247
intro 20248
mp 20158 20225 20249
intro 20250
mp 20161 1932 20251
mp 20197 1932 13422
mp 20161 20253 20251
intro 20254
mp 20200 20252 20255
intro 20256
mp 20203 20204 20257
intro 20258
mp 20146 20147 20259
intro 20260
gen 20261
mp 336 20105 20262
intro 20263
= 5374 17
spec 1293 59 1932
* 300 69
= 20267 1
* 3991 5
= 20269 1
= 20269 64
refl 5125
law 20272
subst 20271 1548 127 1932 20273
subst 20270 246 17 1932 20274
= 1 20269
* 300 70
= 5079 20277
spec 15880 5 15881
spec 20278 1 20279
subst 20276 5125 5374 20280 20273
subst 20268 5125 17 20275 20281
mp 20265 20266 20282
intro 20283
mp 1295 1932 20284
intro 20285
gen 20286
mp 249 1932 20287
intro 20288
dne 20289
mp 4666 1932 20290
intro 20291
gen 20292
mp 249 1932 20293
intro 20294
dne 20295
intro 20296
intro 20297
gen 20298
gen 20299
gen 20300
mp 263 20264 20301
intro 20302
imp 132 89
= 236 235
= 235 5223
imp 20306 5614
imp 17818 20307
= 5223 236
imp 20309 1659
imp 14865 20310
all 20311
spec 241 5 1932
spec 20312 17 20313
spec 20308 1 20314
imp 19741 464
spec 221 17 1932
spec 20316 5 20317
mp 20304 20318 1932
mp 475 20315 20319
* 127 6
= 1 20321
refl 235
law 20323
subst 20322 235 236 1932 20324
mp 20305 20320 20325
subst 1273 5 17 20326 3365
mp 37 1932 20327
intro 20328
= 5223 235
imp 20330 3972
imp 147 20331
* 142 208
= 20333 236
imp 20334 4059
imp 8353 20335
all 20336
spec 241 17 1932
spec 20337 5 20338
spec 20332 1 20339
mp 132 20340 1932
mp 237 20341 1932
mp 37 1932 20342
intro 20343
mp 20304 20329 20344
intro 20345
dne 20346
intro 20347
gen 20348
gen 20349
gen 20350
mp 245 20303 20351
intro 20352
= 19047 0
= 142 143
= 1 15558
refl 5960
law 20357
subst 20356 5960 127 3437 20358
subst 20355 0 1 3334 20359
subst 3430 128 17 1932 20360
intro 20361
= 19612 0
= 16023 0
imp 20364 206
spec 233 64 1932
spec 20365 1 20366
+ 4740 5
= 20368 1
= 1 19750
mulS 1 5
law 20371
refl 19047
law 20373
subst 20370 19047 19612 20372 20374
subst 20369 19047 0 1932 20375
mp 20363 20367 20376
mp 206 20362 20377
intro 20378
+ 20321 19047
+ 20321 0
= 20380 20381
+ 1 19750
= 20383 3339
= 19750 0
imp 20384 20385
+ 1 19755
= 20387 13
= 19755 5
imp 20388 20389
all 20390
spec 46 19047 1932
spec 20391 0 20392
spec 20386 20321 20393
* 142 183
+ 20395 19750
= 20396 1
* 128 6
* 7905 183
= 20399 1
* 17 6
* 127 183
= 20402 1
+ 20395 0
= 1 20404
add0 20321
law 20406
refl 20381
law 20408
subst 20405 20381 20321 20407 20409
= 1 20395
refl 20321
law 20412
subst 20411 20321 20401 1932 20413
subst 20403 20321 20381 20410 20414
* 1 183
= 20399 20416
refl 20398
law 20418
subst 20417 128 17 1932 20419
subst 20400 20401 20381 20415 20420
+ 4970 127
+ 64 20422
+ 1 20423
= 1 20399
* 3317 3260
+ 5 142
* 20427 10378
= 20428 1
+ 1 64
+ 20430 20422
+ 18109 1
+ 5 16023
= 20432 20433
spec 22 64 15335
spec 20434 20422 20435
* 1 3260
* 127 3260
+ 20437 20438
* 5 10378
* 142 10378
+ 20440 20441
= 20442 1
+ 20430 20438
+ 18109 20441
= 20445 20432
= 20441 1
+ 127 4970
spec 7146 4970 7147
+ 16186 163
+ 4807 161
= 20451 1
+ 127 163
+ 142 161
= 20454 143
refl 20453
law 20456
subst 20455 163 4970 5269 20457
= 20451 18394
spec 53 127 1932
refl 20450
law 20461
subst 20459 16186 127 20460 20462
subst 20452 20453 20448 20458 20463
* 142 337
+ 4807 1550
= 20465 20466
spec 18179 51 18180
spec 20467 5 20468
subst 20447 20450 20448 20464 20469
subst 20447 20448 20422 20449 20470
refl 20444
law 20472
subst 20446 20438 20422 20471 20473
+ 1 20441
= 20442 20475
= 20440 1
+ 52 64
+ 15385 4740
+ 1 4740
= 20479 20480
refl 20478
law 20482
subst 20481 52 1 15445 20483
spec 15452 5 15453
subst 20477 20478 20430 20484 20485
refl 20439
law 20487
subst 20476 20437 20430 20486 20488
subst 20443 20444 20431 20474 20489
* 20427 1
+ 59 1550
= 20491 20492
spec 79 127 15463
spec 20493 3260 20494
subst 20429 20439 20431 20490 20495
subst 20429 20431 20424 20436 20496
* 3317 6
* 20427 183
= 20499 20491
refl 20498
law 20501
subst 20500 6 3260 17859 20502
spec 7146 1 7147
subst 20417 128 3317 20504 20419
subst 20400 20498 20426 20503 20505
subst 20400 20426 20424 20497 20506
subst 20425 20398 20424 20507 20419
+ 20422 20430
+ 1778 142
+ 20510 18109
= 20511 1
+ 64 127
+ 1 20513
+ 4970 20514
+ 4740 142
+ 5 20516
+ 1778 20517
= 20518 1
+ 4970 20513
+ 1 20520
+ 1778 20516
+ 5 20522
= 20523 8
+ 1778 16023
+ 4740 17297
= 20525 20526
spec 18286 64 18287
spec 20527 127 20528
refl 20521
law 20530
subst 20524 20520 20423 20529 20531
spec 18286 1 18287
spec 17299 20513 20533
subst 20519 20521 20424 20532 20534
+ 127 20430
+ 4970 20536
+ 142 18109
+ 1778 20538
= 20539 17297
= 20538 1
+ 127 64
+ 1 20542
+ 142 4740
+ 5 20544
= 20545 8
spec 7146 64 7147
refl 20543
law 20548
subst 20546 20542 20513 20547 20549
spec 10430 64 15791
subst 20541 20543 20514 20550 20551
refl 20537
law 20553
subst 20540 20536 20514 20552 20554
+ 20510 1
+ 1778 143
= 20556 20557
+ 897 5
+ 20559 1
= 20560 18282
all 20561
spec 23 4970 1932
spec 20562 127 20563
spec 20558 20430 20564
subst 20512 20537 20515 20555 20565
subst 20512 20515 20424 20535 20566
+ 20422 19047
+ 20510 19750
= 20569 20556
= 19750 1
= 19750 59
subst 20572 6 3260 17859 20374
subst 20571 20437 20430 20486 20573
refl 20568
law 20575
subst 20570 19047 20430 20574 20576
= 20396 20383
= 20395 1
= 20395 1550
subst 20580 6 3260 17859 20413
subst 20579 20438 20422 20471 20581
refl 20380
law 20583
subst 20578 20321 20422 20582 20584
subst 20397 20568 20509 20577 20585
subst 20397 20509 20424 20567 20586
subst 20397 20424 20398 20508 20587
subst 20397 20398 20381 20421 20588
mp 20382 20394 20589
mp 20354 20379 20590
mp 3972 1932 20591
intro 20592
gen 20593
mp 131 1932 20594
intro 20595
dne 20596
intro 20597
intro 20598
gen 20599
gen 20600
gen 20601
mp 242 20353 20602
intro 20603
+ 5 208
= 20605 0
= 208 0
imp 20606 20607
imp 232 20608
all 20609
= 3339 0
imp 20611 3856
ind 232
mp 20612 20613 3929
= 9 0
nz 8
law 20616
s 18
= 20618 1
+ 17 6
= 1 20620
addS 5 1
law 20622
refl 20605
law 20624
subst 20621 20605 9 20623 20625
subst 20619 20605 0 1932 20626
mp 20615 20617 20627
intro 20628
dne 20629
intro 20630
intro 20631
gen 20632
mp 20610 20614 20633
gen 20634
mp 234 20604 20635
intro 20636
spec 11287 1 11288
spec 5580 5 20638
spec 12321 1 12322
mp 123 20640 1932
mp 202 20641 1932
mp 201 20639 20642
mp 219 20643 1932
mp 13404 13405 20644
intro 20645
dne 20646
intro 20647
intro 20648
gen 20649
gen 20650
mp 230 20637 20651
intro 20652
mp 207 19361 1932
= 662 127
imp 20655 89
all 20656
imp 20657 89
spec 20656 1 1932
+ 661 5
= 20660 1
= 1 148
refl 150
law 20663
subst 20662 150 17 1932 20664
subst 1440 17 150 20665 3327
= 20660 143
+ 51 3317
+ 127 208
+ 142 6
= 1 20670
= 20670 1
+ 142 3260
= 20673 1
+ 51 7905
= 20675 337
refl 10426
law 20677
subst 20676 128 3317 20504 20678
+ 142 337
+ 51 143
= 20680 20681
spec 15783 51 15784
spec 20682 1 20683
subst 20674 10426 20668 20679 20684
= 20670 143
refl 20669
law 20687
subst 20686 208 337 17888 20688
subst 20672 10425 20668 20685 20689
subst 20671 20669 20668 20690 20688
+ 10380 1
+ 10423 5
= 20693 1
+ 10423 1
= 20695 20681
spec 3264 127 3265
spec 20696 1 20697
subst 20694 10426 20668 20679 20698
= 20660 13
refl 765
law 20701
subst 20700 399 10380 16348 20702
subst 20661 20692 20668 20699 20703
subst 20661 20668 20669 20691 20704
subst 20667 208 5 8146 20705
subst 20661 150 17 20666 20706
mp 5571 20659 20707
intro 20708
mp 20658 1932 20709
intro 20710
gen 20711
mp 211 20654 20712
intro 20713
dne 20714
mp 5574 1932 20715
intro 20716
= 127 128
subst 20718 0 1 3334 10167
subst 6177 25 5 1932 20719
mp 37 1932 20720
intro 20721
dne 20722
mp 5574 1932 20723
intro 20724
mp 207 20717 20725
intro 20726
dne 20727
mp 5574 1932 20728
intro 20729
gen 20730
mp 122 1932 20731
intro 20732
dne 20733
intro 20734
intro 20735
gen 20736
gen 20737
mp 226 20653 20738
intro 20739
imp 201 89
= 8 183
imp 20742 89
all 20743
imp 20744 89
imp 20741 20745
all 20746
imp 221 20747
all 20748
imp 112 89
imp 20750 1316
all 20751
ind 221
mp 112 1932 6577
intro 20754
dne 20755
intro 20756
gen 20757
mp 20752 20753 20758
spec 190 1 1932
spec 189 17 20760
spec 20316 1 1932
imp 735 6330
spec 190 17 1932
spec 20763 1 20764
mp 136 20765 1932
subst 6302 208 5 8146 20766
mp 5574 1932 20767
intro 20768
mp 388 20762 20769
mp 380 20761 20770
subst 19737 208 5 8146 20771
mp 5478 1932 20772
intro 20773
gen 20774
mp 211 20654 20775
intro 20776
dne 20777
mp 20745 1932 20778
intro 20779
spec 112 6 1932
subst 19671 0 1 3334 20781
mp 20745 1932 20782
intro 20783
mp 207 20780 20784
intro 20785
dne 20786
intro 20787
gen 20788
intro 20789
gen 20790
mp 20749 20759 20791
mp 222 20740 20792
intro 20793
imp 20607 89
= 6 208
imp 20796 89
all 20797
imp 20798 89
imp 20795 20799
imp 213 20800
all 20801
imp 3856 89
= 0 208
imp 20804 89
all 20805
imp 20806 89
imp 20803 20807
ind 213
mp 3856 1932 3029
intro 20810
dne 20811
intro 20812
mp 20808 20809 20813
= 208 208
spec 20797 1 1932
refl 208
law 20817
mp 20815 20816 20818
intro 20819
intro 20820
intro 20821
gen 20822
mp 20802 20814 20823
mp 214 20794 20824
intro 20825
mp 201 20639 1932
spec 125 1 1932
spec 124 5 20828
subst 1273 5 1 1932 3365
mp 1386 20829 20830
mp 219 20827 20831
mp 13404 13405 20832
intro 20833
intro 20834
gen 20835
gen 20836
mp 205 20826 20837
intro 20838
nz 1
law 20840
= 20605 7064
+ 1 6
= 20843 3339
= 6 0
imp 20844 20845
+ 1 183
= 20847 13
= 183 5
imp 20848 20849
all 20850
spec 46 208 1932
spec 20851 0 20852
spec 20846 5 20853
= 20620 1
subst 17828 5 7064 9243 1932
+ 17 3260
= 20857 1
+ 17 337
= 20859 17837
spec 15627 51 15628
spec 20860 1 20861
subst 20858 3262 17825 17835 20862
= 20620 25
subst 20864 208 337 17888 20625
subst 20855 16799 17825 20863 20865
subst 20855 17825 7 17864 20866
subst 20855 7 7064 20856 20867
mp 20842 20854 20868
mp 20607 20841 20869
mp 89 1932 20870
intro 20871
gen 20872
mp 194 1932 20873
intro 20874
dne 20875
intro 20876
gen 20877
mp 197 20839 20878
intro 20879
spec 6364 1 1932
+ 399 5
= 20882 208
= 1 150
refl 25
law 20885
subst 20884 25 5 1932 20886
subst 1273 5 25 20887 3365
= 20882 1
+ 51 42
s 25
s 150
= 1 20892
= 20892 1
+ 42 51
+ 7523 51
= 20896 1
+ 1 10378
spec 16800 17 16802
+ 1 10397
+ 5 10399
= 20901 8
refl 20900
law 20903
subst 20902 10397 10378 10398 20904
+ 7523 1
= 20906 15625
spec 22 17 15335
spec 20907 51 20908
subst 20897 20900 20898 20905 20909
subst 20897 20898 20890 20899 20910
s 42
= 1 20896
+ 42 0
s 20914
+ 7523 0
s 20916
= 20917 208
add0 42
law 20919
refl 20915
law 20921
subst 20918 20914 42 20920 20922
addS 42 0
law 20924
subst 20897 20915 20912 20923 20925
refl 20895
law 20927
subst 20913 20895 20912 20926 20928
= 20892 208
refl 20891
law 20931
subst 20930 25 42 7560 20932
subst 20894 20912 20895 20929 20933
subst 20894 20895 20890 20911 20934
subst 20893 20891 20890 20935 20932
+ 10380 5
= 20937 1
+ 51 150
= 20939 337
refl 17837
law 20941
subst 20940 25 42 7560 20942
= 20692 10426
spec 3264 17 3265
spec 20944 1 20945
subst 20938 17837 20890 20943 20946
= 20882 13
refl 184
law 20949
subst 20948 183 10378 10414 20950
subst 20889 17836 20890 20947 20951
subst 20889 20890 20891 20936 20952
subst 20883 25 5 20888 20953
mp 185 20881 20954
intro 20955
mp 6366 1932 20956
intro 20957
gen 20958
mp 122 1932 20959
intro 20960
dne 20961
intro 20962
gen 20963
gen 20964
mp 191 20880 20965
intro 20966
spec 145 1 1932
+ 128 5
= 20969 18
= 8793 128
= 7905 127
imp 20971 20972
= 12868 8
= 12867 5
imp 20974 20975
all 20976
spec 40 128 1932
spec 20977 17 20978
spec 20973 5 20979
+ 7905 17
= 20981 1
+ 1 7523
+ 148 5
= 1 20984
= 20984 1
+ 7824 5
= 20987 1
+ 5 3317
spec 32 127 15643
+ 17 7905
= 20991 25
refl 15625
law 20993
subst 20992 128 3317 20504 20994
+ 7824 1
+ 17 143
= 20996 20997
spec 15293 127 15294
spec 20998 1 20999
subst 20988 15625 20989 20995 21000
subst 20988 20989 20983 20990 21001
= 20984 13
refl 174
law 21004
subst 21003 150 7523 7849 21005
subst 20986 20906 20983 21002 21006
subst 20985 174 20983 21007 21005
+ 20427 17
= 21009 1
+ 1 150
+ 5 148
= 21012 8
refl 21011
law 21014
subst 21013 150 7523 7849 21015
+ 20427 1
= 21017 10429
spec 22 127 15335
spec 21018 5 21019
subst 21010 21011 20983 21016 21020
= 20981 42
refl 20969
law 21023
subst 21022 128 3317 20504 21024
subst 20982 3318 20983 21021 21025
subst 20982 20983 174 21008 21026
subst 20982 174 18 1932 21027
mp 20970 20980 21028
mp 129 20968 21029
intro 21030
mp 147 1932 21031
intro 21032
gen 21033
mp 177 1932 21034
intro 21035
dne 21036
intro 21037
gen 21038
gen 21039
gen 21040
mp 182 20967 21041
intro 21042
+ 1138 1
= 21044 161
imp 21045 89
all 21046
imp 21047 89
+ 10244 1
= 21049 1138
imp 21050 89
all 21051
imp 21052 89
+ 4970 1550
+ 1138 21054
= 21055 161
spec 21051 21054 1932
+ 1778 64
+ 10244 21058
= 21059 1058
= 1 15183
refl 575
law 21062
subst 21061 575 142 1932 21063
subst 3320 142 575 21064 3322
* 15183 5
+ 1778 21066
+ 10244 21067
* 15183 1
= 21068 21069
= 1 7905
refl 128
law 21072
subst 21071 128 17 1932 21073
subst 1440 17 128 21074 3327
= 21068 1
+ 4970 897
+ 4414 21077
+ 64 21078
* 575 128
* 15183 7905
= 1 21081
= 21081 1
+ 5 300
* 21084 3317
+ 17 612
* 21086 20427
= 21087 1
+ 64 4970
+ 4414 897
+ 21089 21090
+ 4740 1778
+ 937 4938
+ 21092 21093
= 21094 1
+ 4970 21090
+ 64 21096
+ 1778 21093
+ 4740 21098
= 21099 16023
+ 1778 15263
+ 937 17297
= 21101 21102
spec 18286 4414 18287
spec 21103 897 21104
refl 21097
law 21106
subst 21100 21096 21078 21105 21107
+ 21092 1
= 21109 20526
spec 16133 4970 16134
spec 21110 21090 21111
subst 21095 21097 21079 21108 21112
* 5 3317
* 300 3317
+ 21114 21115
* 17 20427
* 612 20427
+ 21117 21118
= 21119 1
+ 21089 21115
+ 21092 21118
= 21122 21109
= 21118 1
+ 1291 1138
+ 4026 10244
= 21126 1
+ 4414 1138
+ 937 10244
= 21129 15263
spec 15852 127 15853
refl 21128
law 21132
subst 21130 1138 897 21131 21133
+ 1 10244
= 21126 21135
refl 21125
law 21137
subst 21136 1291 4414 15854 21138
subst 21127 21128 21090 21134 21139
spec 9069 1 9070
spec 8746 127 21141
subst 21124 21125 21090 21140 21142
refl 21121
law 21144
subst 21123 21115 21090 21143 21145
+ 1 21118
= 21119 21147
= 21117 1
+ 59 4970
+ 69 1778
= 21151 18131
refl 21150
law 21153
subst 21152 59 64 4659 21154
spec 15401 1 15402
spec 72 127 21156
subst 21149 21150 21089 21155 21157
refl 21116
law 21159
subst 21148 21114 21089 21158 21160
subst 21120 21121 21091 21146 21161
* 21086 1
+ 70 2654
= 21163 21164
* 150 1
+ 246 59
= 21166 21167
all 21168
spec 80 5 1932
spec 21169 300 21170
spec 21165 3317 21171
subst 21088 21116 21091 21162 21172
subst 21088 21091 21079 21113 21173
* 21084 128
* 21086 7905
= 21176 21163
refl 21175
law 21178
subst 21177 128 3317 20504 21179
* 1 7905
= 21081 21181
spec 7629 5 7630
refl 21080
law 21184
subst 21182 575 21084 21183 21185
subst 21083 21175 21085 21180 21186
subst 21083 21085 21079 21174 21187
subst 21082 21080 21079 21188 21185
+ 4414 4970
+ 64 21190
+ 897 21191
+ 937 1778
+ 4740 21193
+ 4938 21194
= 21195 1
+ 897 21190
+ 64 21197
+ 4938 21193
+ 4740 21199
= 21200 16023
= 21199 1
+ 897 4970
+ 4414 21203
+ 4938 1778
+ 937 21205
= 21206 15263
+ 4938 1
+ 1 4938
= 21208 21209
spec 15 897 1932
spec 21210 4970 21211
refl 21204
law 21213
subst 21207 21203 21077 21212 21214
+ 4938 15263
+ 937 21208
= 21216 21217
+ 5037 8
+ 5037 1
+ 5 21220
= 21219 21221
all 21222
spec 34 897 1932
spec 21223 4414 21224
spec 21218 4970 21225
subst 21202 21204 21078 21215 21226
refl 21198
law 21228
subst 21201 21197 21078 21227 21229
+ 4938 16023
+ 4740 21208
= 21231 21232
spec 21223 64 21224
spec 21233 21190 21234
subst 21196 21198 21079 21230 21235
* 575 1
+ 4970 21237
+ 897 21238
+ 4938 21067
= 21240 21208
= 21067 1
+ 64 4414
+ 4970 21243
+ 4740 937
+ 1778 21245
= 21246 1
+ 4970 4414
+ 64 21248
+ 1778 937
+ 4740 21250
= 21251 16023
spec 18132 4414 18133
refl 21249
law 21254
subst 21252 21248 21190 21253 21255
spec 20527 4414 20528
subst 21247 21249 21191 21256 21257
= 21067 17297
= 21066 1
* 21084 1
* 21086 5
= 21262 1
+ 59 1291
+ 69 4026
= 21265 1
+ 64 1291
+ 4740 4026
= 21268 16023
refl 21267
law 21270
subst 21269 1291 4414 15854 21271
= 21265 9040
refl 21264
law 21274
subst 21273 59 64 4659 21275
subst 21266 21267 21243 21272 21276
spec 21165 1 21171
subst 21263 21264 21243 21277 21278
= 21066 64
refl 21237
law 21281
subst 21280 575 21084 21183 21282
subst 21260 21261 21243 21279 21283
refl 21238
law 21285
subst 21259 21237 21243 21284 21286
subst 21242 21244 21191 21258 21287
refl 21239
law 21289
subst 21241 21238 21191 21288 21290
+ 1 21067
= 21068 21292
+ 1138 21238
refl 21294
law 21295
subst 21293 1138 897 21131 21296
subst 21076 21239 21192 21291 21297
subst 21076 21192 21079 21236 21298
subst 21076 21079 21080 21189 21299
subst 21070 128 17 21075 21300
subst 21060 575 142 21065 21301
mp 21056 21057 21302
intro 21303
mp 21053 1932 21304
intro 21305
gen 21306
mp 131 1932 21307
intro 21308
dne 21309
mp 21048 1932 21310
intro 21311
gen 21312
mp 146 1932 21313
intro 21314
dne 21315
intro 21316
intro 21317
gen 21318
gen 21319
gen 21320
gen 21321
mp 173 21043 21322
intro 21323
= 2216 148
imp 21325 89
all 21326
imp 21327 89
= 2255 1359
imp 21329 89
all 21330
imp 21331 89
+ 1359 8
= 21333 148
spec 21330 8 1932
+ 1141 18
= 21336 3317
+ 15183 1
= 21336 21338
= 21336 1
+ 5 8501
+ 1 21341
+ 575 128
+ 15183 7905
= 1 21344
= 21344 1
+ 21084 3317
+ 21086 20427
= 21348 1
+ 1 8501
+ 5 21350
spec 32 8501 15643
+ 300 3317
+ 5 21353
+ 612 20427
+ 17 21355
= 21356 25
= 21355 1
+ 1 1359
+ 5 1141
= 21360 8
refl 21359
law 21362
subst 21361 1359 8501 8502 21363
+ 619 8
+ 5 7758
= 21365 21366
all 21367
spec 34 300 1932
spec 21368 1 21369
spec 7514 127 21370
subst 21358 21359 21350 21364 21371
refl 21354
law 21373
subst 21357 21353 21350 21372 21374
+ 21086 1
+ 17 2652
= 21376 21377
spec 15293 300 15294
spec 21378 3317 21379
subst 21349 21354 21351 21375 21380
subst 21349 21351 21342 21352 21381
+ 21084 128
+ 21086 7905
= 21384 21376
refl 21383
law 21386
subst 21385 128 3317 20504 21387
+ 1 7905
= 21344 21389
refl 21343
law 21391
subst 21390 575 21084 21183 21392
subst 21346 21383 21347 21388 21393
subst 21346 21347 21342 21382 21394
subst 21345 21343 21342 21395 21392
+ 8501 13
+ 142 612
+ 21398 7969
= 21399 1
+ 1 21084
+ 127 21401
+ 5 21086
+ 142 21403
= 21404 1
+ 127 21084
+ 1 21406
+ 142 21086
+ 5 21408
= 21409 8
+ 142 25
= 21411 20997
spec 15783 5 15784
spec 21412 300 21413
refl 21407
law 21415
subst 21410 21406 21341 21414 21416
spec 10430 21084 15791
subst 21405 21407 21342 21417 21418
+ 300 13
+ 127 21420
+ 612 7969
+ 142 21422
= 21423 143
= 21422 1
+ 1 575
+ 5 15183
= 21427 8
refl 21426
law 21429
subst 21428 575 21084 21183 21430
spec 7514 5 21370
subst 21425 21426 21401 21431 21432
refl 21421
law 21434
subst 21424 21420 21401 21433 21435
+ 21398 1
+ 142 2652
= 21437 21438
= 8804 15780
all 21440
spec 23 127 1932
spec 21441 300 21442
spec 21439 13 21443
subst 21400 21421 21402 21436 21444
subst 21400 21402 21342 21419 21445
+ 8501 8
+ 21398 18
= 21448 21437
refl 21447
law 21450
subst 21449 8 13 7991 21451
+ 1 18
= 21336 21453
refl 21333
law 21455
subst 21454 1359 8501 8502 21456
subst 21340 21447 21397 21452 21457
subst 21340 21397 21342 21446 21458
subst 21340 21342 21343 21396 21459
subst 21339 128 17 21075 21460
subst 21337 575 142 21065 21461
mp 21334 21335 21462
intro 21463
mp 21332 1932 21464
intro 21465
gen 21466
mp 131 1932 21467
intro 21468
dne 21469
mp 21328 1932 21470
intro 21471
gen 21472
mp 146 1932 21473
intro 21474
dne 21475
intro 21476
intro 21477
gen 21478
gen 21479
gen 21480
gen 21481
mp 160 21324 21482
intro 21483
= 10428 17
spec 6349 8 1932
+ 300 18
= 21487 1
= 21487 13
= 1 12867
subst 21490 7905 127 1932 12997
subst 3359 127 7905 21491 3361
+ 1 20427
+ 12867 5
= 1 21494
= 21494 1
+ 13173 5
= 21497 1
+ 5 3350
spec 32 142 15643
+ 17 575
= 21501 25
spec 7269 1 7270
refl 10429
law 21504
subst 21502 143 3350 21503 21505
+ 13173 1
+ 17 6347
= 21507 21508
spec 15293 142 15294
spec 21509 1 21510
subst 21498 10429 21499 21506 21511
subst 21498 21499 21493 21500 21512
= 21494 13
spec 7269 5 7270
refl 8793
law 21516
subst 21514 7905 20427 21515 21517
subst 21496 21017 21493 21513 21518
subst 21495 8793 21493 21519 21517
+ 142 13
+ 300 7969
= 21522 1
+ 5 12867
= 21524 8
refl 21389
law 21526
subst 21525 7905 20427 21515 21527
spec 7515 1 7516
spec 15782 5 21529
subst 21523 21389 21493 21528 21530
= 21487 6347
refl 10428
law 21533
subst 21532 8 13 7991 21534
subst 21488 21521 21493 21531 21535
subst 21488 21493 8793 21520 21536
subst 21489 7905 127 21492 21537
subst 21488 128 17 21075 21538
mp 21485 21486 21539
intro 21540
mp 6351 1932 21541
intro 21542
gen 21543
mp 131 1932 21544
intro 21545
dne 21546
mp 14865 1932 21547
intro 21548
gen 21549
mp 131 1932 21550
intro 21551
dne 21552
intro 21553
intro 21554
gen 21555
gen 21556
gen 21557
mp 141 21484 21558
intro 21559
= 7064 1
spec 121 0 1932
= 9239 1
subst 21563 5 1 1932 3385
mp 21561 21562 21564
intro 21565
intro 21566
gen 21567
gen 21568
mp 126 21560 21569
intro 21570
= 17870 208
spec 115 51 1932
= 1 6
subst 21574 208 337 17888 20818
subst 17874 337 208 21575 17872
mp 21572 21573 21576
intro 21577
gen 21578
mp 118 21571 21579
intro 21580
spec 110 1 1932
mp 3 21582 6135
intro 21583
gen 21584
mp 113 21581 21585
intro 21586
= 3339 1
spec 105 0 1932
mp 21588 21589 17878
intro 21590
gen 21591
mp 108 21587 21592
intro 21593
* 1 0
= 21595 0
spec 100 0 1932
mul0 1
law 21598
mp 21596 21597 21599
intro 21600
gen 21601
mp 103 21594 21602
intro 21603
spec 95 1 1932
mp 56 21605 9322
intro 21606
gen 21607
mp 98 21604 21608
intro 21609
spec 90 51 1932
mp 53 21611 15445
intro 21612
gen 21613
mp 93 21610 21614
intro 21615
* 69 208
* 17 236
= 21617 21618
imp 84 21619
all 21620
* 59 0
* 5 21595
= 21622 21623
ind 84
* 69 0
= 21626 1
= 3936 70
= 1 3932
refl 21595
law 21630
subst 21629 21595 0 21599 21631
refl 3932
law 21633
subst 21628 0 21595 21632 21634
= 1 3936
subst 21636 3932 0 3941 21634
subst 3020 3932 21623 21635 21637
mul0 59
law 21639
subst 21627 0 21623 21638 21640
mp 21624 21625 21641
* 449 6
= 21643 1
+ 82 69
* 449 5
+ 21646 449
= 21647 1
+ 83 69
+ 18527 449
= 21650 1
+ 59 5
* 17 21652
+ 69 17
* 127 21654
= 21655 246
= 1 20401
mulS 5 1
law 21658
refl 236
law 21660
subst 21657 236 21652 21659 21661
refl 21653
law 21663
subst 21656 21652 236 21662 21664
= 1 21655
* 127 1425
+ 18527 246
= 21667 21668
spec 16196 59 16197
spec 21669 5 21670
subst 21666 21653 21649 21671 21664
subst 21651 21653 21618 21665 21672
= 21647 17637
refl 21645
law 21675
subst 21674 82 83 1932 21676
subst 21648 21649 21618 21673 21677
mulS 69 1
law 21679
subst 21644 21645 21618 21678 21680
intro 21681
gen 21682
mp 21621 21642 21683
gen 21684
gen 21685
mp 87 21616 21686
intro 21687
* 2544 5
= 21689 1
* 1 18
* 5 2544
= 21692 1
+ 4656 64
+ 4970 4740
= 21695 1
+ 70 64
+ 163 4740
= 21698 5910
spec 66 1 1932
spec 65 5 21700
refl 21697
law 21702
subst 21699 64 59 21701 21703
= 21695 20480
spec 65 17 21700
refl 21694
law 21707
subst 21705 4656 70 21706 21708
subst 21696 21697 77 21704 21709
* 5 128
+ 4970 59
= 21711 21712
spec 73 17 15437
spec 21713 5 21714
subst 21693 21694 77 21710 21715
* 2544 1
* 1 2544
= 21717 21718
spec 66 18 1932
spec 21719 1 21720
subst 21690 21691 77 21716 21721
gen 21722
gen 21723
gen 21724
mp 81 21688 21725
intro 21726
* 17 20605
+ 69 235
= 21728 21729
imp 72 21730
all 21731
* 5 3339
+ 59 3932
= 21733 21734
ind 72
* 17 7064
= 21737 1
= 69 1
+ 59 0
+ 69 0
= 21741 1425
refl 21740
law 21743
subst 21742 0 3932 21637 21744
= 1 21741
add0 59
law 21747
subst 21746 21740 59 21748 21744
subst 21739 21740 21734 21745 21749
= 21737 70
refl 21733
law 21752
subst 21751 3339 1 17878 21753
subst 21738 59 21734 21750 21754
mp 21735 21736 21755
* 127 20620
= 21757 1
* 17 9
* 127 20618
= 21760 1
+ 68 17
* 127 18
+ 21763 127
= 21764 1
+ 71 17
+ 449 163
+ 21767 127
= 21768 1
+ 70 17
+ 69 21770
+ 163 127
+ 449 21772
= 21773 1613
mulS 17 1
law 21775
subst 20322 235 21770 21776 20324
refl 21771
law 21778
subst 21774 21770 235 21777 21779
+ 21767 1
+ 449 5910
= 21781 21782
+ 6180 1
+ 1644 8
= 21784 21785
all 21786
spec 23 69 1932
spec 21787 70 21788
spec 21783 17 21789
subst 21769 21771 21729 21780 21790
= 21764 3317
refl 21762
law 21793
subst 21792 68 71 1932 21794
subst 21765 21766 21729 21791 21795
mulS 17 8
law 21797
subst 21761 21762 21729 21796 21798
= 21757 246
refl 21728
law 21801
subst 21800 20605 9 20623 21802
subst 21758 21759 21729 21799 21803
intro 21804
gen 21805
mp 21732 21756 21806
gen 21807
gen 21808
mp 75 21727 21809
intro 21810
= 236 19379
imp 65 21812
all 21813
= 21595 48
ind 65
= 3932 1
subst 8317 48 0 8316 8319
subst 21817 0 48 21818 21599
mp 21815 21816 21819
= 20401 1
= 21654 1
+ 64 5
* 6 17
= 1 21824
spec 62 1 1932
spec 61 5 21826
refl 19379
law 21828
subst 21825 19379 21823 21827 21829
= 21654 42
refl 21652
law 21832
subst 21831 59 64 1932 21833
subst 21822 21823 19379 21830 21834
subst 21821 21652 19379 21835 21659
intro 21836
gen 21837
mp 21814 21820 21838
gen 21839
mp 67 21811 21840
intro 21841
* 6 208
+ 236 208
= 21843 21844
imp 61 21845
all 21846
+ 21595 0
= 19497 21848
ind 61
= 19501 1
= 1 3933
add0 21595
law 21853
refl 21848
law 21855
subst 21852 21848 21595 21854 21856
subst 3020 21595 21848 21857 21632
subst 21851 0 21848 21858 19505
mp 21849 21850 21859
* 183 6
= 21861 1
+ 6379 183
= 21863 1
+ 60 6
+ 69 5
+ 21866 183
= 21867 1
+ 60 5
s 21869
+ 21866 17
s 21871
= 21872 1
+ 21652 1
s 21874
+ 21654 5
s 21876
= 21877 1
+ 21652 208
+ 21654 6
= 21880 20843
refl 21879
law 21882
subst 21881 21652 236 21662 21883
= 1 21880
addS 21652 1
law 21886
subst 21885 21879 21875 21887 21883
subst 21878 21879 21844 21884 21888
= 21872 208
+ 21866 1
+ 1425 5
= 21891 21892
+ 545 1
+ 1613 5
= 21894 21895
all 21896
spec 29 59 1932
spec 21897 1 21898
spec 21893 5 21899
refl 21870
law 21901
subst 21890 21869 21874 21900 21902
subst 21873 21875 21844 21889 21903
addS 60 5
law 21905
subst 21868 21870 21844 21904 21906
= 21863 20847
subst 21908 58 60 1932 19625
subst 21864 21865 21844 21907 21909
mulS 6 1
law 21911
subst 21862 19623 21844 21910 21912
intro 21913
gen 21914
mp 21847 21860 21915
gen 21916
mp 63 21842 21917
intro 21918
* 51 208
= 21920 208
imp 56 21921
all 21922
* 51 0
= 21924 0
ind 56
mul0 51
law 21927
mp 21925 21926 21928
* 51 6
= 21930 1
+ 55 51
+ 266 51
= 21933 1
+ 55 0
s 21935
+ 266 0
s 21937
= 21938 1
s 55
= 267 208
refl 21940
law 21942
subst 21941 55 1 1932 21943
= 21938 208
add0 55
law 21946
refl 21936
law 21948
subst 21945 21935 55 21947 21949
subst 21939 21940 208 21944 21950
addS 55 0
law 21952
subst 21934 21936 208 21951 21953
mulS 51 1
law 21955
subst 21931 21932 208 21954 21956
intro 21957
gen 21958
mp 21923 21929 21959
mp 57 21919 21960
intro 21961
= 15385 1
+ 21595 1
+ 3932 5
= 21965 1
= 21965 13
refl 21964
law 21968
subst 21967 21595 0 21599 21969
subst 21966 2 1 6135 21970
mulS 1 0
law 21972
subst 21963 21964 1 21971 21973
gen 21974
mp 54 21962 21975
intro 21976
* 0 208
= 21978 0
imp 49 21979
all 21980
* 0 0
= 21982 0
ind 49
mul0 0
law 21985
mp 21983 21984 21986
* 0 6
= 21988 1
+ 48 0
+ 6138 0
= 21991 1
add0 48
law 21993
subst 21992 48 0 1932 21994
mulS 0 1
law 21996
subst 21989 21990 0 21995 21997
intro 21998
gen 21999
mp 21981 21987 22000
mp 50 21977 22001
intro 22002
= 128 25
imp 22004 3972
= 143 8
imp 22006 4059
all 22007
spec 40 17 1932
spec 22008 5 22009
spec 22005 1 22010
= 150 1
= 7523 1
spec 14 5 17871
subst 22013 13 8 22014 1932
subst 22012 42 8 22015 7560
mp 36 22011 22016
intro 22017
gen 22018
gen 22019
gen 22020
mp 47 22003 22021
intro 22022
+ 17 208
= 22024 20605
imp 22025 37
imp 38 22026
all 22027
= 7064 3339
imp 22029 119
ind 38
subst 21563 3339 1 17878 1932
subst 1660 7064 1 22032 9243
intro 22033
mp 22030 22031 22034
= 20891 9
inj 25 8
law 22037
+ 127 6
= 22039 1
subst 22040 20605 9 20623 1932
= 1 22039
addS 17 1
law 22043
refl 22024
law 22045
subst 22042 22024 20891 22044 22046
subst 20894 22024 9 22041 22047
mp 22036 22038 22048
mp 36 1932 22049
intro 22050
intro 22051
gen 22052
mp 22028 22035 22053
gen 22054
gen 22055
mp 41 22023 22056
intro 22057
+ 127 18
= 22059 1
+ 2544 5
= 22061 1
+ 7969 1
+ 8853 1
= 22064 16050
spec 15293 17 15294
spec 22065 1 22066
= 22061 13
spec 7558 5 7559
refl 19
law 22070
subst 22068 18 7969 22069 22071
subst 22062 22063 31 22067 22072
= 1 22061
+ 2544 1
= 22075 16049
spec 10448 5 10449
spec 22076 1 22077
subst 22074 19 20 22078 22071
subst 22060 19 31 22073 22079
gen 22080
gen 22081
gen 22082
mp 35 22058 22083
intro 22084
+ 17 13
+ 150 17
= 1 22087
spec 10448 1 10449
spec 15292 5 22089
refl 26
law 22091
subst 22088 26 22086 22090 22092
= 22059 128
refl 20
law 22095
subst 22094 8 13 7991 22096
subst 22060 22086 26 22093 22097
subst 22062 20 26 22098 22078
gen 22099
gen 22100
gen 22101
mp 30 22085 22102
intro 22103
+ 18 208
+ 17 20605
= 22105 22106
imp 21 22107
all 22108
+ 8 0
+ 5 3339
= 22110 22111
ind 21
+ 18 0
= 22114 1
= 18 25
= 1 7064
refl 3339
law 22118
subst 22117 3339 1 17878 22119
subst 22116 1 3339 22120 3388
add0 8
law 22122
subst 22115 8 22111 22121 22123
mp 22112 22113 22124
+ 2544 6
= 22126 1
s 19
s 22061
= 22129 1
s 20
s 22059
= 22132 1
+ 17 9
+ 127 20618
= 22135 128
refl 22134
law 22137
subst 22136 9 20605 20626 22138
= 1 22135
addS 17 8
law 22141
subst 22140 22134 22131 22142 22138
subst 22133 22134 22106 22139 22143
= 22129 208
refl 22128
law 22146
subst 22145 19 20 1932 22147
subst 22130 22131 22106 22144 22148
addS 18 1
law 22150
subst 22127 22128 22106 22149 22151
intro 22152
gen 22153
mp 22109 22125 22154
gen 22155
gen 22156
mp 24 22104 22157
intro 22158
= 20605 17820
imp 14 22160
all 22161
= 3339 2
ind 14
subst 21561 1 2 9290 17878
mp 22163 22164 22165
s 13
= 1 17823
spec 11 1 1932
spec 10 5 22169
subst 22168 17820 22167 22170 17890
= 20618 208
refl 9
law 22173
subst 22172 8 13 1932 22174
subst 20619 22167 17820 22171 22175
subst 20855 9 17820 22176 20623
intro 22177
gen 22178
mp 22162 22166 22179
gen 22180
mp 16 22159 22181
intro 22182
+ 6 208
s 20605
= 22184 22185
imp 10 22186
all 22187
+ 208 0
= 22189 17875
ind 10
+ 6 0
= 22192 1
subst 20796 1 3339 22120 20818
add0 208
law 22195
subst 22193 208 17875 22194 22196
mp 22190 22191 22197
+ 183 6
= 22199 1
s 7
s 17826
= 22202 1
s 9
s 20618
= 22205 208
refl 22204
law 22207
subst 22206 9 20605 20626 22208
= 22202 208
refl 22201
law 22211
subst 22210 7 9 1932 22212
subst 22203 22204 22185 22209 22213
addS 6 1
law 22215
subst 22200 22201 22185 22214 22216
intro 22217
gen 22218
mp 22188 22198 22219
gen 22220
mp 12 22183 22221
intro 22222
+ 0 208
= 22224 208
imp 3 22225
all 22226
= 3329 0
ind 3
mp 22228 22229 3338
+ 0 6
= 22231 1
s 2
s 8794
= 22234 208
refl 22233
law 22236
subst 22235 2 1 1932 22237
addS 0 1
law 22239
subst 22232 22233 208 22238 22240
intro 22241
gen 22242
mp 22227 22230 22243
mp 4 22223 22244"
run_cmd FermatPrimeDvdPA.PeanisMeta.Checked.install ``target ``certificate `FermatPrimeDvdReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ FermatPrimeDvdPA.Peanis.Derives .pa [] target :=
  (FermatPrimeDvdPA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : FermatPrimeDvdPA.Peanis.Env) : FermatPrimeDvdPA.Peanis.Holds ρ target :=
  FermatPrimeDvdPA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ FermatPrimeDvdPA.Peanis.Derives .pa [] .bot := FermatPrimeDvdPA.Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = n0) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((n15 * n16) = n0) → False)) → False) → (((n15 = (Nat.succ 0)) → False) → (n15 = n0)))) → False)) → False) → (((∀ n15 : Nat, (((n0 * n15) = n2) → False)) → False) → (((∀ n15 : Nat, (((n0 * n15) = n3) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n1) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * n2)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n5) + n17) = (Nat.succ ((Nat.succ n1) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n1) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * n3)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n6) + n17) = (Nat.succ ((Nat.succ n1) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n1) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * n4)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n7) + n17) = (Nat.succ ((Nat.succ n1) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n8 = n1)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n8) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n8) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 + n10) = n5) → (((((n9 * n10) = 0) → (((n8 = 0) → (n10 = 0)) → False)) → False) → False)) → False) → (((((n11 + n12) = n6) → (((((n11 * n12) = 0) → (((n8 = 0) → (n12 = 0)) → False)) → False) → False)) → False) → (((((n13 + n14) = n7) → (((((n13 * n14) = 0) → (((n8 = 0) → (n14 = 0)) → False)) → False) → False)) → False) → ((((n9 + n11) + n13) = ((n10 + n12) + n14)) → ((∀ n15 : Nat, (((n0 * n15) = n4) → False)) → False))))))))))))))))))))))))))) :=
  FermatPrimeDvdPA.Peanis.export_negative verified FermatPrimeDvdPA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = n0)) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, ((n15 * n16) = n0)) → (((n15 = (Nat.succ 0)) → False) → (n15 = n0))))) → ((∃ n15 : Nat, ((n0 * n15) = n2)) → ((∃ n15 : Nat, ((n0 * n15) = n3)) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n1)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * n2)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * n2))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n5) + n17) = (Nat.succ ((Nat.succ n1) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n5)))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n1)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * n3)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * n3))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n6) + n17) = (Nat.succ ((Nat.succ n1) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n6)))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n1)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * n4)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * n4))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n7) + n17) = (Nat.succ ((Nat.succ n1) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n7)))))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n8 = n1)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n8) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n8) = n1))))) → ((((n9 + n10) = n5) ∧ (((n9 * n10) = 0) ∧ ((n8 = 0) → (n10 = 0)))) → ((((n11 + n12) = n6) ∧ (((n11 * n12) = 0) ∧ ((n8 = 0) → (n12 = 0)))) → ((((n13 + n14) = n7) ∧ (((n13 * n14) = 0) ∧ ((n8 = 0) → (n14 = 0)))) → ((((n9 + n11) + n13) = ((n10 + n12) + n14)) → (∃ n15 : Nat, ((n0 * n15) = n4)))))))))))))))))))))))))))) :=
  FermatPrimeDvdPA.Peanis.export_correct verified FermatPrimeDvdPA.Peanis.emptyEnv em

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
end FermatPrimeDvdReplay
