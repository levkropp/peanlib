import Lean.Util.CollectAxioms
import Mathlib.Computability.ContextFreeGrammar
import Replay
set_option linter.unusedVariables false
set_option linter.defProp false
set_option linter.auxLemma false
namespace Peanlib.ScopeListSum

abbrev NEx (P : Nat → Prop) := (∀ x, P x → False) → False
abbrev NPair (P Q : Prop) := (P → Q → False) → False
abbrev NLe (x y : Nat) := NEx (fun k => x+k=y)
abbrev NLt (x y : Nat) := NLe x.succ y
abbrev modulus (b i : Nat) := (i.succ*b).succ
abbrev Cell (a b i x : Nat) := NPair (NLt x (modulus b i)) (NEx fun q => a=q*modulus b i+x)
abbrev Table (a b n : Nat) (f : Nat → Nat) := ∀ i, NLt i n → Cell a b i (f i)
abbrev AppendLaw := ∀ a b n y : Nat, NEx fun c => NEx fun d => NPair (Cell c d n y)
    (∀ i x, NLt i n → Cell a b i x → Cell c d i x)

theorem nLeIff (x y : Nat) : NLe x y ↔ x≤y := by
  constructor
  · intro h
    exact Decidable.byContradiction (fun no => h (fun _ e => no (Nat.le.intro e)))
  · intro h no
    let ⟨k,e⟩ := Nat.le.dest h
    exact no k e

theorem nLtIff (x y : Nat) : NLt x y ↔ x<y := nLeIff _ _

theorem undo (x z : Nat) : x+z-x=z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih => exact (congrArg (fun a => a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)

theorem readSub {a b z : Nat} (h : a+z=b) : z=b-a := (undo a z).symm.trans (congrArg (fun w => w-a) h)

theorem smaller {m a b r s : Nat} (hlt : a < b) (h : r < m) : m*a+r < m*b+s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (m*a))
    (Nat.le_trans (Nat.mul_le_mul_left m hlt) (Nat.le_add_right _ _))

theorem splitUnique {m a b r s : Nat} (hr : r<m) (hs : s<m) (he : m*a+r=m*b+s) : a=b ∧ r=s := by
  have e : a=b := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he) (smaller h hs))
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he.symm) (smaller h hr))
  subst b
  exact ⟨rfl,(readSub he).trans (undo _ _)⟩

theorem cellUnique {a b i x y : Nat} (p : Cell a b i x) (q : Cell a b i y) : x=y := by
  apply Decidable.byContradiction
  intro ne
  apply p
  intro hx ex
  apply q
  intro hy ey
  apply ex
  intro u eu
  apply ey
  intro v ev
  have e : modulus b i*u+x=modulus b i*v+y := by
    rw [Nat.mul_comm (modulus b i) u,Nat.mul_comm (modulus b i) v]
    exact eu.symm.trans ev
  exact ne (splitUnique ((nLtIff _ _).mp hx) ((nLtIff _ _).mp hy) e).2

-- This is a double-negative existential, not a choice of a witness code.
-- The only extension primitive is the separately certified PA append law
-- bundled into the unconditional negative export of every scope target.
theorem tableExists (append : AppendLaw) (f : Nat → Nat) (n : Nat) :
    NEx fun a => NEx fun b => Table a b n f := by
  induction n with
  | zero =>
    intro no
    apply no 0
    intro no'
    apply no' 0
    intro i hi
    exact False.elim (Nat.not_lt_zero _ ((nLtIff _ _).mp hi))
  | succ n ih =>
    intro no
    apply ih
    intro a ax
    apply ax
    intro b old
    apply append a b n (f n)
    intro c cx
    apply cx
    intro d both
    apply both
    intro last keep
    apply no c
    intro no'
    apply no' d
    intro i hi
    by_cases e : i=n
    · exact e.symm ▸ last
    · have hi' : i<n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ((nLtIff _ _).mp hi)) e
      have live : NLt i n := (nLtIff _ _).mpr hi'
      exact keep i (f i) live (old i live)

def readNat : List Nat → Nat → Nat
  | [], _ => 0
  | x::_, 0 => x
  | _::l, i+1 => readNat l i

theorem readNatMem (l : List Nat) (i : Nat) (h : i<l.length) : readNat l i ∈ l := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih =>
    cases i with
    | zero => exact .head l
    | succ i => exact .tail a (ih i (Nat.lt_of_succ_lt_succ h))

def scan (l : List Nat) (v : Nat) : Nat → Nat
  | 0 => v
  | i+1 => scan l v i + readNat l i

theorem scanCons (a : Nat) (l : List Nat) (v i : Nat) : scan (a::l) v (i+1) = scan l (v+a) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun t => t+readNat l i) ih

def sumNat (l : List Nat) : Nat := l.foldr Nat.add 0

theorem scanEnd (l : List Nat) (v : Nat) : scan l v l.length = v+sumNat l := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih => exact (scanCons a l v l.length).trans ((ih (v+a)).trans (Nat.add_assoc v a (sumNat l)))

def constScan (a : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => constScan a i+a

theorem constScanEnd (a n : Nat) : constScan a n=sumNat (List.replicate n a) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (fun t => t+a) ih).trans (Nat.add_comm _ _)
end Peanlib.ScopeListSum



namespace Peanlib.CFGRewrite
open Peanlib.ScopeListSum
universe u v
abbrev Cert := ∀ p q i:Nat, NLt i (p+q)→(NLt i p→False)→NEx fun j=>NPair (NLt j q) (i=p+j)

def readOpt {α:Type u} : List α→Nat→Option α
  | [],_=>none
  | a::_,0=>some a
  | _::l,k+1=>readOpt l k

theorem appendLen {α:Type u} (a b:List α) : (a++b).length=a.length+b.length := by
  induction a with
  | nil=>exact (Nat.zero_add _).symm
  | cons x a ih=>exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem appendNil {α:Type u} (a:List α) : a++[]=a := by
  induction a with
  | nil=>rfl
  | cons x a ih=>exact congrArg (List.cons x) ih

theorem appendLeft {α:Type u} (a b:List α) (i:Nat) (h:i<a.length) : readOpt (a++b) i=readOpt a i := by
  induction a generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons x a ih=>cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h)

theorem appendRight {α:Type u} (a b:List α) (i:Nat) : readOpt (a++b) (a.length+i)=readOpt b i := by
  induction a with
  | nil=>exact congrArg (readOpt b) (Nat.zero_add i)
  | cons x a ih=>
    change readOpt (x::(a++b)) (a.length.succ+i)=readOpt b i
    rw [Nat.succ_add]
    exact ih

theorem extLen {α:Type u} (a b:List α) (h:a.length=b.length)
    (e:∀ i,i<a.length → readOpt a i=readOpt b i) : a=b := by
  induction a generalizing b with
  | nil=>cases b with | nil=>rfl | cons b bs=>cases h
  | cons a as ih=>
    cases b with
    | nil=>cases h
    | cons b bs=>
      have hd:a=b:=Option.some.inj (e 0 (Nat.zero_lt_succ _))
      have ht:as=bs:=ih bs (Nat.succ.inj h) (fun i hi=>e (i+1) (Nat.succ_lt_succ hi))
      exact congrArg₂ List.cons hd ht

theorem addSubCancelLeft (p j:Nat) : p+j-p=j := by
  induction p with
  | zero=>rw [Nat.zero_add,Nat.sub_zero]
  | succ p ih=>rw [Nat.succ_add,Nat.succ_sub_succ_eq_sub];exact ih

theorem appendSplitPA (c:Cert) (p q i:Nat) (h:i<p+q) :
    i<p ∨ (i=p+(i-p) ∧ i-p<q) := by
  by_cases hi:i<p
  · exact Or.inl hi
  · apply Or.inr
    apply Decidable.byContradiction
    intro no
    apply c p q i ((nLtIff _ _).mpr h) (fun h=>hi ((nLtIff _ _).mp h))
    intro j hj
    apply hj
    intro lt eq
    have e:i-p=j:=by rw [eq,addSubCancelLeft]
    exact no ⟨by rw [e];exact eq,e.symm ▸ ((nLtIff _ _).mp lt)⟩

theorem splitAtOne {α:Type u} (l:List α) (p q:Nat) (a:α)
    (hl:l.length=p+1+q) (hr:readOpt l p=some a) :
    ∃ pre post:List α,pre.length=p∧post.length=q∧l=pre++a::post := by
  induction l generalizing p with
  | nil=>cases p <;> cases hr
  | cons b l ih=>
    cases p with
    | zero=>
      have e:b=a:=Option.some.inj hr
      have hq:l.length=q:=by
        apply Nat.succ.inj
        exact hl.trans (Nat.succ_add 0 q |>.trans (congrArg Nat.succ (Nat.zero_add q)))
      exact ⟨[],l,rfl,hq,congrArg (fun x=>x::l) e⟩
    | succ p=>
      have hl':l.length=p+1+q:=by
        apply Nat.succ.inj
        exact hl.trans ((Nat.succ_add p 1 |>.symm ▸ rfl : p.succ+1=(p+1).succ) ▸ Nat.succ_add (p+1) q)
      obtain ⟨pre,post,hp,hq,e⟩:=ih p hl' hr
      exact ⟨b::pre,post,congrArg Nat.succ hp,hq,congrArg (List.cons b) e⟩

abbrev Layout {T:Type u} {N:Type v} (r:ContextFreeRule T N) (u v:List (Symbol T N)) (p q:Nat) :=
  u.length=p+1+q ∧ v.length=p+r.output.length+q ∧
  (∀ i,i<p → readOpt u i=readOpt v i) ∧
  readOpt u p=some (Symbol.nonterminal r.input) ∧
  (∀ j,j<r.output.length → readOpt v (p+j)=readOpt r.output j) ∧
  (∀ j,j<q → readOpt u (p+1+j)=readOpt v (p+r.output.length+j))

theorem layoutOfParts {T:Type u} {N:Type v} (r:ContextFreeRule T N) (p q:List (Symbol T N)) :
    Layout r (p++Symbol.nonterminal r.input::q) (p++(r.output++q)) p.length q.length := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact (appendLen _ _).trans ((congrArg (p.length+·) (Nat.one_add q.length).symm).trans (Nat.add_assoc p.length 1 q.length).symm)
  · exact (appendLen _ _).trans ((congrArg (p.length+·) (appendLen _ _)).trans (Nat.add_assoc _ _ _).symm)
  · intro i h
    exact (appendLeft _ _ _ h).trans (appendLeft _ _ _ h).symm
  · exact (congrArg (readOpt (p++Symbol.nonterminal r.input::q)) (Nat.add_zero p.length).symm).trans (appendRight p _ 0)
  · intro j hj
    exact (appendRight p _ j).trans (appendLeft _ _ j hj)
  · intro j hj
    rw [Nat.add_assoc,Nat.add_assoc]
    exact (appendRight p _ (1+j)).trans ((congrArg (readOpt (Symbol.nonterminal r.input::q)) (Nat.one_add j)).trans ((appendRight r.output q j).symm.trans (appendRight p _ (r.output.length+j)).symm))

theorem partsOfLayout (c:Cert) {T:Type u} {N:Type v} {r:ContextFreeRule T N}
    {l s:List (Symbol T N)} {p q:Nat} (h:Layout r l s p q) :
    ∃ a b:List (Symbol T N),l=a++Symbol.nonterminal r.input::b∧s=a++(r.output++b) := by
  obtain ⟨hl,hs,hpre,hmid,hout,hpost⟩:=h
  obtain ⟨a,b,ha,hb,he⟩:=splitAtOne l p q _ hl hmid
  subst l
  refine ⟨a,b,rfl,?_⟩
  apply extLen
  · rw [hs,appendLen,appendLen,ha,hb,Nat.add_assoc]
  · intro i hi
    have hi':i<p+(r.output.length+q):=by rw [←Nat.add_assoc,←hs];exact hi
    cases appendSplitPA c p (r.output.length+q) i hi' with
    | inl hp=>
      have ha':i<a.length:=ha.symm ▸ hp
      exact (hpre i hp).symm.trans ((appendLeft _ _ _ ha').trans (appendLeft _ _ _ ha').symm)
    | inr hp=>
      obtain ⟨ei,hk⟩:=hp
      let j:=i-p
      have ej:i=p+j:=ei
      cases appendSplitPA c r.output.length q j hk with
      | inl hj=>
        rw [ej]
        exact (hout j hj).trans ((ha ▸ appendRight a (r.output++b) j).trans (appendLeft _ _ j hj)).symm
      | inr hj=>
        obtain ⟨e2,hz⟩:=hj
        let z:=j-r.output.length
        have ex:i=p+r.output.length+z:=ej.trans ((congrArg (p+·) e2).trans (Nat.add_assoc _ _ _).symm)
        rw [ex]
        have readL:readOpt (a++Symbol.nonterminal r.input::b) (p+1+z)=readOpt b z:=by
          rw [←ha,Nat.add_assoc,appendRight,Nat.one_add];rfl
        have readR:readOpt (a++(r.output++b)) (p+r.output.length+z)=readOpt b z:=by
          rw [←ha,Nat.add_assoc,appendRight,appendRight]
        exact ((hpost z hz).symm.trans readL).trans readR.symm
end Peanlib.CFGRewrite

namespace Peanlib.CFGRewrite
universe u v
theorem appendAssoc {α:Type u} (a b c:List α) : (a++b)++c=a++(b++c) := by
  induction a with | nil=>rfl | cons x a ih=>exact congrArg (List.cons x) ih

theorem layoutOfRewrite {T:Type u} {N:Type v} {r:ContextFreeRule T N}
    {l s:List (Symbol T N)} (h:r.Rewrites l s) : ∃ p q:Nat,Layout r l s p q := by
  induction h with
  | head s=>exact ⟨0,s.length,layoutOfParts r [] s⟩
  | @cons x l s h ih=>
    obtain ⟨p,q,hl,hs,hpre,hmid,hout,hpost⟩:=ih
    refine ⟨p+1,q,?_,?_,?_,hmid,?_,?_⟩
    · change l.length+1=(p+1)+1+q
      rw [hl]
      exact (Nat.succ_add (p+1) q).symm
    · change s.length+1=(p+1)+r.output.length+q
      rw [hs,Nat.succ_add,Nat.succ_add]
    · intro i hi
      cases i with
      | zero=>rfl
      | succ i=>exact hpre i (Nat.lt_of_succ_lt_succ hi)
    · intro j hj
      rw [Nat.succ_add]
      exact hout j hj
    · intro j hj
      rw [Nat.succ_add,Nat.succ_add,Nat.succ_add,Nat.succ_add]
      have hh:=hpost j hj
      rw [Nat.succ_add] at hh
      exact hh

theorem existsPartsPA (c:Cert) {T:Type u} {N:Type v} {r:ContextFreeRule T N}
    {l s:List (Symbol T N)} (h:r.Rewrites l s) :
    ∃ p q:List (Symbol T N),l=p++[Symbol.nonterminal r.input]++q ∧ s=p++r.output++q := by
  obtain ⟨p,q,hl⟩:=layoutOfRewrite h
  obtain ⟨a,b,ha,hb⟩:=partsOfLayout c hl
  exact ⟨a,b,ha.trans (appendAssoc a [Symbol.nonterminal r.input] b).symm,hb.trans (appendAssoc a r.output b).symm⟩

theorem fromParts {T:Type u} {N:Type v} (r:ContextFreeRule T N)
    (a b:List (Symbol T N)) : r.Rewrites (a++[Symbol.nonterminal r.input]++b) (a++r.output++b) := by
  induction a with
  | nil=>exact ContextFreeRule.Rewrites.head b
  | cons x a ih=>exact ContextFreeRule.Rewrites.cons x ih

theorem rewritesIffPA (c:Cert) {T:Type u} {N:Type v} {r:ContextFreeRule T N}
    {l s:List (Symbol T N)} :
    r.Rewrites l s ↔ ∃ p q:List (Symbol T N),l=p++[Symbol.nonterminal r.input]++q ∧ s=p++r.output++q := by
  constructor
  · exact existsPartsPA c
  · rintro ⟨a,b,rfl,rfl⟩
    exact fromParts r a b

theorem memAppendRight {α:Type u} (a b:List α) {x:α} (h:x∈b) : x∈a++b := by
  induction a with
  | nil=>exact h
  | cons y a ih=>exact List.Mem.tail y ih

theorem inputMemPA (c:Cert) {T:Type u} {N:Type v} {r:ContextFreeRule T N}
    {l s:List (Symbol T N)} (h:r.Rewrites l s) : Symbol.nonterminal r.input∈l := by
  obtain ⟨a,b,rfl,_⟩:=existsPartsPA c h
  rw [appendAssoc]
  exact memAppendRight a _ (List.Mem.head b)

theorem appendLeftPA (c:Cert) {T:Type u} {N:Type v} {r:ContextFreeRule T N}
    {l s:List (Symbol T N)} (h:r.Rewrites l s) (p:List (Symbol T N)) :
    r.Rewrites (p++l) (p++s) := by
  obtain ⟨a,b,rfl,rfl⟩:=existsPartsPA c h
  rw [←appendAssoc p (a++[Symbol.nonterminal r.input]) b,←appendAssoc p a [Symbol.nonterminal r.input],←appendAssoc p (a++r.output) b,←appendAssoc p a r.output]
  exact fromParts r (p++a) b

theorem appendRightPA (c:Cert) {T:Type u} {N:Type v} {r:ContextFreeRule T N}
    {l s:List (Symbol T N)} (h:r.Rewrites l s) (p:List (Symbol T N)) :
    r.Rewrites (l++p) (s++p) := by
  obtain ⟨a,b,rfl,rfl⟩:=existsPartsPA c h
  rw [appendAssoc (a++[Symbol.nonterminal r.input]) b p,appendAssoc (a++r.output) b p]
  exact fromParts r a (b++p)
end Peanlib.CFGRewrite

namespace Peanlib.CFGRewrite
open Peanlib.ScopeListSum
universe u v
abbrev Comp := ∀ n i:Nat, NLt i n→NEx fun j=>i+j+1=n
abbrev RevCert := NPair Cert Comp

theorem splitCert (c:RevCert) : Cert := by
  intro p q i h no deny
  apply c
  intro split _
  exact split p q i h no deny

theorem compPA (c:RevCert) (n i:Nat) (h:i<n) : i+(n-(i+1))+1=n := by
  apply Decidable.byContradiction
  intro deny
  apply c
  intro _ rev
  apply rev n i ((nLtIff _ _).mpr h)
  intro j eq
  have e:(i+1)+j=n:=(Nat.add_right_comm i 1 j).trans eq
  have e':n-(i+1)=j:=(congrArg (fun z=> z-(i+1)) e).symm.trans (addSubCancelLeft (i+1) j)
  exact deny (e' ▸ eq)

theorem revAux {α:Type u} (l r t:List α) : l.reverseAux (r++t)=l.reverseAux r++t := by
  induction l generalizing r with
  | nil=>rfl
  | cons a l ih=>exact ih (a::r)

theorem revCons {α:Type u} (a:α) (l:List α) : (a::l).reverse=l.reverse++[a] :=
  revAux l [] [a]

theorem revAuxLen {α:Type u} (l r:List α) : (l.reverseAux r).length=l.length+r.length := by
  induction l generalizing r with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (ih (a::r)).trans (Nat.succ_add _ _).symm

theorem revLen {α:Type u} (l:List α) : l.reverse.length=l.length := revAuxLen l []

theorem revRead {α:Type u} (l:List α) (i j:Nat) (e:i+j+1=l.length) : readOpt l.reverse i=readOpt l j := by
  induction l generalizing i j with
  | nil=>exact False.elim (Nat.noConfusion e)
  | cons a l ih=>
    cases j with
    | zero=>
      have h:i=l.length:=Nat.succ.inj e
      rw [revCons,h,←revLen l]
      exact appendRight l.reverse [a] 0
    | succ j=>
      have h:i+j+1=l.length:=Nat.succ.inj e
      have hi:i<l.length:=Eq.mpr (congrArg (fun z=>i<z) h.symm) (Nat.succ_le_succ (Nat.le_add_right i j))
      have hr:i<l.reverse.length:=(revLen l).symm ▸ hi
      rw [revCons,appendLeft _ _ _ hr]
      exact ih i j h

theorem revAppend {α:Type u} (a b:List α) : (a++b).reverse=b.reverse++a.reverse := by
  induction a with
  | nil=>exact (appendNil _).symm
  | cons x a ih=>
    change (x::(a++b)).reverse=b.reverse++(x::a).reverse
    rw [revCons,ih,revCons,appendAssoc]

theorem reverseInvPA (c:RevCert) {α:Type u} (l:List α) : l.reverse.reverse=l := by
  have hl:l.reverse.reverse.length=l.length:=(revLen _).trans (revLen _)
  apply extLen _ _ hl
  intro i hi
  have h:i<l.length:=hl ▸ hi
  let j:=l.length-(i+1)
  have e:i+j+1=l.length:=compPA c _ _ h
  exact (revRead l.reverse i j (e.trans (revLen l).symm)).trans (revRead l j i ((congrArg (·+1) (Nat.add_comm j i)).trans e))

theorem ruleRevInvPA (c:RevCert) {T:Type u} {N:Type v} (r:ContextFreeRule T N) : r.reverse.reverse=r := by
  cases r with
  | mk a l=>exact congrArg (ContextFreeRule.mk a) (reverseInvPA c l)

theorem ruleRevInjPA (c:RevCert) {T:Type u} {N:Type v} : Function.Injective (ContextFreeRule.reverse : ContextFreeRule T N→ContextFreeRule T N) := by
  intro a b h
  exact (ruleRevInvPA c a).symm.trans ((congrArg ContextFreeRule.reverse h).trans (ruleRevInvPA c b))

theorem ruleRevSurjPA (c:RevCert) {T:Type u} {N:Type v} : Function.Surjective (ContextFreeRule.reverse : ContextFreeRule T N→ContextFreeRule T N) :=
  fun r=>⟨r.reverse,ruleRevInvPA c r⟩

theorem rewriteReversePA (c:RevCert) {T:Type u} {N:Type v} {r:ContextFreeRule T N}
    {l s:List (Symbol T N)} (h:r.Rewrites l s) : r.reverse.Rewrites l.reverse s.reverse := by
  obtain ⟨a,b,rfl,rfl⟩:=existsPartsPA (splitCert c) h
  rw [revAppend,revAppend,revAppend,revAppend,←appendAssoc,←appendAssoc]
  exact fromParts r.reverse b.reverse a.reverse

theorem rewriteReverseIffPA (c:RevCert) {T:Type u} {N:Type v} {r:ContextFreeRule T N}
    {l s:List (Symbol T N)} : r.reverse.Rewrites l.reverse s.reverse ↔ r.Rewrites l s := by
  constructor
  · intro h
    have he:=rewriteReversePA c h
    rw [ruleRevInvPA c,reverseInvPA c,reverseInvPA c] at he
    exact he
  · exact rewriteReversePA c

theorem rewriteReverseCommPA (c:RevCert) {T:Type u} {N:Type v} {r:ContextFreeRule T N}
    {l s:List (Symbol T N)} : r.reverse.Rewrites l s ↔ r.Rewrites l.reverse s.reverse := by
  have e:=rewriteReverseIffPA c (r:=r.reverse) (l:=l) (s:=s)
  rw [ruleRevInvPA c] at e
  exact e.symm
end Peanlib.CFGRewrite

open Peanlib.CFGRewrite
universe u v

namespace Peanlib.ScopeListSum
theorem scopeExact_cfg_f2c485a0af03b9c0 : ∀ {T:Type u} {N:Type v},∀ r:ContextFreeRule T N,r.reverse.reverse=r := by
  intro T N r
  exact ruleRevInvPA Replay.exportedNegative r

theorem scopeExact_cfg_7ec34ca80d03c8d4 : ∀ {T:Type u} {N:Type v},Function.Involutive (ContextFreeRule.reverse : ContextFreeRule T N → ContextFreeRule T N) := by
  intro T N
  exact ruleRevInvPA Replay.exportedNegative

theorem scopeExact_cfg_d8c22c641b01c39d : ∀ {T:Type u} {N:Type v},Function.Bijective (ContextFreeRule.reverse : ContextFreeRule T N → ContextFreeRule T N) := by
  intro T N
  exact ⟨ruleRevInjPA Replay.exportedNegative,ruleRevSurjPA Replay.exportedNegative⟩

theorem scopeExact_cfg_99cf6b2f0facc75a : ∀ {T:Type u} {N:Type v},Function.Injective (ContextFreeRule.reverse : ContextFreeRule T N → ContextFreeRule T N) := by
  intro T N
  exact ruleRevInjPA Replay.exportedNegative

theorem scopeExact_cfg_a2b2b501b51e9128 : ∀ {T:Type u} {N:Type v},Function.Surjective (ContextFreeRule.reverse : ContextFreeRule T N → ContextFreeRule T N) := by
  intro T N
  exact ruleRevSurjPA Replay.exportedNegative

theorem scopeExact_cfg_cfdf4ae564386716 : ∀ {T:Type u} {N:Type v} {r:ContextFreeRule T N} {l s:List (Symbol T N)},r.Rewrites l s → r.reverse.Rewrites l.reverse s.reverse := by
  intro T N r l s h
  exact rewriteReversePA Replay.exportedNegative h

theorem scopeExact_cfg_64eac9cd565ecfd3 : ∀ {T:Type u} {N:Type v} {r:ContextFreeRule T N} {l s:List (Symbol T N)},r.reverse.Rewrites l.reverse s.reverse ↔ r.Rewrites l s := by
  intro T N r l s
  exact rewriteReverseIffPA Replay.exportedNegative

theorem scopeExact_cfg_716ca7b399f8f0e2 : ∀ {T:Type u} {N:Type v} {r:ContextFreeRule T N} {l s:List (Symbol T N)},r.reverse.Rewrites l s ↔ r.Rewrites l.reverse s.reverse := by
  intro T N r l s
  exact rewriteReverseCommPA Replay.exportedNegative

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_cfg_f2c485a0af03b9c0
#print axioms Peanlib.ScopeListSum.scopeExact_cfg_7ec34ca80d03c8d4
#print axioms Peanlib.ScopeListSum.scopeExact_cfg_d8c22c641b01c39d
#print axioms Peanlib.ScopeListSum.scopeExact_cfg_99cf6b2f0facc75a
#print axioms Peanlib.ScopeListSum.scopeExact_cfg_a2b2b501b51e9128
#print axioms Peanlib.ScopeListSum.scopeExact_cfg_cfdf4ae564386716
#print axioms Peanlib.ScopeListSum.scopeExact_cfg_64eac9cd565ecfd3
#print axioms Peanlib.ScopeListSum.scopeExact_cfg_716ca7b399f8f0e2

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ContextFreeRule.reverse_reverse
  let proof := `Peanlib.ScopeListSum.scopeExact_cfg_f2c485a0af03b9c0
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_cfg_f2c485a0af03b9c0

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ContextFreeRule.reverse_involutive
  let proof := `Peanlib.ScopeListSum.scopeExact_cfg_7ec34ca80d03c8d4
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_cfg_7ec34ca80d03c8d4

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ContextFreeRule.reverse_bijective
  let proof := `Peanlib.ScopeListSum.scopeExact_cfg_d8c22c641b01c39d
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_cfg_d8c22c641b01c39d

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ContextFreeRule.reverse_injective
  let proof := `Peanlib.ScopeListSum.scopeExact_cfg_99cf6b2f0facc75a
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_cfg_99cf6b2f0facc75a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ContextFreeRule.reverse_surjective
  let proof := `Peanlib.ScopeListSum.scopeExact_cfg_a2b2b501b51e9128
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_cfg_a2b2b501b51e9128

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ContextFreeRule.Rewrites.reverse
  let proof := `Peanlib.ScopeListSum.scopeExact_cfg_cfdf4ae564386716
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_cfg_cfdf4ae564386716

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ContextFreeRule.rewrites_reverse
  let proof := `Peanlib.ScopeListSum.scopeExact_cfg_64eac9cd565ecfd3
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_cfg_64eac9cd565ecfd3

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `ContextFreeRule.rewrites_reverse_comm
  let proof := `Peanlib.ScopeListSum.scopeExact_cfg_716ca7b399f8f0e2
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_cfg_716ca7b399f8f0e2
