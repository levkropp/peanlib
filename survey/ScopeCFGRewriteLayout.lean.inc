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
