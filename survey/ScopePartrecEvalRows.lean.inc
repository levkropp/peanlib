namespace Peanlib.PartrecEval
open Nat.Partrec.Code
structure Row where
  spent:Nat
  code:Nat
  input:Nat
  out:Nat

def mkRow (d:Nat) (c:Code) (n x:Nat) : Row := ⟨d,encodeCode c,n,x⟩
abbrev tagA (p:Nat) := 2*(2*p)+4
abbrev tagB (p:Nat) := 2*(2*p+1)+4
abbrev tagC (p:Nat) := 2*(2*p)+1+4
abbrev tagD (p:Nat) := 2*(2*p+1)+1+4

inductive RuleN (Seen:Row→Prop) : Row→Prop
  | zero {d n}: RuleN Seen ⟨d,0,n,0⟩
  | succ {d n}: RuleN Seen ⟨d,1,n,n+1⟩
  | left {d a b}: RuleN Seen ⟨d,2,Nat.pair a b,a⟩
  | right {d a b}: RuleN Seen ⟨d,3,Nat.pair a b,b⟩
  | pair {d a b n y z}: Seen ⟨d,a,n,y⟩→Seen ⟨d,b,n,z⟩→RuleN Seen ⟨d,tagA (Nat.pair a b),n,Nat.pair y z⟩
  | comp {d a b n y x}: Seen ⟨d,b,n,y⟩→Seen ⟨d,a,y,x⟩→RuleN Seen ⟨d,tagB (Nat.pair a b),n,x⟩
  | prec0 {d a b u x}: Seen ⟨d,a,u,x⟩→RuleN Seen ⟨d,tagC (Nat.pair a b),Nat.pair u 0,x⟩
  | precS {d a b u m y x}: Seen ⟨d+1,tagC (Nat.pair a b),Nat.pair u m,y⟩→
      Seen ⟨d,b,Nat.pair u (Nat.pair m y),x⟩→RuleN Seen ⟨d,tagC (Nat.pair a b),Nat.pair u (m+1),x⟩
  | find0 {d a u m}: Seen ⟨d,a,Nat.pair u m,0⟩→RuleN Seen ⟨d,tagD a,Nat.pair u m,m⟩
  | findS {d a u m y x}: Seen ⟨d,a,Nat.pair u m,y⟩→y≠0→Seen ⟨d+1,tagD a,Nat.pair u (m+1),x⟩→
      RuleN Seen ⟨d,tagD a,Nat.pair u m,x⟩

theorem RuleN.mapSeen {P Q:Row→Prop} (map:∀ r,P r→Q r) {r:Row} (h:RuleN P r) : RuleN Q r := by
  cases h with
  | zero=>exact .zero
  | succ=>exact .succ
  | left=>exact .left
  | right=>exact .right
  | pair f g=>exact .pair (map _ f) (map _ g)
  | comp g f=>exact .comp (map _ g) (map _ f)
  | prec0 f=>exact .prec0 (map _ f)
  | precS f g=>exact .precS (map _ f) (map _ g)
  | find0 f=>exact .find0 (map _ f)
  | findS f h g=>exact .findS (map _ f) h (map _ g)

inductive WT (K:Nat) : List Row→Prop
  | nil : WT K []
  | snoc {l:List Row} {r:Row} : WT K l → (r.input+r.spent<K) → RuleN (fun x=>x∈l) r→WT K (l++[r])

theorem appendNil (l:List Row) : l++[]=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons a) ih

theorem appendAssoc (l r t:List Row) : (l++r)++t=l++(r++t) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons a) ih

theorem lengthAppend (l r:List Row) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem WT.append {K:Nat} {l r:List Row} (a:WT K l) (b:WT K r) : WT K (l++r) := by
  induction b with
  | nil=>exact (appendNil l).symm ▸ a
  | @snoc t row ht hg rule ih=>
    rw [←appendAssoc]
    exact .snoc ih hg (rule.mapSeen (fun x h=>List.mem_append_right l h))

theorem lastMem (l:List Row) (r:Row) : r∈l++[r] := List.mem_append_right l (List.Mem.head [])
theorem guardFrom {K k n d:Nat} (hn:n≤k) (he:k+1+d=K) : n+d<K :=
  he ▸ Nat.add_lt_add_right (Nat.lt_succ_of_le hn) d
theorem shiftFuel {K k d:Nat} (he:k+1+d=K) : k+(d+1)=K :=
  (Nat.add_succ k d).trans ((Nat.succ_add k d).symm.trans he)

theorem traceFromExec {f:Nat} {c:Code} {n x:Nat} (h:Exec f c n x) :
    ∀ K d:Nat, f+d=K→∃ l:List Row,WT K (l++[mkRow d c n x]) := by
  induction h with
  | @zero k n hn=>
    intro K d he
    exact ⟨[],WT.snoc .nil (guardFrom hn he) .zero⟩
  | @succ k n hn=>
    intro K d he
    exact ⟨[],WT.snoc .nil (guardFrom hn he) .succ⟩
  | @left k n a b hn p=>
    intro K d he
    exact ⟨[],WT.snoc .nil (guardFrom hn he) (p ▸ RuleN.left)⟩
  | @right k n a b hn p=>
    intro K d he
    exact ⟨[],WT.snoc .nil (guardFrom hn he) (p ▸ RuleN.right)⟩
  | @pair k n a b y z hn f g hf hg=>
    intro K d he
    obtain ⟨l,hl⟩:=hf K d he
    obtain ⟨r,hr⟩:=hg K d he
    refine ⟨(l++[mkRow d a n y])++(r++[mkRow d b n z]),WT.snoc (hl.append hr) (guardFrom hn he) ?_⟩
    exact .pair (List.mem_append_left _ (lastMem _ _)) (List.mem_append_right _ (lastMem _ _))
  | @comp k n a b y x hn g f hg hf=>
    intro K d he
    obtain ⟨l,hl⟩:=hg K d he
    obtain ⟨r,hr⟩:=hf K d he
    refine ⟨(l++[mkRow d b n y])++(r++[mkRow d a y x]),WT.snoc (hl.append hr) (guardFrom hn he) ?_⟩
    exact .comp (List.mem_append_left _ (lastMem _ _)) (List.mem_append_right _ (lastMem _ _))
  | @prec0 k n a b u x hn p f hf=>
    intro K d he
    obtain ⟨l,hl⟩:=hf K d he
    refine ⟨l++[mkRow d a u x],WT.snoc hl (guardFrom hn he) ?_⟩
    exact p ▸ RuleN.prec0 (lastMem _ _)
  | @precS k n a b u m y x hn p prev next hp hg=>
    intro K d he
    obtain ⟨l,hl⟩:=hp K (d+1) (shiftFuel he)
    obtain ⟨r,hr⟩:=hg K d he
    refine ⟨(l++[mkRow (d+1) (.prec a b) (Nat.pair u m) y])++(r++[mkRow d b (Nat.pair u (Nat.pair m y)) x]),WT.snoc (hl.append hr) (guardFrom hn he) ?_⟩
    exact p ▸ RuleN.precS (List.mem_append_left _ (lastMem _ _)) (List.mem_append_right _ (lastMem _ _))
  | @find0 k n a u m hn p f hf=>
    intro K d he
    obtain ⟨l,hl⟩:=hf K d he
    refine ⟨l++[mkRow d a n 0],WT.snoc hl (guardFrom hn he) ?_⟩
    have e:mkRow d a n 0=⟨d,encodeCode a,Nat.pair u m,0⟩ := congrArg (fun z=>mkRow d a z 0) p.symm
    have seen:⟨d,encodeCode a,Nat.pair u m,0⟩∈l++[mkRow d a n 0] :=
      Eq.mp (congrArg (fun rr=>rr∈l++[mkRow d a n 0]) e) (lastMem l (mkRow d a n 0))
    exact Eq.mp (congrArg (fun nn=>RuleN (fun rr=>rr∈l++[mkRow d a n 0]) ⟨d,tagD (encodeCode a),nn,m⟩) p) (RuleN.find0 seen)
  | @findS k n a u m y x hn p f hy g hf hg=>
    intro K d he
    obtain ⟨l,hl⟩:=hf K d he
    obtain ⟨r,hr⟩:=hg K (d+1) (shiftFuel he)
    refine ⟨(l++[mkRow d a n y])++(r++[mkRow (d+1) (.rfind' a) (Nat.pair u (m+1)) x]),WT.snoc (hl.append hr) (guardFrom hn he) ?_⟩
    have e:mkRow d a n y=⟨d,encodeCode a,Nat.pair u m,y⟩ := congrArg (fun z=>mkRow d a z y) p.symm
    let rows:=(l++[mkRow d a n y])++(r++[mkRow (d+1) (.rfind' a) (Nat.pair u (m+1)) x])
    have seen:⟨d,encodeCode a,Nat.pair u m,y⟩∈rows :=
      Eq.mp (congrArg (fun rr=>rr∈rows) e) (List.mem_append_left _ (lastMem l (mkRow d a n y)))
    have seen2:mkRow (d+1) (.rfind' a) (Nat.pair u (m+1)) x∈rows := List.mem_append_right _ (lastMem _ _)
    exact Eq.mp (congrArg (fun nn=>RuleN (fun rr=>rr∈rows) ⟨d,tagD (encodeCode a),nn,x⟩) p) (RuleN.findS seen hy seen2)
def Earlier (l:List Row) (i:Nat) (r:Row) : Prop :=
  ∃ j:Nat,j<i ∧ ∃ hj:j<l.length,l[j]'hj=r

theorem indexOfMem {r:Row} {l:List Row} (h:r∈l) : ∃ i:Nat,∃ hi:i<l.length,l[i]'hi=r := by
  induction h with
  | head t=>exact ⟨0,Nat.succ_pos _,rfl⟩
  | tail x h ih=>
    obtain ⟨i,hi,e⟩:=ih
    exact ⟨i+1,Nat.succ_lt_succ hi,e⟩

theorem lenAppendBound (l t:List Row) {i:Nat} (hi:i<l.length) : i<(l++t).length := by
  rw [lengthAppend]
  exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)

theorem readAppendLeft (l t:List Row) (i:Nat) (hi:i<l.length) :
    (l++t)[i]'(lenAppendBound l t hi)=l[i]'hi := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem readSnocEnd (l:List Row) (r:Row) (h:l.length<(l++[r]).length) :
    (l++[r])[l.length]'h=r := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    exact ih (Nat.lt_of_succ_lt_succ h)

theorem earlierAppend (l t:List Row) (i:Nat) (r:Row) (h:Earlier l i r) :
    Earlier (l++t) i r := by
  obtain ⟨j,hj,hl,e⟩:=h
  exact ⟨j,hj,lenAppendBound l t hl,(readAppendLeft l t j hl).trans e⟩

theorem WT.info {K:Nat} {l:List Row} (wt:WT K l) (i:Nat) (hi:i<l.length) :
    (l[i]'hi).input + (l[i]'hi).spent<K ∧ RuleN (Earlier l i) (l[i]'hi) := by
  induction wt generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | @snoc l r old bound rule ih=>
    by_cases e:i<l.length
    · have eq:(l++[r])[i]'hi=l[i]'e:=readAppendLeft l [r] i e
      rw [eq]
      have oldInfo:=ih i e
      exact ⟨oldInfo.1,oldInfo.2.mapSeen (earlierAppend l [r] i)⟩
    · have leq:i<l.length+1 := by rw [lengthAppend] at hi; exact hi
      have ie:i=l.length:=Nat.le_antisymm (Nat.le_of_lt_succ leq) (Nat.le_of_not_gt e)
      subst i
      rw [readSnocEnd l r hi]
      refine ⟨bound,rule.mapSeen ?_⟩
      intro row mem
      obtain ⟨j,jl,eq⟩:=indexOfMem mem
      exact ⟨j,jl,lenAppendBound l [r] jl,(readAppendLeft l [r] j jl).trans eq⟩
end Peanlib.PartrecEval
