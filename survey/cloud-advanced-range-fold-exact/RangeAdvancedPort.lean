import RangeFoldPort
namespace Peanlib.CloudRangeAdvanced
open Peanlib.CloudNatCastMapPrime Peanlib.CloudGeomRange Peanlib.CloudIntervalFold Peanlib.Compare
universe u
private theorem sumPlus {A:Type u} [AddCommMonoid A] (f g:Nat→A) (n:Nat) :
    sumCF (fun i=>f i+g i) n=sumCF f n+sumCF g n := by
  refine propagate (fun k=>sumCF (fun i=>f i+g i) k=sumCF f k+sumCF g k) ?_ ?_ n
  · exact (zero_add _).symm
  · intro k ih
    rw [sumSucc,sumSucc f,sumSucc g,ih]
    calc
      _=f k+(g k+(sumCF f k+sumCF g k)) := add_assoc _ _ _
      _=f k+((g k+sumCF f k)+sumCF g k) := congrArg (f k+·) (add_assoc _ _ _).symm
      _=f k+((sumCF f k+g k)+sumCF g k) := congrArg (fun z=>f k+(z+sumCF g k)) (add_comm _ _)
      _=f k+(sumCF f k+(g k+sumCF g k)) := congrArg (f k+·) (add_assoc _ _ _)
      _=_ := (add_assoc _ _ _).symm
private theorem subStep {a b:Nat} (h:a≤b) : b+1-a=b-a+1 := by
  have e:a+(b-a+1)=b+1:=by rw [←Nat.add_assoc,addSub h]
  exact (readSub e).symm
theorem diagFlip {A:Type u} [AddCommMonoid A] (n:Nat) (f:Nat→Nat→A) :
    sumCF (fun m=>sumCF (fun k=>f k (m-k)) (m+1)) n =
    sumCF (fun m=>sumCF (f m) (n-m)) n := by
  refine propagate (fun k=>sumCF (fun m=>sumCF (fun i=>f i (m-i)) (m+1)) k=
    sumCF (fun m=>sumCF (f m) (k-m)) k) ?_ ?_ n
  · rfl
  · intro k ih
    rw [sumSucc (fun m=>sumCF (fun i=>f i (m-i)) (m+1)) k,sumSucc (fun m=>sumCF (f m) (k+1-m)) k]
    have e:=rangeCongr (fun m=>sumCF (f m) (k+1-m)) (fun m=>f m (k-m)+sumCF (f m) (k-m)) k (fun m hm=>by rw [subStep (Nat.le_of_lt hm),sumSucc])
    rw [e,sumPlus,ih]
    have h:k+1-k=1:= (readSub rfl).symm
    rw [h]
    change sumCF (fun i=>f i (k-i)) (k+1)+sumCF (fun m=>sumCF (f m) (k-m)) k =
      (f k 0+0)+(sumCF (fun m=>f m (k-m)) k+sumCF (fun m=>sumCF (f m) (k-m)) k)
    rw [sumSucc (fun i=>f i (k-i)) k,Nat.sub_self,add_zero,add_assoc]
@[instance_reducible] private def addCF {A:Type u} [CommMonoid A] : AddCommMonoid (Additive A) where
  add := fun a b=>(show A from a)*(show A from b)
  add_assoc := fun a b c=>mul_assoc (show A from a) (show A from b) (show A from c)
  zero := (1:A)
  zero_add := fun a=>one_mul (show A from a)
  add_zero := fun a=>mul_one (show A from a)
  nsmul := fun n a=>(show A from a)^n
  nsmul_zero := fun a=>pow_zero (show A from a)
  nsmul_succ := fun n a=>pow_succ (show A from a) n
  add_comm := fun a b=>mul_comm (show A from a) (show A from b)
theorem prodDiagFlip {A:Type u} [CommMonoid A] (n:Nat) (f:Nat→Nat→A) :
    prodCF (fun m=>prodCF (fun k=>f k (m-k)) (m+1)) n =
    prodCF (fun m=>prodCF (f m) (n-m)) n :=
  @diagFlip (Additive A) (addCF (A:=A)) n f
theorem sumIcoBot {A:Type u} [AddCommMonoid A] {a b:Nat} (h:a<b) (f:Nat→A) :
    sumIco f a b=f a+sumIco f (a+1) b := by
  have e:sumIco f a (a+1)=f a := by
    have hq:1=a+1-a:=readSub rfl
    unfold sumIco;rw [←hq];change f a+0=f a;rw [add_zero]
  have ee:=sumConsecutive f (Nat.le_succ a) (Nat.succ_le_of_lt h)
  rw [e] at ee
  exact ee.symm
theorem prodIcoBot {A:Type u} [CommMonoid A] {a b:Nat} (h:a<b) (f:Nat→A) :
    prodIco f a b=f a*prodIco f (a+1) b := @sumIcoBot (Additive A) (addCF (A:=A)) a b h f
private theorem icoCongr {A:Type u} [AddCommMonoid A] (f g:Nat→A) (a b:Nat) (h:∀ i, a≤i→i<b→f i=g i) :
    sumIco f a b=sumIco g a b := by
  rw [sumIcoRange,sumIcoRange]
  apply rangeCongr
  intro i hi
  have ha:a≤a+i:=Nat.le.intro rfl
  have hb:a+i<b := by
    have e: a+i<a+(b-a):=Nat.add_lt_add_left hi a
    by_cases hab:a≤b
    · rw [addSub hab] at e;exact e
    · rw [subZero (Nat.le_of_lt (Nat.lt_of_not_ge hab)),Nat.add_zero] at e
      exact False.elim (Nat.not_lt_of_ge ha e)
  exact h _ ha hb
private theorem icoPlus {A:Type u} [AddCommMonoid A] (f g:Nat→A) (a b:Nat) :
    sumIco (fun i=>f i+g i) a b=sumIco f a b+sumIco g a b := by
  rw [sumIcoRange,sumIcoRange,sumIcoRange,sumPlus]
private theorem emptyIco {A:Type u} [AddMonoid A] (f:Nat→A) {a b:Nat} (h:b≤a) : sumIco f a b=0 := by unfold sumIco;rw [subZero h];rfl
private theorem singleIco {A:Type u} [AddMonoid A] (f:Nat→A) (a:Nat) : sumIco f a (a+1)=f a := by
  have e:1=a+1-a:=readSub rfl
  unfold sumIco;rw [←e];change f a+0=f a;rw [add_zero]
theorem triangle {A:Type u} [AddCommMonoid A] (a b:Nat) (f:Nat→Nat→A) :
    sumIco (fun i=>sumIco (f i) i b) a b = sumIco (fun j=>sumIco (fun i=>f i j) a (j+1)) a b := by
  by_cases hab:a≤b
  · have e:∀ k:Nat,sumIco (fun i=>sumIco (f i) i (a+k)) a (a+k)=
      sumIco (fun j=>sumIco (fun i=>f i j) a (j+1)) a (a+k) := by
      refine propagate (fun k=>sumIco (fun i=>sumIco (f i) i (a+k)) a (a+k)=
        sumIco (fun j=>sumIco (fun i=>f i j) a (j+1)) a (a+k)) ?_ ?_
      · rw [Nat.add_zero,emptyIco _ (Nat.le_refl _),emptyIco _ (Nat.le_refl _)]
      · intro k ih
        rw [Nat.add_succ,sumIcoSucc (Nat.le.intro rfl),sumIcoSucc (Nat.le.intro rfl)]
        have q:=icoCongr (fun i=>sumIco (f i) i (a+k+1)) (fun i=>sumIco (f i) i (a+k)+f i (a+k)) a (a+k)
          (fun i _ hi=>sumIcoSucc (Nat.le_of_lt hi) (f i))
        rw [q,icoPlus,ih,singleIco,add_assoc,←sumIcoSucc (Nat.le.intro rfl)]
    have d:=e (b-a);rw [addSub hab] at d;exact d
  · rw [emptyIco _ (Nat.le_of_lt (Nat.lt_of_not_ge hab)),emptyIco _ (Nat.le_of_lt (Nat.lt_of_not_ge hab))]
theorem triangleStrict {A:Type u} [AddCommMonoid A] (a b:Nat) (f:Nat→Nat→A) :
    sumIco (fun i=>sumIco (f i) (i+1) b) a b = sumIco (fun j=>sumIco (fun i=>f i j) a j) a b := by
  by_cases hab:a≤b
  · have e:∀ k:Nat,sumIco (fun i=>sumIco (f i) (i+1) (a+k)) a (a+k)=
      sumIco (fun j=>sumIco (fun i=>f i j) a j) a (a+k) := by
      refine propagate (fun k=>sumIco (fun i=>sumIco (f i) (i+1) (a+k)) a (a+k)=
        sumIco (fun j=>sumIco (fun i=>f i j) a j) a (a+k)) ?_ ?_
      · rw [Nat.add_zero,emptyIco _ (Nat.le_refl _),emptyIco _ (Nat.le_refl _)]
      · intro k ih
        rw [Nat.add_succ,sumIcoSucc (Nat.le.intro rfl),sumIcoSucc (Nat.le.intro rfl)]
        have q:=icoCongr (fun i=>sumIco (f i) (i+1) (a+k+1)) (fun i=>sumIco (f i) (i+1) (a+k)+f i (a+k)) a (a+k)
          (fun i _ hi=>sumIcoSucc (Nat.succ_le_of_lt hi) (f i))
        rw [q,icoPlus,ih,emptyIco _ (Nat.le_refl _),add_zero]
    have d:=e (b-a);rw [addSub hab] at d;exact d
  · rw [emptyIco _ (Nat.le_of_lt (Nat.lt_of_not_ge hab)),emptyIco _ (Nat.le_of_lt (Nat.lt_of_not_ge hab))]
private theorem subDiffLE {a b t:Nat} (h:a≤b) : t-b≤t-a := by
  by_cases hb:b≤t
  · have e:=readSub ((Nat.add_assoc a (b-a) (t-b)).symm.trans
        ((congrArg (fun z=>z+(t-b)) (addSub h)).trans (addSub hb)))
    exact Nat.le.intro ((Nat.add_comm (t-b) (b-a)).trans e)
  · have e:=subZero (Nat.le_of_lt (Nat.lt_of_not_ge hb))
    rw [e];exact Nat.zero_le _
theorem icoReflect {A:Type u} [AddCommMonoid A] (f:Nat→A) (k:Nat) {m n:Nat} (hm:m≤n+1) :
    sumIco (fun i=>f (n-i)) k m=sumIco f (n+1-m) (n+1-k) := by
  by_cases hkm:k≤m
  · let t:=m-k
    let c:=n+1-m
    have e1:k+t=m:=addSub hkm
    have e2:m+c=n+1:=addSub hm
    have e3:t+c=n+1-k:=readSub ((Nat.add_assoc k t c).symm.trans ((congrArg (fun z=>z+c) e1).trans e2))
    have e4:(n+1-k)-c=t:= (readSub ((Nat.add_comm c t).trans e3)).symm
    rw [sumIcoRange,sumIcoRange]
    change sumCF (fun i=>f (n-(k+i))) t=sumCF (fun i=>f (c+i)) ((n+1-k)-c)
    rw [e4,←sumReflect (fun i=>f (n-(k+i))) t]
    apply rangeCongr
    intro i hi
    apply congrArg f
    have e5:i+(t-1-i)=t-1:=addSub (Nat.le_sub_one_of_lt hi)
    have e6:1+(t-1)=t:=addSub (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le i)) (Nat.succ_le_of_lt hi))
    have e7:k+(t-1-i)+(c+i)+1=n+1 := by
      calc
        _=k+((t-1-i)+(c+i))+1 := congrArg (·+1) (Nat.add_assoc k (t-1-i) (c+i))
        _=k+((t-1-i)+(i+c))+1 := congrArg (fun z=>k+((t-1-i)+z)+1) (Nat.add_comm c i)
        _=k+(((t-1-i)+i)+c)+1 := congrArg (fun z=>k+z+1) (Nat.add_assoc (t-1-i) i c).symm
        _=k+((i+(t-1-i))+c)+1 := congrArg (fun z=>k+(z+c)+1) (Nat.add_comm (t-1-i) i)
        _=k+((t-1)+c)+1 := congrArg (fun z=>k+(z+c)+1) e5
        _=k+(((t-1)+c)+1) := Nat.add_assoc k _ 1
        _=k+((t-1)+(c+1)) := congrArg (k+·) (Nat.add_assoc (t-1) c 1)
        _=k+((t-1)+(1+c)) := congrArg (fun z=>k+((t-1)+z)) (Nat.add_comm c 1)
        _=k+(((t-1)+1)+c) := congrArg (k+·) (Nat.add_assoc (t-1) 1 c).symm
        _=k+((1+(t-1))+c) := congrArg (fun z=>k+(z+c)) (Nat.add_comm (t-1) 1)
        _=k+(t+c) := congrArg (fun z=>k+(z+c)) e6
        _=n+1 := (Nat.add_assoc k t c).symm.trans ((congrArg (fun z=>z+c) e1).trans e2)
    have e8:k+(t-1-i)+(c+i)=n:=Nat.succ.inj e7
    exact (readSub e8).symm
  · have ge:m≤k:=Nat.le_of_lt (Nat.lt_of_not_ge hkm)
    rw [emptyIco _ ge,emptyIco _ (subDiffLE ge)]
theorem prodIcoReflect {A:Type u} [CommMonoid A] (f:Nat→A) (k:Nat) {m n:Nat} (hm:m≤n+1) :
    prodIco (fun i=>f (n-i)) k m=prodIco f (n+1-m) (n+1-k) :=
  @icoReflect (Additive A) (addCF (A:=A)) f k m n hm
private theorem loopAppend (n:Nat) (l t:List Nat) :
    List.range.loop n (l++t)=List.range.loop n l++t := by
  refine propagate (fun k=>∀ l t:List Nat,List.range.loop k (l++t)=List.range.loop k l++t) ?_ ?_ n l t
  · intro l t;rfl
  · intro k ih l t;exact ih (k::l) t
private theorem rangeSucc (n:Nat) : List.range (n+1)=List.range n++[n] := loopAppend n [] [n]
private theorem rangeAppend (s a b:Nat) :
    List.range' s (a+b)=List.range' s a++List.range' (s+a) b := by
  refine propagate (fun k=>∀ s:Nat,List.range' s (k+b)=List.range' s k++List.range' (s+k) b) ?_ ?_ a s
  · intro s;rw [Nat.zero_add,Nat.add_zero];rfl
  · intro k ih s
    rw [Nat.succ_add]
    change s::List.range' (s+1) (k+b)=s::(List.range' (s+1) k++List.range' (s+(k+1)) b)
    rw [ih,Nat.add_assoc s 1 k,Nat.add_comm 1 k]
private theorem filterAppend (f:Nat→Bool) (l t:List Nat) : (l++t).filter f=l.filter f++t.filter f := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (match f a with | true=>a::(l++t).filter f | false=>(l++t).filter f)=(match f a with | true=>a::l.filter f | false=>l.filter f)++t.filter f
    rw [ih]
    cases f a <;> rfl
private theorem filterRange (n m:Nat) :
    (List.range m).filter (fun i=>decide (n≤i))=List.range' n (m-n) := by
  refine propagate (fun k=>(List.range k).filter (fun i=>decide (n≤i))=List.range' n (k-n)) ?_ ?_ m
  · rw [Nat.zero_sub];rfl
  · intro k ih
    rw [rangeSucc,filterAppend,ih]
    by_cases h:n≤k
    · have e:decide (n≤k)=true:=decide_eq_true h
      have len:k+1-n=(k-n)+1:=subStep h
      rw [len,rangeAppend,addSub h]
      have fe:([k]:List Nat).filter (fun i=>decide (n≤i))=[k] := by
        change (match decide (n≤k) with | true=>[k] | false=>[])= [k]
        rw [e]
      rw [fe];rfl
    · have e:decide (n≤k)=false:=decide_eq_false h
      have h1:k<n:=Nat.lt_of_not_ge h
      rw [subZero (Nat.le_of_lt h1),subZero (Nat.succ_le_of_lt h1)]
      change (match decide (n≤k) with | true=>[k] | false=>[])=[]
      rw [e]
section Filter
variable {A:Type u} [g:AddCommGroup A]
local instance (priority:=4000) filterSub : Sub A := g.toAddGroup.toSubNegMonoid.toSub
theorem filteredSum {f:Nat→A} {n m:Nat} (h:n≤m) :
    sumCF f m-sumCF f n=sumList f ((List.range m).filter (fun i=>decide (n≤i))) := by
  rw [filterRange]
  exact (sumIcoEqSub f h).symm
end Filter
section ProdFilter
variable {A:Type u} [g:CommGroup A]
local instance (priority:=4000) filterOne : One A := g.toGroup.toDivInvMonoid.toMonoid.toMulOneClass.toOne
local instance (priority:=4000) filterDiv : Div A := g.toGroup.toDivInvMonoid.toDiv
theorem filteredProd {f:Nat→A} {n m:Nat} (h:n≤m) :
    prodCF f m/prodCF f n=(((List.range m).filter (fun i=>decide (n≤i))).map f).foldr (·*·) 1 := by
  rw [filterRange]
  exact (prodIcoEqDiv f h).symm
end ProdFilter
section Ring
open Peanlib.CloudGroupPower
variable {R:Type u} [g:Ring R]
local instance (priority:=4000) cleanNeg : Neg R := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanSub : Sub R := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toSub
local instance (priority:=3000) cleanSubNegZero : SubNegZeroMonoid R where
  toSubNegMonoid := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid
  neg_zero := by
    let ag := g.toAddGroupWithOne.toAddGroup
    let z := ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero.zero
    exact (ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.add_zero (ag.toSubNegMonoid.toNeg.neg z)).symm.trans (ag.neg_add_cancel z)
private theorem cancelSub (a b c:R) : a-c-(b-c)=a-b := by
  rw [sub_eq_add_neg,sub_eq_add_neg,sub_eq_add_neg,neg_add_rev,neg_neg,add_assoc,←add_assoc (-c),neg_add_cancel,zero_add]
  exact (sub_eq_add_neg _ _).symm
theorem geomIcoMul (x:R) {m n:Nat} (h:m≤n) :
    sumIco (fun i=>x^i) m n*(x-1)=x^n-x^m := by
  rw [sumIcoEqSub _ h,sub_mul,geomMul,geomMul]
  exact cancelSub _ _ _
theorem geomIcoNeg (x:R) {m n:Nat} (h:m≤n) :
    sumIco (fun i=>x^i) m n*(1-x)=x^m-x^n := by
  rw [sumIcoEqSub _ h,sub_mul,geomMulNeg,geomMulNeg]
  rw [sub_eq_add_neg,sub_eq_add_neg,sub_eq_add_neg,neg_add_rev,neg_neg,add_assoc]
  calc
    _=1+(-x^n+(x^m+(-1))) := rfl
    _=1+((x^m+(-x^n))+(-1)) := by rw [←add_assoc (-x^n) (x^m),add_comm (-x^n) (x^m)]
    _=x^m+(-x^n) := by rw [←add_assoc,add_comm (1:R),add_assoc,add_neg_cancel,add_zero]
    _=x^m-x^n := (sub_eq_add_neg _ _).symm
private theorem sumMulRight (f:Nat→R) (a:R) (n:Nat) :
    sumCF (fun i=>f i*a) n=sumCF f n*a := by
  refine propagate (fun k=>sumCF (fun i=>f i*a) k=sumCF f k*a) ?_ ?_ n
  · exact (zero_mul _).symm
  · intro k ih;rw [sumSucc,sumSucc,ih,add_mul]
private theorem expDiff {i m n:Nat} (hi:i<m) (hm:m≤n) : (m-1-i)+(n-m)=n-1-i := by
  have e1:=addSub (Nat.le_sub_one_of_lt hi)
  have e2:=addSub (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le i)) (Nat.succ_le_of_lt hi))
  have e3:(i+1)+(m-1-i)=m := by
    rw [Nat.add_assoc,Nat.add_comm 1 (m-1-i),←Nat.add_assoc,e1,Nat.add_comm, e2]
  have e4:(i+1)+((m-1-i)+(n-m))=n := by rw [←Nat.add_assoc,e3,addSub hm]
  have e5:(i+1)+ (n-1-i)=n := by
    have hi':i<n:=Nat.lt_of_lt_of_le hi hm
    have a:=addSub (Nat.le_sub_one_of_lt hi')
    have b:=addSub (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le i)) (Nat.succ_le_of_lt hi'))
    rw [Nat.add_assoc,Nat.add_comm 1 (n-1-i),←Nat.add_assoc,a,Nat.add_comm,b]
  exact (readSub e4).trans (readSub e5).symm
private theorem prefixSplit (x y:R) {m n:Nat} (h:m≤n) :
    sumCF (fun i=>x^i*y^(n-1-i)) m=sumCF (fun i=>x^i*y^(m-1-i)) m*y^(n-m) := by
  rw [←sumMulRight]
  apply rangeCongr
  intro i hi;rw [mul_assoc,←addPower,expDiff hi h]
theorem mulGeomIco {x y:R} (hc:Commute x y) {m n:Nat} (h:m≤n) :
    (x-y)*sumIco (fun i=>x^i*y^(n-1-i)) m n=x^n-x^m*y^(n-m) := by
  rw [sumIcoEqSub _ h,mul_sub,mulGeom2 hc,prefixSplit x y h,←mul_assoc,mulGeom2 hc,sub_mul,←addPower,addSub h]
  exact cancelSub _ _ _
theorem geomIco2Mul {x y:R} (hc:Commute x y) {m n:Nat} (h:m≤n) :
    sumIco (fun i=>x^i*y^(n-1-i)) m n*(x-y)=x^n-y^(n-m)*x^m := by
  have e:Commute (x-y) y := by change (x-y)*y=y*(x-y);rw [sub_mul,mul_sub,show x*y=y*x from hc]
  rw [sumIcoEqSub _ h,sub_mul,geom2Mul hc,prefixSplit x y h,mul_assoc,
    show y^(n-m)*(x-y)=(x-y)*y^(n-m) from (commuteRight e (n-m)).symm,←mul_assoc,geom2Mul hc,
    sub_mul,←addPower,addSub h,show y^(n-m)*x^m=x^m*y^(n-m) from (commuteBoth hc m (n-m)).symm]
  exact cancelSub _ _ _
end Ring
theorem commMulGeomIco {R:Type u} [CommRing R] (x y:R) {m n:Nat} (h:m≤n) :
    (x-y)*sumIco (fun i=>x^i*y^(n-1-i)) m n=x^n-x^m*y^(n-m) :=
  mulGeomIco (show Commute x y from mul_comm _ _) h
theorem powerGeomSym {R:Type u} [CommRing R] {x:R} {m n:Nat} :
    (x^m-1)*sumCF (fun i=>x^i) n=(x^n-1)*sumCF (fun i=>x^i) m := by
  rw [←geomMul x m,←geomMul x n]
  calc
    _=sumCF (fun i=>x^i) m*((x-1)*sumCF (fun i=>x^i) n) := mul_assoc _ _ _
    _=sumCF (fun i=>x^i) m*(sumCF (fun i=>x^i) n*(x-1)) := congrArg (_*·) (mul_comm _ _)
    _=(sumCF (fun i=>x^i) m*sumCF (fun i=>x^i) n)*(x-1) := (mul_assoc _ _ _).symm
    _=(sumCF (fun i=>x^i) n*sumCF (fun i=>x^i) m)*(x-1) := congrArg (·*(x-1)) (mul_comm _ _)
    _=sumCF (fun i=>x^i) n*(sumCF (fun i=>x^i) m*(x-1)) := mul_assoc _ _ _
    _=_ := by rw [mul_comm (sumCF (fun i=>x^i) m),←mul_assoc]
section Ordered
variable {R:Type u} [CommSemiring R] [PartialOrder R] [AddLeftReflectLE R]
  [AddLeftMono R] [ExistsAddOfLE R] [Sub R] [OrderedSub R]
private theorem subEq {a b z:R} (h:z+b=a) : a-b=z := by
  apply le_antisymm
  · exact (tsub_le_iff_right).mpr (h.symm ▸ le_refl (z+b))
  · have t: a≤(a-b)+b := (tsub_le_iff_right).mp (le_refl (a-b))
    have hz:z+b≤(a-b)+b:=le_trans (show z+b≤a from h ▸ le_refl _) t
    have hz':b+z≤b+(a-b):=by rw [add_comm b z,add_comm b (a-b)];exact hz
    exact (add_le_add_iff_left b).mp hz' 
theorem geomGe {x y:R} (h:y≤x) (n:Nat) :
    sumCF (fun i=>x^i*y^(n-1-i)) n*(x-y)=x^n-y^n := by
  obtain ⟨z,hz⟩:=ExistsAddOfLE.exists_add_of_le h
  have e:z+y=x:=(add_comm z y).trans hz.symm
  have u:x-y=z:=subEq e
  have t:=commGeom2MulAdd z y n
  rw [e] at t
  rw [u]
  exact (subEq t).symm
theorem geomLe {x y:R} (h:x≤y) (n:Nat) :
    sumCF (fun i=>x^i*y^(n-1-i)) n*(y-x)=y^n-x^n := by
  rw [commGeom2Comm x y]
  exact geomGe h n
theorem geomOneGe {x:R} (h:1≤x) (n:Nat) : sumCF (fun i=>x^i) n*(x-1)=x^n-1 := by
  have t:=geomGe h n
  rw [geomWithOne,Peanlib.CloudGroupPower.onePower] at t
  exact t
theorem geomOneLe {x:R} (h:x≤1) (n:Nat) : sumCF (fun i=>x^i) n*(1-x)=1-x^n := by
  have t:=geomLe h n
  rw [geomWithOne,Peanlib.CloudGroupPower.onePower] at t
  exact t
end Ordered
end Peanlib.CloudRangeAdvanced
#print axioms Peanlib.CloudRangeAdvanced.diagFlip
#print axioms Peanlib.CloudRangeAdvanced.prodDiagFlip
#print axioms Peanlib.CloudRangeAdvanced.sumIcoBot
#print axioms Peanlib.CloudRangeAdvanced.prodIcoBot
#print axioms Peanlib.CloudRangeAdvanced.triangle
#print axioms Peanlib.CloudRangeAdvanced.triangleStrict

#print axioms Peanlib.CloudRangeAdvanced.geomIcoMul
#print axioms Peanlib.CloudRangeAdvanced.geomIcoNeg
#print axioms Peanlib.CloudRangeAdvanced.mulGeomIco
#print axioms Peanlib.CloudRangeAdvanced.geomIco2Mul
#print axioms Peanlib.CloudRangeAdvanced.commMulGeomIco
#print axioms Peanlib.CloudRangeAdvanced.powerGeomSym

#print axioms Peanlib.CloudRangeAdvanced.icoReflect
#print axioms Peanlib.CloudRangeAdvanced.prodIcoReflect

#print axioms Peanlib.CloudRangeAdvanced.geomGe
#print axioms Peanlib.CloudRangeAdvanced.geomLe
#print axioms Peanlib.CloudRangeAdvanced.geomOneGe
#print axioms Peanlib.CloudRangeAdvanced.geomOneLe

#print axioms Peanlib.CloudRangeAdvanced.filteredSum
#print axioms Peanlib.CloudRangeAdvanced.filteredProd
