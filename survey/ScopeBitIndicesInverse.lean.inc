namespace Peanlib.ScopeListSum

abbrev SumScaleLaw := ∀ a b c d n m x y : Nat,
   Cell a b 0 0 → Cell c d 0 0 → Cell a b n x → Cell c d n y →
   Joint2 (fun x d=>d+x) (fun y d=>m*d+y) a b c d n → y=m*x

theorem sumScaleValue (app : AppendLaw) (claim : SumScaleLaw) (m : Nat) (l : List Nat) :
    sumNat (l.map (m*·))=m*sumNat l := by
  apply Decidable.byContradiction
  intro bad
  let r := l.map (m*·)
  let f := foldScan (fun x d=>d+x) l.reverse 0
  let g := foldScan (fun y d=>d+y) r.reverse 0
  let δ := readNat l.reverse
  apply withTwoTables app l.length f g
  intro a b c d tf tg
  have rg : ∀ i, i<l.length → g (i+1)=m*(δ i)+g i := by
    intro i hi
    have live : i<l.reverse.length := (reverseLen l).symm ▸ hi
    have hd : readNat r.reverse i=m*(δ i) := by
      change readNat (l.map (m*·)).reverse i=m*δ i
      rw [reverseMap]
      exact readMap (m*·) l.reverse i live
    exact congrArg (fun x=>x+g i) hd
  have step := joint2Law (F:=fun x d=>d+x) (G:=fun y d=>m*d+y) (δ:=δ) tf tg (fun _ _=>rfl) rg
  have p := claim a b c d l.length m (f l.length) (g l.length) (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step
  have ef : f l.length=sumNat l := revScanEnd (fun x d=>d+x) l 0
  have eg : g l.length=sumNat r := (congrArg g (mapLen (m*·) l).symm).trans (revScanEnd (fun x d=>d+x) r 0)
  exact bad (eg.symm.trans (p.trans (congrArg (m*·) ef)))

abbrev BinaryPowerAddLaw := ∀ k m x y z : Nat, BitPowerGraph k x → BitPowerGraph m y →
    BitPowerGraph (k+m) z → z=x*y
abbrev BinaryWeightFactorLaw := ∀ x y : Nat, x+(x*2)*y=x*(2*y+1)

theorem binaryPowAddValue (app : AppendLaw) (claim : BinaryPowerAddLaw) (k m : Nat) :
    Nat.pow 2 (k+m)=Nat.pow 2 k*Nat.pow 2 m :=
  claim k m _ _ _ (bitPowerGraph app k) (bitPowerGraph app m) (bitPowerGraph app (k+m))

theorem weightMapAdd (app : AppendLaw) (claim : BinaryPowerAddLaw) (l : List Nat) (k : Nat) :
    bitWeights (l.map (·+k))=(bitWeights l).map (Nat.pow 2 k*·) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    exact congrArg₂ List.cons ((binaryPowAddValue app claim x k).trans (Nat.mul_comm _ _)) ih

theorem weightShiftSum (app : AppendLaw) (scale : SumScaleLaw) (powerAdd : BinaryPowerAddLaw) (l : List Nat) (k : Nat) :
    sumNat (bitWeights (l.map (·+k)))=Nat.pow 2 k*sumNat (bitWeights l) := by
  exact (congrArg sumNat (weightMapAdd app powerAdd l k)).trans (sumScaleValue app scale (Nat.pow 2 k) (bitWeights l))

theorem mapSubOrigin (k : Nat) (l : List Nat) {x : Nat} (h : x∈l.map (·-k)) :
    ∃ y,y∈l ∧ x=y-k := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    cases h with
    | head => exact ⟨a,List.Mem.head _,rfl⟩
    | tail _ h =>
      obtain ⟨y,hm,e⟩ := ih h
      exact ⟨y,List.Mem.tail a hm,e⟩

theorem subLtOfLtClean {k a b : Nat} (ka : k≤a) (ab : a<b) : a-k<b-k := by
  have kb := Nat.le_trans ka (Nat.le_of_lt ab)
  apply Nat.lt_of_not_ge
  intro h
  have hh := Nat.add_le_add_left h k
  exact Nat.not_le_of_gt ab (Eq.mp (congrArg₂ Nat.le (addSub kb) (addSub ka)) hh)

theorem pairwiseSubClean (k : Nat) (l : List Nat) (h : l.Pairwise (fun a b : Nat=>a<b))
    (hk : ∀ x∈l,k≤x) : (l.map (·-k)).Pairwise (fun a b : Nat=>a<b) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a l head tail ih =>
    constructor
    · intro y hy
      obtain ⟨x,hx,e⟩ := mapSubOrigin k l hy
      exact Eq.mpr (congrArg (Nat.lt (a-k)) e) (subLtOfLtClean (hk a (List.Mem.head _)) (head x hx))
    · exact ih (fun x hx=>hk x (List.Mem.tail a hx))

theorem mapSubAddClean (k : Nat) (l : List Nat) (hk : ∀ x∈l,k≤x) :
    (l.map (·-k)).map (·+k)=l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact congrArg₂ List.cons ((Nat.add_comm _ _).trans (addSub (hk a (List.Mem.head _)))) (ih (fun x hx=>hk x (List.Mem.tail a hx)))

theorem mapSuccThenAdd (l : List Nat) (a : Nat) : (l.map (·+1)).map (·+a)=l.map (·+(a+1)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    exact congrArg₂ List.cons ((Nat.add_assoc x 1 a).trans (congrArg (x+·) (Nat.add_comm 1 a))) ih

theorem getIndexMemNat {l : List Nat} {x : Nat} (h:x∈l) : ∃ i : Fin l.length, l.get i=x := by
  induction h with
  | head l => exact ⟨⟨0,Nat.zero_lt_succ _⟩,rfl⟩
  | tail y h ih =>
    obtain ⟨i,e⟩ := ih
    exact ⟨⟨i.val+1,Nat.succ_lt_succ i.isLt⟩,e⟩

theorem pairwiseFromGetLt (l : List Nat)
    (h : ∀ i j : Fin l.length, i.val<j.val → l.get i<l.get j) :
    l.Pairwise (fun a b : Nat=>a<b) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    constructor
    · intro y hy
      obtain ⟨j,e⟩ := getIndexMemNat hy
      have res := h ⟨0,Nat.zero_lt_succ _⟩ ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩ (Nat.zero_lt_succ _)
      exact Eq.mp (congrArg (Nat.lt a) e) res
    · exact ih (fun i j hij=>h ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩ (Nat.succ_lt_succ hij))

theorem bitIndicesInverseValue (app : AppendLaw) (trace : MulPowerTraceLaw) (evenLaw : BitEvenLaw) (oddLaw : BitOddLaw)
    (scale : SumScaleLaw) (powerAdd : BinaryPowerAddLaw) (factor : BinaryWeightFactorLaw)
    (l : List Nat) (hl : l.Pairwise (fun a b : Nat=>a<b)) : cleanBitIndices (sumNat (bitWeights l))=l := by
  have aux : ∀ k, ∀ l : List Nat, l.length=k → l.Pairwise (fun a b : Nat=>a<b) → cleanBitIndices (sumNat (bitWeights l))=l := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro l len hl
      cases l with
      | nil => exact bitIndicesZeroClean
      | cons a l =>
        cases hl with
        | cons head tail =>
          let s := a+1
          let r := l.map (·-s)
          have hsub : ∀ x∈l,s≤x := fun x hx=>head x hx
          have hrange : r.map (·+s)=l := mapSubAddClean s l hsub
          have sortedR := pairwiseSubClean s l tail hsub
          have lenR : r.length=l.length := mapLen _ _
          have lr : r.length<k := Eq.mp (congrArg (Nat.lt r.length) len) (Eq.mpr (congrArg (fun z=>z<l.length+1) lenR) (Nat.lt_succ_self l.length))
          have ihR := ih r.length lr r rfl sortedR
          let v := sumNat (bitWeights r)
          have wtail : sumNat (bitWeights l)=Nat.pow 2 s*v := (congrArg (fun t=>sumNat (bitWeights t)) hrange).symm.trans (weightShiftSum app scale powerAdd r s)
          have ww : sumNat (bitWeights (a::l))=Nat.pow 2 a*(2*v+1) := by
            change Nat.pow 2 a+sumNat (bitWeights l)=Nat.pow 2 a*(2*v+1)
            rw [wtail]
            exact factor (Nat.pow 2 a) v
          have shift := bitPowerShiftValue app trace evenLaw a (2*v+1)
          have odd := bitOddValue oddLaw v
          have rshift : (0::(cleanBitIndices v).map (·+1)).map (·+a)=a::l := by
            change (0+a)::((cleanBitIndices v).map (·+1)).map (·+a)=a::l
            rw [ihR]
            exact congrArg₂ List.cons (Nat.zero_add a) ((mapSuccThenAdd r a).trans hrange)
          exact (congrArg cleanBitIndices ww).trans (shift.trans ((congrArg (List.map (·+a)) odd).trans rshift))
  exact aux l.length l rfl hl

end Peanlib.ScopeListSum
