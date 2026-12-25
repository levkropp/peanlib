namespace Peanlib.ScopeListSum

abbrev SumScaleTwoLaw := ∀ a b c d n x y : Nat,
   Cell a b 0 0 → Cell c d 0 0 → Cell a b n x → Cell c d n y →
   Joint2 (fun x d=>d+x) (fun y d=>2*d+y) a b c d n → y=2*x

theorem sumScaleTwoValue (app : AppendLaw) (claim : SumScaleTwoLaw) (l : List Nat) :
    sumNat (l.map (2*·))=2*sumNat l := by
  apply Decidable.byContradiction
  intro bad
  let r := l.map (2*·)
  let f := foldScan (fun x d=>d+x) l.reverse 0
  let g := foldScan (fun y d=>d+y) r.reverse 0
  let δ := readNat l.reverse
  apply withTwoTables app l.length f g
  intro a b c d tf tg
  have rg : ∀ i, i<l.length → g (i+1)=2*(δ i)+g i := by
    intro i hi
    have live : i<l.reverse.length := (reverseLen l).symm ▸ hi
    have hd : readNat r.reverse i=2*(δ i) := by
      change readNat (l.map (2*·)).reverse i=2*δ i
      rw [reverseMap]
      exact readMap (2*·) l.reverse i live
    exact congrArg (fun x=>x+g i) hd
  have step := joint2Law (F:=fun x d=>d+x) (G:=fun y d=>2*d+y) (δ:=δ) tf tg (fun _ _=>rfl) rg
  have p := claim a b c d l.length (f l.length) (g l.length) (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step
  have ef : f l.length=sumNat l := revScanEnd (fun x d=>d+x) l 0
  have eg : g l.length=sumNat r := (congrArg g (mapLen (2*·) l).symm).trans (revScanEnd (fun x d=>d+x) r 0)
  exact bad (eg.symm.trans (p.trans (congrArg (2*·) ef)))

def bitWeights (l : List Nat) : List Nat := l.map (fun i=>Nat.pow 2 i)

theorem bitWeightShift (l : List Nat) :
    bitWeights (l.map (·+1))=(bitWeights l).map (2*·) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    exact congrArg₂ List.cons (Nat.mul_comm (Nat.pow 2 x) 2) ih

theorem binaryWeightsHorner (app : AppendLaw) (scale : SumScaleTwoLaw) (n : Nat) :
    sumNat (bitWeights (cleanBitIndices n))=hornerNat 2 (cleanDigits 2 n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases nz : n=0
    · cases nz
      rw [bitIndicesZeroClean,cleanDigitsZero]
      rfl
    · let q := n/2
      have ihq := ih q (digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero nz))
      have bstep := bitIndicesStepClean n nz
      have dstep := cleanDigitsStepEq (b:=2) (n:=n) (Nat.le_refl 2) (Nat.pos_of_ne_zero nz)
      change cleanBitIndices n=Bool.casesOn (cleanLand 1 n !=0) ((cleanBitIndices q).map (·+1))
        (0::(cleanBitIndices q).map (·+1)) at bstep
      have wshift := bitWeightShift (cleanBitIndices q)
      have scaleValue := sumScaleTwoValue app scale (bitWeights (cleanBitIndices q))
      by_cases z : n%2=0
      · rw [cleanLandEven n z] at bstep
        have bstep' : cleanBitIndices n=(cleanBitIndices q).map (·+1) := bstep
        rw [bstep',dstep,z,wshift]
        change sumNat ((bitWeights (cleanBitIndices q)).map (2*·))=0+2*hornerNat 2 (cleanDigits 2 q)
        exact scaleValue.trans ((congrArg (2*·) ihq).trans (Nat.zero_add _).symm)
      · have one : n%2=1 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.mod_lt n (Nat.zero_lt_succ 1))) (Nat.pos_of_ne_zero z)
        rw [cleanLandOdd n one] at bstep
        have bstep' : cleanBitIndices n=0::(cleanBitIndices q).map (·+1) := bstep
        rw [bstep',dstep,one]
        change 1+sumNat (bitWeights ((cleanBitIndices q).map (·+1)))=1+2*hornerNat 2 (cleanDigits 2 q)
        rw [wshift]
        exact congrArg (1+·) (scaleValue.trans (congrArg (2*·) ihq))

end Peanlib.ScopeListSum
