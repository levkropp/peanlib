import SiegelGraph
namespace Peanlib.SiegelEquiv
open Peanlib.SiegelNative Peanlib.SiegelGraph Matrix Finset
attribute [local instance] Matrix.seminormedAddCommGroup
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

def decodedMatrix (pa pb qa qb m n : Nat) : Matrix (Fin m) (Fin n) Int :=
  fun i j => (read pa pb (i.val*n+j.val):Int) - (read qa qb (i.val*n+j.val):Int)
def decodedVector (a b c d n : Nat) : Fin n→Int := fun j => (read a b j.val:Int) - (read c d j.val:Int)

theorem decodedMatrixBound {pa pb qa qb m n H : Nat} (h : MatrixBound pa pb qa qb m n H) :
    ∀ i j, (decodedMatrix pa pb qa qb m n i j).natAbs ≤ H := by
  intro i j
  let p := read pa pb (i.val*n+j.val)
  let q := read qa qb (i.val*n+j.val)
  have h' := (gapIff _ _).mp (h i.val j.val p q ((ltIff _ _).mpr i.isLt) ((ltIff _ _).mpr j.isLt) (readCell ..) (readCell ..)).1
  change ((p:Int) - (q:Int)).natAbs ≤ H
  omega

theorem digitReadBound {a b n B i : Nat} (h : DigitBound a b n B) (hi : i<n) : read a b i ≤ B := by
  have g := (ltIff _ _).mp (h i (read a b i) ((ltIff _ _).mpr hi) (readCell ..))
  omega

theorem termDiff (pa pb qa qb n i a b c d B j : Nat) (h1 : read a b j ≤ B) (h2 : read c d j ≤ B) :
    (term pa pb qa qb n i a b B j : Int) - (term pa pb qa qb n i c d B j : Int) =
      ((read pa pb (i*n+j):Int) - (read qa qb (i*n+j):Int))*((read a b j:Int)-(read c d j:Int)) := by
  unfold term
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  ring

theorem rowDifference {pa pb qa qb m n B a b c d : Nat}
    (h1 : DigitBound a b n B) (h2 : DigitBound c d n B) (i : Fin m) :
    ((∑ j ∈ Finset.range n, term pa pb qa qb n i.val a b B j : Nat):Int) -
    ((∑ j ∈ Finset.range n, term pa pb qa qb n i.val c d B j : Nat):Int) =
    (decodedMatrix pa pb qa qb m n).mulVec (decodedVector a b c d n) i := by
  change _ = ∑ j : Fin n, decodedMatrix pa pb qa qb m n i j * decodedVector a b c d n j
  push_cast
  rw [← Finset.sum_sub_distrib]
  let f := fun j : Nat => ((read pa pb (i.val*n+j):Int)-(read qa qb (i.val*n+j):Int))*((read a b j:Int)-(read c d j:Int))
  calc
    _ = ∑ j ∈ Finset.range n, f j := by
      apply Finset.sum_congr rfl
      intro j hj
      exact termDiff pa pb qa qb n i.val a b c d B j (digitReadBound h1 (Finset.mem_range.mp hj)) (digitReadBound h2 (Finset.mem_range.mp hj))
    _ = _ := (Fin.sum_univ_eq_sum_range f n).symm

theorem collisionNative {pa pb qa qb m n B : Nat} (h : CollidingVectors pa pb qa qb m n B) :
    ∃ t : Fin n→Int, t ≠ 0 ∧ (decodedMatrix pa pb qa qb m n).mulVec t = 0 ∧ ∀ j, (t j).natAbs ≤ B := by
  obtain ⟨a,b,c,d,h1,h2,hd,hr⟩ := h
  let t := decodedVector a b c d n
  refine ⟨t,?_,?_,?_⟩
  · intro ht
    obtain ⟨i,x,y,hi,hx,hy,hne⟩ := hd
    have eq := congrFun ht ⟨i,(ltIff _ _).mp hi⟩
    change (read a b i:Int)-(read c d i:Int)=0 at eq
    have e1 := cellRead hx
    have e2 := cellRead hy
    omega
  · funext i
    obtain ⟨z,hx,hy⟩ := hr i.val ((ltIff _ _).mpr i.isLt)
    have q := (rowValue hx).symm.trans (rowValue hy)
    have e := rowDifference (pa:=pa) (pb:=pb) (qa:=qa) (qb:=qb) h1 h2 i
    rw [q,sub_self] at e
    exact e.symm
  · intro j
    have l := digitReadBound h1 j.isLt
    have r := digitReadBound h2 j.isLt
    change ((read a b j.val:Int)-(read c d j.val:Int)).natAbs ≤ B
    omega

-- Every native signed vector is represented by its nonnegative positive and
-- negative coordinates, which have the SAME bound B.
def coordPlus {n : Nat} (t : Fin n→Int) (j : Nat) : Nat := if h : j<n then (t ⟨j,h⟩).toNat else 0
def coordMinus {n : Nat} (t : Fin n→Int) (j : Nat) : Nat := if h : j<n then (-t ⟨j,h⟩).toNat else 0

theorem vectorTables (append : AppendLaw) {n B : Nat} (t : Fin n→Int) (hB : ∀ j, (t j).natAbs ≤ B) :
    ∃ a b c d, DigitBound a b n B ∧ DigitBound c d n B ∧ decodedVector a b c d n = t := by
  obtain ⟨a,b,ha⟩ := tableExists append (coordPlus t) n
  obtain ⟨c,d,hc⟩ := tableExists append (coordMinus t) n
  have pat : ∀ i (hi : i<n), read a b i = (t ⟨i,hi⟩).toNat := by
    intro i hi
    exact (cellRead (ha i ((ltIff _ _).mpr hi))).symm.trans (dif_pos hi)
  have nat : ∀ i (hi : i<n), read c d i = (-t ⟨i,hi⟩).toNat := by
    intro i hi
    exact (cellRead (hc i ((ltIff _ _).mpr hi))).symm.trans (dif_pos hi)
  refine ⟨a,b,c,d,?_,?_,?_⟩
  · intro i x hi hx
    have h := (ltIff _ _).mp hi
    have ex := (cellRead hx).trans (pat i h)
    have e := Int.toNat_add_toNat_neg_eq_natAbs (t ⟨i,h⟩)
    have q := hB ⟨i,h⟩
    exact (ltIff _ _).mpr (by omega)
  · intro i x hi hx
    have h := (ltIff _ _).mp hi
    have ex := (cellRead hx).trans (nat i h)
    have e := Int.toNat_add_toNat_neg_eq_natAbs (t ⟨i,h⟩)
    have q := hB ⟨i,h⟩
    exact (ltIff _ _).mpr (by omega)
  · funext j
    change (read a b j.val:Int)-(read c d j.val:Int)=t j
    rw [pat j.val j.isLt,nat j.val j.isLt]
    exact Int.toNat_sub_toNat_neg _

theorem nativeCollision (append : AppendLaw) {pa pb qa qb m n B : Nat} (t : Fin n→Int) (hne : t≠0)
    (hz : (decodedMatrix pa pb qa qb m n).mulVec t=0) (hB : ∀ j, (t j).natAbs ≤ B) :
    CollidingVectors pa pb qa qb m n B := by
  classical
  obtain ⟨a,b,c,d,h1,h2,ht⟩ := vectorTables append t hB
  refine ⟨a,b,c,d,h1,h2,?_,?_⟩
  · have he : ∃ i : Fin n, t i ≠ 0 := by
      by_contra h
      apply hne; funext i; exact not_not.mp (fun g=>h ⟨i,g⟩)
    obtain ⟨i,hi⟩ := he
    have neq : read a b i.val ≠ read c d i.val := by
      intro e
      apply hi
      rw [← ht]
      change (read a b i.val:Int)-(read c d i.val:Int)=0
      rw [e,sub_self]
    exact ⟨i.val,read a b i.val,read c d i.val,(ltIff _ _).mpr i.isLt,readCell ..,readCell ..,neq⟩
  · intro i hi
    let i' : Fin m := ⟨i,(ltIff _ _).mp hi⟩
    have eq := rowDifference (m:=m) (pa:=pa) (pb:=pb) (qa:=qa) (qb:=qb) h1 h2 i'
    rw [ht] at eq
    have hz' := congrFun hz i'
    change (decodedMatrix pa pb qa qb m n).mulVec t i'=0 at hz'
    rw [hz'] at eq
    change ((∑ j ∈ Finset.range n, term pa pb qa qb n i a b B j : Nat):Int) - ((∑ j ∈ Finset.range n, term pa pb qa qb n i c d B j : Nat):Int) = 0 at eq
    have same : (∑ j ∈ Finset.range n, term pa pb qa qb n i a b B j) = (∑ j ∈ Finset.range n, term pa pb qa qb n i c d B j) := by omega
    refine ⟨_,rowRealize append pa pb qa qb n i a b B n,?_⟩
    rw [same]
    exact rowRealize append pa pb qa qb n i c d B n

-- The exact arbitrary positive-exponent root is constructed independently of
-- the Siegel theorem, through the least natural number with power above T.
theorem integerRoot (d T : Nat) (hd : 0<d) : ∃ B : Nat, B^d ≤ T ∧ T < (B+1)^d := by
  have hex : ∃ k : Nat, T < k^d := by
    refine ⟨T+1,lt_of_lt_of_le (Nat.lt_succ_self T) ?_⟩
    have h1 : 1 ≤ T+1 := by omega
    have hp := Nat.pow_le_pow_right h1 (show 1≤d by omega)
    simpa using hp
  let k := Nat.find hex
  have hk : T < k^d := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h
    rw [h,zero_pow (Nat.ne_of_gt hd)] at hk
    omega
  let B := k-1
  have heq : k=B+1 := by omega
  refine ⟨B,?_ ,heq ▸ hk⟩
  have notlt : ¬ T<B^d := by
    intro h
    have q := Nat.find_min' hex h
    change k ≤ B at q
    omega
  omega

theorem rootContains {B d T x : Nat} (hd : 0<d) (hhi : T < (B+1)^d) (hx : x^d≤T) : x≤B := by
  by_contra hn
  have h := Nat.pow_le_pow_left (show B+1≤x by omega) d
  omega

-- Full native integer statement implies the literal whole PA-coded theorem,
-- without using its pigeonhole proof or the original Mathlib theorem.
theorem nativeToGraph (append : AppendLaw) (h : NativeBound) : FullTarget := by
  intro pa pb qa qb m n H hm hn hH hM
  have hm' := (ltIff _ _).mp hm
  have hn' := (ltIff _ _).mp hn
  have hH' := (gapIff _ _).mp hH
  let d := n-m
  let T := (n*H)^m
  have hd : 0<d := by dsimp [d]; omega
  obtain ⟨B,hlo,hhi⟩ := integerRoot d T hd
  let A := decodedMatrix pa pb qa qb m n
  obtain ⟨t,ht,hz,hb⟩ := h m n H hm' hn' hH' A (decodedMatrixBound hM)
  have hb' : ∀ j, (t j).natAbs ≤ B := fun j=>rootContains hd hhi (hb j)
  refine ⟨d,T,B,(ltIff _ _).mpr hd,by dsimp [d]; omega,powerRealize append ..,?_,nativeCollision append t ht hz hb'⟩
  exact ⟨B^d,(B+1)^d,powerRealize append ..,powerRealize append ..,(gapIff _ _).mpr hlo,(ltIff _ _).mpr hhi⟩

-- Flatten all m*n entries of the arbitrary full signed matrix; the original
-- dimensions and every original entry are reconstructed by Euclidean division.
def matrixEntry {m n : Nat} (A : Matrix (Fin m) (Fin n) Int) (k : Nat) : Int :=
  if hi : k/n<m then if hj : k%n<n then A ⟨k/n,hi⟩ ⟨k%n,hj⟩ else 0 else 0

theorem matrixEntryAt {m n : Nat} (A : Matrix (Fin m) (Fin n) Int) (i : Fin m) (j : Fin n) :
    matrixEntry A (i.val*n+j.val)=A i j := by
  have hn : 0<n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hq : (i.val*n+j.val)/n=i.val := by
    rw [Nat.mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hr : (i.val*n+j.val)%n=j.val := by
    rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  unfold matrixEntry
  simp only [hq,hr,dif_pos i.isLt,dif_pos j.isLt]

theorem matrixTables (append : AppendLaw) {m n H : Nat} (A : Matrix (Fin m) (Fin n) Int) (hA : ∀ i j, (A i j).natAbs ≤ H) :
    ∃ pa pb qa qb, MatrixBound pa pb qa qb m n H ∧ decodedMatrix pa pb qa qb m n = A := by
  obtain ⟨pa,pb,hp⟩ := tableExists append (fun k => (matrixEntry A k).toNat) (m*n)
  obtain ⟨qa,qb,hq⟩ := tableExists append (fun k => (-matrixEntry A k).toNat) (m*n)
  have live (i : Fin m) (j : Fin n) : LtG (i.val*n+j.val) (m*n) := (ltIff _ _).mpr (by
    have hi := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hi
    have hj := j.isLt
    omega)
  have posAt (i : Fin m) (j : Fin n) : read pa pb (i.val*n+j.val) = (A i j).toNat := by
    rw [← matrixEntryAt A i j]
    exact (cellRead (hp _ (live i j))).symm
  have negAt (i : Fin m) (j : Fin n) : read qa qb (i.val*n+j.val) = (-A i j).toNat := by
    rw [← matrixEntryAt A i j]
    exact (cellRead (hq _ (live i j))).symm
  refine ⟨pa,pb,qa,qb,?_,?_⟩
  · intro i j p q hi hj ep eq
    let i' : Fin m := ⟨i,(ltIff _ _).mp hi⟩
    let j' : Fin n := ⟨j,(ltIff _ _).mp hj⟩
    have e1 := (cellRead ep).trans (posAt i' j')
    have e2 := (cellRead eq).trans (negAt i' j')
    have sum := Int.toNat_add_toNat_neg_eq_natAbs (A i' j')
    have bound := hA i' j'
    refine ⟨(gapIff _ _).mpr (by omega),?_⟩
    rw [e1,e2]
    by_cases h : 0 ≤ A i' j'
    · rw [Int.toNat_of_nonpos (by omega : -A i' j' ≤ 0),Nat.mul_zero]
    · rw [Int.toNat_of_nonpos (by omega : A i' j' ≤ 0),Nat.zero_mul]
  · ext i j
    change (read pa pb (i.val*n+j.val):Int)-(read qa qb (i.val*n+j.val):Int)=A i j
    rw [posAt i j,negAt i j]
    exact Int.toNat_sub_toNat_neg _

theorem graphToNative (append : AppendLaw) (h : FullTarget) : NativeBound := by
  intro m n H hm hn hH A hA
  obtain ⟨pa,pb,qa,qb,hM,hEq⟩ := matrixTables append A hA
  obtain ⟨d,T,B,hd,hn',hT,hRoot,hColl⟩ := h pa pb qa qb m n H
    ((ltIff _ _).mpr hm) ((ltIff _ _).mpr hn) ((gapIff _ _).mpr hH) hM
  have dd : d=n-m := by omega
  have tt : T=(n*H)^m := powerValue hT
  obtain ⟨l,r,hl,hr,hlo,hhi⟩ := hRoot
  have hB : B^(n-m)≤(n*H)^m := by
    rw [← dd,← tt,← powerValue hl]
    exact (gapIff _ _).mp hlo
  obtain ⟨t,ht,hz,hb⟩ := collisionNative hColl
  refine ⟨t,ht,?_ ,fun j => le_trans (Nat.pow_le_pow_left (hb j) (n-m)) hB⟩
  rwa [hEq] at hz
end Peanlib.SiegelEquiv
#print axioms Peanlib.SiegelEquiv.nativeToGraph
#print axioms Peanlib.SiegelEquiv.graphToNative
