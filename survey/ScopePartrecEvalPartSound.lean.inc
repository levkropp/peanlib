namespace Peanlib.PartrecEval
open Nat.Partrec.Code
theorem nativeSoundTree (pi:UnpairPair) {k c n x} (h:Exec k c n x) : x ∈ eval c n := by
  induction h with
  | zero hn=>change 0 ∈ Part.some 0;exact Part.mem_some _
  | succ hn=>simp [eval]
  | left hn p=>rw [←p]; simp [eval,pi]
  | right hn p=>rw [←p]; simp [eval,pi]
  | pair hn f g hf hg=>
      apply (pairNative _ _ _ _).mpr
      exact ⟨_,hf,_,hg,rfl⟩
  | comp hn f g hf hg=>
      exact (compNative _ _ _ _).mpr ⟨_,hf,hg⟩
  | prec0 hn p f hf=>rw [←p,eval_prec_zero];exact hf
  | precS hn p f g hf hg=>rw [←p,eval_prec_succ];exact Part.mem_bind hf hg
  | @find0 k n a u m hn p f hf=>
    rw [←p] at hf ⊢
    apply (findNative pi _ _ _ _).mpr
    refine ⟨0,⟨?_,?_⟩,by simp⟩
    · simpa using hf
    · intro i hi
      exact (Nat.not_lt_zero _ hi).elim
  | @findS k n a u m y x hn p f hy next hf hg=>
    rw [←p] at hf ⊢
    apply (findNative pi _ _ _ _).mp at hg;apply (findNative pi _ _ _ _).mpr
    obtain ⟨j,⟨hj,hprev⟩,he⟩:=hg
    refine ⟨j+1,⟨?_,?_⟩,by omega⟩
    · simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hj
    · intro i hi
      cases i with
      | zero=>exact ⟨y,by simpa using hf,hy⟩
      | succ i=>obtain ⟨z,hz,hz0⟩:=hprev (Nat.lt_of_succ_lt_succ hi)
                exact ⟨z,by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hz,hz0⟩
end Peanlib.PartrecEval
