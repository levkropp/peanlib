namespace Peanlib.MatrixSelect
universe u v w
def rowNative {M:Type u} {N:Type v} {R:Type w} [DecidableEq M] (A:Matrix M N R) (i:M) (b:N→R) : Matrix M N R :=
  Function.update (β:=fun _=>N→R) A i b
def colNative {M:Type u} {N:Type v} {R:Type w} [DecidableEq N] (A:Matrix M N R) (j:N) (b:M→R) : Matrix M N R :=
  fun i=>Function.update (β:=fun _=>R) (A i) j (b i)
theorem rowNativeCF {M:Type u} {N:Type v} {R:Type w} [DecidableEq M] (A:Matrix M N R) (i:M) (b:N→R) (i':M) :
    rowNative A i b i'=updateRowCF A i b i' := by
  change Function.update (β:=fun _=>N→R) A i b i'=(if i'=i then b else A i')
  by_cases h:i'=i
  · cases h
    unfold Function.update
    rw [dif_pos rfl,if_pos rfl]
  · unfold Function.update
    rw [dif_neg h,if_neg h]
theorem colNativeCF {M:Type u} {N:Type v} {R:Type w} [DecidableEq N] (A:Matrix M N R) (j:N) (b:M→R) (i:M) (j':N) :
    colNative A j b i j'=updateColCF A j b i j' := by
  change Function.update (β:=fun _=>R) (A i) j (b i) j'=(if j'=j then b i else A i j')
  by_cases h:j'=j
  · cases h
    unfold Function.update
    rw [dif_pos rfl,if_pos rfl]
  · unfold Function.update
    rw [dif_neg h,if_neg h]
end Peanlib.MatrixSelect
