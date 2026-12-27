import IntervalHost
namespace Peanlib.SignedIntervalCloud
open Peanlib.Compare Peanlib.SignedEncoding Peanlib.SignedCongr
open Finset Int
abbrev DivMap (I:Code→Code→Code→Prop) (a b r x:Code):Prop := CE (fun y=> nPair (I a b (rawMul r y)) (Eqv x (rawMul r y)))
def Ldivco (a b r:Int) := {x ∈ Ico a b | r ∣ x}
def Ldivoc (a b r:Int) := {x ∈ Ioc a b | r ∣ x}
def Rdivco (a b r:Int) (hr:0<r) := (Ico ⌈a / (r:ℚ)⌉ ⌈b / (r:ℚ)⌉).map ⟨(·*r), mul_left_injective₀ hr.ne'⟩
def Rdivoc (a b r:Int) (hr:0<r) := (Ioc ⌊a / (r:ℚ)⌋ ⌊b / (r:ℚ)⌋).map ⟨(·*r), mul_left_injective₀ hr.ne'⟩
theorem divLeftCo (a b r x:Code) : nPair (CIco a b x) (SDvd r x) ↔ decode x ∈ Ldivco (decode a) (decode b) (decode r) := by rw [pairIff,icoIff,sdvdIff]; simp only [Ldivco,Finset.mem_filter,Finset.mem_Ico]
theorem divLeftOc (a b r x:Code) : nPair (CIoc a b x) (SDvd r x) ↔ decode x ∈ Ldivoc (decode a) (decode b) (decode r) := by rw [pairIff,iocIff,sdvdIff]; simp only [Ldivoc,Finset.mem_filter,Finset.mem_Ioc]
theorem divMapCo (a b r x:Code) (hr:0<decode r) : DivMap CIco a b r x ↔ decode x ∈ Rdivco (decode a) (decode b) (decode r) hr := by
 unfold DivMap Rdivco
 rw [ceIff]
 have hpos:0 < (decode r:ℚ) := Int.cast_pos.mpr hr
 simp only [Finset.mem_map,Finset.mem_Ico,ceil_le,lt_ceil,div_le_iff₀ hpos,lt_div_iff₀ hpos,Function.Embedding.coeFn_mk,←Int.cast_mul,Int.cast_lt,Int.cast_le]
 constructor
 · rintro ⟨y,h⟩; rw [pairIff,icoIff,eqv_iff,rawMul_correct] at h
   have h2 : decode x = decode r * decode y := h.2
   rw [Int.mul_comm (decode r) (decode y)] at h h2
   exact ⟨decode y,h.1,h2.symm⟩
 · rintro ⟨y,h,e⟩; refine ⟨encode y,?_⟩
   rw [pairIff,icoIff,eqv_iff,rawMul_correct]
   rw [decode_encode,Int.mul_comm (decode r) y]
   exact ⟨h,e.symm⟩
theorem divMapOc (a b r x:Code) (hr:0<decode r) : DivMap CIoc a b r x ↔ decode x ∈ Rdivoc (decode a) (decode b) (decode r) hr := by
 unfold DivMap Rdivoc
 rw [ceIff]
 have hpos:0 < (decode r:ℚ) := Int.cast_pos.mpr hr
 simp only [Finset.mem_map,Finset.mem_Ioc,floor_lt,le_floor,div_lt_iff₀ hpos,le_div_iff₀ hpos,Function.Embedding.coeFn_mk,←Int.cast_mul,Int.cast_lt,Int.cast_le]
 constructor
 · rintro ⟨y,h⟩; rw [pairIff,iocIff,eqv_iff,rawMul_correct] at h
   have h2 : decode x = decode r * decode y := h.2
   rw [Int.mul_comm (decode r) (decode y)] at h h2
   exact ⟨decode y,h.1,h2.symm⟩
 · rintro ⟨y,h,e⟩; refine ⟨encode y,?_⟩
   rw [pairIff,iocIff,eqv_iff,rawMul_correct]
   rw [decode_encode,Int.mul_comm (decode r) y]
   exact ⟨h,e.symm⟩
end Peanlib.SignedIntervalCloud
