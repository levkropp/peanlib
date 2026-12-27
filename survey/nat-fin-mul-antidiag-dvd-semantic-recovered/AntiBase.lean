import ListSupport
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Algebra.BigOperators.Fin
namespace Peanlib.AntiBase
open Peanlib.Compare Peanlib.ScopeListSum Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev ProductStep (a b c d n:Nat) := ∀ i,NLt i n→NEx fun x=>NEx fun y=>NPair (Cell c d i x) (NPair (Cell a b i y) (Cell c d (i+1) (x*y)))
abbrev Product (a b n z:Nat) := NEx fun c=>NEx fun d=>NPair (Cell c d 0 1) (NPair (Cell c d n z) (ProductStep a b c d n))
abbrev LawD := ∀ a b n z i x:Nat, Product a b n z→z≠0→NLt i n→Cell a b i x→nDvd x z
abbrev LawNZ := ∀ a b n z i x:Nat, Product a b n z→z≠0→NLt i n→Cell a b i x→x≠0
abbrev CodedD := NPair AppendLaw LawD
abbrev CodedNZ := NPair AppendLaw LawNZ
abbrev RawD := ∀ {n d:Nat}{f:Fin d→Nat},f∈Nat.finMulAntidiag d n→∀ i:Fin d,f i∣n
abbrev RawNZ := ∀ {d n:Nat}{f:Fin d→Nat},f∈Nat.finMulAntidiag d n→∀ i:Fin d,f i≠0

def decode (a b i:Nat):Nat := a%modulus b i
theorem readCell (a b i:Nat):Cell a b i (decode a b i) := by
  intro bad
  apply bad ((nLtIff _ _).mpr (Nat.mod_lt _ (Nat.succ_pos _)))
  intro deny
  exact deny (a/modulus b i) (Nat.div_add_mod' a (modulus b i)).symm
def prodPrefix (r:Nat→Nat):Nat→Nat
  | 0=>1
  | i+1=>prodPrefix r i*r i

theorem finProductPrefix (r:Nat→Nat)(n:Nat):(∏ i:Fin n,r i.val)=prodPrefix r n := by
  induction n with
  | zero=>simp [prodPrefix]
  | succ n ih=>
    rw [Fin.prod_univ_castSucc,prodPrefix]
    exact congrArg (·*r n) ih

theorem productRead (a b n z:Nat)(h:Product a b n z):z=prodPrefix (decode a b) n := by
  apply Decidable.byContradiction
  intro deny
  apply h
  intro c hc;apply hc;intro d fields;apply fields;intro h0 rest;apply rest;intro hz step
  have all:∀ i≤n,Cell c d i (prodPrefix (decode a b) i):=by
    intro i
    induction i with
    | zero=>intro _;exact h0
    | succ i ih=>
      intro hi
      have live:NLt i n:=(nLtIff _ _).mpr hi
      have prev:=ih (Nat.le_trans (Nat.le_succ i) hi)
      intro bad
      apply step i live
      intro x hx;apply hx;intro y hy;apply hy;intro a0 b0;apply b0;intro a1 a2
      have ex:=cellUnique a0 prev
      have ey:=cellUnique a1 (readCell a b i)
      exact (ex ▸ ey ▸ a2) bad
  exact deny (cellUnique hz (all n (Nat.le_refl n)))

theorem decodedMember (a b n z:Nat)(h:Product a b n z)(hn:z≠0):
    (fun i:Fin n=>decode a b i.val)∈Nat.finMulAntidiag n z := by
  apply Nat.mem_finMulAntidiag.mpr
  exact ⟨(finProductPrefix (decode a b) n).trans (productRead a b n z h).symm,hn⟩

theorem rawDToLaw (raw:RawD):LawD := by
  intro a b n z i x h hn hi hx
  have hit:decode a b i∣z := raw (decodedMember a b n z h hn) ⟨i,(nLtIff _ _).mp hi⟩
  exact (cellUnique hx (readCell a b i)).symm ▸ (nDvdIff _ _).mpr hit

theorem rawNZToLaw (raw:RawNZ):LawNZ := by
  intro a b n z i x h hn hi hx
  have hit:decode a b i≠0 := raw (decodedMember a b n z h hn) ⟨i,(nLtIff _ _).mp hi⟩
  exact (cellUnique hx (readCell a b i)).symm ▸ hit

def rowFun {n:Nat}(g:Fin n→Nat)(i:Nat):Nat:=if h:i<n then g ⟨i,h⟩ else 0
theorem rowAt {n:Nat}(g:Fin n→Nat)(i:Fin n):rowFun g i.val=g i := by
  unfold rowFun
  rw [dif_pos i.isLt]
theorem rowProduct {n:Nat}(g:Fin n→Nat):prodPrefix (rowFun g) n=∏ i,g i := by
  exact (finProductPrefix (rowFun g) n).symm.trans (Finset.prod_congr rfl (fun i _=>rowAt g i))

theorem withProduct (app:AppendLaw) {n z:Nat}(g:Fin n→Nat)(hg:(∏ i,g i)=z)
    (go:∀ a b,Product a b n z→Table a b n (rowFun g)→False):False := by
  apply tableExists app (rowFun g) n
  intro a na;apply na;intro b tab
  apply tableExists app (prodPrefix (rowFun g)) (n+1)
  intro c nc;apply nc;intro d pt
  have first:Cell c d 0 1:=pt 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have last:Cell c d n z:=(rowProduct g |>.trans hg) ▸ pt n ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have step:ProductStep a b c d n:=by
    intro i hi no;apply no (prodPrefix (rowFun g) i);intro no2;apply no2 (rowFun g i);intro no3
    have live:NLt i (n+1):=(nLtIff _ _).mpr (Nat.lt_succ_of_lt ((nLtIff _ _).mp hi))
    have next:NLt (i+1) (n+1):=(nLtIff _ _).mpr (Nat.succ_lt_succ ((nLtIff _ _).mp hi))
    exact no3 (pt i live) (fun no4=>no4 (tab i hi) (pt (i+1) next))
  have product:Product a b n z:=fun no=>no c (fun no2=>no2 d (fun no3=>no3 first (fun no4=>no4 last step)))
  exact go a b product tab

theorem codedDToRaw (coded:CodedD):RawD := by
  intro n d f hf i
  obtain ⟨hp,hn⟩:=Nat.mem_finMulAntidiag.mp hf
  apply Decidable.byContradiction;intro deny
  apply coded
  intro app law
  apply withProduct app f hp
  intro a b prod tab
  have hit:=law a b d n i.val (rowFun f i.val) prod hn ((nLtIff _ _).mpr i.isLt) (tab i.val ((nLtIff _ _).mpr i.isLt))
  exact deny (rowAt f i ▸ (nDvdIff _ _).mp hit)

theorem codedNZToRaw (coded:CodedNZ):RawNZ := by
  intro d n f hf i hnz
  obtain ⟨hp,hn⟩:=Nat.mem_finMulAntidiag.mp hf
  apply coded
  intro app law
  apply withProduct app f hp
  intro a b prod tab
  have hit:=law a b d n i.val (rowFun f i.val) prod hn ((nLtIff _ _).mpr i.isLt) (tab i.val ((nLtIff _ _).mpr i.isLt))
  exact hit ((rowAt f i).trans hnz)
end Peanlib.AntiBase
