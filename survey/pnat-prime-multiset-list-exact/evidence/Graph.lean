import View
namespace Peanlib.PNatFactorsGraph
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.PNatFactorsView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev SameInput (a b c d n:Nat) := ∀ i x y, NLt i n → Cell a b i x → Cell c d i y → x=y
abbrev ProdStep (e f a b n:Nat) := ∀ i x y, NLt i n → Cell e f i x → Cell a b i y → Cell e f (i+1) (x*y)
abbrev ProdLaw := ∀ a b c d e f g h n x y:Nat, SameInput a b c d n → Cell e f 0 1 → Cell g h 0 1 → ProdStep e f a b n → ProdStep g h c d n → Cell e f n x → Cell g h n y → x=y
abbrev CodeMem (a b n w:Nat) := NEx fun i=>NPair (NLt i n) (Cell a b i w)
abbrev MemLaw := ∀ a b c d n w:Nat, SameInput a b c d n → NPair (CodeMem a b n w → CodeMem c d n w) (CodeMem c d n w → CodeMem a b n w)
abbrev Bundle := NPair AppendLaw (NPair ProdLaw MemLaw)

theorem sameInputValue {l m:List Nat} {a b c d n:Nat} (h:∀ i,i<n → readNat l i=readNat m i) (tl:Table a b n (readNat l)) (tm:Table c d n (readNat m)) : SameInput a b c d n := by
  intro i x y hi hx hy
  exact (cellUnique hx (tl i hi)).trans ((h i ((nLtIff _ _).mp hi)).trans (cellUnique hy (tm i hi)).symm)

theorem productStepValue {l:List Nat} {n a b e f:Nat} (tl:Table a b n (readNat l)) (tf:Table e f (n+1) (foldScan Nat.mul l 1)) : ProdStep e f a b n := by
  intro i x y hi hx hy
  have h := (nLtIff _ _).mp hi
  have ex := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_succ_of_lt h)))
  have ey := cellUnique hy (tl i hi)
  rw [ex,ey]
  exact tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ h))

theorem productLast {l:List Nat} {n e f:Nat} (hn:n=l.length) (tf:Table e f (n+1) (foldScan Nat.mul l 1)) : Cell e f n (nProd l) := by
  have t := tf n ((nLtIff _ _).mpr (Nat.lt_succ_self n))
  have eq : foldScan Nat.mul l 1 n=nProd l := by rw [hn,foldEndMul,Nat.one_mul]; rfl
  rw [eq] at t; exact t

theorem productEqual (app:AppendLaw) (law:ProdLaw) (l m:List Nat) (hn:l.length=m.length) (h:∀ i,i<l.length → readNat l i=readNat m i) : nProd l=nProd m := by
  let n:=l.length
  apply Stable.take; intro deny
  apply tableExists app (readNat l) n
  intro a ha; apply ha; intro b tl
  apply tableExists app (readNat m) n
  intro c hc; apply hc; intro d tm
  apply tableExists app (foldScan Nat.mul l 1) (n+1)
  intro e he; apply he; intro f tf
  apply tableExists app (foldScan Nat.mul m 1) (n+1)
  intro g hg; apply hg; intro t tg
  exact deny (law a b c d e f g t n (nProd l) (nProd m) (sameInputValue h tl tm)
    (tf 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))) (tg 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _)))
    (productStepValue tl tf) (productStepValue tm tg) (productLast rfl tf) (productLast hn tg))

def memDecClean (w:Nat) : (l:List Nat) → Decidable (w∈l)
  | [] => isFalse (fun h=>nomatch h)
  | a::l => match Nat.decEq w a with
    | isTrue eq => isTrue (eq ▸ List.Mem.head l)
    | isFalse ne => match memDecClean w l with
      | isTrue t => isTrue (List.Mem.tail a t)
      | isFalse no => isFalse (fun h=>match h with | .head _ => ne rfl | .tail _ h => no h)
instance stableMemNat (w:Nat) (l:List Nat) : Stable (w∈l) := ⟨@Decidable.byContradiction _ (memDecClean w l)⟩

theorem memIndex {w:Nat} {l:List Nat} (h:w∈l) : ∃ i, i<l.length ∧ readNat l i=w := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    cases h with
    | head => exact ⟨0,Nat.succ_pos _,rfl⟩
    | tail _ h =>
      obtain ⟨i,hi,eq⟩ := ih h
      exact ⟨i+1,Nat.succ_lt_succ hi,eq⟩

theorem memCodeIff {l:List Nat} {a b n w:Nat} (hn:n=l.length) (tl:Table a b n (readNat l)) : CodeMem a b n w ↔ w∈l := by
  constructor
  · intro h; apply Stable.take; intro bad
    apply h; intro i hi; apply hi; intro ib cw
    have bound := (nLtIff _ _).mp ib
    have e := cellUnique cw (tl i ib)
    rw [e] at bad
    exact bad (readNatMem l i (hn ▸ bound))
  · intro h; obtain ⟨i,hi,eq⟩ := memIndex h
    have ib := (nLtIff _ _).mpr (hn.symm ▸ hi)
    intro bad; apply bad i; intro contra
    exact contra ib (eq ▸ tl i ib)

theorem membershipEqual (app:AppendLaw) (law:MemLaw) (l m:List Nat) (hn:l.length=m.length) (h:∀ i,i<l.length → readNat l i=readNat m i) (w:Nat) : w∈l ↔ w∈m := by
  let n:=l.length
  apply Stable.take; intro deny
  apply tableExists app (readNat l) n
  intro a ha; apply ha; intro b tl
  apply tableExists app (readNat m) n
  intro c hc; apply hc; intro d tm
  have eq := law a b c d n w (sameInputValue h tl tm)
  apply eq; intro forward backward
  exact deny ⟨fun wl=>(memCodeIff hn tm).mp (forward ((memCodeIff rfl tl).mpr wl)),fun wm=>(memCodeIff rfl tl).mp (backward ((memCodeIff hn tm).mpr wm))⟩
end Peanlib.PNatFactorsGraph
#print axioms Peanlib.PNatFactorsGraph.productEqual
#print axioms Peanlib.PNatFactorsGraph.membershipEqual
