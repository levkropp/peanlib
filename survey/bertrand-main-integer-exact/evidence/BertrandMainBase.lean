import KummerValBridge
namespace Peanlib.BertrandMainExact
open KummerVal.Compare
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev RootGraph (n r:Nat) := nPair (nle (r*r) n) (nle n.succ (r.succ*r.succ))
abbrev PGraph (p i d:Nat) := nTrace (fun _ x=>x*p) i d
abbrev MainLaw := ∀ n r q u v w : Nat,
  nle 512 n → RootGraph (2*n) r → nQuot (2*n) 3 q →
  PGraph (2*n) r u → PGraph 4 q v → PGraph 4 n w → nle (n*u*v) w

theorem powAt (p i:Nat) : PGraph p i (Nat.pow p i) :=
  (traceIff (f:=fun j=>Nat.pow p j) rfl (fun _=>rfl) i _
    (KummerVal.Checked.power_total.exportedNegative p i)).mpr rfl

theorem rootGraph (n:Nat): RootGraph n n.sqrt :=
  fun reject => reject ((nleIff _ _).mpr (rootCorrect n).1) ((nltIff _ _).mpr (rootCorrect n).2)

theorem mainGraph (claim:MainLaw) {n : Nat} (h:512≤n) :
    n * Nat.pow (2*n) (Nat.sqrt (2*n)) * Nat.pow 4 (2*n/3) ≤ Nat.pow 4 n :=
  (nleIff _ _).mp (claim n (Nat.sqrt (2*n)) (2*n/3)
    (Nat.pow (2*n) (Nat.sqrt (2*n))) (Nat.pow 4 (2*n/3)) (Nat.pow 4 n)
    ((nleIff _ _).mpr h) (rootGraph (2*n)) ((ndivIff _ _ _).mpr rfl) (powAt _ _) (powAt _ _) (powAt _ _))
end Peanlib.BertrandMainExact
#print axioms Peanlib.BertrandMainExact.powAt
#print axioms Peanlib.BertrandMainExact.rootGraph
#print axioms Peanlib.BertrandMainExact.mainGraph
