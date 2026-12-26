namespace Peanlib.PartrecEval
open Peanlib.ScopeListSum Peanlib.PairView
structure Tables where
  a0:Nat
  b0:Nat
  a1:Nat
  b1:Nat
  a2:Nat
  b2:Nat
  a3:Nat
  b3:Nat
abbrev NodeG (T:Tables) (i:Nat) (r:Row) :=
  NPair (Cell T.a0 T.b0 i r.spent) (NPair (Cell T.a1 T.b1 i r.code)
    (NPair (Cell T.a2 T.b2 i r.input) (Cell T.a3 T.b3 i r.out)))
abbrev ChildG (T:Tables) (i:Nat) (r:Row) := NEx fun j=>NPair (NLt j i) (NodeG T j r)
abbrev OrN (P Q:Prop) := (P→False)→Q

abbrev G0 (T:Tables) (i d c n x:Nat) := NPair (c=0) (x=0)
abbrev G1 (T:Tables) (i d c n x:Nat) := NPair (c=1) (x=n+1)
abbrev G2 (T:Tables) (i d c n x:Nat) := NEx fun a=>NEx fun b=>NPair (c=2) (NPair (PairPA a b n) (x=a))
abbrev G3 (T:Tables) (i d c n x:Nat) := NEx fun a=>NEx fun b=>NPair (c=3) (NPair (PairPA a b n) (x=b))
abbrev G4 (T:Tables) (i d c n x:Nat) := NEx fun a=>NEx fun b=>NEx fun p=>NEx fun y=>NEx fun z=>NPair (PairPA a b p) (NPair (c=tagA p) (NPair (ChildG T i ⟨d,a,n,y⟩) (NPair (ChildG T i ⟨d,b,n,z⟩) (PairPA y z x))))
abbrev G5 (T:Tables) (i d c n x:Nat) := NEx fun a=>NEx fun b=>NEx fun p=>NEx fun y=>NPair (PairPA a b p) (NPair (c=tagB p) (NPair (ChildG T i ⟨d,b,n,y⟩) (ChildG T i ⟨d,a,y,x⟩)))
abbrev G6 (T:Tables) (i d c n x:Nat) := NEx fun a=>NEx fun b=>NEx fun p=>NEx fun u=>NPair (PairPA a b p) (NPair (c=tagC p) (NPair (PairPA u 0 n) (ChildG T i ⟨d,a,u,x⟩)))
abbrev G7 (T:Tables) (i d c n x:Nat) := NEx fun a=>NEx fun b=>NEx fun p=>NEx fun u=>NEx fun m=>NEx fun o=>NEx fun y=>NEx fun t=>NEx fun z=>NPair (PairPA a b p) (NPair (c=tagC p) (NPair (PairPA u (m+1) n) (NPair (PairPA u m o) (NPair (ChildG T i ⟨d+1,c,o,y⟩) (NPair (PairPA m y t) (NPair (PairPA u t z) (ChildG T i ⟨d,b,z,x⟩)))))))
abbrev G8 (T:Tables) (i d c n x:Nat) := NEx fun a=>NEx fun u=>NEx fun m=>NPair (c=tagD a) (NPair (PairPA u m n) (NPair (ChildG T i ⟨d,a,n,0⟩) (x=m)))
abbrev G9 (T:Tables) (i d c n x:Nat) := NEx fun a=>NEx fun u=>NEx fun m=>NEx fun y=>NEx fun o=>NPair (c=tagD a) (NPair (PairPA u m n) (NPair (ChildG T i ⟨d,a,n,y⟩) (NPair (y=0→False) (NPair (PairPA u (m+1) o) (ChildG T i ⟨d+1,c,o,x⟩)))))
abbrev RulesG (T:Tables) (i:Nat) (r:Row) := OrN (G0 T i r.spent r.code r.input r.out) (OrN (G1 T i r.spent r.code r.input r.out) (OrN (G2 T i r.spent r.code r.input r.out) (OrN (G3 T i r.spent r.code r.input r.out) (OrN (G4 T i r.spent r.code r.input r.out) (OrN (G5 T i r.spent r.code r.input r.out) (OrN (G6 T i r.spent r.code r.input r.out) (OrN (G7 T i r.spent r.code r.input r.out) (OrN (G8 T i r.spent r.code r.input r.out) (G9 T i r.spent r.code r.input r.out)))))))))
abbrev LawG (T:Tables) (L K:Nat) := ∀ i d c n x, NLe i L→NodeG T i ⟨d,c,n,x⟩→
  NPair (NLt (n+d) K) (RulesG T i ⟨d,c,n,x⟩)
abbrev TraceG (K c n x:Nat) :=
  NEx fun a0=>NEx fun b0=>NEx fun a1=>NEx fun b1=>NEx fun a2=>NEx fun b2=>NEx fun a3=>NEx fun b3=>NEx fun L=>
    NPair (NodeG ⟨a0,b0,a1,b1,a2,b2,a3,b3⟩ L ⟨0,c,n,x⟩) (LawG ⟨a0,b0,a1,b1,a2,b2,a3,b3⟩ L K)

def np {P Q:Prop} (p:P) (q:Q) : NPair P Q := fun no=>no p q
def ne {P:Nat→Prop} (a:Nat) (p:P a) : NEx P := fun no=> no a p
def ol {P Q:Prop} (p:P) : OrN P Q := fun no=>False.elim (no p)
def orr {P Q:Prop} (q:Q) : OrN P Q := fun _=>q

theorem ruleToGraph {Seen:Row→Prop} (T:Tables) (i:Nat) (map:∀ r,Seen r→ChildG T i r) {r:Row} (h:RuleN Seen r) : RulesG T i r := by
  cases h with
  | @zero d n=>exact ol (np rfl rfl)
  | @succ d n=>exact orr (ol (np rfl rfl))
  | @left d a b=>exact orr (orr (ol (ne a (ne b (np rfl (np (pairGraph a b) rfl))))))
  | @right d a b=>exact orr (orr (orr (ol (ne a (ne b (np rfl (np (pairGraph a b) rfl)))))))
  | @pair d a b n y z f g=>exact orr (orr (orr (orr (ol (ne a (ne b (ne (Nat.pair a b) (ne y (ne z (np (pairGraph a b) (np rfl (np (map _ f) (np (map _ g) (pairGraph y z))))))))))))))
  | @comp d a b n y x g f=>exact orr (orr (orr (orr (orr (ol (ne a (ne b (ne (Nat.pair a b) (ne y (np (pairGraph a b) (np rfl (np (map _ g) (map _ f)))))))))))))
  | @prec0 d a b u x f=>exact orr (orr (orr (orr (orr (orr (ol (ne a (ne b (ne (Nat.pair a b) (ne u (np (pairGraph a b) (np rfl (np (pairGraph u 0) (map _ f))))))))))))))
  | @precS d a b u m y x f g=>exact orr (orr (orr (orr (orr (orr (orr (ol (ne a (ne b (ne (Nat.pair a b) (ne u (ne m (ne (Nat.pair u m) (ne y (ne (Nat.pair m y) (ne (Nat.pair u (Nat.pair m y)) (np (pairGraph a b) (np rfl (np (pairGraph u (m+1)) (np (pairGraph u m) (np (map _ f) (np (pairGraph m y) (np (pairGraph u (Nat.pair m y)) (map _ g))))))))))))))))))))))))
  | @find0 d a u m f=>exact orr (orr (orr (orr (orr (orr (orr (orr (ol (ne a (ne u (ne m (np rfl (np (pairGraph u m) (np (map _ f) rfl))))))))))))))
  | @findS d a u m y x f h g=>exact orr (orr (orr (orr (orr (orr (orr (orr (orr (ne a (ne u (ne m (ne y (ne (Nat.pair u (m+1)) (np rfl (np (pairGraph u m) (np (map _ f) (np h (np (pairGraph u (m+1)) (map _ g)))))))))))))))))))
end Peanlib.PartrecEval
