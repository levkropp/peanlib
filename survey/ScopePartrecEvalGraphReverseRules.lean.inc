namespace Peanlib.PartrecEval
open Peanlib.ScopeListSum Peanlib.PairView

theorem readPairG {a b p:Nat} (g:PairPA a b p) : p=Nat.pair a b := by
  apply Decidable.byContradiction
  intro deny
  apply g
  intro low high
  by_cases h:a<b
  · exact deny ((low ((nLtIff _ _).mpr h)).trans (show Nat.pair a b=b*b+a from if_pos h).symm)
  · exact deny ((high ((nLeIff _ _).mpr (Nat.le_of_not_gt h))).trans (show Nat.pair a b=a*a+a+b from if_neg h).symm)

theorem rulesElim {Seen:Row→Prop} (T:Tables) (i:Nat) (r:Row)
    (h:RulesG T i r) (map:∀ row,ChildG T i row→Seen row) (deny:RuleN Seen r→False) : False := by
  rcases r with ⟨d,c,n,x⟩
  have no0 : G0 T i d c n x→False := by
    intro h
    apply h
    intro hc hx
    subst c
    subst x
    exact deny RuleN.zero
  have no1 : G1 T i d c n x→False := by
    intro h
    apply h
    intro hc hx
    subst c
    subst x
    exact deny RuleN.succ
  have no2 : G2 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro b h
    apply h
    intro hc h
    apply h
    intro p hx
    subst c
    have en:=readPairG p
    subst n
    subst x
    exact deny RuleN.left
  have no3 : G3 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro b h
    apply h
    intro hc h
    apply h
    intro p hx
    subst c
    have en:=readPairG p
    subst n
    subst x
    exact deny RuleN.right
  have no4 : G4 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro b h
    apply h
    intro p h
    apply h
    intro y h
    apply h
    intro z h
    apply h
    intro hp h
    apply h
    intro hc h
    apply h
    intro f h
    apply h
    intro g hx
    have ep:=readPairG hp
    subst p
    subst c
    have ex:=readPairG hx
    subst x
    exact deny (RuleN.pair (map _ f) (map _ g))
  have no5 : G5 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro b h
    apply h
    intro p h
    apply h
    intro y h
    apply h
    intro hp h
    apply h
    intro hc h
    apply h
    intro g f
    have ep:=readPairG hp
    subst p
    subst c
    exact deny (RuleN.comp (map _ g) (map _ f))
  have no6 : G6 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro b h
    apply h
    intro p h
    apply h
    intro u h
    apply h
    intro hp h
    apply h
    intro hc h
    apply h
    intro hn f
    have ep:=readPairG hp
    subst p
    subst c
    have en:=readPairG hn
    subst n
    exact deny (RuleN.prec0 (map _ f))
  have no7 : G7 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro b h
    apply h
    intro p h
    apply h
    intro u h
    apply h
    intro m h
    apply h
    intro o h
    apply h
    intro y h
    apply h
    intro t h
    apply h
    intro z h
    apply h
    intro hp h
    apply h
    intro hc h
    apply h
    intro hn h
    apply h
    intro ho h
    apply h
    intro f h
    apply h
    intro ht h
    apply h
    intro hz g
    have ep:=readPairG hp
    subst p
    subst c
    have en:=readPairG hn
    subst n
    have eo:=readPairG ho
    subst o
    have et:=readPairG ht
    subst t
    have ez:=readPairG hz
    subst z
    exact deny (RuleN.precS (map _ f) (map _ g))
  have no8 : G8 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro u h
    apply h
    intro m h
    apply h
    intro hc h
    apply h
    intro hn h
    apply h
    intro f hx
    subst c
    have en:=readPairG hn
    subst n
    subst x
    exact deny (RuleN.find0 (map _ f))
  have no9 : G9 T i d c n x→False := by
    intro h
    apply h
    intro a h
    apply h
    intro u h
    apply h
    intro m h
    apply h
    intro y h
    apply h
    intro o h
    apply h
    intro hc h
    apply h
    intro hn h
    apply h
    intro f h
    apply h
    intro hy h
    apply h
    intro ho g
    subst c
    have en:=readPairG hn
    subst n
    have eo:=readPairG ho
    subst o
    exact deny (RuleN.findS (map _ f) hy (map _ g))
  exact no9 (h no0 no1 no2 no3 no4 no5 no6 no7 no8)
end Peanlib.PartrecEval
