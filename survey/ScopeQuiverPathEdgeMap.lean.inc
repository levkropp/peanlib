namespace Peanlib.QuiverPath
open Quiver
universe u v u2 v2 u3 v3

theorem chainFromIndexPA (c:EdgeCert) {α:Type u} (R:α→α→Prop) (l:List α)
    (h:∀ i,i+1<l.length→∃ x y,pathRead l i=some x ∧ pathRead l (i+1)=some y ∧ R x y) :
    l.IsChain R := by
  induction l with
  | nil=>exact List.IsChain.nil
  | cons a l ih=>
    cases l with
    | nil=>exact List.IsChain.singleton a
    | cons b l=>
      have hb:1<(a::b::l).length:=by
        change 1<l.length+1+1
        exact Eq.mp (congrArg (fun n=>1<n) (congrArg (·+1) (Nat.add_comm 1 l.length))) (endIndex (core c) 1 l.length)
      obtain ⟨x,y,hx,hy,hr⟩:=h 0 hb
      have ex:a=x:=Option.some.inj hx
      have ey:b=y:=Option.some.inj hy
      subst x
      subst y
      apply List.IsChain.cons_cons hr
      apply ih
      intro i hi
      exact h (i+1) (Nat.succ_lt_succ hi)

theorem adjacentToListPA (c:EdgeCert) {V:Type u} [Quiver.{v} V] {a b:V} (p:Path a b)
    (i:Nat) (hi:i+1<(b::p.toList).length) :
    ∃ x y,pathRead (b::p.toList) i=some x ∧ pathRead (b::p.toList) (i+1)=some y ∧ Nonempty (y ⟶ x) := by
  induction p generalizing i with
  | nil=>
    have h:i+1≤0:=ltSuccLe (core c) hi
    exact False.elim (succNZ (core c) _ (leZero (core c) h))
  | @cons x y p e ih=>
    cases i with
    | zero=>exact ⟨y,x,rfl,rfl,⟨e⟩⟩
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem chainConsPA (c:EdgeCert) {V:Type u} [Quiver.{v} V] {a b:V} (p:Path a b) :
    (b::p.toList).IsChain (fun x y=>Nonempty (y ⟶ x)) :=
  chainFromIndexPA c _ _ (adjacentToListPA c p)

theorem chainPA (c:EdgeCert) {V:Type u} [Quiver.{v} V] {a b:V} (p:Path a b) :
    p.toList.IsChain (fun x y=>Nonempty (y ⟶ x)) := by
  apply chainFromIndexPA c
  intro i hi
  exact adjacentToListPA c p (i+1) (Nat.succ_lt_succ hi)

def mapEdge {V:Type u} [Quiver.{v} V] {W:Type u2} [Quiver.{v2} W] (F:Prefunctor V W) (e:EdgeRow V) : EdgeRow W :=
  ⟨F.obj e.src,F.obj e.dst,F.map e.arrow⟩

theorem mapEdges {V:Type u} [Quiver.{v} V] {W:Type u2} [Quiver.{v2} W] (F:Prefunctor V W) {a b:V} (p:Path a b) :
    edgeRows (F.mapPath p)=(edgeRows p).map (mapEdge F) := by
  induction p with | nil=>rfl | cons p e ih=>exact congrArg (List.cons _) ih

theorem mapPathCompPA (c:EdgeCert) {V:Type u} [Quiver.{v} V] {W:Type u2} [Quiver.{v2} W] (F:Prefunctor V W)
    {a b d:V} (p:Path a b) (q:Path b d) : F.mapPath (p.comp q)=(F.mapPath p).comp (F.mapPath q) := by
  apply edgesInjective c
  rw [mapEdges,edgeCompPA c,listMapAppend,edgeCompPA c,mapEdges,mapEdges]

theorem mapEdgeId {V:Type u} [Quiver.{v} V] (e:EdgeRow V) : mapEdge (Prefunctor.id V) e=e := by cases e;rfl

theorem mapIdEdges {V:Type u} [Quiver.{v} V] (l:List (EdgeRow V)) : l.map (mapEdge (Prefunctor.id V))=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg₂ List.cons (mapEdgeId a) ih

theorem mapPathIdPA (c:EdgeCert) {V:Type u} [Quiver.{v} V] {a b:V} (p:Path a b) :
    (Prefunctor.id V).mapPath p=p := by
  apply edgesInjective c
  exact (mapEdges _ p).trans (mapIdEdges _)

theorem mapCompEdges {V:Type u} [Quiver.{v} V] {W:Type u2} [Quiver.{v2} W] {U:Type u3} [Quiver.{v3} U]
    (F:Prefunctor V W) (G:Prefunctor W U) (l:List (EdgeRow V)) :
    l.map (mapEdge (F.comp G))=(l.map (mapEdge F)).map (mapEdge G) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons _) ih

theorem mapPathCompApplyPA (c:EdgeCert) {V:Type u} [Quiver.{v} V] {W:Type u2} [Quiver.{v2} W] {U:Type u3} [Quiver.{v3} U]
    (F:Prefunctor V W) (G:Prefunctor W U) {a b:V} (p:Path a b) :
    (F.comp G).mapPath p=G.mapPath (F.mapPath p) := by
  apply edgesInjective c
  have left:=mapEdges (F.comp G) p
  have right:=(mapEdges G (F.mapPath p)).trans (congrArg (List.map (mapEdge G)) (mapEdges F p))
  exact left.trans ((mapCompEdges F G _).trans right.symm)
end Peanlib.QuiverPath
