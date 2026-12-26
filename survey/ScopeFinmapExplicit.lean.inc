namespace Peanlib.FinmapExplicit
open Peanlib.AListExact Peanlib.ListSigmaLookup Peanlib.AListUnionExact
universe u v
theorem lookupEmptyPA (c:Peanlib.ListCountErase.Cert) {K:Type u} {V:K→Type v} [DecidableEq K] (a:K) :
    List.dlookup (β:=V) a []=none :=
  (dlookupNone c a []).mpr (fun h=>nomatch h)
theorem lookupSingletonPA (c:Peanlib.ListCountErase.Cert) {K:Type u} {V:K→Type v} [DecidableEq K] (a:K) (b:V a) :
    List.dlookup a [Sigma.mk a b]=some b :=
  (dlookupMem c a b [Sigma.mk a b] (show (a::([]:List K)).Nodup from
    List.Pairwise.cons (fun _ h=>by cases h) List.Pairwise.nil)).mpr (.head _)
end Peanlib.FinmapExplicit
