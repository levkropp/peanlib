namespace Peanlib.ScopeListSum
universe u v
def sortRelEmbFn {α:Type u} {β:Type v} {r:α→α→Prop} {s:β→β→Prop} (e:RelEmbedding r s) : α→β := e.toEmbedding.toFun
theorem sortRelEmbIff {α:Type u} {β:Type v} {r:α→α→Prop} {s:β→β→Prop} (e:RelEmbedding r s) (a b:α) :
    s (sortRelEmbFn e a) (sortRelEmbFn e b)↔r a b := e.map_rel_iff'
end Peanlib.ScopeListSum
