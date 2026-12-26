prelude
namespace TinyInd
inductive Tree : Type where
  | leaf : Tree
  | node : Tree → Tree
#print axioms Tree
#print axioms Tree.leaf
#print axioms Tree.node
#print axioms Tree.rec
end TinyInd
