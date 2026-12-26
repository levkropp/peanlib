import DecodeBlock
import IndBytes
namespace IndFixture
open Lean4Lean RustInd
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
def actualInd : IndVal := ⟨⟨`TinyInd.Tree,[],(.sort (.succ .zero))⟩,0,0,[`TinyInd.Tree],[`TinyInd.Tree.leaf,`TinyInd.Tree.node],0,true,false,false⟩
def actualLeaf : CtorVal := ⟨⟨`TinyInd.Tree.leaf,[],(.const `TinyInd.Tree [])⟩,`TinyInd.Tree,0,0,0,false⟩
def actualNode : CtorVal := ⟨⟨`TinyInd.Tree.node,[],(.forallE (.const `TinyInd.Tree []) (.const `TinyInd.Tree []))⟩,`TinyInd.Tree,1,0,1,false⟩
def actualRec : RecVal := ⟨⟨`TinyInd.Tree.rec,[`u],(.forallE (.forallE (.const `TinyInd.Tree []) (.sort (.param 0))) (.forallE (.app (.bvar 0) (.const `TinyInd.Tree.leaf [])) (.forallE (.forallE (.const `TinyInd.Tree []) (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.const `TinyInd.Tree.node []) (.bvar 1))))) (.forallE (.const `TinyInd.Tree []) (.app (.bvar 3) (.bvar 0))))))⟩,[`TinyInd.Tree],0,0,1,2,false,false,[⟨`TinyInd.Tree.leaf,0,(.lam (.forallE (.const `TinyInd.Tree []) (.sort (.param 0))) (.lam (.app (.bvar 0) (.const `TinyInd.Tree.leaf [])) (.lam (.forallE (.const `TinyInd.Tree []) (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.const `TinyInd.Tree.node []) (.bvar 1))))) (.bvar 1))))⟩,⟨`TinyInd.Tree.node,1,(.lam (.forallE (.const `TinyInd.Tree []) (.sort (.param 0))) (.lam (.app (.bvar 0) (.const `TinyInd.Tree.leaf [])) (.lam (.forallE (.const `TinyInd.Tree []) (.forallE (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.const `TinyInd.Tree.node []) (.bvar 1))))) (.lam (.const `TinyInd.Tree []) (.app (.app (.bvar 1) (.bvar 0)) (.app (.app (.app (.app (.const `TinyInd.Tree.rec [(.param 0)]) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)))))))⟩]⟩
def expectedBlock : IndBlock := ⟨[actualInd],[actualLeaf,actualNode],[actualRec]⟩
end IndFixture
