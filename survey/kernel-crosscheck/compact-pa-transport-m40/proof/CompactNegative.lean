import CompactPA
open Peanis CompactPA
namespace CompactNegative
def q : Form := .eq .zero .zero
def qbad : Form := .eq .zero (.succ .zero)
def goodRow : Row := ⟨[],[],q,.law (.refl .zero)⟩
def good : List Row := [goodRow]
theorem goodExact : verified q good [] = some (.law (.refl .zero)) := rfl
theorem goodDerives : Derives .pa [] q := verify_derives goodExact
theorem wrongTarget : verified qbad good [] = none := rfl
theorem wrongRoot : verified q good [true] = none := rfl
theorem wrongRootContext : verified q [⟨[],[q],q,.hyp⟩] [] = none := rfl
theorem duplicateKey : verified q [goodRow,goodRow] [] = none := rfl
theorem forwardKey :
 verified q [⟨[],[],q,.dne [true]⟩,⟨[true],[],q,.law (.refl .zero)⟩] [true] = none := rfl
theorem missingChild : verified q [⟨[],[],q,.dne [false]⟩] [] = none := rfl
theorem wrongChildGoal :
 verified q [goodRow,⟨[true],[],q,.app q [] []⟩] [true]=none := rfl
theorem wrongChildContext :
 verified (.imp q q) [goodRow,⟨[true],[],.imp q q,.intro []⟩] [true]=none := rfl
theorem wrongLaw : verified qbad [⟨[],[],qbad,.law (.refl .zero)⟩] []=none := rfl
theorem wrongSpec :
 verified qbad [⟨[],[],qbad,.specN (.eq (.var 0) (.var 0)) .zero [false]⟩] []=none := rfl
theorem wrongPAInduction :
 verified ((Form.mem .zero 0).inductionAx) [⟨[],[],(Form.mem .zero 0).inductionAx,.ind (.mem .zero 0)⟩] []=none := rfl
theorem rootMustBeLast :
 verified q [goodRow,⟨[true],[],q,.law (.refl .zero)⟩] []=none := rfl
#print axioms goodExact
#print axioms goodDerives
#print axioms wrongTarget
#print axioms wrongRoot
#print axioms wrongRootContext
#print axioms duplicateKey
#print axioms forwardKey
#print axioms missingChild
#print axioms wrongChildGoal
#print axioms wrongChildContext
#print axioms wrongLaw
#print axioms wrongSpec
#print axioms wrongPAInduction
#print axioms rootMustBeLast
end CompactNegative
