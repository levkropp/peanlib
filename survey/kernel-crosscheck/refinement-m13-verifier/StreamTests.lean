import BoundStream
open PAData

def good : String :=
  "M12-CONSTRUCTOR-1 8
C 1
C 6
A 1 0
A 2 0
C 11
A 4 0
C 20
A 6 5
T 3
P 7
"
def badGoal : String :=
  "M12-CONSTRUCTOR-1 9
C 1
C 6
A 1 0
A 2 0
C 11
A 4 0
C 20
A 6 5
C 5
T 8
P 7
"
def test (s : String) : Bool := match parseStream s with
  | .ok p => (checkBound p).isSome
  | .error _ => false
def parsed (s : String) : Bool := (parseStream s).isOk
#eval test good
#eval test badGoal
#eval parsed (good.replace "C 1
" "C 01
")
#eval parsed (good.replace "C 1
" "C 31
")
#eval parsed (good.replace "A 1 0" "A 2 0")
#eval parsed (good.replace "T 3" "T 8")
#eval parsed (good ++ "P 7
")
#eval test (good.replace "T 3" "T 0")
#eval test (good.replace "P 7" "P 3")