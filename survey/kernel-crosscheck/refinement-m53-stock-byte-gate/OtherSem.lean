import OtherParseA
import OtherParseB
namespace RustOther
open SleanMetadata RustBuild RustWord
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false
structure MEnv where
  vals : Var→Val
  a : Packed
  b : Packed
  c : Packed

def MEnv.row (env : MEnv) : Kid→Packed
  | .a => env.a | .b => env.b | .c => env.c

def MEnv.set (env : MEnv) (v : Var) (x : Val) : MEnv :=
  {env with vals:=fun k => if k=v then x else env.vals k}

def input (i rawFvar levelFlags : Nat) (nondep : Bool) (a b c : Packed) : MEnv :=
  ⟨fun v =>
    match v with
    | .index => .num i | .rawFVar => .num rawFvar | .levelFlags => .num levelFlags
    | .nondep => .bool nondep | .flagInput => .num levelFlags | _ => .num 0,
   a,b,c⟩

def evalM (ops : Ops) (convert : Nat→Option Nat) (env : MEnv) : MExpr→Option Val
  | .num n => some (.num n)
  | .bool b => some (.bool b)
  | .ref v => some (env.vals v)
  | .satAdd1 a => do pure (.num (min ((← RustWord.num (← evalM ops convert env a))+1) wordMax))
  | .shl a b => do pure (.num ((← RustWord.num (← evalM ops convert env a)) <<< (← RustWord.num (← evalM ops convert env b))))
  | .band a b => do pure (.num ((← RustWord.num (← evalM ops convert env a)) &&& (← RustWord.num (← evalM ops convert env b))))
  | .bor a b => do pure (.num ((← RustWord.num (← evalM ops convert env a)) ||| (← RustWord.num (← evalM ops convert env b))))
  | .eq a b => do pure (.bool (decide ((← evalM ops convert env a)=(← evalM ops convert env b))))
  | .ne a b => do pure (.bool (decide ((← evalM ops convert env a)≠(← evalM ops convert env b))))
  | .lt a b => do pure (.bool (decide ((← RustWord.num (← evalM ops convert env a))<(← RustWord.num (← evalM ops convert env b)))))
  | .ite c a b => do if (← RustWord.bool (← evalM ops convert env c)) then evalM ops convert env a else evalM ops convert env b
  | .flags c => do pure (.num (← ops.flags (env.row c)))
  | .range c => do pure (.num (← ops.range (env.row c)))
  | .parent c => do pure (.num (← ops.parent (env.row c)))
  | .wider a b => do pure (.num (← ops.wider (env.row a) (env.row b)))
  | .under a => do pure (.num (← ops.under (← RustWord.num (← evalM ops convert env a))))
  | .max a b => do pure (.num (max (← RustWord.num (← evalM ops convert env a)) (← RustWord.num (← evalM ops convert env b))))
  | .levelConvert a => do pure (.num (← convert (← RustWord.num (← evalM ops convert env a))))

def levelSource (f : Nat) : Option Nat := do
  let [c1,v1,c2,v2] ← parseFragment levelFlagsTemplate ExactOther.levelFlagsRust | none
  let env := input 0 0 f false zeroPacked zeroPacked zeroPacked
  let first ← if (← RustWord.bool (← evalM modelOps (some ∘ levelExprFlags) env c1)) then
    RustWord.num (← evalM modelOps (some ∘ levelExprFlags) env v1) else some 0
  let env' := env.set .flagAccum (.num first)
  let second ← if (← RustWord.bool (← evalM modelOps (some ∘ levelExprFlags) env' c2)) then
    RustWord.num (← evalM modelOps (some ∘ levelExprFlags) env' v2) else some 0
  pure (first|||second)

theorem and_pow_mask (n i : Nat) :
    n &&& (2^i) = if n.testBit i then 2^i else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.testBit_two_pow]
  by_cases h : i=j
  · subst j
    cases h' : n.testBit i <;> simp [h',Nat.testBit_two_pow]
  · cases h' : n.testBit i <;> simp [h,h',Nat.testBit_two_pow]

theorem level_convert_semantics (f : Nat) : levelSource f=some (levelExprFlags f) := by
  unfold levelSource
  rw [level_flags_parse]
  have h1 : f &&& 1=if f.testBit 0 then 1 else 0 := and_pow_mask f 0
  have h2 : f &&& 2=if f.testBit 1 then 2 else 0 := and_pow_mask f 1
  cases hb1 : f.testBit 0 <;> cases hb2 : f.testBit 1 <;>
    simp [hb1,hb2] at h1 h2 <;>
    simp [flagExprs,evalM,input,RustWord.num,RustWord.bool,MEnv.set,h1,h2,levelExprFlags,hb1,hb2]

def assign (ops : Ops) (env : MEnv) (vars : List Var) (es : List MExpr) :
    Option (MEnv×List MExpr) :=
  match vars,es with
  | [],es => some (env,es)
  | v::vs,e::es => do
    let x ← evalM ops levelSource env e
    assign ops (env.set v x) vs es
  | _,[] => none

def runPack (isLet : Bool) (env : MEnv) (vs : List Var) (es : List MExpr) : Option Packed := do
  let (env,es) ← assign parsedOps env vs es
  let [extra,flags,range,support] := es | none
  let extra ← RustWord.bool (← evalM parsedOps levelSource env extra)
  let flags ← RustWord.num (← evalM parsedOps levelSource env flags)
  let range ← RustWord.num (← evalM parsedOps levelSource env range)
  let support ← RustWord.num (← evalM parsedOps levelSource env support)
  executeMake ExactWords.makeRust isLet extra flags range support

def executeBranch (template : List Part) (src : List Nat) (isLet : Bool) (env : MEnv) (vs : List Var) : Option Packed := do
  runPack isLet env vs (← parseFragment template src)

def emptyInput : MEnv := input 0 0 0 false zeroPacked zeroPacked zeroPacked

theorem bvar_source_semantics (i : Nat) :
    executeBranch bvarTemplate ExactOther.bvarRust false (input i 0 0 false zeroPacked zeroPacked zeroPacked) [.lbr,.sup] =
      some (nativeMake false false 0 (min (i+1) wordMax) (if i<31 then 1 <<< i else wordMax)) := by
  unfold executeBranch
  rw [bvar_parse]
  simp [runPack,assign,bvarExprs,evalM,input,MEnv.set,RustWord.bool,RustWord.num,actual_make_semantics,supportMax,supportNone]
  split <;> rfl

theorem fvar_source_semantics (raw : Nat) :
    executeBranch fvarTemplate ExactOther.fvarRust false (input 0 raw 0 false zeroPacked zeroPacked zeroPacked) [.own,.flags] =
      some (nativeMake false false (1 ||| if raw &&& halfWord=0 then 32 else 0) 0 0) := by
  unfold executeBranch
  rw [fvar_parse]
  simp [runPack,assign,fvarExprs,evalM,input,MEnv.set,RustWord.bool,RustWord.num,actual_make_semantics]
  by_cases h : raw &&& halfWord=0 <;> simp [h,runPack,assign,fvarExprs,evalM,input,MEnv.set,RustWord.bool,RustWord.num,actual_make_semantics]

theorem mvar_source_semantics :
    executeBranch mvarTemplate ExactOther.mvarRust false emptyInput []=
      some (nativeMake false false 2 0 0) := by
  unfold executeBranch
  rw [mvar_parse]
  simp [runPack,assign,mvarExprs,evalM,RustWord.bool,RustWord.num,actual_make_semantics]

theorem sort_source_semantics (f : Nat) :
    executeBranch sortTemplate ExactOther.sortRust false (input 0 0 f false zeroPacked zeroPacked zeroPacked) [.flags]=
      some (nativeMake false false (levelExprFlags f) 0 0) := by
  unfold executeBranch
  rw [sort_parse]
  simp [runPack,assign,levelExprs,evalM,input,MEnv.set,RustWord.bool,RustWord.num,level_convert_semantics,actual_make_semantics]

theorem const_source_semantics (f : Nat) :
    executeBranch constTemplate ExactOther.constRust false (input 0 0 f false zeroPacked zeroPacked zeroPacked) [.flags]=
      some (nativeMake false false (levelExprFlags f) 0 0) := by
  unfold executeBranch
  rw [const_parse]
  simp [runPack,assign,levelExprs,evalM,input,MEnv.set,RustWord.bool,RustWord.num,level_convert_semantics,actual_make_semantics]

theorem let_source_semantics (a b c : Packed) (nondep : Bool) :
    executeBranch letTemplate ExactOther.letRust true (input 0 0 0 nondep a b c) [.flags,.lbr]=
      some (nativeMake true nondep (nativeFlags a ||| nativeFlags b ||| nativeFlags c)
        (max (nativeWider a b) (nativeUnder (nativeRange c))) supportNone) := by
  unfold executeBranch
  rw [let_parse]
  simp [runPack,assign,letExprs,evalM,input,MEnv.set,RustWord.bool,RustWord.num,parsed_ops_exact,modelOps,MEnv.row,actual_make_semantics]

theorem nat_small_source_semantics :
    executeBranch natSmallTemplate ExactOther.natSmallRust false emptyInput []=
      some (nativeMake false false 0 0 0) := by
  unfold executeBranch
  rw [nat_small_parse]
  simp [runPack,assign,plainExprs,evalM,RustWord.bool,RustWord.num,actual_make_semantics]

theorem nat_big_source_semantics :
    executeBranch natBigTemplate ExactOther.natBigRust false emptyInput []=
      some (nativeMake false true 0 0 0) := by
  unfold executeBranch
  rw [nat_big_parse]
  simp [runPack,assign,plainExprs,evalM,RustWord.bool,RustWord.num,actual_make_semantics]

theorem str_source_semantics :
    executeBranch strTemplate ExactOther.strRust false emptyInput []=
      some (nativeMake false false 0 0 0) := by
  unfold executeBranch
  rw [str_parse]
  simp [runPack,assign,plainExprs,evalM,RustWord.bool,RustWord.num,actual_make_semantics]

theorem mdata_source_semantics (a : Packed) :
    executeBranch mdataTemplate ExactOther.mdataRust false (input 0 0 0 false a zeroPacked zeroPacked) []=
      some (nativeMake false false (nativeFlags a) (nativeRange a) (nativeSupportForParent a)) := by
  unfold executeBranch
  rw [mdata_parse]
  simp [runPack,assign,passExprs,evalM,input,MEnv.set,RustWord.bool,RustWord.num,parsed_ops_exact,modelOps,MEnv.row,actual_make_semantics]

theorem proj_source_semantics (a : Packed) :
    executeBranch projTemplate ExactOther.projRust false (input 0 0 0 false a zeroPacked zeroPacked) []=
      some (nativeMake false false (nativeFlags a) (nativeRange a) (nativeSupportForParent a)) := by
  unfold executeBranch
  rw [proj_parse]
  simp [runPack,assign,passExprs,evalM,input,MEnv.set,RustWord.bool,RustWord.num,parsed_ops_exact,modelOps,MEnv.row,actual_make_semantics]

#print axioms level_convert_semantics
#print axioms bvar_source_semantics
#print axioms fvar_source_semantics
#print axioms mvar_source_semantics
#print axioms sort_source_semantics
#print axioms const_source_semantics
#print axioms let_source_semantics
#print axioms nat_small_source_semantics
#print axioms nat_big_source_semantics
#print axioms str_source_semantics
#print axioms mdata_source_semantics
#print axioms proj_source_semantics
end RustOther
