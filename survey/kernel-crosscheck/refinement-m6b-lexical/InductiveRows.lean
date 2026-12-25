import Rows
namespace CanonicalJson

def jsonList {α : Type} (f : α → JVal) : List α → JItems
  | [] => .nil
  | a::as => .cons (f a) (jsonList f as)

theorem jsonList_inj {α : Type} {f : α → JVal} (hf : ∀ a b, f a=f b → a=b)
    {a b : List α} (h : jsonList f a=jsonList f b) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [jsonList]
  | cons x xs ih =>
    cases b with
    | nil => simp [jsonList] at h
    | cons y ys =>
      simp [jsonList] at h
      rw [hf _ _ h.1,ih h.2]

structure IndType where
  all : List Nat
  ctors : List Nat
  recFlag : Bool
  reflexive : Bool
  unsafeFlag : Bool
  ls : List Nat
  n : Nat
  indices : Nat
  nested : Nat
  params : Nat
  ty : Nat

def IndType.json (x : IndType) : JVal :=
  (JVal.obj (JFields.cons [97,108,108] (JVal.arr (nums x.all)) (JFields.cons [99,116,111,114,115] (JVal.arr (nums x.ctors)) (JFields.cons [105,115,82,101,99] (JVal.bool x.recFlag) (JFields.cons [105,115,82,101,102,108,101,120,105,118,101] (JVal.bool x.reflexive) (JFields.cons [105,115,85,110,115,97,102,101] (JVal.bool x.unsafeFlag) (JFields.cons [108,101,118,101,108,80,97,114,97,109,115] (JVal.arr (nums x.ls)) (JFields.cons [110,97,109,101] (JVal.num x.n) (JFields.cons [110,117,109,73,110,100,105,99,101,115] (JVal.num x.indices) (JFields.cons [110,117,109,78,101,115,116,101,100] (JVal.num x.nested) (JFields.cons [110,117,109,80,97,114,97,109,115] (JVal.num x.params) (JFields.cons [116,121,112,101] (JVal.num x.ty) JFields.nil))))))))))))

theorem IndType.json_injective (a b : IndType) (h : a.json=b.json) : a=b := by
  cases a; cases b
  simp only [IndType.json,JVal.obj.injEq,JFields.cons.injEq,JVal.num.injEq,JVal.bool.injEq,JVal.arr.injEq] at h
  simp_all
  all_goals grind [nums_eq]

structure Ctor where
  cidx : Nat
  induct : Nat
  unsafeFlag : Bool
  ls : List Nat
  n : Nat
  fields : Nat
  params : Nat
  ty : Nat

def Ctor.json (x : Ctor) : JVal :=
  (JVal.obj (JFields.cons [99,105,100,120] (JVal.num x.cidx) (JFields.cons [105,110,100,117,99,116] (JVal.num x.induct) (JFields.cons [105,115,85,110,115,97,102,101] (JVal.bool x.unsafeFlag) (JFields.cons [108,101,118,101,108,80,97,114,97,109,115] (JVal.arr (nums x.ls)) (JFields.cons [110,97,109,101] (JVal.num x.n) (JFields.cons [110,117,109,70,105,101,108,100,115] (JVal.num x.fields) (JFields.cons [110,117,109,80,97,114,97,109,115] (JVal.num x.params) (JFields.cons [116,121,112,101] (JVal.num x.ty) JFields.nil)))))))))

theorem Ctor.json_injective (a b : Ctor) (h : a.json=b.json) : a=b := by
  cases a; cases b
  simp only [Ctor.json,JVal.obj.injEq,JFields.cons.injEq,JVal.num.injEq,JVal.bool.injEq,JVal.arr.injEq] at h
  simp_all
  all_goals grind [nums_eq]

structure RecRule where
  ctor : Nat
  fields : Nat
  rhs : Nat

def RecRule.json (x : RecRule) : JVal :=
  (JVal.obj (JFields.cons [99,116,111,114] (JVal.num x.ctor) (JFields.cons [110,102,105,101,108,100,115] (JVal.num x.fields) (JFields.cons [114,104,115] (JVal.num x.rhs) JFields.nil))))

theorem RecRule.json_injective (a b : RecRule) (h : a.json=b.json) : a=b := by
  cases a; cases b
  simp only [RecRule.json,JVal.obj.injEq,JFields.cons.injEq,JVal.num.injEq,JVal.bool.injEq,JVal.arr.injEq] at h
  simp_all
  all_goals grind [nums_eq]

structure Recursor where
  all : List Nat
  unsafeFlag : Bool
  k : Bool
  ls : List Nat
  n : Nat
  indices : Nat
  minors : Nat
  motives : Nat
  params : Nat
  rules : List RecRule
  ty : Nat

def Recursor.json (x : Recursor) : JVal :=
  (JVal.obj (JFields.cons [97,108,108] (JVal.arr (nums x.all)) (JFields.cons [105,115,85,110,115,97,102,101] (JVal.bool x.unsafeFlag) (JFields.cons [107] (JVal.bool x.k) (JFields.cons [108,101,118,101,108,80,97,114,97,109,115] (JVal.arr (nums x.ls)) (JFields.cons [110,97,109,101] (JVal.num x.n) (JFields.cons [110,117,109,73,110,100,105,99,101,115] (JVal.num x.indices) (JFields.cons [110,117,109,77,105,110,111,114,115] (JVal.num x.minors) (JFields.cons [110,117,109,77,111,116,105,118,101,115] (JVal.num x.motives) (JFields.cons [110,117,109,80,97,114,97,109,115] (JVal.num x.params) (JFields.cons [114,117,108,101,115] (JVal.arr (jsonList RecRule.json x.rules)) (JFields.cons [116,121,112,101] (JVal.num x.ty) JFields.nil))))))))))))

theorem Recursor.json_injective (a b : Recursor) (h : a.json=b.json) : a=b := by
  cases a; cases b
  simp only [Recursor.json,JVal.obj.injEq,JFields.cons.injEq,JVal.num.injEq,JVal.bool.injEq,JVal.arr.injEq] at h
  simp_all
  grind [nums_eq,jsonList_inj RecRule.json_injective]

structure IndBlock where
  ctors : List Ctor
  recs : List Recursor
  types : List IndType

def IndBlock.row (b : IndBlock) : Row :=
  .inductiveR (jsonList Ctor.json b.ctors) (jsonList Recursor.json b.recs) (jsonList IndType.json b.types)

theorem IndBlock.row_injective {a b : IndBlock} (h : a.row=b.row) : a=b := by
  cases a; cases b
  simp [IndBlock.row] at h
  obtain ⟨e1,e2,e3⟩ := h
  have h1 := jsonList_inj Ctor.json_injective e1
  have h2 := jsonList_inj Recursor.json_injective e2
  have h3 := jsonList_inj IndType.json_injective e3
  simp_all

theorem IndBlock.byte_identity {a b : IndBlock} (h : a.row.json.bytes=b.row.json.bytes) : a=b :=
  IndBlock.row_injective (Row.byte_identity h)

#print axioms IndBlock.byte_identity
end CanonicalJson

