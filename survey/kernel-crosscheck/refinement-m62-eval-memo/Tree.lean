import Frame
namespace CanonicalJson

mutual
inductive JVal where
  | str (s : List Nat)
  | num (n : Nat)
  | bool (b : Bool)
  | arr (xs : JItems)
  | obj (xs : JFields)
inductive JItems where
  | nil
  | cons (x : JVal) (tail : JItems)
inductive JFields where
  | nil
  | cons (key : List Nat) (value : JVal) (tail : JFields)
end

-- A sibling separator is carried explicitly by the surrounding list.
mutual
def JVal.tokens : JVal → List Token
  | .str s => [.str s]
  | .num n => [.num n]
  | .bool b => [.bool b]
  | .arr xs => .punct .lbrack :: xs.tokens
  | .obj xs => .punct .lbrace :: xs.tokens

def JItems.tokens : JItems → List Token
  | .nil => [.punct .rbrack]
  | .cons v .nil => v.tokens ++ [.punct .rbrack]
  | .cons v (tail@(.cons _ _)) => v.tokens ++ .punct .comma :: tail.tokens

def JFields.tokens : JFields → List Token
  | .nil => [.punct .rbrace]
  | .cons k v .nil => .str k :: .punct .colon :: v.tokens ++ [.punct .rbrace]
  | .cons k v (tail@(.cons _ _ _)) => .str k :: .punct .colon :: v.tokens ++ .punct .comma :: tail.tokens
end

theorem JVal.tokens_nonempty (v : JVal) : v.tokens ≠ [] := by
  cases v <;> simp [JVal.tokens]

theorem JVal.tokens_notClose (v : JVal) (a b : List Token) :
    (v.tokens ++ a ≠ .punct .rbrack :: b) ∧
    (v.tokens ++ a ≠ .punct .rbrace :: b) := by
  cases v <;> simp [JVal.tokens]

mutual
theorem JVal.prefix (v w : JVal) (a b : List Token)
    (h : v.tokens ++ a = w.tokens ++ b) : v=w ∧ a=b := by
  cases v <;> cases w <;> simp [JVal.tokens] at h
  case str.str => exact ⟨by rw [h.1],h.2⟩
  case num.num => exact ⟨by rw [h.1],h.2⟩
  case bool.bool => exact ⟨by rw [h.1],h.2⟩
  case arr.arr v w => obtain ⟨e,r⟩ := JItems.prefix v w a b h; exact ⟨by rw [e],r⟩
  case obj.obj v w => obtain ⟨e,r⟩ := JFields.prefix v w a b h; exact ⟨by rw [e],r⟩
termination_by sizeOf v

theorem JItems.prefix (v w : JItems) (a b : List Token)
    (h : v.tokens ++ a = w.tokens ++ b) : v=w ∧ a=b := by
  cases v with
  | nil =>
    cases w with
    | nil => exact ⟨rfl,by simpa [JItems.tokens] using h⟩
    | cons x xs =>
      cases xs <;> exact False.elim ((JVal.tokens_notClose x _ a).1 (by simpa [JItems.tokens,List.append_assoc] using h.symm))
  | cons x xs =>
    cases w with
    | nil =>
      cases xs <;> exact False.elim ((JVal.tokens_notClose x _ b).1 (by simpa [JItems.tokens,List.append_assoc] using h))
    | cons y ys =>
      cases xs <;> cases ys
      case nil.nil =>
        obtain ⟨e,r⟩ := JVal.prefix x y _ _ (by simpa [JItems.tokens,List.append_assoc] using h)
        exact ⟨by rw [e],by simpa using r⟩
      case nil.cons =>
        obtain ⟨_,r⟩ := JVal.prefix x y _ _ (by simpa [JItems.tokens,List.append_assoc] using h)
        simp at r
      case cons.nil =>
        obtain ⟨_,r⟩ := JVal.prefix x y _ _ (by simpa [JItems.tokens,List.append_assoc] using h)
        simp at r
      case cons.cons x' xs' y' ys' =>
        obtain ⟨e,r⟩ := JVal.prefix x y _ _ (by simpa [JItems.tokens,List.append_assoc] using h)
        have rr : (JItems.cons x' xs').tokens ++ a = (JItems.cons y' ys').tokens ++ b := by simpa using r
        obtain ⟨et,rt⟩ := JItems.prefix (.cons x' xs') (.cons y' ys') a b rr
        exact ⟨by rw [e,et],rt⟩
termination_by sizeOf v

theorem JFields.prefix (v w : JFields) (a b : List Token)
    (h : v.tokens ++ a = w.tokens ++ b) : v=w ∧ a=b := by
  cases v with
  | nil =>
    cases w with
    | nil => exact ⟨rfl,by simpa [JFields.tokens] using h⟩
    | cons k x xs => cases xs <;> simp [JFields.tokens] at h
  | cons k x xs =>
    cases w with
    | nil => cases xs <;> simp [JFields.tokens] at h
    | cons l y ys =>
      cases xs <;> cases ys <;> simp only [JFields.tokens,List.cons_append,List.append_assoc,List.cons.injEq,Token.str.injEq,and_true,true_and] at h
      case nil.nil =>
        obtain ⟨e,r⟩ := JVal.prefix x y _ _ h.2
        exact ⟨by rw [h.1,e],by simpa using r⟩
      case nil.cons =>
        obtain ⟨_,r⟩ := JVal.prefix x y _ _ h.2
        simp at r
      case cons.nil =>
        obtain ⟨_,r⟩ := JVal.prefix x y _ _ h.2
        simp at r
      case cons.cons k' x' xs' l' y' ys' =>
        obtain ⟨e,r⟩ := JVal.prefix x y _ _ h.2
        have rr : (JFields.cons k' x' xs').tokens ++ a = (JFields.cons l' y' ys').tokens ++ b := by simpa using r
        obtain ⟨et,rt⟩ := JFields.prefix (.cons k' x' xs') (.cons l' y' ys') a b rr
        exact ⟨by rw [h.1,e,et],rt⟩
termination_by sizeOf v
end

theorem JVal.token_injective {v w : JVal} (h : v.tokens=w.tokens) : v=w :=
  (JVal.prefix v w [] [] (by simpa using h)).1

theorem safe_punct (p : Punct) {tail : List Token} (h : SafeTokens tail) :
    SafeTokens (.punct p::tail) := ⟨True.intro,h⟩

theorem safe_str (s : List Nat) {tail : List Token} (h : SafeTokens tail) :
    SafeTokens (.str s::tail) := ⟨True.intro,h⟩

theorem punct_noDigit (p : Punct) (tail : List Token) :
    NoDigitHead (renderTokens (.punct p::tail)) := by
  cases p <;> rfl

mutual
theorem JVal.safeAppend (v : JVal) (tail : List Token) (h : SafeTokens tail)
    (hn : NoDigitHead (renderTokens tail)) : SafeTokens (v.tokens ++ tail) := by
  cases v with
  | str s => simpa [JVal.tokens] using safe_str s h
  | num n => simp [JVal.tokens,SafeTokens,Boundary,hn,h]
  | bool b => simp [JVal.tokens,SafeTokens,Boundary,h]
  | arr xs => simpa [JVal.tokens] using safe_punct .lbrack (JItems.safeAppend xs tail h)
  | obj xs => simpa [JVal.tokens] using safe_punct .lbrace (JFields.safeAppend xs tail h)
termination_by sizeOf v

theorem JItems.safeAppend (v : JItems) (tail : List Token) (h : SafeTokens tail) :
    SafeTokens (v.tokens ++ tail) := by
  cases v with
  | nil => simpa [JItems.tokens] using safe_punct .rbrack h
  | cons x xs =>
    cases xs with
    | nil =>
      simpa [JItems.tokens,List.append_assoc] using
        JVal.safeAppend x (.punct .rbrack::tail) (safe_punct .rbrack h) (punct_noDigit .rbrack tail)
    | cons x' xs' =>
      let ts := (JItems.cons x' xs').tokens ++ tail
      have hh := JItems.safeAppend (.cons x' xs') tail h
      simpa [JItems.tokens,List.append_assoc,ts] using
        JVal.safeAppend x (.punct .comma::ts) (safe_punct .comma hh) (punct_noDigit .comma ts)
termination_by sizeOf v

theorem JFields.safeAppend (v : JFields) (tail : List Token) (h : SafeTokens tail) :
    SafeTokens (v.tokens ++ tail) := by
  cases v with
  | nil => simpa [JFields.tokens] using safe_punct .rbrace h
  | cons k x xs =>
    cases xs with
    | nil =>
      simpa [JFields.tokens,List.append_assoc] using safe_str k (safe_punct .colon
        (JVal.safeAppend x (.punct .rbrace::tail) (safe_punct .rbrace h) (punct_noDigit .rbrace tail)))
    | cons k' x' xs' =>
      let ts := (JFields.cons k' x' xs').tokens ++ tail
      have hh := JFields.safeAppend (.cons k' x' xs') tail h
      simpa [JFields.tokens,List.append_assoc,ts] using safe_str k (safe_punct .colon
        (JVal.safeAppend x (.punct .comma::ts) (safe_punct .comma hh) (punct_noDigit .comma ts)))
termination_by sizeOf v
end

theorem JVal.safe (v : JVal) : SafeTokens v.tokens := by
  simpa using JVal.safeAppend v [] True.intro True.intro

def JVal.bytes (v : JVal) : List Nat := renderTokens v.tokens

theorem JVal.bytes_injective {v w : JVal} (h : v.bytes=w.bytes) : v=w :=
  JVal.token_injective (renderTokens_injective v.safe w.safe h)

theorem jsonStreamIdentity {a b : List JVal}
    (h : frame (a.map JVal.bytes)=frame (b.map JVal.bytes)) : a=b := by
  have hh : a.map JVal.tokens = b.map JVal.tokens := record_stream_injective
    (by intro r hr; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr; exact v.safe)
    (by intro r hr; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr; exact v.safe)
    (by rw [List.map_map,List.map_map]; exact h)
  clear h
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at hh
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at hh
      rw [JVal.token_injective hh.1,ih hh.2]

#print axioms JVal.token_injective
#print axioms JVal.safe
#print axioms JVal.bytes_injective
#print axioms jsonStreamIdentity
end CanonicalJson

