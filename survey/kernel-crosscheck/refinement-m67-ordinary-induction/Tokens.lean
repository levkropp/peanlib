import Bytes
import Decimal
namespace CanonicalJson

theorem escapeByte_not_quote_head (c : Nat) (tail rest : List Nat) :
    escapeByte c ++ tail ≠ 34::rest := by
  by_cases h34 : c=34 <;> by_cases h92 : c=92 <;> by_cases h10 : c=10 <;>
  by_cases h13 : c=13 <;> by_cases hc : c<32 <;> simp [escapeByte,h34,h92,h10,h13,hc]

theorem escaped_delimited_prefix {xs ys a b : List Nat}
    (h : escape xs ++ 34::a = escape ys ++ 34::b) :
    xs=ys ∧ a=b := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simpa [escape] using h
    | cons y ys =>
      change 34::a = escapeByte y ++ escape ys ++ 34::b at h
      exact False.elim (escapeByte_not_quote_head y (escape ys ++ 34::b) a
        (by simpa [List.append_assoc] using h.symm))
  | cons x xs ih =>
    cases ys with
    | nil =>
      change escapeByte x ++ escape xs ++ 34::a = 34::b at h
      exact False.elim (escapeByte_not_quote_head x (escape xs ++ 34::a) b
        (by simpa [List.append_assoc] using h))
    | cons y ys =>
      have h' := congrArg unescapeOne h
      rw [escape_cons,escape_cons,List.append_assoc,List.append_assoc,
        unescapeOne_append,unescapeOne_append] at h'
      obtain ⟨xy,t⟩ := Prod.mk.inj (Option.some.inj h')
      obtain ⟨e,tail⟩ := ih t
      exact ⟨by rw [xy,e],tail⟩

theorem quoted_prefix {xs ys a b : List Nat}
    (h : quoted xs ++ a = quoted ys ++ b) :
    xs=ys ∧ a=b := by
  have h' : escape xs ++ 34::a = escape ys ++ 34::b := by
    simpa [quoted,List.append_assoc] using h
  exact escaped_delimited_prefix h'

def NoDigitHead : List Nat → Prop
  | [] => True
  | c::_ => isDigit c = false

theorem take_digits_append {xs ys : List Nat}
    (hx : ∀ c ∈ xs, isDigit c = true) (hy : NoDigitHead ys) :
    List.takeWhile isDigit (xs++ys) = xs := by
  induction xs with
  | nil => cases ys <;> simp_all [NoDigitHead]
  | cons c cs ih =>
    simp [List.takeWhile_cons,hx c (by simp),ih (fun b hb => hx b (by simp [hb]))]

theorem decimal_prefix {x y : Nat} {a b : List Nat}
    (ha : NoDigitHead a) (hb : NoDigitHead b)
    (h : decimal x ++ a = decimal y ++ b) :
    x=y ∧ a=b := by
  have q := congrArg (List.takeWhile isDigit) h
  rw [take_digits_append (decimal_is_digit x) ha,
      take_digits_append (decimal_is_digit y) hb] at q
  have xy := decimal_injective q
  subst y
  exact ⟨rfl,List.append_cancel_left h⟩

inductive Punct where
  | lbrace | rbrace | lbrack | rbrack | comma | colon
  deriving DecidableEq, Repr

def Punct.byte : Punct → Nat
  | .lbrace => 123
  | .rbrace => 125
  | .lbrack => 91
  | .rbrack => 93
  | .comma => 44
  | .colon => 58

inductive Token where
  | punct (p : Punct)
  | str (s : List Nat)
  | num (n : Nat)
  | bool (b : Bool)
  deriving DecidableEq, Repr

def renderToken : Token → List Nat
  | .punct p => [p.byte]
  | .str s => quoted s
  | .num n => decimal n
  | .bool true => [116,114,117,101]
  | .bool false => [102,97,108,115,101]

def Token.kind : Token → Nat
  | .str _ => 0
  | .num _ => 1
  | .bool _ => 2
  | .punct _ => 3

def byteClass : Nat → Nat := fun c =>
  if c=34 then 0 else if isDigit c then 1 else if c=116 ∨ c=102 then 2 else 3

def headClass : List Nat → Nat
  | [] => 4
  | c::_ => byteClass c

theorem renderToken_nonempty (t : Token) : renderToken t ≠ [] := by
  cases t with
  | punct p => simp [renderToken]
  | str s => simp [renderToken,quoted]
  | num n => exact decimal_nonempty n
  | bool b => cases b <;> simp [renderToken]

theorem render_head_class (t : Token) (rest : List Nat) :
    headClass (renderToken t ++ rest) = t.kind := by
  cases t with
  | punct p => cases p <;> rfl
  | str s => rfl
  | bool b => cases b <;> rfl
  | num n =>
    change headClass (decimal n ++ rest) = 1
    cases h : decimal n with
    | nil => exact False.elim (decimal_nonempty n h)
    | cons c cs =>
      have hc := decimal_is_digit n c (by rw [h]; simp)
      have hd : 48 ≤ c ∧ c < 58 := of_decide_eq_true hc
      have h34 : c ≠ 34 := by omega
      simp [headClass,byteClass,h34,hc]

def Boundary (t : Token) (rest : List Nat) : Prop :=
  match t with
  | .num _ => NoDigitHead rest
  | _ => True

theorem token_prefix {x y : Token} {a b : List Nat}
    (ha : Boundary x a) (hb : Boundary y b)
    (h : renderToken x ++ a = renderToken y ++ b) :
    x=y ∧ a=b := by
  have tag : x.kind=y.kind := by
    rw [← render_head_class x a, ← render_head_class y b,h]
  cases x with
  | punct p =>
    cases y <;> simp [Token.kind] at tag
    case punct q =>
      cases p <;> cases q <;> simp_all [renderToken,Punct.byte]
  | str s =>
    cases y <;> simp [Token.kind] at tag
    case str t =>
      obtain ⟨e,r⟩ := quoted_prefix h
      exact ⟨congrArg Token.str e,r⟩
  | num n =>
    cases y <;> simp [Token.kind] at tag
    case num m =>
      obtain ⟨e,r⟩ := decimal_prefix ha hb h
      exact ⟨congrArg Token.num e,r⟩
  | bool v =>
    cases y <;> simp [Token.kind] at tag
    case bool w =>
      cases v <;> cases w <;> simp_all [renderToken]

def renderTokens (ts : List Token) : List Nat := ts.flatMap renderToken

def SafeTokens : List Token → Prop
  | [] => True
  | t::ts => Boundary t (renderTokens ts) ∧ SafeTokens ts

theorem renderTokens_injective {xs ys : List Token} (hx : SafeTokens xs) (hy : SafeTokens ys)
    (h : renderTokens xs = renderTokens ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hh : [] = renderToken y ++ renderTokens ys := h
      exact False.elim (renderToken_nonempty y (List.append_eq_nil_iff.mp hh.symm).1)
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hh : renderToken x ++ renderTokens xs = [] := h
      exact False.elim (renderToken_nonempty x (List.append_eq_nil_iff.mp hh).1)
    | cons y ys =>
      obtain ⟨e,r⟩ := token_prefix hx.1 hy.1 h
      rw [e,ih hx.2 hy.2 r]

#print axioms quoted_prefix
#print axioms decimal_prefix
#print axioms token_prefix
#print axioms renderTokens_injective
end CanonicalJson

