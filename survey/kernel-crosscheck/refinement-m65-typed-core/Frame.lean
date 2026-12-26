import Tokens
namespace CanonicalJson

def NoLF (xs : List Nat) : Prop := ∀ c ∈ xs, c ≠ 10

theorem noLF_append {a b : List Nat} (ha : NoLF a) (hb : NoLF b) : NoLF (a++b) := by
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · exact ha c h
  · exact hb c h

theorem hex_ne_lf (c : Nat) : hex c ≠ 10 := by
  unfold hex
  split <;> omega

theorem escapeByte_noLF (c : Nat) : NoLF (escapeByte c) := by
  by_cases h34 : c=34 <;> by_cases h92 : c=92 <;> by_cases h10 : c=10 <;>
  by_cases h13 : c=13 <;> by_cases hc : c<32 <;>
  simp [escapeByte,NoLF,hex_ne_lf,h34,h92,h10,h13,hc]

theorem escape_noLF (xs : List Nat) : NoLF (escape xs) := by
  induction xs with
  | nil => simp [escape,NoLF]
  | cons c cs ih => rw [escape_cons]; exact noLF_append (escapeByte_noLF c) ih

theorem quoted_noLF (xs : List Nat) : NoLF (quoted xs) := by
  unfold quoted
  apply noLF_append
  · exact noLF_append (by simp [NoLF]) (escape_noLF xs)
  · simp [NoLF]

theorem decimal_noLF (n : Nat) : NoLF (decimal n) := by
  intro c hc
  have hd : 48 ≤ c ∧ c < 58 := of_decide_eq_true (decimal_is_digit n c hc)
  omega

theorem token_noLF (t : Token) : NoLF (renderToken t) := by
  cases t with
  | punct p => cases p <;> simp [renderToken,Punct.byte,NoLF]
  | str s => exact quoted_noLF s
  | num n => exact decimal_noLF n
  | bool b => cases b <;> simp [renderToken,NoLF]

theorem tokens_noLF (ts : List Token) : NoLF (renderTokens ts) := by
  induction ts with
  | nil => simp [renderTokens,NoLF]
  | cons t ts ih => exact noLF_append (token_noLF t) ih

def splitLine : List Nat → Option (List Nat × List Nat)
  | [] => none
  | c::cs => if c=10 then some ([],cs) else do
      let (pre,tail) ← splitLine cs
      some (c::pre,tail)

theorem splitLine_append {line : List Nat} (h : NoLF line) (tail : List Nat) :
    splitLine (line ++ 10::tail) = some (line,tail) := by
  induction line with
  | nil => rfl
  | cons c cs ih =>
    simp [splitLine,h c (by simp),ih (fun b hb => h b (by simp [hb]))]

def frame : List (List Nat) → List Nat
  | [] => []
  | r::rs => r ++ 10::frame rs

theorem frame_injective {a b : List (List Nat)} (ha : ∀ r ∈ a, NoLF r)
    (hb : ∀ r ∈ b, NoLF r) (h : frame a=frame b) : a=b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons r rs => simp [frame] at h
  | cons r rs ih =>
    cases b with
    | nil => simp [frame] at h
    | cons q qs =>
      have hh := congrArg splitLine h
      rw [frame,frame,splitLine_append (ha r (by simp)),splitLine_append (hb q (by simp))] at hh
      obtain ⟨e,t⟩ := Prod.mk.inj (Option.some.inj hh)
      rw [e,ih (fun x hx => ha x (by simp [hx])) (fun x hx => hb x (by simp [hx])) t]

theorem record_stream_injective {a b : List (List Token)}
    (ha : ∀ r ∈ a, SafeTokens r) (hb : ∀ r ∈ b, SafeTokens r)
    (h : frame (a.map renderTokens)=frame (b.map renderTokens)) : a=b := by
  have hh := frame_injective (a:=a.map renderTokens) (b:=b.map renderTokens)
    (by intro x hx; obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx; exact tokens_noLF r)
    (by intro x hx; obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx; exact tokens_noLF r) h
  clear h
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons r rs ih =>
    cases b with
    | nil => simp at hh
    | cons q qs =>
      simp only [List.map_cons,List.cons.injEq] at hh
      rw [renderTokens_injective (ha r (by simp)) (hb q (by simp)) hh.1,
          ih (fun x hx => ha x (by simp [hx])) (fun x hx => hb x (by simp [hx])) hh.2]

#print axioms escapeByte_noLF
#print axioms frame_injective
#print axioms record_stream_injective
end CanonicalJson

