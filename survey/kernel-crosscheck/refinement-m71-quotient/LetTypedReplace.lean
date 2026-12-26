import ReplaceView
import ReplaceSource
namespace RustZeta
open Lean4Lean RustApp RustEval RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Source-shaped cold replacement of a supported value graph, with exact
source guard and independently established allocation age relation. -/
def sourceReplace (noneId : Nat) (ps : List Binding) (locals : Locals) (v : RValue) : Option VExpr :=
  if parseApp ExactReplace.prefixRust ReplaceGrammar.prefixRust &&
    parseApp ExactReplace.suffixRust ReplaceGrammar.suffixRust then replaceView noneId ps locals v
  else none

theorem source_replace_sound (noneId : Nat) (ps : List Binding) (locals : Locals) (v : RValue)
    (h : Allocated v) :
    sourceReplace noneId ps locals v=readV (replacedLocals ps locals) v := by
  simp only [sourceReplace,source_replace_prefix,source_replace_suffix,Bool.and_self,↓reduceIte]
  exact replace_view_sound _ _ _ _ h

def openRead (locals : Locals) (bound i : Nat) : Option VExpr :=
  if i=bound then some (.bvar 0) else (locals i).map VExpr.lift

theorem readV_inst (before after : Locals) (v : RValue) (x : VExpr)
    (h : ∀ i∈support v, after i=(before i).map (VExpr.inst · x)) :
    readV after v=(readV before v).map (VExpr.inst · x) := by
  induction v with
  | localV i => exact h i (by simp [support])
  | sort i l => rfl
  | const i n ls => rfl
  | app i f a ihf iha =>
    have hf : ∀ j∈support f, _ := fun j hj=>h j (by simp [support,hj])
    have ha : ∀ j∈support a, _ := fun j hj=>h j (by simp [support,hj])
    simp only [readV,ihf hf,iha ha]
    cases readV before f <;> cases readV before a <;> rfl

theorem single_binding_readback (locals : Locals) (bound i : Nat) (x : VExpr) :
    replacedLocals [(bound,x)] locals i=(openRead locals bound i).map (VExpr.inst · x) := by
  by_cases h : i=bound
  · subst i; simp [replacedLocals,lastBinding,openRead,VExpr.inst,VExpr.instVar]
  · have he : bound≠i := Ne.symm h
    simp [replacedLocals,lastBinding,openRead,h,he]
    cases hi : locals i with
    | none => rfl
    | some v =>
      change some v=some (v.lift.inst x)
      rw [VExpr.inst_lift]

/-- Source LetTyped zeta takes the bound local's actual value and creates a
fresh Bound with one pair; all unrelated locals use the external context
readback, including the necessary binder lift before instantiation. -/
def sourceLetTypedZeta (noneId bound : Nat) (locals : Locals) (value : VExpr) (body : RValue) :
    Option VExpr :=
  if parseApp ExactZeta.zetaRust ZetaGrammar.zetaRust &&
     parseApp ExactReplace.bindRust ReplaceGrammar.bindRust && bound≠noneId then
    sourceReplace noneId [(bound,value)] locals body
  else none

theorem source_let_typed_zeta (noneId bound : Nat) (locals : Locals) (value : VExpr) (body : RValue)
    (halloc : Allocated body) (hbound : bound≠noneId) :
    sourceLetTypedZeta noneId bound locals value body =
      (readV (openRead locals bound) body).map (VExpr.inst · value) := by
  have hd : decide (bound≠noneId)=true := decide_eq_true hbound
  simp only [sourceLetTypedZeta,source_zeta,source_bind,Bool.and_self,hd,↓reduceIte]
  rw [source_replace_sound _ _ _ _ halloc]
  exact readV_inst (openRead locals bound) (replacedLocals [(bound,value)] locals) body value fun i _=>single_binding_readback locals bound i value

theorem actual_let_typed_fragment (noneId bound : Nat) (locals : Locals) (value : VExpr)
    (hbound : bound≠noneId) :
    sourceLetTypedZeta noneId bound locals value (.localV bound)=some value := by
  rw [source_let_typed_zeta _ _ _ _ _ (.localV _) hbound]
  simp [readV,openRead,VExpr.inst,VExpr.instVar]

theorem source_let_typed_sound (env : VEnv) (U : Nat) (Γ : List VExpr)
    (noneId bound : Nat) (locals : Locals) (value : VExpr) (body : RValue)
    (A B r out : VExpr) (halloc : Allocated body) (hbound : bound≠noneId)
    (hbody : readV (openRead locals bound) body=some r)
    (hstep : sourceLetTypedZeta noneId bound locals value body=some out)
    (ht : infer env U (A::Γ) r=some B)
    (hv : infer env U Γ value=some A) :
    env.IsDefEq U Γ (.app (.lam A r) value) out (B.inst value) := by
  rw [source_let_typed_zeta _ _ _ _ _ halloc hbound,hbody] at hstep
  cases hstep
  exact .beta (infer_sound ht) (infer_sound hv)

#print axioms source_let_typed_sound
#print axioms source_replace_sound
#print axioms readV_inst
#print axioms single_binding_readback
#print axioms source_let_typed_zeta
#print axioms actual_let_typed_fragment
end RustZeta
