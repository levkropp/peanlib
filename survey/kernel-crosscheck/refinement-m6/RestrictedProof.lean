import RestrictedModel
namespace RealRestricted
open CoreTyping

/-- Exact generated restricted Rust inference succeeds only when independently
verified M5 inference calculates the same type. Checked u32 successor can refuse. -/
theorem inferRust_refines (h : inferRust G e = some t) : infer sampleSig G e = some t := by
  induction e generalizing G t with
  | sort u =>
    by_cases hu : u < u32Max <;> simp [inferRust,hu] at h
    subst t
    rfl
  | fvar x => exact h
  | const c =>
    by_cases hc : c = 0 <;> simp [inferRust,hc] at h
    subst c
    subst t
    rfl
  | pi a b ia ib =>
    cases ha : inferRust G a with
    | none => simp [inferRust,ha] at h
    | some atype =>
      cases atype <;> simp [inferRust,ha] at h
      case sort u =>
        cases hb : inferRust G b with
        | none => simp [hb] at h
        | some bt =>
          cases bt <;> simp [hb] at h
          case sort v =>
            subst t
            simp [infer,ia ha,ib hb,piLevel]
  | lam x a body ia ib =>
    cases hx : lookup x G with
    | some ty => simp [inferRust,hx] at h
    | none =>
      cases ha : inferRust G a with
      | none => simp [inferRust,hx,ha] at h
      | some atype =>
        cases atype <;> simp [inferRust,hx,ha] at h
        case sort u =>
          cases hb : inferRust ((x,a)::G) body with
          | none => simp [hb] at h
          | some b =>
            cases hm : mentions x b <;> simp [hb,hm] at h
            case false =>
              subst t
              simp [infer,hx,ia ha,ib hb,hm]
  | app f a fi ai =>
    cases hf : inferRust G f with
    | none => simp [inferRust,hf] at h
    | some ft =>
      cases ft <;> simp [inferRust,hf] at h
      case pi d b =>
        cases ha : inferRust G a with
        | none => simp [ha] at h
        | some atype =>
          by_cases he : atype = d
          · simp [ha,he] at h
            subst t
            simp [infer,fi hf,ai ha,he]
          · simp [ha,he] at h

theorem theoremGate_sound (h : theoremGate expected val = true) :
    Typing sampleSig [] expected (.sort 0) ∧ Typing sampleSig [] val expected := by
  simp [theoremGate] at h
  exact ⟨infer_sound (inferRust_refines h.1),infer_sound (inferRust_refines h.2)⟩

/-- Entire post-authentication actual restricted algorithm: source-represented
input must decode all baseline/type/proof rows through the bounded gate, then the
independently typed target is the exact decoded term. No NBE/checker helper oracle. -/
theorem run_sound {read : Nat → Option Row} (h : run read baseline expected proof = true) :
    ∃ r1 r2 r3 ty val,
      decode read 128 100000 0 baseline = some (.sort 0,r1) ∧
      decode read 128 r1 0 expected = some (ty,r2) ∧
      decode read 128 r2 0 proof = some (val,r3) ∧
      Typing sampleSig [] ty (.sort 0) ∧ Typing sampleSig [] val ty := by
  unfold run at h
  cases hb : decode read 128 100000 0 baseline with
  | none => simp [hb] at h
  | some p =>
    obtain ⟨base,r1⟩ := p
    cases base <;> simp [hb] at h
    case sort u =>
      cases u with
      | succ u => simp at h
      | zero =>
        cases ht : decode read 128 r1 0 expected with
        | none => simp [ht] at h
        | some p =>
          obtain ⟨ty,r2⟩ := p
          cases hp : decode read 128 r2 0 proof with
          | none => simp [ht,hp] at h
          | some p =>
            obtain ⟨val,r3⟩ := p
            simp [ht,hp] at h
            exact ⟨r1,r2,r3,ty,val,rfl,ht,hp,theoremGate_sound h⟩

/-- If independent parser/row identity binding is supplied, the same intended
serialized theorem rather than merely some existential term is typed. -/
theorem intended_run_sound {read : Nat → Option Row}
    (h : run read baseline expected proof = true)
    (typeBind : ∀ n k e, decode read 128 n 0 expected = some (e,k) → e = intendedType)
    (proofBind : ∀ n k e, decode read 128 n 0 proof = some (e,k) → e = intendedProof) :
    Typing sampleSig [] intendedType (.sort 0) ∧ Typing sampleSig [] intendedProof intendedType := by
  obtain ⟨r1,r2,r3,ty,val,_,ht,hp,h⟩ := run_sound h
  rw [typeBind r1 r2 ty ht,proofBind r2 r3 val hp] at h
  exact h

#print axioms inferRust_refines
#print axioms theoremGate_sound
#print axioms run_sound
#print axioms intended_run_sound
end RealRestricted