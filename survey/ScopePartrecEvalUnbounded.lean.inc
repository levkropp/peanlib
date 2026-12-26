namespace Peanlib.PartrecEval
open Peanlib.ScopeListSum Peanlib.PartrecDecode Nat.Partrec.Code

abbrev FreeLaw (T:Tables) (L:Nat) := ∀ i d c n x,NLe i L→NodeG T i ⟨d,c,n,x⟩→RulesG T i ⟨d,c,n,x⟩
abbrev FreeG (c n x:Nat) :=
  NEx fun a0=>NEx fun b0=>NEx fun a1=>NEx fun b1=>NEx fun a2=>NEx fun b2=>NEx fun a3=>NEx fun b3=>NEx fun L=>
    NPair (NodeG ⟨a0,b0,a1,b1,a2,b2,a3,b3⟩ L ⟨0,c,n,x⟩) (FreeLaw ⟨a0,b0,a1,b1,a2,b2,a3,b3⟩ L)

abbrev SoundTarget := ∀ k c n x, TraceG k c n x→FreeG c n x
abbrev CompleteTarget := ∀ c n x,FreeG c n x↔NEx (fun k=>TraceG k c n x)
abbrev RawSound := ∀ {k:Nat} {c:Code} {n x:Nat}, x∈evaln k c n→x∈eval c n
abbrev RawComplete := ∀ {c:Code} {n x:Nat},x∈eval c n↔∃ k,x∈evaln k c n

theorem oldCert : Combined := fun deny => Replay.exportedNegative (fun old _ => old deny)
theorem codedSound : SoundTarget := by
  intro k c n x tr deny
  apply Replay.exportedNegative
  intro _ laws
  apply laws
  intro sound _
  exact sound k c n x tr deny
theorem freeBounded {c n x:Nat} (tr:FreeG c n x) : NEx (fun k=>TraceG k c n x) := by
  intro deny
  apply Replay.exportedNegative
  intro _ laws
  apply laws
  intro _ bound
  exact bound c n x tr deny
theorem codedComplete : CompleteTarget := by
  intro c n x
  constructor
  · exact freeBounded
  · intro bounded deny
    exact bounded (fun k h=>codedSound k c n x h deny)

theorem nativeBounded {c:Code} {n x:Nat} : x∈eval c n ↔ ∃ k,evalCF k c n=some x := by
  constructor
  · intro h
    obtain ⟨k,tr⟩:=nativeCompleteTree oldCert h
    exact ⟨k,execSound (pairInv oldCert) (unpairInv oldCert) tr⟩
  · rintro ⟨k,h⟩
    exact nativeSoundTree (pairInv oldCert) (execComplete (pairInv oldCert) (unpairInv oldCert) ⟨k,c⟩ n x h)

theorem existsOfNegative {p:Nat→Prop} (h:NEx p) : ∃ k,p k :=
  Classical.byContradiction (fun no=>h (fun k hk=>no ⟨k,hk⟩))

theorem freeNative {c:Code} {n x:Nat} : FreeG (encodeCode c) n x ↔ x∈eval c n := by
  constructor
  · intro h
    obtain ⟨k,hk⟩:=existsOfNegative (freeBounded h)
    exact nativeBounded.mpr ⟨k,(traceIff oldCert).mp hk⟩
  · intro h
    obtain ⟨k,hk⟩:=nativeBounded.mp h
    exact codedSound k (encodeCode c) n x (evalTrace oldCert hk)

theorem rawEvalEq (k:Nat) (c:Code) (n:Nat) : evaln k c n=evalCF k c n := by
  let wf := Nat.Partrec.Code.evaln._unary._proof_1
  have recEq (p:P) : ∀ n,evaln p.1 p.2 n=evalCF p.1 p.2 n := by
    induction p using wf.induction with
    | h p ih =>
      rcases p with ⟨k,c⟩
      intro n
      change evaln k c n=evalCF k c n
      rw [evalStepEq]
      cases k with
      | zero => rw [evaln];rfl
      | succ k =>
        cases c with
        | zero => rw [evaln];rfl
        | succ => rw [evaln];rfl
        | left => rw [evaln];rfl
        | right => rw [evaln];rfl
        | pair a b =>
          rw [evaln]
          simp only [evalStepCF,ih ⟨k+1,a⟩ (pairL k a b),ih ⟨k+1,b⟩ (pairR k a b)]
        | comp a b =>
          rw [evaln]
          simp only [evalStepCF,ih ⟨k+1,a⟩ (compL k a b),ih ⟨k+1,b⟩ (compR k a b)]
        | prec a b =>
          rw [evaln]
          simp only [evalStepCF,ih ⟨k+1,a⟩ (precL k a b),ih ⟨k+1,b⟩ (precR k a b),ih ⟨k,.prec a b⟩ (prevFuel k (.prec a b))]
        | rfind' a =>
          rw [evaln]
          simp only [evalStepCF,ih ⟨k+1,a⟩ (rfindL k a),ih ⟨k,.rfind' a⟩ (prevFuel k (.rfind' a)),dite_eq_ite]
  exact recEq ⟨k,c⟩ n
theorem rawEvalIff {k:Nat} {c:Code} {n x:Nat} : x∈evaln k c n↔evalCF k c n=some x := by rw [rawEvalEq];rfl

theorem rawToCodedSound (h:RawSound) : SoundTarget := by
  intro k c n x tr
  let a:=decodeCF (decoderCert oldCert) c
  have e:encodeCode a=c:=encodeDecodePA (decoderCert oldCert) c
  rw [←e] at tr ⊢
  apply freeNative.mpr
  exact h (rawEvalIff.mpr ((traceIff oldCert).mp tr))

theorem codedToRawSound (h:SoundTarget) : RawSound := by
  intro k c n x tr
  exact freeNative.mp (h k (encodeCode c) n x (evalTrace oldCert (rawEvalIff.mp tr)))

theorem closedSound : RawSound↔SoundTarget := ⟨rawToCodedSound,codedToRawSound⟩

theorem rawToCodedComplete (h:RawComplete) : CompleteTarget := by
  intro c n x
  let a:=decodeCF (decoderCert oldCert) c
  have e:encodeCode a=c:=encodeDecodePA (decoderCert oldCert) c
  rw [←e]
  constructor
  · intro free deny
    obtain ⟨k,hk⟩:=h.mp (freeNative.mp free)
    exact deny k (evalTrace oldCert (rawEvalIff.mp hk))
  · intro bounded
    obtain ⟨k,hk⟩:=existsOfNegative bounded
    exact freeNative.mpr (h.mpr ⟨k,rawEvalIff.mpr ((traceIff oldCert).mp hk)⟩)

theorem codedToRawComplete (h:CompleteTarget) : RawComplete := by
  intro c n x
  constructor
  · intro native
    obtain ⟨k,hk⟩:=existsOfNegative ((h (encodeCode c) n x).mp (freeNative.mpr native))
    exact ⟨k,rawEvalIff.mpr ((traceIff oldCert).mp hk)⟩
  · rintro ⟨k,hk⟩
    exact freeNative.mp ((h (encodeCode c) n x).mpr (fun deny=>deny k (evalTrace oldCert (rawEvalIff.mp hk))))

theorem closedComplete : RawComplete↔CompleteTarget := ⟨rawToCodedComplete,codedToRawComplete⟩
end Peanlib.PartrecEval
