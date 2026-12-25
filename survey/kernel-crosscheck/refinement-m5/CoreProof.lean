import ExtractedCore
namespace CoreTyping

/-- Contracts for concrete checker helpers, explicitly separate from the typing proof.
Rep is assumed faithful only for live values in the admitted fragment.
Conversion is represented by equality of these nondependent normal terms.
No claim that arbitrary Lean defeq success yields this without a readback/refinement proof. -/
structure SoundAPI (S : Signature) (G : Context) (api : API) : Prop where
  sigWF : WFSignature S
  ctxWF : WFContext S G
  checked : ∀ v t, api.checkV v = some t → Typing S G (api.rep v) (api.rep t)
  pi : ∀ ft p, api.ensurePi ft = some p →
    ∃ a b, api.rep ft = .pi a b ∧ api.rep p = .pi a b
  domain : ∀ p a b d, api.rep p = .pi a b → api.dom p = some d → api.rep d = a
  instantiate : ∀ p a b v t, api.rep p = .pi a b → api.inst p v = some t → api.rep t = b
  equal : ∀ mode a b, api.defEq mode a b = some true → api.rep a = api.rep b

theorem checkArg_sound (s : SoundAPI S G api) (h : checkArg api a d = some true) :
    Typing S G (api.rep a) (api.rep d) := by
  unfold checkArg at h
  cases ht : api.checkV a with
  | none => simp [ht] at h
  | some t =>
    have ha := s.checked a t ht
    by_cases he : t = d
    · simpa [he] using ha
    · cases hh : api.eagerArg a
      · have hq : api.defEq api.eagerMode t d = some true := by simpa [ht,he,hh] using h
        have eq := s.equal api.eagerMode t d hq
        simpa [eq] using ha
      · have hq : api.defEq true t d = some true := by simpa [ht,he,hh] using h
        have eq := s.equal true t d hq
        simpa [eq] using ha

/-- The actual shown-path suffix is sound for any starting pref whose type has
been independently established (including a valid cached pref), provided helper
contracts hold for each operation. The returned type is the declarative type of
the left-associated application spine, with no restriction on arity. -/
theorem appSuffix_sound (s : SoundAPI S G api)
    (hp : Typing S G pref (api.rep ft))
    (h : appSuffix api keep ft args = some result) :
    Typing S G (apps pref (args.map api.rep)) (api.rep result) := by
  induction args generalizing ft pref with
  | nil =>
    simp [appSuffix] at h
    subst result
    simpa [apps] using hp
  | cons a rest ih =>
    rw [appSuffix] at h
    cases hpi : api.ensurePi ft with
    | none => simp [hpi] at h
    | some p =>
      cases hd : api.dom p with
      | none => simp [hpi,hd] at h
      | some d =>
        cases hc : checkArg api a d with
        | none => simp [hpi,hd,hc] at h
        | some ok =>
          cases ok
          · simp [hpi,hd,hc] at h
          · cases hi : api.inst p a with
            | none => simp [hpi,hd,hi] at h
            | some t =>
              obtain ⟨domain,codomain,hft,hp'⟩ := s.pi ft p hpi
              have hdom := s.domain p domain codomain d hp' hd
              have ht := s.instantiate p domain codomain a t hp' hi
              have harg := checkArg_sound s hc
              rw [hdom] at harg
              rw [hft] at hp
              have hap : Typing S G (.app pref (api.rep a)) (api.rep t) := by
                rw [ht]
                exact .app hp harg
              cases rest with
              | nil =>
                simp [hpi,hd,hc,hi,appSuffix] at h
                subst result
                simpa [apps] using hap
              | cons b more =>
                cases hk : keep t with
                | none => simp [hpi,hd,hi,hk] at h
                | some _ =>
                  have htail : appSuffix api keep t (b::more) = some result := by
                    simpa [hpi,hd,hc,hi,hk] using h
                  simpa [apps] using ih hap htail

/-- No-pref-cache case: the pref type is the successful actual check_v head. -/
theorem checkSpine_sound (s : SoundAPI S G api)
    (hh : api.checkV head = some ft)
    (hs : appSuffix api keep ft args = some result) :
    Typing S G (apps (api.rep head) (args.map api.rep)) (api.rep result) :=
  appSuffix_sound s (s.checked head ft hh) hs

/-- Local branch reads exactly the existing live value slot; caller must ensure
the local context maps the slot to that variable's declared type. In particular
a stale closed scope entry cannot justify a term. -/
theorem localBranch_sound (rep : V → Expr) (binding : ∀ t,
    ts[i]? = some (some t) → lookup x G = some (rep t))
    (h : localBranch ts i = some t) :
    Typing S G (.fvar x) (rep t) := by
  unfold localBranch at h
  cases hr : ts[i]? with
  | none => simp [hr] at h
  | some v =>
    simp [hr] at h
    subst v
    exact .fvar (binding t hr)

theorem sortBranch_sound (rep : V → Expr) (levelRep : V → Nat)
    (mk : ∀ x, rep (mkSort x) = .sort (levelRep x))
    (su : ∀ x, levelRep (succ x) = levelRep x + 1)
    (h : sortBranch valid succ mkSort l = some t) :
    Typing S G (rep (mkSort l)) (rep t) := by
  unfold sortBranch at h
  cases hv : valid l with
  | none => simp [hv] at h
  | some _ =>
    simp [hv] at h
    subst t
    rw [mk,mk,su]
    exact .sort

/-- Monomorphic constant dispatch: the source const_use gate must have succeeded;
either actual const_type cache or eval path must identify the declared type.
Universe substitution in polymorphic constants is deliberately not erased. -/
theorem constBranch_sound (rep : V → Expr)
    (cacheSound : ∀ t, cached c = some t → lookup c S = some (rep t))
    (evalSound : ∀ t, evalType c = some t → lookup c S = some (rep t))
    (h : constBranch useConst cached evalType c = some t) :
    Typing S G (.const c) (rep t) := by
  unfold constBranch at h
  cases hu : useConst c with
  | none => simp [hu] at h
  | some _ =>
    cases hc : cached c with
    | none =>
      have he : evalType c = some t := by simpa [hu,hc] using h
      exact .const (evalSound t he)
    | some tc =>
      simp [hu,hc] at h
      subst t
      exact .const (cacheSound tc hc)

theorem apps_append (h : Expr) (xs ys : List Expr) :
    apps h (xs ++ ys) = apps (apps h xs) ys := by
  induction xs generalizing h with
  | nil => rfl
  | cons a xs ih => simp [apps,ih]

/-- All actual intermediate application handles represent the corresponding prefix.
This discharges the prefix identity premise given mk_app representation preservation. -/
theorem partsBuild_rep (rep : V → Expr) (mkApp : V → V → V)
    (happ : ∀ f a, rep (mkApp f a) = .app (rep f) (rep a))
    (h : (partsBuild mkApp head args)[i]? = some p) :
    rep p = apps (rep head) ((args.take i).map rep) := by
  induction args generalizing head i with
  | nil =>
    cases i with
    | zero => simp [partsBuild] at h; subst p; rfl
    | succ i => simp [partsBuild] at h
  | cons a rest ih =>
    cases i with
    | zero => simp [partsBuild] at h; subst p; rfl
    | succ i =>
      have ht : (partsBuild mkApp (mkApp head a) rest)[i]? = some p := by
        simpa [partsBuild] using h
      simpa [apps,happ] using ih ht

/-- Successful longest-prior cache hit came from a real earlier prefix handle and key. -/
theorem findPrior_hit (h : findPrior parts key cached n = some (some (i,t))) :
    i < n ∧ ∃ p k, parts[i]? = some p ∧ key p = some k ∧ cached k = some t := by
  induction n with
  | zero => simp [findPrior] at h
  | succ n ih =>
    cases n with
    | zero => simp [findPrior] at h
    | succ n =>
      rw [findPrior] at h
      cases hp : parts[n+1]? with
      | none => simp [hp] at h
      | some p =>
        cases hk : key p with
        | none => simp [hp,hk] at h
        | some k =>
          cases hc : cached k with
          | none =>
            have htail : findPrior parts key cached (n+1) = some (some (i,t)) := by
              simpa [hp,hk,hc] using h
            obtain ⟨hlt,hex⟩ := ih htail
            exact ⟨by omega,hex⟩
          | some ty =>
            simp [hp,hk,hc] at h
            obtain ⟨rfl,rfl⟩ := h
            exact ⟨by omega,p,k,hp,hk,hc⟩

/-- Full shown-path application under actual key/cache, mk_app and helper refinement.
It covers both hit and miss on the longest-prior-prefix scan, not just head checking. -/
theorem shownApp_sound (s : SoundAPI S G api)
    (happ : ∀ f a, api.rep (mkApp f a) = .app (api.rep f) (api.rep a))
    (cacheOK : ∀ p k t, key p = some k → cached k = some t →
      Typing S G (api.rep p) (api.rep t))
    (h : shownApp api mkApp key cached keep head args = some t) :
    Typing S G (apps (api.rep head) (args.map api.rep)) (api.rep t) := by
  unfold shownApp at h
  cases hf : findPrior (partsBuild mkApp head args) key cached args.length with
  | none => simp [hf] at h
  | some hit =>
    cases hit with
    | none =>
      cases hh : api.checkV head with
      | none => simp [hf,hh] at h
      | some ft =>
        have hs : appSuffix api keep ft args = some t := by simpa [hf,hh] using h
        exact checkSpine_sound s hh hs
    | some it =>
      obtain ⟨i,ft⟩ := it
      obtain ⟨_,p,k,hp,hk,hc⟩ := findPrior_hit hf
      have hrep := partsBuild_rep api.rep mkApp happ hp
      have hty := cacheOK p k ft hk hc
      rw [hrep] at hty
      have hs : appSuffix api keep ft (args.drop i) = some t := by simpa [hf] using h
      have result := appSuffix_sound s hty hs
      rw [← apps_append, ← List.map_append, List.take_append_drop] at result
      exact result

/-- Discharge the ensure_pi contract from the *actual* tag test and WHNF equality
for this represented normal fragment, rather than assuming the whole helper. -/
theorem ensurePiBranch_sound (rep : V → Expr)
    (tagOK : ∀ p, isPi p = true → ∃ a b, rep p = .pi a b)
    (whnfOK : ∀ t w, whnf t = some w → rep t = rep w)
    (h : ensurePiBranch isPi whnf t = some p) :
    ∃ a b, rep t = .pi a b ∧ rep p = .pi a b := by
  unfold ensurePiBranch at h
  cases ht : isPi t with
  | true =>
    simp [ht] at h
    subst p
    obtain ⟨a,b,h⟩ := tagOK t ht
    exact ⟨a,b,h,h⟩
  | false =>
    cases hw : whnf t with
    | none => simp [ht,hw] at h
    | some w =>
      cases hp : isPi w with
      | false => simp [ht,hw,hp] at h
      | true =>
        simp [ht,hw,hp] at h
        subst p
        obtain ⟨a,b,h⟩ := tagOK w hp
        exact ⟨a,b,(whnfOK t w hw).trans h,h⟩

/-- Direct n.d read on the Pi/PiTyped path (fallback eval is not needed). -/
theorem domBranch_sound (rep : V → Expr)
    (_hp : rep p = .pi a b)
    (tagOK : isPi p = true)
    (fieldOK : rep (fieldD p) = a)
    (h : domBranch isPi fieldD evalOther p = some d) :
    rep d = a := by
  simp [domBranch,tagOK] at h
  subst d
  exact fieldOK

/-- Contracts for actual optimized check_app_v helper states (singleton path). -/
structure SoundFast (S : Signature) (G : Context) (f : FastAPI) : Prop where
  base : SoundAPI S G f.api
  replaceDomain : ∀ p a b d, f.api.rep p = .pi a b →
    f.replaceDomainEmpty p = some d → f.api.rep d = a
  bindReplace : ∀ p a b v t, f.api.rep p = .pi a b →
    f.bindReplaceBody p v = some t → f.api.rep t = b
  closureD : ∀ p a b, f.api.rep p = .pi a b → f.api.rep (f.closureDomain p) = a
  closureBody : ∀ p a b v t, f.api.rep p = .pi a b →
    f.readAndPushEvalBody p v = some t → f.api.rep t = b

/-- Actual ordinary (non-shown) check_app_v specialization at one argument;
both PiTyped replacement and Pi closure/evaluation paths are covered. -/
theorem fastSingle_sound (sf : SoundFast S G f) (h : fastSingle f head arg = some result) :
    Typing S G (.app (f.api.rep head) (f.api.rep arg)) (f.api.rep result) := by
  unfold fastSingle at h
  cases hh : f.api.checkV head with
  | none => simp [hh] at h
  | some ft =>
    cases hp : f.api.ensurePi ft with
    | none => simp [hh,hp] at h
    | some p =>
      obtain ⟨a,b,hft,htp⟩ := sf.base.pi ft p hp
      have hhead := sf.base.checked head ft hh
      rw [hft] at hhead
      cases ht : f.tagPi p with
      | false =>
        cases hd : f.replaceDomainEmpty p with
        | none => simp [hh,hp,ht,hd] at h
        | some d =>
          cases hc : checkArg f.api arg d with
          | none => simp [hh,hp,ht,hd,hc] at h
          | some v =>
            cases v with
            | false => simp [hh,hp,ht,hd,hc] at h
            | true =>
              have hi : f.bindReplaceBody p arg = some result := by simpa [hh,hp,ht,hd,hc] using h
              have ha := checkArg_sound sf.base hc
              rw [sf.replaceDomain p a b d htp hd] at ha
              rw [sf.bindReplace p a b arg result htp hi]
              exact .app hhead ha
      | true =>
        cases hc : checkArg f.api arg (f.closureDomain p) with
        | none => simp [hh,hp,ht,hc] at h
        | some v =>
          cases v with
          | false => simp [hh,hp,ht,hc] at h
          | true =>
            have hi : f.readAndPushEvalBody p arg = some result := by simpa [hh,hp,ht,hc] using h
            have ha := checkArg_sound sf.base hc
            rw [sf.closureD p a b htp] at ha
            rw [sf.closureBody p a b arg result htp hi]
            exact .app hhead ha

#print axioms fastSingle_sound
#print axioms partsBuild_rep
#print axioms findPrior_hit
#print axioms shownApp_sound
#print axioms ensurePiBranch_sound
#print axioms domBranch_sound
#print axioms checkArg_sound
#print axioms appSuffix_sound
#print axioms checkSpine_sound
#print axioms localBranch_sound
#print axioms sortBranch_sound
#print axioms constBranch_sound
end CoreTyping