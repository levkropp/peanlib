abbrev PathStepLaw := ∀ a b:Nat,a+b.succ=(a+b).succ
abbrev PathSuccNZLaw := ∀ a:Nat,a.succ=0→False
abbrev PathZeroSumLaw := ∀ a b:Nat,a+b=0→NPair (a=0) (b=0)
abbrev PathCancelLaw := ∀ a b c:Nat,a+b=a+c→b=c
abbrev PathLEZeroLaw := ∀ n:Nat,NLe n 0→n=0
abbrev PathCutLaw := ∀ n k:Nat,NLe n k.succ→(NLe n k→False)→n=k.succ
abbrev PathPredLaw := ∀ n:Nat,(n=0→False)→NEx fun k=>n=k.succ
abbrev PathEndLaw := ∀ a b:Nat,NLt a (a+b).succ
abbrev PathLtSuccLaw := ∀ n k:Nat,NLt n k.succ→NLe n k
abbrev Cert := NPair PathStepLaw (NPair PathSuccNZLaw (NPair PathZeroSumLaw (NPair PathCancelLaw
  (NPair PathLEZeroLaw (NPair PathCutLaw (NPair PathPredLaw (NPair PathEndLaw PathLtSuccLaw)))))))
