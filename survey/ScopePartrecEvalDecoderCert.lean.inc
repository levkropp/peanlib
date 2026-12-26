abbrev FrameG (i z:Nat) :=
  nPair (nlt i 4→z=0) (nle 4 i→
    nEx fun n=>nEx fun q=>nEx fun m=>nEx fun x=>nEx fun y=>nEx fun a=>nEx fun b=>
      nPair (n+4=i) (nPair (D2 n q x) (nPair (D2 q m y)
        (nPair (PairPA a b m) (nPair (PairPA q m z)
          (nPair (nlt m i) (nPair (nlt a i) (nlt b i))))))))
abbrev FrameTotal := ∀ i,nEx (FrameG i)
abbrev DagTotal := ∀ n,nEx fun a=>nEx fun b=>∀ i x,nlt i n→nCell a b i x→FrameG i x
abbrev Cert := nPair LECert (nPair FieldsLaw (nPair FrameTotal DagTotal))
