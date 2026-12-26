abbrev Cert :=
  NP (∀ n,Graph 0 n (n+1))
    (NP (∀ m z,Graph m 1 z→Graph (m+1) 0 z)
      (NP (∀ m n t z,Graph (m+1) n t→Graph m t z→Graph (m+1) (n+1) z)
        (NP (∀ n z,Graph 0 n z→z=n+1)
          (NP (∀ m z,Graph (m+1) 0 z→Graph m 1 z)
            (NP (∀ m n z,Graph (m+1) (n+1) z→NEx (fun t=>NP (Graph (m+1) n t) (Graph m t z)))
              (NP (∀ m n,NEx (fun z=>Graph m n z))
                (∀ m n x y,Graph m n x→Graph m n y→x=y)))))))
