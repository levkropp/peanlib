Theory peanisWire
Ancestors
  peanisPa list arithmetic
Libs
  bossLib

Datatype:
  pvalue = VNat num | VTerm pterm | VForm pform | VLaw plaw | VProof pcert
          | Pending num (pvalue list)
End
Datatype:
  dnode = LitN num | ConstTag num | ApplyNode num num
End

Definition arity_def:
  arity t =
    if MEM t [1;5;18;19] then 0
    else if MEM t [0;2;9;10;11;13;14;16;20;21;23;24;25;29;30] then 1
    else if MEM t [22;26;27] then 3
    else if t = 28 then 5 else 2
End

Definition construct_def:
  construct t args = case (t,args) of
    (0,[VNat n]) => SOME (VTerm (PVar n))
  | (1,[]) => SOME (VTerm PZero)
  | (2,[VTerm a]) => SOME (VTerm (PSucc a))
  | (3,[VTerm a;VTerm b]) => SOME (VTerm (PAdd a b))
  | (4,[VTerm a;VTerm b]) => SOME (VTerm (PMul a b))
  | (5,[]) => SOME (VForm PBot)
  | (6,[VTerm a;VTerm b]) => SOME (VForm (PEq a b))
  | (7,[VTerm a;VNat i]) => SOME (VForm (PMem a i))
  | (8,[VForm a;VForm b]) => SOME (VForm (PImp a b))
  | (9,[VForm p]) => SOME (VForm (PAllN p))
  | (10,[VForm p]) => SOME (VForm (PAllS p))
  | (11,[VTerm a]) => SOME (VLaw (PRefl a))
  | (12,[VTerm a;VTerm b]) => SOME (VLaw (PInjective a b))
  | (13,[VTerm a]) => SOME (VLaw (PNonzero a))
  | (14,[VTerm a]) => SOME (VLaw (PAddZero a))
  | (15,[VTerm a;VTerm b]) => SOME (VLaw (PAddSucc a b))
  | (16,[VTerm a]) => SOME (VLaw (PMulZero a))
  | (17,[VTerm a;VTerm b]) => SOME (VLaw (PMulSucc a b))
  | (18,[]) => SOME (VProof PHole)
  | (19,[]) => SOME (VProof PHyp)
  | (20,[VLaw l]) => SOME (VProof (PLaw l))
  | (21,[VProof d]) => SOME (VProof (PIntro d))
  | (22,[VForm a;VProof f;VProof x]) => SOME (VProof (PApp a f x))
  | (23,[VProof d]) => SOME (VProof (PDne d))
  | (24,[VProof d]) => SOME (VProof (PGenN d))
  | (25,[VProof d]) => SOME (VProof (PGenS d))
  | (26,[VForm p;VTerm t;VProof d]) => SOME (VProof (PSpecN p t d))
  | (27,[VForm p;VNat i;VProof d]) => SOME (VProof (PSpecS p i d))
  | (28,[VForm p;VTerm a;VTerm b;VProof e;VProof d]) => SOME (VProof (PSubst p a b e d))
  | (29,[VForm p]) => SOME (VProof (PInd p))
  | (30,[VForm p]) => SOME (VProof (PComp p))
  | _ => NONE
End
Definition mkconst_def:
  mkconst t = if t > 30 then NONE else if arity t = 0 then construct t [] else SOME (Pending t [])
End
Definition apply_def:
  (apply (SOME (Pending t args)) (SOME v) =
    if LENGTH (args ++ [v]) < arity t then SOME (Pending t (args ++ [v]))
    else if LENGTH (args ++ [v]) = arity t then construct t (args ++ [v]) else NONE) /\
  (apply _ _ = NONE)
End
Definition fetch_def:
  fetch vals i = if i < LENGTH vals then EL i vals else NONE
End
Definition row_def:
  (row vals (LitN n) = SOME (VNat n)) /\
  (row vals (ConstTag t) = mkconst t) /\
  (row vals (ApplyNode f a) = apply (fetch vals f) (fetch vals a))
End
Definition prior_def:
  (prior i (LitN n) = T) /\
  (prior i (ConstTag t) = (t <= 30)) /\
  (prior i (ApplyNode f a) = (f < i /\ a < i))
End
Definition decode_def:
  (decode [] vals = SOME vals) /\
  (decode (n::ns) vals =
    if prior (LENGTH vals) n then decode ns (SNOC (row vals n) vals) else NONE)
End
Definition select_def:
  select nodes ti pi =
    case decode nodes [] of
      NONE => NONE
    | SOME vals => (case (fetch vals ti,fetch vals pi) of
                       (SOME (VForm p),SOME (VProof d)) => SOME (p,d)
                     | _ => NONE)
End
Definition verify_def:
  verify nodes ti pi = case select nodes ti pi of NONE => F | SOME (p,d) => accept p d
End

Theorem verify_sound:
  !nodes ti pi. verify nodes ti pi ==>
    ?p d. select nodes ti pi = SOME (p,d) /\ fscoped p 0 0 /\ first p /\ pa_derives [] p
Proof
  rw [verify_def] >> Cases_on `select nodes ti pi` >> fs [] >>
  PairCases_on `x` >> fs [] >> metis_tac [accept_sound]
QED

Theorem decode_length:
  !nodes vals out. decode nodes vals = SOME out ==> LENGTH out = LENGTH vals + LENGTH nodes
Proof
  Induct >> rw [decode_def,AllCaseEqs()] >> first_x_assum drule >> simp []
QED

Theorem verify_small:
  verify [ConstTag 1;ConstTag 6;ApplyNode 1 0;ApplyNode 2 0;
          ConstTag 11;ApplyNode 4 0;ConstTag 20;ApplyNode 6 5;ConstTag 18] 3 7
Proof
  EVAL_TAC
QED

fun audit_created (name,th) = let val (oracles,axioms)=Tag.dest_tag (Thm.tag th) in
 print ("CREATION AUDIT "^name^" tags=["^String.concatWith "," oracles^"] axioms=["^String.concatWith "," axioms^"]\n");
 if List.all (fn x=>x="DISK_THM") oracles andalso null axioms then () else raise Fail "unexpected theorem oracle/axiom" end;
val _ = List.app audit_created [("verify_sound",verify_sound),("decode_length",decode_length)];
