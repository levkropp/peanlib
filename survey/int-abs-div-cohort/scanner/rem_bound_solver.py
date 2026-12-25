import sys,json,hashlib
from pathlib import Path
sys.path[:0]=['peanlib-public/survey/signed-rational']
from signed_tasks import *
k,t=(V(a) for a in ['k','t'])
s=['s',k];M=add(s,t)
F=lower(alls([k,t],conj(['lt',k,M],['lt',t,M])))
P=lower(gens([k,t],both(witness(t,'ring'),witness(k,'ring'))))
a=Path('abs-div-next/auto');id='absdiv_auto_'+hashlib.sha256(json.dumps(F,separators=(',',':')).encode()).hexdigest()[:16]
(a/'tasks'/(id+'.json')).write_text(json.dumps(['pa',F,'?'],separators=(',',':'))+'\n')
(a/'proofs'/(id+'.json')).write_text(json.dumps(['pa',F,P],separators=(',',':'))+'\n')
p=a/'proposals.json';rs=json.loads(p.read_text());alias='absdiv_auto_int_emod_lt_abs';typ='∀ (a n:Int), n≠0 → a%n<iabs n';rep='Replay_'+id+'.exportedNegative'
proof=f'''theorem {alias} : {typ} := by
  intro a n hn
  rw [iabsMagnitude]
  let m:=n.natAbs
  have hm:0<m:=nonzeroMagnitude n hn
  cases a with
  | ofNat a =>
    let r:=a%m
    let t:=m-(r+1)
    have E:r.succ+t=m:=Peanlib.Compare.addSub (Nat.mod_lt a hm)
    have H : r<r.succ+t := by
      apply Decidable.byContradiction
      intro no
      exact {rep} r t (fun h _=>no ((negLeIff _ _).mp h))
    exact intNatLt.mpr ((congrArg (fun u=>r<u) E).mp H)
  | negSucc a =>
    let r:=a%m
    let t:=m-(r+1)
    have E:r.succ+t=m := Peanlib.Compare.addSub (Nat.mod_lt a hm)
    have H : t<r.succ+t := by
      apply Decidable.byContradiction
      intro no
      exact {rep} r t (fun _ h=>no ((negLeIff _ _).mp h))
    change Int.subNatNat m (r+1)<(m:Int)
    rw [negRemAsNat a m hm]
    exact intNatLt.mpr ((congrArg (fun u=>t<u) E).mp H)'''
rs.append(dict(source='Int.emod_lt_abs',id=id,alias=alias,normal=True,normalizedType=typ,theorem=proof));p.write_text(json.dumps(rs,indent=2)+'\n')
