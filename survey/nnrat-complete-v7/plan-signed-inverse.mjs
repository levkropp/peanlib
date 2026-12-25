import {json,save} from '../../tools/environment.mjs'
const old=json('.work/nnrat-complete/plans-inverse.json')[0],R='Peanlib.RatCoreBridge.',O='Peanlib.RatOrderBridge.',I='Peanlib.NNRatInverseSupport.',Q=R+'NNQ',rows=[]
const q=n=>'('+R+'nnNat '+n+')',iv=n=>'('+I+'nninv '+q(n)+')',rc=n=>'('+R+'rinv ('+R+'rnat '+n+'))'
const args=n=>old.args.slice(0,6).map(s=>s.replace(/\bq\b/g,q(n)))
const invNum=(n,h)=>'by\n    have e := certificate (fun e => Nat.not_lt_zero 0 (Eq.mp (congrArg (fun x : Nat => 0<x) e.1) '+h+'))\n    exact ('+R+'nnNumInt '+iv(n)+').symm.trans (congrArg Int.ofNat e.1)'
const invDen=(n,h)=>'by\n    have e := certificate (fun e => Nat.not_lt_zero 0 (Eq.mp (congrArg (fun x : Nat => 0<x) e.1) '+h+'))\n    exact e.2'
function add(name,binders,n,ty,host,order=false){rows.push({...old,name:'Rat.'+name,binders,args:args(n),normalizedType:ty,host,ratOrderSupport:order})}
add('inv_natCast_num_of_pos',['n','h'],'n','\u2200 {n : Nat}, 0<n \u2192 '+rc('n')+'.num=1',invNum('n','h'))
add('inv_ofNat_num',['n','h'],'n','\u2200 (n : Nat) [h : Nat.AtLeastTwo n], '+rc('n')+'.num=1',invNum('n','(Nat.lt_of_lt_of_le (Nat.succ_pos 1) h.prop)'))
add('inv_ofNat_den',['n','h'],'n','\u2200 (n : Nat) [h : Nat.AtLeastTwo n], '+rc('n')+'.den=n',invDen('n','(Nat.lt_of_lt_of_le (Nat.succ_pos 1) h.prop)'))
add('inv_natCast_num',['n'],'n','\u2200 n : Nat, '+rc('n')+'.num=Int.sign (Int.ofNat n)','by\n    cases n with\n    | zero => rfl\n    | succ n =>\n      have e := certificate (fun e => Nat.not_lt_zero 0 (Eq.mp (congrArg (fun x : Nat => 0<x) e.1) (Nat.succ_pos n)))\n      exact ('+R+'nnNumInt '+iv('(n+1)')+').symm.trans (congrArg Int.ofNat e.1)')
const n='a.natAbs',pos='(('+O+'signedLt 0 (Int.ofNat n)).mp h)',signed='('+R+'rinv ('+R+'rint a))'
for(const [name,kind] of [['inv_intCast_num_of_pos','num'],['inv_intCast_den_of_pos','den']]){
 add(name,['a','h'],n,'\u2200 {a : Int}, Int.lt 0 a \u2192 '+(kind==='num'?signed+'.num=1':'Int.ofNat '+signed+'.den=a'),'by\n    cases a with\n    | ofNat n =>\n      have hp := '+pos+'\n      change 0+0 < 0+n at hp\n      rw [Nat.zero_add, Nat.zero_add] at hp\n      have e := certificate (fun e => Nat.not_lt_zero 0 (Eq.mp (congrArg (fun x : Nat => 0<x) e.1) hp))\n      exact '+(kind==='num'?'('+R+'nnNumInt '+iv('n')+').symm.trans (congrArg Int.ofNat e.1)':'congrArg Int.ofNat e.2')+'\n    | negSucc k => exact False.elim ('+O+'intNegNotPositive k h)',true)
}
add('inv_intCast_num',['a'],n,'\u2200 a : Int, '+signed+'.num=Int.sign a','by\n    cases a with\n    | ofNat n =>\n      cases n with\n      | zero => rfl\n      | succ n =>\n        have e := certificate (fun e => Nat.not_lt_zero 0 (Eq.mp (congrArg (fun x : Nat => 0<x) e.1) (Nat.succ_pos n)))\n        exact ('+R+'nnNumInt '+iv('(n+1)')+').symm.trans (congrArg Int.ofNat e.1)\n    | negSucc n =>\n      change ('+R+'rinv ('+R+'rint (Int.negSucc n))).num=Int.negSucc 0\n      unfold '+R+'rinv\n      rw [dif_pos (show ('+R+'rint (Int.negSucc n)).num < 0 from '+R+'intNegative n)]\n      rfl',true)
save('.work/nnrat-complete/plans-signed-inverse.json',JSON.stringify(rows))
