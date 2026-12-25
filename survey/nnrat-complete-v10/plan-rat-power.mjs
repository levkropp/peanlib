import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,all,every,gen,gens,intro,intros,mp,apply,use,have,spec,invoke,induct,lemma,request,entries,sym} from '../../tools/calculus.mjs'
import {power as P,coprime as C} from '../../tools/graphs.mjs'
import {divides as dvd} from '../../tools/sequence.mjs'
import {forward} from '../../tools/divisibility.mjs'
import {commonOne} from '../../tools/euclid.mjs'
import {flipC} from '../../tools/coprime.mjs'
import '../../tools/scaling.mjs'
import {change} from '../../tools/order.mjs'
import {zeroPower,peelPower} from '../../tools/power.mjs'
import {json,save,sha,line} from '../../tools/environment.mjs'
const [a,b,c,d,n,x,y,z,i,j]=vars('a b c d n x y z i j')
lemma('rat_coprime_mul_right',[a,b,c],[C(a,b),C(a,c)],C(a,mul(b,c)),gen(d,intros(2,
  commonOne(a,c,d,'hyp',forward(dvd(d,mul(b,c)),dvd(d,c),apply('nat_coprime_dvd_mul_left',[b,c,d],[apply('nat_coprime_of_dvd_left',[d,a,b])]))))))
const one=gen(d,intros(2,apply('dvd_one',[d])))
const base=gen(x,intro(change(t=>C(a,t),1,x,sym(zeroPower(b,x)),one)))
const ih=invoke([z],[P(b,n,z)],C(a,z),[y])
const step=gen(x,intro(peelPower(b,n,x,y,change(t=>C(a,t),mul(y,b),x,sym(),apply('rat_coprime_mul_right',[a,y,b],[ih,'hyp'])))))
lemma('rat_coprime_pow_right',[a,b],[C(a,b)],all(n,all(x,imp(P(b,n,x),C(a,x)))),induct(n,base,step))
const cpBX=invoke([i,j],[P(a,i,j)],C(b,j),[n,x],['hyp'],apply('rat_coprime_pow_right',[b,a],[flipC(a,b)]))
const cpXB=flipC(b,x,cpBX)
lemma('rat_coprime_pow_pair',[a,b,n,x,y],[C(a,b),P(a,n,x),P(b,n,y)],C(x,y),invoke([i,j],[P(b,i,j)],C(x,j),[n,y],['hyp'],apply('rat_coprime_pow_right',[x,b],[cpXB])))
const req=request('rat_coprime_pow_pair'),known=new Set(json('pa.json').map(x=>x[0])),tot=json('pa.json').find(x=>x[0]==='power_total'),full=req[2],custom=full[1].filter(x=>!known.has(x[0])),task=['pa',['and',tot[1],req[1]],'?'],proof=['library',custom,['both',['use','power_total'],full[2]]]
const R='Peanlib.RatCoreBridge.',S='Peanlib.RatSignedNormalizeBridge.',P0='Peanlib.RatPowerSupport.',N=R+'NNQ',rp=(q,n)=>'('+P0+'rpow Replay.exportedNegative '+q+' '+n+')',np=(q,n)=>'('+P0+'nnPow Replay.exportedNegative '+q+' '+n+')',rows=[]
function addrow(name,binders,ty,host){rows.push({name,task,proof,ast:task[1],id:'ratpower_'+sha(line(task)).slice(0,16),negative:true,ratCoreSupport:true,ratOrderSupport:true,ratInvSupport:true,ratNormSupport:true,ratPowerSupport:true,binders,args:[],normalizedType:ty,host})}
const fieldEq=(q,n)=>'('+P0+'powNorm certificate '+q+' '+n+').trans ('+S+'normSignedCoprime _ _ ('+P0+'rpow certificate '+q+' '+n+').den_nz ('+P0+'rpow certificate '+q+' '+n+').reduced)'
addrow('Rat.pow_eq_mkRat',['q','n'],'\u2200 (q : Rat) (n : Nat), '+rp('q','n')+'='+S+'normSigned (Int.pow q.num n) (Nat.pow q.den n)',P0+'powNorm certificate q n')
addrow('Rat.pow_eq_divInt',['q','n'],'\u2200 (q : Rat) (n : Nat), '+rp('q','n')+'='+S+'divSigned (Int.pow q.num n) (Int.pow (Int.ofNat q.den) n)',P0+'powNorm certificate q n')
const q='(\u27e8num,den,hd,hr\u27e9 : Rat)',r=rp(q,'n')
addrow("Rat.mk'_pow",['num','den','hd','hr','n'],'\u2200 (num : Int) (den : Nat) (hd : den\u22600) (hr : Nat.Coprime num.natAbs den) (n : Nat), '+r+'='+r,fieldEq(q,'n'))
addrow('NNRat.coe_pow',['q','n'],'\u2200 (q : '+N+') (n : Nat), '+np('q','n')+'.val='+rp('q.val','n'),fieldEq('q.val','n'))
addrow('NNRat.num_pow',['q','n'],'\u2200 (q : '+N+') (n : Nat), '+R+'nnnum '+np('q','n')+'=Nat.pow ('+R+'nnnum q) n','(congrArg (fun r : Rat => r.num.natAbs) ('+fieldEq('q.val','n')+')).trans ('+P0+'absPow q.val.num n)')
addrow('NNRat.den_pow',['q','n'],'\u2200 (q : '+N+') (n : Nat), '+R+'nnden '+np('q','n')+'=Nat.pow ('+R+'nnden q) n','congrArg Rat.den ('+fieldEq('q.val','n')+')')
addrow('NNRat.coe_zpow',['q','i'],'\u2200 (q : '+N+') (i : Int), ('+P0+'nnzpow Replay.exportedNegative q i).val='+P0+'rzpow Replay.exportedNegative q.val i',P0+'coeZPow certificate q i')
save('.work/nnrat-complete/plans-rat-power.json',JSON.stringify(rows));console.log('planned',rows.length,'custom PA helper lemmas',custom.length)
