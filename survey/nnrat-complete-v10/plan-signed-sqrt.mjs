import {json,save,sha,line} from '../../tools/environment.mjs'
const old=json('.work/nnrat-complete/plans-operations.json').find(r=>r.name==='NNRat.coe_div'),abs=json('.work/nnrat-complete/plans-abs-sub.json')[0],cross=json('.work/nnrat-complete/plans-signed-positive.json')[0],sq=json('pa.json').find(x=>x[0]==='sqrt_square'),full=old.proof,task=['pa',['and',old.task[1],['and',abs.task[1],['and',sq[1],cross.task[1]]]],'?'],proof=['library',full[1],['both',full[2],['both',abs.proof,['both',['use','sqrt_square'],cross.proof]]]],R='Peanlib.RatCoreBridge.',P='Peanlib.RatProductBridge.',S='Peanlib.RatSqrtSupport.',A='Peanlib.NNRatSignedAbsSupport.',rows=[]
const rmul=(a,b)=>'('+P+'rmul Replay.arithmetic.1 '+a+' '+b+')',rt=q=>'('+S+'rsqrt '+q+')'
function add(name,b,ty,host){rows.push({...old,name:'Rat.'+name,task,proof,ast:task[1],id:'ratsqrt_'+sha(line(task)).slice(0,16),ratLiftSupport:true,ratSignedAbs:true,ratSquareSupport:true,ratDivisionExtra:true,ratSqrtSupport:true,binders:b,args:[],normalizedType:ty,host})}
add('sqrt_eq',['q'],'\u2200 q : Rat, '+rt(rmul('q','q'))+'='+A+'rabs q',S+'sqrtSquare certificate.1 certificate.2.1 certificate.2.2.1 q')
add('exists_mul_self',['q'],'\u2200 q : Rat, (\u2203 r : Rat, '+rmul('r','r')+'=q) \u2194 '+rmul(rt('q'),rt('q'))+'=q',S+'existsSquare certificate.1 certificate.2.1 certificate.2.2.1 q')
add('sqrt_nonneg',['q'],'\u2200 q : Rat, '+R+'rle '+R+'rzero '+rt('q'),S+'sqrtNonneg certificate.2.2.2 q')
add('sqrt_intCast',['z'],'\u2200 z : Int, '+rt('('+R+'rint z)')+'='+R+'rint (Int.ofNat (Nat.sqrt z.toNat))',S+'sqrtIntCast certificate.2.2.1 z')
for(const name of ['sqrt_natCast','sqrt_ofNat'])add(name,['n'],'\u2200 n : Nat, '+rt('('+R+'rnat n)')+'='+R+'rnat (Nat.sqrt n)',S+'sqrtIntCast certificate.2.2.1 (Int.ofNat n)')
save('.work/nnrat-complete/plans-signed-sqrt.json',JSON.stringify(rows))
