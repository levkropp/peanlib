import {json,save} from '../../tools/environment.mjs'
const old=json('.work/nnrat-complete/plans-abs-sub.json')[0],R='Peanlib.RatCoreBridge.',S='Peanlib.RatSignedNormalizeBridge.',A='Peanlib.NNRatSignedAbsSupport.',rows=[]
function add(name,type,host){rows.push({...old,name:'Rat.'+name,ratNormSupport:true,ratSignedAbs:true,binders:['q'],args:[],normalizedType:'\u2200 q : Rat, '+type,host})}
add('den_abs_eq_den','('+A+'rabs q).den=q.den','('+A+'absFields certificate q).2')
add('num_abs_eq_abs_num','('+A+'rabs q).num='+A+'iabs q.num','('+A+'absFields certificate q).1.trans ('+A+'intAbsRealize q.num).symm')
add('abs_def',A+'rabs q='+S+'divSigned (Int.ofNat q.num.natAbs) (Int.ofNat q.den)','(show '+A+'rabs q=(\u27e8Int.ofNat q.num.natAbs,q.den,q.den_nz,q.reduced\u27e9 : Rat) from '+R+'ratFields ('+A+'absFields certificate q).1 ('+A+'absFields certificate q).2).trans ('+S+'normSignedCoprime (Int.ofNat q.num.natAbs) q.den q.den_nz q.reduced).symm')
const cop='(Eq.mpr (congrArg (fun z : Int => Nat.Coprime z.natAbs q.den) ('+A+'intAbsRealize q.num)) q.reduced)'
add("abs_def'",A+'rabs q=(\u27e8'+A+'iabs q.num,q.den,q.den_nz,'+cop+'\u27e9 : Rat)',R+'ratFields (('+A+'absFields certificate q).1.trans ('+A+'intAbsRealize q.num).symm) ('+A+'absFields certificate q).2')
save('.work/nnrat-complete/plans-signed-abs.json',JSON.stringify(rows))
