import {save,sha,line,json} from '../../tools/environment.mjs'
const R='Peanlib.RatCoreBridge.',S='Peanlib.RatSignedNormalizeBridge.',P='Subtype',PN='{n : Nat // 0 < n}',rows=[],v=i=>['v',i],eq=(a,b)=>['=',a,b],and=(a,b)=>['and',a,b],imp=(a,b)=>['imp',a,b],iff=(a,b)=>['iff',a,b],wrap=(n,g)=>{for(let i=0;i<n;i++)g=['all',g];return g}
const i1=wrap(1,eq(v(0),v(0))),p1=['gen','ring'],refl=wrap(2,and(eq(v(1),v(1)),eq(v(0),v(0)))),rp=['gen',['gen',['both','ring','ring']]]
function put(name,f,proof,binders,args,host,normalizedType,extra={}){const task=['pa',f,'?'];rows.push({name:'Rat.'+name,task,proof,ast:f,id:'ratcoreextra_'+sha(line(task)).slice(0,16),binders,args,host,normalizedType,ratCoreSupport:true,...extra})}
const p=q=>'(\u27e8'+q+'.den, '+R+'denPos '+q+'\u27e9 : '+PN+')',one='(\u27e81, Nat.succ_pos 0\u27e9 : '+PN+')'
put('coe_pnatDen',i1,p1,['q'],['q.den'],'certificate','\u2200 q : Rat, '+p('q')+'.val=q.den')
const e=eq(v(1),v(0)),f=wrap(2,iff(e,e)),proof=['gen',['gen',['both',['intro','hyp'],['intro','hyp']]]]
put('pnatDen_eq_iff_den_eq',f,proof,['q','n'],['q.den','n.val'],'Iff.intro (fun h => certificate.mp (congrArg Subtype.val h)) (fun h => Subtype.ext (certificate.mpr h))','\u2200 {q : Rat} {n : '+PN+'}, '+p('q')+' = n \u2194 q.den=n.val')
for(const k of ['zero','one'])put('pnatDen_'+k,eq(1,1),'ring',[],[],'Subtype.ext certificate',p(R+'r'+k)+'='+one)
put('mk\x27_num_den',refl,rp,['q'],['q.num.natAbs','q.den'],R+'ratFields (congrArg (fun _ : Nat => q.num) certificate.1) certificate.2','\u2200 q : Rat, (\u27e8q.num,q.den,q.den_nz,q.reduced\u27e9 : Rat)=q')
const eh=wrap(1,imp(eq(v(0),1),eq(v(0),1))),ep=['gen',['intro','hyp']]
put('eq_num_of_isInt',eh,ep,['q','h'],['q.den','(by\n    change (q.den == 1) = true at h\n    cases e : q.den with\n    | zero => exact False.elim (Bool.noConfusion ((congrArg (fun x : Nat => (x == 1) = true) e) \u25b8 h))\n    | succ n =>\n      cases n with\n      | zero => rfl\n      | succ n => exact False.elim (Bool.noConfusion ((congrArg (fun x : Nat => (x == 1) = true) e) \u25b8 h)))'],R+'ratFields rfl certificate','\u2200 {q : Rat}, q.isInt=true \u2192 q='+R+'rint q.num')
put('mkRat_eq_divInt',refl,rp,['n','d'],['n.natAbs','d'],R+'ratFields (congrArg (fun _ : Nat => ('+S+'normSigned n d).num) certificate.1) (congrArg (fun _ : Nat => ('+S+'normSigned n d).den) certificate.2)','\u2200 (n : Int) (d : Nat), '+S+'normSigned n d='+S+'divSigned n (Int.ofNat d)',{ratNormSupport:true,ratOrderSupport:true})
save('.work/nnrat-complete/plans-signed-fields.json',JSON.stringify(rows))
