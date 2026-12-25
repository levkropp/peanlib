import {json,read,sha,line,save,pretty} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=(s)=>({v:s}), plus=(a,b)=>['+',a,b], s=a=>['s',a], eq=(a,b)=>['=',a,b],lt=(a,b)=>['lt',a,b],le=(a,b)=>['le',a,b],imp=(a,b)=>['imp',a,b],and=(a,b)=>['and',a,b],iff=(a,b)=>['iff',a,b],not=a=>['not',a],G=(p,i,a)=>and(imp(lt(i,p),eq(a,i)),imp(le(p,i),eq(a,s(i))))
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),atom=a=>Array.isArray(a)&&['=','lt','le'].includes(a[0]),wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=imp(h,g);for(let i=0;i<n;i++)g=['all',g];return g}
const binder=x=>Array.isArray(x)&&["all","ex"].includes(x[0]); const linearRel=atom;
function shift(t,d=1,depth=0){
 if(!Array.isArray(t))return t
 if(t[0]==='v')return ['v',t[1]>=depth?t[1]+d:t[1]]
 if(binder(t))return [t[0],shift(t[1],d,depth+1)]
 return [t[0],...t.slice(1).map(x=>shift(x,d,depth))]
}
function instantiate(t,w,depth=0){
 if(!Array.isArray(t))return t
 if(t[0]==='v')return t[1]===depth?shift(w,depth):['v',t[1]>depth?t[1]-1:t[1]]
 if(binder(t))return [t[0],instantiate(t[1],w,depth+1)]
 return [t[0],...t.slice(1).map(x=>instantiate(x,w,depth))]
}
const mul=(a,b)=>['*',a,b],v=i=>['v',i]
function lin(hs,g){
 const used=new Map()
 function atomize(t){if(!Array.isArray(t))return t;if(t[0]==='v'||t[0]==='*'){let k=JSON.stringify(t);if(!used.has(k))used.set(k,{term:t,i:used.size});return v(used.get(k).i)}return [t[0],...t.slice(1).map(atomize)]}
 const h=hs.map(atomize),goal=atomize(g),ts=[...used.values()];let f=wrap(ts.length,h,goal),d=linearScript(f).proof
 if(!d)throw Error('linear failure '+JSON.stringify([hs,g]))
 for(const x of ts.reverse()){let b=f[1];d=['spec',b,x.term,d];f=instantiate(b,x.term)}
 for(const h of hs){if(!same(f[1],h))throw Error('wrong premise');d=['mp',h,d,'hyp'];f=f[2]}
 if(!same(f,g))throw Error('wrong goal')
 return d
}
const ap=v(5),an=v(4),ad=v(3),bp=v(2),bn=v(1),bd=v(0),pa=le(ap,an),pb=le(bp,bn),La=plus(mul(ap,bd),mul(bn,ad)),Ra=plus(mul(an,bd),mul(bp,ad)),hab=le(La,Ra),adPos=lt(0,ad),bdPos=lt(0,bd)
const c00=imp(pa,imp(pb,le(0,0))),c01=imp(pa,imp(not(pb),le(bn,bp))),c10=imp(not(pa),imp(pb,'bot')),c11=imp(not(pa),imp(not(pb),hab)),goal=and(and(c00,c01),and(c10,c11))
const p00=['intro',['intro',['use','le_refl',0]]]
const p01=['intro',['intro',['have',lt(bn,bp),['mp',not(pb),['use','rp_not_le',bp,bn],'hyp'],lin([lt(bn,bp)],le(bn,bp))]]]
const apPos=lt(an,ap),t1=lt(mul(an,bd),mul(ap,bd)),t2=le(mul(bp,ad),mul(bn,ad))
const mulStrict=['mp',le(bd,bd),['mp',bdPos,['mp',apPos,['use','rp_mul_lt_mul',an,ap,bd,bd],'hyp'],'hyp'],['use','le_refl',bd]]
const mulLe=['mp',le(ad,ad),['mp',pb,['use','mul_le_mul',bp,bn,ad,ad],'hyp'],['use','le_refl',ad]]
const p10=['intro',['intro',['have',apPos,['mp',not(pa),['use','rp_not_le',ap,an],'hyp'],['have',t1,mulStrict,['have',t2,mulLe,lin([hab,t1,t2],'bot')]]]]]
const p11=['intro',['intro','hyp']],hs=[adPos,bdPos,hab],task=['pa',wrap(6,hs,goal),'?'];let proof=['both',['both',p00,p01],['both',p10,p11]];for(const _ of hs)proof=['intro',proof];for(let i=0;i<6;i++)proof=['gen',proof]
const R='Peanlib.RatCoreBridge.',O='Peanlib.RatOrderBridge.',L='Peanlib.NNRatLiftSupport.'
const simp='simp only ['+O+'crossLeft,'+O+'crossRight,'+R+'rzero,'+R+'rint,'+O+'ipos,'+O+'ineg,Nat.mul_one,Nat.zero_mul,Nat.add_zero,Nat.zero_add]'
const toP=(x)=>'((show '+O+'ipos '+x+'.num ≤ '+O+'ineg '+x+'.num from by have k := ('+O+'ratLeCross '+x+' '+R+'rzero).mp h'+x+'; '+simp+' at k; exact k))'
const notP=(x)=>'(fun e => h'+x+' (('+O+'ratLeCross '+x+' '+R+'rzero).mpr (by '+simp+'; exact e)))'
const row={name:'NNRat.toNNRat_mono',task,proof,ast:task[1],id:'nnratmaxmono_'+sha(line(task)).slice(0,16),ratCoreSupport:true,ratOrderSupport:true,ratLiftSupport:true,binders:['a','b','h'],args:['('+O+'ipos a.num)','('+O+'ineg a.num)','a.den','('+O+'ipos b.num)','('+O+'ineg b.num)','b.den','('+R+'denPos a)','('+R+'denPos b)','(('+O+'ratLeCross a b).mp h)'],normalizedType:'∀ {a b : Rat}, '+R+'rle a b → '+O+'nnle ('+L+'nnTo a) ('+L+'nnTo b)',host:'by\n    change '+R+'rle ('+L+'rmax a '+R+'rzero) ('+L+'rmax b '+R+'rzero)\n    unfold '+L+'rmax\n    split\n    · rename_i ha\n      split\n      · rfl\n      · rename_i hb\n        apply ('+O+'ratLeCross '+R+'rzero b).mpr\n        '+simp+'\n        exact certificate.1.2 '+toP('a')+' '+notP('b')+'\n    · rename_i ha\n      split\n      · rename_i hb\n        exact False.elim (certificate.2.1 '+notP('a')+' '+toP('b')+')\n      · exact h'}
save('.work/nnrat-complete/plans-lift-mono.json',JSON.stringify([row]))

