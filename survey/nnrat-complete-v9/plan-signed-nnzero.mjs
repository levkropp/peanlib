import {json,read,sha,line,save,pretty} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=(s)=>({v:s}), plus=(a,b)=>['+',a,b], s=a=>['s',a], eq=(a,b)=>['=',a,b],lt=(a,b)=>['lt',a,b],le=(a,b)=>['le',a,b],imp=(a,b)=>['imp',a,b],and=(a,b)=>['and',a,b],iff=(a,b)=>['iff',a,b],not=a=>['not',a],GUnused=(p,i,a)=>and(imp(lt(i,p),eq(a,i)),imp(le(p,i),eq(a,s(i))))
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
const p=v(2),n=v(1),d=v(0),pn=le(p,n),np=lt(n,p),z1=eq(p,0),z2=eq(n,0),z=and(z1,z2),L=plus(mul(p,d),mul(n,d)),Rr=plus(mul(n,d),mul(p,d)),e=eq(L,Rr),rle=le(L,Rr),goal=and(imp(pn,and(pn,not(np))),and(imp(z,pn),rle)),q1=['intro',['both','hyp',['intro',lin([pn,np],'bot')]]],q2=['intro',['have',z1,['left',z2,'hyp'],['have',z2,['right',z1,'hyp'],lin([z1,z2],pn)]]],q3=['have',e,'ring',lin([e],rle)],f=wrap(3,[],goal),proof=['gen',['gen',['gen',['both',q1,['both',q2,q3]]]]]
const task=['pa',f,'?'],R='Peanlib.RatCoreBridge.',O='Peanlib.RatOrderBridge.',S='Peanlib.RatSignedNormalizeBridge.',Lr='Peanlib.NNRatLiftSupport.',A='Peanlib.NNRatSignedAbsSupport.',C='Peanlib.RatToNNCutSupport.',N=R+'NNQ',rows=[]
function add(name,binders,ty,host){rows.push({name:'Rat.'+name,task,proof,ast:f,id:'ratnnzero_'+sha(line(task)).slice(0,16),ratCoreSupport:true,ratOrderSupport:true,ratNormSupport:true,ratLiftSupport:true,binders,args:['('+O+'ipos q.num)','('+O+'ineg q.num)','q.den'],normalizedType:ty,host})}
add('toNNRat_pos',['q'],'\u2200 {q : Rat}, '+O+'nnlt '+R+'nnzero ('+Lr+'nnTo q) \u2194 '+R+'rlt '+R+'rzero q','by\n    change '+R+'rlt '+R+'rzero ('+Lr+'rmax q '+R+'rzero) \u2194 '+R+'rlt '+R+'rzero q\n    unfold '+Lr+'rmax\n    split\n    \u00b7 rename_i h\n      exact \u27e8fun h0 => False.elim (Nat.not_lt_zero 0 (('+S+'ratPosSign '+R+'rzero).mp h0)),fun hp => False.elim ((certificate.1 (('+S+'ratNonposSign q).mp h)).2 (('+S+'ratPosSign q).mp hp))\u27e9\n    \u00b7 exact Iff.rfl')
add('toNNRat_eq_zero',['q'],'\u2200 {q : Rat}, '+Lr+'nnTo q='+R+'nnzero \u2194 '+R+'rle q '+R+'rzero','by\n    constructor\n    \u00b7 intro e\n      have h := congrArg Subtype.val e\n      change '+Lr+'rmax q '+R+'rzero='+R+'rzero at h\n      unfold '+Lr+'rmax at h\n      split at h\n      \u00b7 rename_i h0; exact h0\n      \u00b7 exact ('+S+'ratNonposSign q).mpr (certificate.2.1 \u27e8congrArg (fun a : Rat => '+O+'ipos a.num) h,congrArg (fun a : Rat => '+O+'ineg a.num) h\u27e9)\n    \u00b7 intro h; apply Subtype.ext\n      change '+Lr+'rmax q '+R+'rzero='+R+'rzero\n      unfold '+Lr+'rmax\n      rw [if_pos (('+S+'ratNonposSign q).mpr (certificate.1 (('+S+'ratNonposSign q).mp h)).1)]')
add('le_coe_toNNRat',['q'],'\u2200 q : Rat, '+R+'rle q ('+Lr+'nnTo q).val','by\n    change '+R+'rle q ('+Lr+'rmax q '+R+'rzero)\n    unfold '+Lr+'rmax\n    split\n    \u00b7 rename_i h; exact ('+S+'ratNonposSign q).mpr (certificate.1 (('+S+'ratNonposSign q).mp h)).1\n    \u00b7 exact ('+O+'ratLeCross q q).mpr certificate.2.2')
const abs=json('.work/nnrat-complete/plans-signed-abs.json')[0]
rows.push({...abs,name:'Rat.coe_nnabs',binders:['q'],args:[],normalizedType:'\u2200 q : Rat, '+A+'rabs q='+A+'rabs q',host:R+'ratFields (('+A+'absFields certificate q).1.trans ('+A+'absFields certificate q).1.symm) (('+A+'absFields certificate q).2.trans ('+A+'absFields certificate q).2.symm)'})
const cut=json('.work/nnrat-complete/plans-signed-nncut.json')[0],lift=json('.work/nnrat-complete/plans-lift.json')[0],combined=['pa',and(cut.task[1],lift.task[1]),'?'],sub='(\u27e8p,h\u27e9 : '+N+')',args=lift.args.map(s=>s.replace(/\bq\b/g,sub)),liftBody=lift.host.replace('rename_i h;','rename_i hh;').replace('.mp h);','.mp hh);').replace(/\bq\b/g,sub).replace(/\bcertificate\b/g,'lc')
rows.push({...cut,name:'Rat.toNNRat_le_toNNRat_iff',task:combined,proof:['both',cut.proof,lift.proof],ast:combined[1],id:'ratnncutlift_'+sha(line(combined)).slice(0,16),binders:['p','q','h'],args:[],normalizedType:'\u2200 {p q : Rat}, '+R+'rle '+R+'rzero p \u2192 ('+O+'nnle ('+Lr+'nnTo q) ('+Lr+'nnTo p) \u2194 '+R+'rle q p)',host:'by\n    have lc := certificate.2 '+args.join(' ')+'\n    have e : '+Lr+'nnTo p='+sub+' := '+liftBody.replace(/\n/g,'\n    ')+'\n    rw [e]\n    exact '+C+'toLe certificate.1 q '+sub})
save('.work/nnrat-complete/plans-signed-nnzero.json',JSON.stringify(rows))