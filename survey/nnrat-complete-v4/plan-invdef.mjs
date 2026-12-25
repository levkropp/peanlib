import {json,save,sha,line} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=k=>['v',k],s=a=>['s',a],add=(a,b)=>['+',a,b],mul=(a,b)=>['*',a,b],eq=(a,b)=>['=',a,b],le=(a,b)=>['le',a,b],lt=(a,b)=>['lt',a,b],imp=(a,b)=>['imp',a,b],not=a=>['not',a],and=(a,b)=>['and',a,b],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),binder=x=>Array.isArray(x)&&['all','ex'].includes(x[0])
const linearRel=a=>Array.isArray(a)&&['=','le','lt'].includes(a[0])
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=imp(h,g);for(let i=0;i<n;i++)g=['all',g];return g}
function shift(t,d=1,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return V(t[1]>=depth?t[1]+d:t[1]);if(binder(t))return [t[0],shift(t[1],d,depth+1)];return [t[0],...t.slice(1).map(x=>shift(x,d,depth))]}
function instantiate(t,w,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return t[1]===depth?shift(w,depth):V(t[1]>depth?t[1]-1:t[1]);if(binder(t))return [t[0],instantiate(t[1],w,depth+1)];return [t[0],...t.slice(1).map(x=>instantiate(x,w,depth))]}
function lin(n,hs,g){if(hs.some(h=>same(h,g)))return 'hyp';let d=linearScript(wrap(n,hs,g)).proof;if(!d)throw Error('no linear proof '+JSON.stringify([hs,g]));for(let k=0;k<n+hs.length;k++)d=d[1];return d}
const R='Peanlib.RatCoreBridge.',I='Peanlib.NNRatInverseSupport.',B='Peanlib.RatNormalizeBridge.',N=R+'NNQ',num=R+'nnnum',den=R+'nnden',inv=I+'nninv',q='('+inv+' q)',n=V(4),d=V(3),g=V(2),m=V(1),e=V(0)
const z0=eq(n,0),nz=not(z0),d1=eq(d,1),m0=eq(m,0),ed=eq(e,d),nume=eq(m,d),dene=eq(e,n),g1=eq(g,1),IG=and(imp(z0,and(m0,ed)),imp(nz,and(nume,dene)))
const dvd=(a,b)=>['ex',eq(mul(shift(a),V(0)),shift(b))],cp=['all',imp(dvd(V(0),shift(n)),imp(dvd(V(0),shift(d)),eq(V(0),1)))],dN=dvd(d,n),dD=dvd(d,d),gD=dvd(g,d),gN=dvd(g,n)
const cpD=['mp',dD,['mp',dN,['spec',cp[1],d,'hyp'],['witness',0,['trans',0,'ring',['symm','hyp']]]],['witness',1,'ring']]
const G=and(gD,and(gN,['all',imp(dvd(V(0),shift(d)),imp(dvd(V(0),shift(n)),dvd(V(0),shift(g))))]))
const cpG=['mp',gD,['mp',gN,['spec',cp[1],g,'hyp'],['left',G[2][2],['right',gD,'hyp']]],['left',G[2],'hyp']]
const zeroOut=and(m0,eq(e,1)),nonOut=and(g1,and(nume,dene)),goal=and(imp(z0,zeroOut),imp(nz,nonOut))
const zProof=['intro',['have',d1,cpD,['have',and(m0,ed),['mp',z0,['left',IG[2],'hyp'],'hyp'],['both',['left',ed,'hyp'],['trans',d,['right',m0,'hyp'],'hyp']]]]]
const nProof=['intro',['both',cpG,['mp',nz,['right',IG[1],'hyp'],'hyp']]]
const task=['pa',wrap(5,[IG,cp,G],goal),'?'],proof=['gen',['gen',['gen',['gen',['gen',['intro',['intro',['intro',['both',zProof,nProof]]]]]]]]]
const row={name:'NNRat.inv_def',task,proof,ast:task[1],id:'nnratinvdef_'+sha(line(task)).slice(0,16),ratCoreSupport:true,ratOrderSupport:true,ratNormSupport:true,ratInvSupport:true,binders:['q'],args:['('+num+' q)','('+den+' q)','(Nat.gcd ('+den+' q) ('+num+' q))','('+num+' '+q+')','('+den+' '+q+')','('+I+'nnInvGraph q)','('+R+'reducedRealize ('+num+' q) ('+den+' q) q.val.reduced)','(Peanlib.SubgraphSupport.gcdGraph ('+den+' q) ('+num+' q))'],normalizedType:'∀ (q : '+N+'), '+q+' = '+B+'nnDivNat ('+den+' q) ('+num+' q)',host:'by\n    by_cases h : '+num+' q=0\n    · have e := certificate.1 h\n      exact ('+R+'nnZeroOfAbsDen e.1 e.2).trans (by rw [h]; exact ('+B+'nnDivZero ('+den+' q)).symm)\n    · have e := certificate.2 h\n      have hm : '+num+' ('+B+'nnDivNat ('+den+' q) ('+num+' q)) = '+den+' q := by\n        change ('+B+'normNat ('+den+' q) ('+num+' q)).num.natAbs = '+den+' q; unfold '+B+'normNat; rw [dif_neg h,dif_pos e.1] <;> rfl\n      have hd : '+den+' ('+B+'nnDivNat ('+den+' q) ('+num+' q)) = '+num+' q := by\n        change ('+B+'normNat ('+den+' q) ('+num+' q)).den = '+num+' q; unfold '+B+'normNat; rw [dif_neg h,dif_pos e.1] <;> rfl\n      exact '+R+'nnFields (e.2.1.trans hm.symm) (e.2.2.trans hd.symm)'}
save('.work/nnrat-complete/plans-invdef.json',JSON.stringify([row]))



