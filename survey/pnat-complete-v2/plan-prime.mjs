import {json,save,sha,line} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const V=k=>['v',k],s=a=>['s',a],add=(a,b)=>['+',a,b],mul=(a,b)=>['*',a,b],eq=(a,b)=>['=',a,b],le=(a,b)=>['le',a,b],lt=(a,b)=>['lt',a,b],imp=(a,b)=>['imp',a,b],not=a=>['not',a],and=(a,b)=>['and',a,b],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),binder=x=>Array.isArray(x)&&['all','ex'].includes(x[0])
const linearRel=a=>Array.isArray(a)&&['=','le','lt'].includes(a[0])
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=imp(h,g);for(let i=0;i<n;i++)g=['all',g];return g}
function shift(t,d=1,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return V(t[1]>=depth?t[1]+d:t[1]);if(binder(t))return [t[0],shift(t[1],d,depth+1)];return [t[0],...t.slice(1).map(x=>shift(x,d,depth))]}
function instantiate(t,w,depth=0){if(!Array.isArray(t))return t;if(t[0]==='v')return t[1]===depth?shift(w,depth):V(t[1]>depth?t[1]-1:t[1]);if(binder(t))return [t[0],instantiate(t[1],w,depth+1)];return [t[0],...t.slice(1).map(x=>instantiate(x,w,depth))]}
function lin(n,hs,g){if(hs.some(h=>same(h,g)))return 'hyp';let d=linearScript(wrap(n,hs,g)).proof;if(!d)throw Error('no linear proof '+JSON.stringify([hs,g]));for(let k=0;k<n+hs.length;k++)d=d[1];return d}
const n=V(0),pos=lt(0,n),ne=not(eq(n,1)),lib=json('pa.json').find(x=>x[0]==='nat_exists_prime_and_dvd')[1],E=lib[1][2],full=E[1],pc=full[1],dvd=full[2],P=pc[2],primeB=and(pc[1],['all',imp(le(V(0),V(1)),P[1])]),goal=['ex',and(le(V(0),V(1)),and(primeB,dvd))]
const hPos=shift(pos),nz=not(eq(V(1),0)),nzP=['intro',lin(2,[hPos,eq(V(1),0)],'bot')],bound=['mp',nz,['mp',dvd,['use','dvd_le',V(0),V(1)],'hyp'],nzP]
const pp=['both',['left',P,'hyp'],['gen',['intro',['spec',shift(P)[1],V(0),['right',shift(pc[1]),'hyp']]]]]
const after=['have',pc,['left',dvd,'hyp'],['have',dvd,['right',pc,'hyp'],['witness',V(0),['both',bound,['both',pp,'hyp']]]]]
const proof=['gen',['intro',['intro',['obtain',full,['mp',ne,['use','nat_exists_prime_and_dvd',n],'hyp'],after]]]]
const task=['pa',wrap(1,[pos,ne],goal),'?'],N='Peanlib.PNatCompletePrime.',row={name:'PNat.exists_prime_and_dvd',task,proof,ast:task[1],id:'pnatprimeexist_'+sha(line(task)).slice(0,16),primeSupport:true,binders:['n','h'],args:['n.val','n.property','(fun e => h (Subtype.eq e))'],host:'by\n    obtain ⟨p,hp,pr,hd⟩ := certificate\n    let q : PNat := ⟨p,Nat.lt_trans (Nat.succ_pos 0) pr.1⟩\n    exact ⟨q,'+N+'boundedPrimeRealize p pr,'+N+'fromNDvd hd⟩',normalizedType:'∀ {n : PNat}, n ≠ (⟨1,Nat.succ_pos 0⟩ : PNat) → ∃ p : PNat, '+N+'MathlibView.prime p.val ∧ '+N+'pdvd p n'}
save('.work/pnat-complete/plans-prime.json',JSON.stringify([row]));console.log('planned')
