import {json,save,sha,line} from '../../tools/environment.mjs'
import {linearScript} from '../../tools/linear-search.mjs'
const z='(⟨0%n, Nat.mod_lt 0 (Nat.pos_of_ne_zero inst.out)⟩ : Fin n)',zp='(⟨0%(n+1), Nat.mod_lt 0 (Nat.zero_lt_succ n)⟩ : Fin (n+1))', rows=[]
const V=k=>['v',k],eq=(a,b)=>['=',a,b],lt=(a,b)=>['lt',a,b],iff=(a,b)=>['iff',a,b],imp=(a,b)=>['imp',a,b],plus=(a,b)=>['+',a,b]
function arith(name,ast,binders,args,host,normalizedType,proof=null){const task=['pa',ast,'?'];proof??=linearScript(ast).proof;if(!proof)throw Error(name+' unproved');rows.push({name:'Fin.'+name,task,proof,ast,id:'fintop_'+sha(line(task)).slice(0,16),binders,args,host,normalizedType})}
const refl=['all',eq(V(0),V(0))], head='∀ (n : Nat) [inst : NeZero n], ',headI='∀ {n : Nat} [inst : NeZero n], '
arith('val_top',refl,['n','inst'],['(n-1)'],'certificate',head+'n-1 = n-1')
for(const name of ['rev_bot','rev_zero_eq_top'])arith(name,refl,['n','inst'],[z+'.rev.val'],'Fin.eq_of_val_eq certificate',(name==='rev_bot'?headI:head)+z+'.rev = '+z+'.rev')
const inv=json('.work/fin-gcd6/plans-first.json').find(p=>p.name==='Fin.rev_involutive')
rows.push({...inv,name:'Fin.rev_top',binders:['n','inst'],args:inv.args.map(s=>s.replace(/\bx0\b/g,'n').replace(/\bx1\b/g,z)),normalizedType:headI+z+'.rev.rev = '+z})
const n=V(2),v=V(1),r=V(0),h=eq(plus(plus(v,1),r),n),vz=eq(v,0),go=iff(eq(v,r),eq(n,1)),wrap=(hs,g)=>{for(let a of [...hs].reverse())g=imp(a,g);for(let i=0;i<3;i++)g=['all',g];return g}
const lin=(hs,g)=>{let d=linearScript(wrap(hs,g)).proof;for(let i=0;i<3+hs.length;i++)d=d[1];return d}
const pr=['gen',['gen',['gen',['intro',['intro',['both',['intro',lin([h,vz,go[1]],go[2])],['intro',lin([h,vz,go[2]],go[1])]]]]]]]
arith('zero_eq_top',wrap([h,vz],go),['n','inst'],['n',z+'.val',z+'.rev.val','((Peanlib.SubgraphSupport.subGraph n (Nat.succ '+z+'.val)).1 '+z+'.isLt)','(Nat.zero_mod n)'],'Iff.intro (fun e => certificate.mp (congrArg Fin.val e)) (fun e => Fin.eq_of_val_eq (certificate.mpr e))',headI+z+' = '+z+'.rev ↔ n=1',pr)
save('.work/fin-gcd6/plans-top.json',JSON.stringify(rows))

