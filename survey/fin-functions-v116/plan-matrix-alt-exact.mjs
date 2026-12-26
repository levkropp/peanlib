import '../../tools/proofs.mjs';
import {vars,add,eq,lt,lemma,request,apply,both,intro,witness,via,rw,sym} from '../../tools/calculus.mjs';
import {remainder as R,modEq as M} from '../../tools/graphs.mjs';
import {mtrans} from '../../tools/modular.mjs';
import {linearScript} from '../../tools/linear-search.mjs';
import {json,sha,line} from '../../tools/environment.mjs';
import {saveCompactPlan} from './plan-compact.mjs';
const [n,k,r,d,x,y,u,z]=vars('n k r d x y u z');
lemma('matrix_alt_small',[n,k,r],[R(k,n,r),lt(k,n)],eq(r,k),apply('remainder_unique',[k,n,r,k],['hyp',both(intro('rfl'),intro(both('hyp',witness(0,'ring'))))]));
lemma('matrix_alt_right',[n,k,r,d],[R(k,n,r),eq(add(n,d),k),lt(d,n)],eq(r,d),apply('remainder_unique',[k,n,r,d],['hyp',both(intro(via(add(n,d),rw(n,0,'hyp','ring'),'hyp')),intro(both('hyp',witness(1,via(add(n,d),'ring','hyp')))))]));
const mResid=(a,b)=>apply('nat_mod_mod_eq',[a,n,b]);
lemma('matrix_alt_odd_mod',[n,x,y,u,z],[R(x,n,y),R(1,n,u),R(add(y,u),n,z)],M(n,z,add(x,1)),mtrans(n,z,add(y,u),add(x,1),mResid(add(y,u),z),apply('nat_mod_eq_add',[n,y,x,u,1],[mResid(x,y),mResid(1,u)])));
const v=i=>['v',i],A=(a,b)=>['+',a,b],LT=(a,b)=>['lt',a,b],E=(a,b)=>['=',a,b],N=v(1),I=v(0);
const forms=[],proofs=[],known=new Set(json('pa.json').map(e=>e[0])),lib=new Map();
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=['imp',h,g];for(let i=0;i<n;i++)g=['all',g];return g};
function linear(name,n,hs,g){const f=wrap(n,hs,g),p=linearScript(f);if(!p.proof)throw Error(name+': '+JSON.stringify(p));forms.push(f);proofs.push(p.proof)}
function req(name){const r=request(name);forms.push(r[1]);if(r[2][0]==='library'){for(const e of r[2][1].filter(e=>!known.has(e[0]))){if(lib.has(e[0])&&JSON.stringify(lib.get(e[0]))!==JSON.stringify(e))throw Error('conflict '+e[0]);lib.set(e[0],e)}proofs.push(r[2][2]);}else proofs.push(r[2]);}
linear('double bound',2,[LT(I,N)],LT(A(I,I),A(N,N)));linear('bit bound',2,[LT(I,N)],LT(A(A(I,I),1),A(N,N)));linear('cut bound',3,[E(A(v(2),v(0)),v(1)),LT(v(1),A(v(2),v(2)))],LT(v(0),v(2)));req('matrix_alt_small');req('matrix_alt_right');req('matrix_alt_odd_mod');
const ast=forms.reduceRight((r,l)=>['and',l,r]),proof=['library',[...lib.values()],proofs.reduceRight((r,l)=>['both',l,r])],task=['pa',ast,'?'],id='matrixalt_'+sha(line(task)).slice(0,16);
const rows=[],P='Peanlib.MatrixAltExact.',Q='Peanlib.FinTupleCons.',T='∀ {α:Type u} {n:Nat} (x:α) (u:Fin n→α) (i:Fin (n+1)), ',cf=`@${Q}consCF n (fun _=>α) x u`,ap=`${P}vecAppendCF rfl (${cf}) (${cf})`;
function addRow(name,host,normalizedType){rows.push({name:'Matrix.'+name,task,ast,proof,id,binders:['α','n','x','u','i'],host:P+host,normalizedType,normalizedOnly:true,rawFirst:false,polymorphic:true,tupleIndexSupport:true,tupleConsSupport:true,listModSupport:true,matrixAltSupport:true})}
addRow('cons_vec_bit0_eq_alt0','consBit0 certificate x u i',T+`${cf} (Fin.add i i)=${P}alt0CF rfl (${ap}) i`);
addRow('cons_vec_bit1_eq_alt1','consBit1 certificate x u i',T+`${cf} (Fin.add (Fin.add i i) (${P}oneCF n))=${P}alt1CF rfl (${ap}) i`);
const compact=saveCompactPlan('.work/fin-functions/plans-matrix-alt-exact.json',rows);console.log(id,compact.expandedSHA256,rows.length);