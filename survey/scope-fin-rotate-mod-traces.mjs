import '../tools/proofs.mjs';
import {vars,add,eq,lt,lemma,apply,both,intro,witness,via,congr,sym,request} from '../tools/calculus.mjs';
import {remainder as R} from '../tools/graphs.mjs';
import {json,sha,line} from '../tools/environment.mjs';
import {prover,saveResult} from '../tools/prover.mjs';
import {resolve,join} from 'node:path';import {mkdirSync} from 'node:fs';
const [n,k,r,z]=vars('n k r z');
lemma('fe_rotate_mod_small',[n,k,r],[R(k,n,r),lt(k,n)],eq(r,k),apply('remainder_unique',[k,n,r,k],['hyp',both(intro('rfl'),intro(both('hyp',witness(0,'ring'))))]));
lemma('fe_rotate_mod_self',[n,r],[R(n,n,r),lt(0,n)],eq(r,0),apply('remainder_unique',[n,n,r,0],['hyp',both(intro(sym()),intro(both('hyp',witness(1,'ring'))))]));
lemma('fe_rotate_mod_add_once',[n,k,r],[R(add(n,k),n,r),lt(k,n)],eq(r,k),apply('remainder_unique',[add(n,k),n,r,k],['hyp',both(intro(via(add(0,k),'ring',congr(z,add(z,k),0,n,sym()))),intro(both('hyp',witness(1,'ring'))))]));
const base='survey/finite-data/fin-equiv-arithmetic/receipt';const prevTask=json(base+'/task.json'),prevProof=json(base+'/proof.json');
const old=prevProof[2][0]==='library'?prevProof[2][2]:prevProof[2];
const known=new Set(json('pa.json').map(r=>r[0])),custom=new Map(),forms=[],proofs=[];
for(const n of ['fe_rotate_mod_small','fe_rotate_mod_self','fe_rotate_mod_add_once','remainder_zero']){
 const req=request(n);forms.push(req[1]);if(req[2][0]==='library'){for(const row of req[2][1])if(!known.has(row[0]))custom.set(row[0],row);proofs.push(req[2][2]);}else proofs.push(req[2]);
}
const ast=['and',prevTask[1],forms.reduceRight((r,l)=>['and',l,r])],proof=['library',[...custom.values()],['both',old,proofs.reduceRight((r,l)=>['both',l,r])]],task=['pa',ast,'?'],id='finrotmod_'+sha(line(task)).slice(0,16);
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover(json('pa.json'));
try{const result=await worker.verify(task,['pa',ast,proof]);if(!result.ok){console.log(result.trial.issues);process.exitCode=1}else{saveResult(result,join(out,id));console.log(id)}}finally{await worker.close()}
