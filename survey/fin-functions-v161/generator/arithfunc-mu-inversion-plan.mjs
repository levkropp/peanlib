import '../../tools/proofs.mjs'
import {vars,mul,eq,neg,and,both,pack,entries,lemma,request,use,apply,intro,via,sym,congr} from '../../tools/calculus.mjs'
import {quotient as Q} from '../../tools/graphs.mjs'
import {divides as D} from '../../tools/sequence.mjs'
import {change} from '../../tools/order.mjs'
import {factorLeft,scaleDvd,unscaleDvd} from '../../tools/scaling.mjs'
import {mulCancel} from '../../tools/mod-cancel.mjs'
import {iff} from '../../tools/divisibility.mjs'
import fs from 'node:fs'
const [n,a,b,q,t]=vars('miN miA miB miQ miT')
const prod=apply('mul_quotient_of_dvd',[a,n,q])
const fwd=change(t=>D(mul(a,b),t),mul(a,q),n,prod,scaleDvd(a,b,q))
const back=unscaleDvd(a,b,q,change(t=>D(mul(a,b),t),n,mul(a,q),sym(prod),'hyp'))
lemma('scope_mu_divides_quotient',[n,a,b,q],[neg(eq(a,0)),D(a,n),Q(n,a,q)],iff(D(b,q),D(mul(a,b),n)),both(intro(fwd),intro(back)))
const qOne=via(mul(a,1),'ring',mul(a,q),congr(t,mul(a,t),1,q,sym()),prod)
const aOne=mulCancel(q,1,a,via(mul(a,q),'ring',n,prod,a,sym(),'ring'))
lemma('scope_mu_quotient_one_iff',[n,a,q],[neg(eq(a,0)),D(a,n),Q(n,a,q)],iff(eq(q,1),eq(a,n)),both(intro(qOne),intro(aOne)))
const ids=['scope_mu_divides_quotient','scope_mu_quotient_one_iff'];lemma('scope_mu_inversion_graph_bundle',[],[],and(...ids.map(n=>entries.get(n).formula)),both(...ids.map(n=>use(n))))
const newProof=request('scope_mu_inversion_graph_bundle')
const old=JSON.parse(fs.readFileSync('C:/Users/Med/peanlib/survey/fin-functions-v159/evidence/arithfunc-squarefree-mu/proof.json','utf8'))
const prefix=(proof,tag)=>{const script=proof[2],lib=script[0]==='library'?script[1]:[],body=script[0]==='library'?script[2]:script,names=new Set(lib.map(x=>x[0]));function walk(x){if(!Array.isArray(x))return x;if(x[0]==='use'&&names.has(x[1]))return ['use',tag+x[1],...x.slice(2).map(walk)];return x.map(walk)};return [...lib.map(([id,formula,s])=>[tag+id,formula,walk(s)]),[tag+'formula',proof[1],walk(body)]]}
const proof=['pa',and(old[1],newProof[1]),['library',[...prefix(old,'prior_'),...prefix(newProof,'inv_')],['both',['use','prior_formula'],['use','inv_formula']]]]
fs.mkdirSync('.work/arithfunc-mu-inversion-plan',{recursive:true});fs.writeFileSync('.work/arithfunc-mu-inversion-plan/plan.json',JSON.stringify(proof));console.log('combined inversion PA graph bytes',JSON.stringify(proof).length)

