import '../../tools/proofs.mjs'
import {vars,mul,eq,lt,le,neg,and,both,pack,entries,lemma,request,use,apply,intro} from '../../tools/calculus.mjs'
import {quotient as Q} from '../../tools/graphs.mjs'
import {divides as D} from '../../tools/sequence.mjs'
import fs from 'node:fs'
const [n,d,q,k]=vars('prefixN prefixD prefixQ prefixK')
// Actual positive-factor bound, including q=0 and n=0.
const newProof=request('le_quotient_iff')
const old=JSON.parse(fs.readFileSync('C:/Users/Med/peanlib/survey/fin-functions-v151/evidence/antidiagonal-divisor-fold/proof.json','utf8'))
const prefix=(proof,tag)=>{const script=proof[2],lib=script[0]==='library'?script[1]:[],body=script[0]==='library'?script[2]:script,names=new Set(lib.map(x=>x[0]));function walk(x){if(!Array.isArray(x))return x;if(x[0]==='use'&&names.has(x[1]))return ['use',tag+x[1],...x.slice(2).map(walk)];return x.map(walk)};return [...lib.map(([id,formula,s])=>[tag+id,formula,walk(s)]),[tag+'formula',proof[1],walk(body)]]}
const proof=['pa',and(old[1],newProof[1]),['library',[...prefix(old,'div_'),...prefix(newProof,'prefix_')],['both',['use','div_formula'],['use','prefix_formula']]]]
fs.mkdirSync('.work/arithfunc-prefix-plan',{recursive:true});fs.writeFileSync('.work/arithfunc-prefix-plan/plan.json',JSON.stringify(proof));console.log('combined PA prefix graph bytes',JSON.stringify(proof).length)
