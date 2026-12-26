import {and} from '../../tools/calculus.mjs'
import fs from 'node:fs'
const prior=JSON.parse(fs.readFileSync('C:/Users/Med/peanlib/survey/fin-functions-v158/evidence/arithfunc-squarefree-expansion/proof.json','utf8'))
const mu=JSON.parse(fs.readFileSync('C:/Users/Med/peanlib/survey/finite-data/moebius-multiplicative/scope_moebius_multiplicative_mult/proof.json','utf8'))
const prefix=(proof,tag)=>{const script=proof[2],lib=script[0]==='library'?script[1]:[],body=script[0]==='library'?script[2]:script,names=new Set(lib.map(x=>x[0]));function walk(x){if(!Array.isArray(x))return x;if(x[0]==='use'&&names.has(x[1]))return ['use',tag+x[1],...x.slice(2).map(walk)];return x.map(walk)};return [...lib.map(([id,formula,s])=>[tag+id,formula,walk(s)]),[tag+'formula',proof[1],walk(body)]]}
const proof=['pa',and(prior[1],mu[1]),['library',[...prefix(prior,'exp_'),...prefix(mu,'mu_')],['both',['use','exp_formula'],['use','mu_formula']]]]
fs.mkdirSync('.work/arithfunc-squarefree-mu-plan',{recursive:true});fs.writeFileSync('.work/arithfunc-squarefree-mu-plan/plan.json',JSON.stringify(proof));console.log('combined PA proof bytes',JSON.stringify(proof).length)
