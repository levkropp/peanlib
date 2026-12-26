import fs from 'node:fs'
import {proposition} from './v2-proposition.mjs'
import assert from 'node:assert/strict'
const d='.work/int-prime-reuse', sources=new Map()
for(const key of ['Data','Algebra','NumberTheory']){
 const text=fs.readFileSync('.work/latest-public-v2/'+key+'.js','utf8')
 for(const [path,blob,im,decls] of JSON.parse('['+text.slice('globalThis.PeanlibIndex.add('.length,-2)+']')[1])for(const row of decls)sources.set(row[0],{path,ast:row[3]})
}
const targets=JSON.parse(fs.readFileSync('.work/latest-public-v2/targets.json','utf8'))
const baseline=fs.readFileSync(d+'/divisibility-root-rounding-proof/Replay.lean','utf8')
const marker='\nnamespace Replay\n'
for(const [name] of targets){
 const id='v2_'+name.toLowerCase().replaceAll('.','_').replaceAll("'",'_prime'),dir=d+'/v2-direct/'+id
 if(process.argv.length>2&&!process.argv.slice(2).includes(name))continue
 if(!fs.existsSync(dir+'/Replay.lean'))continue
 const ns='V2Proof_'+id
 const raw=fs.readFileSync(dir+'/Replay.lean','utf8'), p=raw.indexOf(marker)
 assert.ok([baseline,...['nat_mod_eq_modulus_mul_add','nat_prime_dvd_mul'].map(id=>fs.readFileSync('replays/'+id+'.lean','utf8'))].some(ref=>raw.slice(0,p)===ref.slice(0,ref.indexOf(marker))),'unexpected replay prelude')
 fs.writeFileSync(d+'/'+ns+'.lean','import RootRoundingReplay\n'+raw.slice(p).replaceAll('namespace Replay','namespace '+ns).replaceAll('end Replay','end '+ns).replaceAll('Replay.',ns+'.'))
 const {path,ast}=sources.get(name),[statement,logical]=proposition(ast)
 const [,negative]=raw.match(/^theorem exportedNegative :\n    (.+) :=$/m)
 let imports='import RootFactorSupport\nimport '+ns+'\nimport Mathlib.'+path.replaceAll('/','.')+'\n'
 if(name.includes('descFactorial'))imports+='import V2Aux_factorial_total\n'
 if(name.includes('sq_sub_sq'))imports+='import V2Aux_power_total\n'
 let code=imports+'\nnamespace '+ns+'\nopen RootExtract.Compare\nset_option maxRecDepth 16384\nset_option maxHeartbeats 64000000\n'
 code+='theorem equivalent :\n    '+negative+' ↔\n    '+statement+' :=\n  '+logical+'\n'
 code+='theorem original : '+statement+' := equivalent.mp exportedNegative\n'
 let dst='original'
 if(name==='Nat.Prime.dvd_or_dvd'){
  dst='clean'
  code+='theorem clean : ∀ (p a b:Nat), RootExtract.MathlibView.prime p → p ∣ a*b → p∣a∨p∣b := by\n  intro p a b h;exact original p a b ((RootExtract.MathlibView.primeIff p).mpr h)\n'
 }
 code+='end '+ns+'\n#print axioms '+ns+'.'+dst+'\n'
 fs.writeFileSync(d+'/V2Host_'+id+'.lean',code)
 const template=fs.readFileSync(d+'/Fresh_fibAddExact.lean','utf8')
 let fresh=template.replace('ExactFibAdd','V2Host_'+id).replace('Int.fib_add',name).replaceAll('Peanlib.IntFibRecPort.fibAddExact',ns+'.'+dst).replace('IntFibReplay_fib_at_step.exportedNegative',ns+'.exportedNegative')
 fs.writeFileSync(d+'/Fresh_V2_'+id+'.lean',fresh)
}
