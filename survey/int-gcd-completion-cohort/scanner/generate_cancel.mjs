import '../peanlib-public/tools/proofs.mjs'
import {request} from '../peanlib-public/tools/calculus.mjs'
import fs from 'node:fs'
import crypto from 'node:crypto'
const p='gcd-int-completion/auto/proposals.json',rows=JSON.parse(fs.readFileSync(p))
const proof=request('dvd_reduced_factor'),f=proof[1],id='gcdmore_auto_'+crypto.createHash('sha256').update(JSON.stringify(f)).digest('hex').slice(0,16)
fs.writeFileSync('gcd-int-completion/auto/tasks/'+id+'.json',JSON.stringify(['pa',f,'?'])+'\n')
fs.writeFileSync('gcd-int-completion/auto/proofs/'+id+'.json',JSON.stringify(proof)+'\n')
for(const source of ['Int.ModEq.cancel_right_div_gcd','Int.ModEq.cancel_left_div_gcd'])rows.push({source,id,alias:'gcdmore_auto_'+source.replaceAll('.','_').toLowerCase(),kind:'dvd_reduced_factor'})
fs.writeFileSync(p,JSON.stringify(rows,null,2)+'\n')
