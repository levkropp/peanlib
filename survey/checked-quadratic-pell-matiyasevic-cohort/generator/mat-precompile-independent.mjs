import {cli,sha} from '../tools/environment.mjs'
import {checkerPin,leanPin,standaloneSource} from '../tools/records.mjs'
import {resolve} from 'node:path'
import {writeFileSync,readFileSync} from 'node:fs'
checkerPin();leanPin()
const root=resolve('.work/mat-source-checkpoint/evidence-in-progress')
const proof=resolve(root,'proof.json'),task=resolve(root,'task.json')
const raw=cli(['emit',proof,task]),src=standaloneSource(raw)
const dir=resolve('.work/pell-matiyasevic-exact')
writeFileSync(resolve(dir,'Replay.lean'),src,{flag:'wx'})
console.log('Independent official emit and precompile input SHA256',sha(src))
