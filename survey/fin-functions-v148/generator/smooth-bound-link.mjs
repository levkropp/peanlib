import fs from 'node:fs'
const read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n')
const earlier=read('survey/nat-rootlane-smooth-core/evidence/scope_smooth_bundle/Replay.lean')
const newReplay=read('.work/smooth-bound-checked/Replay.lean')
const i=earlier.indexOf('namespace Replay'),j=newReplay.indexOf('namespace Replay')
if(i<0 || j<0 || earlier.slice(0,i)!==newReplay.slice(0,j))throw Error('prior and new official stock proof preludes differ')
const body=earlier.slice(i).replaceAll('namespace Replay','namespace SmoothExistingReplay').replaceAll('end Replay','end SmoothExistingReplay').replaceAll('Replay.','SmoothExistingReplay.')
fs.writeFileSync('.work/smooth-bound-build/SmoothExistingReplay.lean','import Replay\n'+body)
console.log('exact common prelude matching',i)

