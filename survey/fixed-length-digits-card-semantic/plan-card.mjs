import '../../tools/proofs.mjs'
import {entries,vars,eq,le,and,every,impl,lemma,apply,use,both,request} from '../../tools/calculus.mjs'
import {power as P} from '../../tools/graphs.mjs'
import {samePower} from '../../tools/recursion.mjs'
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
import fs from 'node:fs'
const [b,l,p,q]=vars('cardBase cardLen cardCount cardPower')
lemma('scope_fixed_length_card_unique',[b,l,p,q],[le(2,b),P(b,l,p),P(b,l,q)],eq(p,q),samePower(b,l,p,q,'hyp','hyp'))
const F=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
lemma('scope_fixed_length_card',[],[],and(F('power_total'),F('scope_fixed_length_card_unique')),both(use('power_total'),use('scope_fixed_length_card_unique')))
const w=prover([]),dir=here('.work/nat-fixed-length-semantic27/receipt');if(fs.existsSync(dir))throw Error('receipt already exists')
try{const proof=request('scope_fixed_length_card'),task=[...proof.slice(0,2),'?'];const res=await w.verify(task,proof,{retainArtifacts:true});if(!res.ok)throw Error(JSON.stringify(res.trial?.issues?.map(i=>({reason:i.reason,path:i.path}))));saveResult(res,dir);installReplayArtifacts(res,dir);console.log('PA VERIFIED scope_fixed_length_card')}finally{await w.close()}

