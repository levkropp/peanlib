import {helpers} from './size-helpers.mjs';import {prover} from '../../tools/prover.mjs';import {json} from '../../tools/environment.mjs';const w=prover([...json('pa.json'),...helpers]);for(const [id,f,d]of helpers.filter(x=>x[0].includes('scope_bit_size_shift_fill'))){const r=await w.attempt(['pa',f,'?'],d);console.log(id,r.ok,JSON.stringify(r.trial?.issues?.map(i=>({reason:i.reason,path:i.path,claim:i.claim}))??[]).slice(0,500));}await w.close()


