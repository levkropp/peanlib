import {helpers} from './scale-helpers.mjs';import {prover} from '../../tools/prover.mjs';import {json} from '../../tools/environment.mjs';const w=prover([...json('pa.json'),...helpers]);try{for(const [id,f,d] of helpers.filter(x=>x[0]==='scope_lucas_scale_component')){const r=await w.attempt(['pa',f,'?'],d);console.log(id,r.ok,JSON.stringify(r.trial?.issues?.map(i=>({reason:i.reason,path:i.path,claim:i.claim}))??[]).slice(0,750))}}finally{await w.close()}


