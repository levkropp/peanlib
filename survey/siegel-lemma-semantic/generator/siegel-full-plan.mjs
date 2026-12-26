import fs from 'node:fs';import './siegel-collision-helpers-v2.mjs';import {request} from '../../../tools/calculus.mjs';
fs.mkdirSync('.work/siegel-full-plan',{recursive:true});const req=request('siegel_matrix_kernel_bound');fs.writeFileSync('.work/siegel-full-plan/reproduced-plan.json',JSON.stringify(req));console.log('Full exact terminal task bytes',JSON.stringify(req.slice(0,2)).length);
