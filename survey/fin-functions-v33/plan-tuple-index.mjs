import {json,save,pretty,sha,line} from '../../tools/environment.mjs';
import {linearScript} from '../../tools/linear-search.mjs';
const v=i=>['v',i],add=(x,y)=>['+',x,y],s=x=>['s',x],lt=(a,b)=>['lt',a,b],le=(a,b)=>['le',a,b],eq=(a,b)=>['=',a,b],imp=(a,b)=>['imp',a,b];
const wrap=(n,hs,g)=>{for(const h of [...hs].reverse())g=imp(h,g);for(let i=0;i<n;i++)g=['all',g];return g};
const forms=[],proofs=[],lib=json('pa.json');
function linear(name,n,hs,g){const f=wrap(n,hs,g),p=linearScript(f);if(!p.proof)throw Error(name+': '+JSON.stringify(p));forms.push(f);proofs.push(p.proof);console.log(name,JSON.stringify(p.proof).length)}
function library(name){const f=lib.find(e=>e[0]===name);if(!f)throw Error(name);forms.push(f[1]);proofs.push(['use',name])}
// Grow left domain, right lower and upper bound, PA subtraction cancellation.
linear('grow',3,[lt(v(0),v(2))],lt(v(0),add(v(2),v(1))));
linear('rightLow',2,[],le(v(1),add(v(1),v(0))));
linear('rightBound',3,[lt(v(0),v(1))],lt(add(v(2),v(0)),add(v(2),v(1))));
library('add_sub_cancel_left');
library('rp_not_lt');
linear('leNotLt',2,[le(v(1),v(0)),lt(v(0),v(1))],'bot');
linear('ltNotEq',2,[lt(v(1),v(0)),eq(v(1),v(0))],'bot');
// Reversal across the two adjacent intervals and inverse offset bounds.
linear('revLeft',5,[eq(add(s(v(2)),v(1)),add(v(4),v(3))),eq(add(s(v(2)),v(0)),v(3))],eq(v(1),add(v(4),v(0))));
linear('revRight',6,[eq(add(v(4),v(2)),v(3)),eq(add(s(v(3)),v(1)),add(v(5),v(4))),eq(add(s(v(2)),v(0)),v(5))],eq(v(1),v(0)));
linear('subBound',4,[eq(add(v(3),v(0)),v(1)),lt(v(1),add(v(3),v(2)))],lt(v(0),v(2)));
linear('lastIndex',2,[le(v(1),v(0)),lt(v(0),s(v(1)))],eq(v(0),v(1)));
const ast=forms.reduceRight((r,l)=>['and',l,r]),proof=proofs.reduceRight((r,l)=>['both',l,r]),task=['pa',ast,'?'];
save('.work/fin-functions/tuple-index-base.json',pretty({ast,proof,task,id:'tupleidx_'+sha(line(task)).slice(0,16)}));
