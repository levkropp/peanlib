import './siegel-root-helpers.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from '../../../tools/calculus.mjs';
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../../../tools/order.mjs';
import {entry} from '../../../tools/sequence.mjs';import {power as P} from '../../../tools/graphs.mjs';import {readPower,samePower} from '../../../tools/recursion.mjs';
import {appendCode,prefix,copyEntry} from '../../../tools/append.mjs';import {readEntry,sameEntry} from '../../../tools/entry.mjs';import {valid,readValid,tabulate,tabulated,totalOn,realize,readBack} from '../../../tools/tabulate.mjs';import {mapsInto,injective} from '../../../tools/finite.mjs';
import {radix,encodeBounded,decodedRadix,radixBound,sameRadixValue,sameRadixDigits,digitAgreement,agreeAt} from './siegel-radix-helpers.mjs';import {matrixBound,rowSum} from './siegel-row-helpers.mjs';import {rootGraph,rootParts} from './siegel-root-helpers.mjs';
const [pa,pb,qa,qb,m,n,H,B,dx,dy,da,db,ea,eb,ra,rb,fa,fb,x,y,u,z,i,j,k,g,h,D,E,L,K,bx,by,ba,bb,bc,bd,xa,xb,xc,xd]=vars('matrix plus code stride minus code stride rows cols bound digit max domain codomain digits code stride prefix code stride row code stride row prefix stride input output intermediate output2 row index another index finite index row value last value domain cardinal codomain cardinal map code stride other input 1 2 other digits stride other pref stride other rows stride other row pref stride');
const mat=[pa,pb,qa,qb,m,n,H],rs=[pa,pb,qa,qb,n],params=[...mat,B],rad=s(B),C=mul(n,H),outRad=s(mul(C,B));
export function rowGraph(pa,pb,qa,qb,n,da,db,B){return (i,z)=>rowSum(pa,pb,qa,qb,n,i,da,db,B,n,z)}
const rowAt=rowGraph(...rs,da,db,B),digitsValid=valid((_,d)=>lt(d,rad),da,db,n),rowsValid=valid(rowAt,ra,rb,m);
const rowTotal=gen(i,intro(use('siegel_row_sum_total',...rs,i,da,db,B,n)));
tabulate('siegel_row_tabulate',[...rs,da,db,B],rowAt);
const rowTab=tabulated('siegel_row_tabulate',[...rs,da,db,B],rowAt,m,rowTotal);
const [q1,q2]=vars('row bound length value');
const rowBound=invoke([q1,q2],[le(q1,n),rowSum(...rs,i,da,db,B,q1,q2)],le(q2,mul(q1,mul(H,B))),[n,g],[refl(n),'hyp'],apply('siegel_row_sum_bound',[...rs,i,da,db,B,m,H],['hyp','hyp','hyp']));
const rowsBounded=gens([i,g],intros(2,have(rowAt(i,g),readValid(rowAt,ra,rb,m,i,g,'hyp','hyp','hyp'),
 change(t=>le(s(g),s(t)),mul(n,mul(H,B)),mul(C,B),'ring',succLe(g,mul(n,mul(H,B)),rowBound)))));
export function imageParts(pa,pb,qa,qb,m,n,H,B,x,y,da,db,ea,eb,ra,rb,fa,fb){return [radix(s(B),n,da,db,ea,eb,x),valid(rowGraph(pa,pb,qa,qb,n,da,db,B),ra,rb,m),radix(s(mul(mul(n,H),B)),m,ra,rb,fa,fb,y)]}
export function image(pa,pb,qa,qb,m,n,H,B,x,y){const [da,db,ea,eb,ra,rb,fa,fb]=vars('digitCode digitStride prefCode prefStride rowCode rowStride rowPref rowPrefStride');return exists([da,db,ea,eb,ra,rb,fa,fb],conj(...imageParts(pa,pb,qa,qb,m,n,H,B,x,y,da,db,ea,eb,ra,rb,fa,fb)))}
const img=(x,y)=>image(...params,x,y),ips=(x,y)=>imageParts(...params,x,y,da,db,ea,eb,ra,rb,fa,fb);
const fullImage=(x,y)=>and(lt(y,E),img(x,y));
const imgWitness=witness(y,both(radixBound(outRad,m,ra,rb,fa,fb,y,E,'hyp','hyp'),witnesses([da,db,ea,eb,ra,rb,fa,fb],pack('hyp','hyp','hyp'))));
const imgOutput=obtainAll([fa,fb,y],radix(outRad,m,ra,rb,fa,fb,y),encodeBounded(outRad,m,ra,rb,rowsBounded),imgWitness);
const imgRows=have(digitsValid,apply('siegel_radix_digits_bounded',[rad,n,da,db,ea,eb,x]),obtainAll([ra,rb],rowsValid,rowTab,imgOutput));
lemma('siegel_image_total',[...params,D,E,x],[matrixBound(...mat),P(rad,n,D),P(outRad,m,E),lt(x,D)],ex(y,fullImage(x,y)),obtainAll([da,db,ea,eb],radix(rad,n,da,db,ea,eb,x),decodedRadix(rad,n,D,x,posSucc(B),'hyp','hyp'),imgRows));
const imageAt=(x,y)=>fullImage(x,y);tabulate('siegel_image_tabulate',[...params,E],imageAt);
const imageMap=tabulated('siegel_image_tabulate',[...params,E],imageAt,D,gen(x,intro(apply('siegel_image_total',[...params,D,E,x]))));
const fullMap=valid(imageAt,L,K,D);
lemma('siegel_image_map_total',[...params,D,E],[matrixBound(...mat),P(rad,n,D),P(outRad,m,E)],exists([L,K],fullMap),imageMap);
const mapBound=gens([i,y],intros(2,left(img(i,y),readValid(imageAt,L,K,D,i,y,'hyp','hyp','hyp'))));
const collisionParts=(x,u,y)=>[lt(x,D),lt(u,D),neg(eq(x,u)),entry(L,K,x,y),entry(L,K,u,y)];
const [cx,cu,cy]=vars('collisionInput1 collisionInput2 collisionOutput');const collision=exists([cx,cu,cy],conj(...collisionParts(cx,cu,cy))); 
const mapInj=gens([x,u,y],intros(4,cases(eq(x,u),eq(x,u),'hyp',absurd(mp(collision,'hyp',witnesses([x,u,y],pack('hyp','hyp','hyp','hyp','hyp')))))));
const pigeon=cases(collision,collision,'hyp',absurd(conflict(E,D,'hyp',ap(use('finite_injection_size',E,D,L,K),[mapsInto(L,K,D,E),mapBound],[injective(L,K,D),mapInj]))));
lemma('siegel_image_pigeonhole',[...params,D,E,L,K],[fullMap,lt(E,D)],collision,pigeon);
// A row-code collision yields different input digits and identical row sums.
export function unequalDigits(n,da,db,ea,eb){const [i,a,b]=vars('different digit index first second');return exists([i,a,b],conj(lt(i,n),entry(da,db,i,a),entry(ea,eb,i,b),neg(eq(a,b))))}
export function agreeRows(pa,pb,qa,qb,m,n,B,da,db,ea,eb){const [i,z]=vars('row index equal row value');return all(i,imp(lt(i,m),ex(z,and(rowSum(pa,pb,qa,qb,n,i,da,db,B,n,z),rowSum(pa,pb,qa,qb,n,i,ea,eb,B,n,z)))))}
export function collidingVectors(pa,pb,qa,qb,m,n,B){const [a,b,c,d]=vars('code1 stride1 code2 stride2');return exists([a,b,c,d],conj(valid((_,z)=>lt(z,s(B)),a,b,n),valid((_,z)=>lt(z,s(B)),c,d,n),unequalDigits(n,a,b,c,d),agreeRows(pa,pb,qa,qb,m,n,B,a,b,c,d)))}
const otherParts=(u,y)=>imageParts(...params,u,y,ba,bb,bc,bd,xa,xb,xc,xd),otherDigits=valid((_,v)=>lt(v,rad),ba,bb,n),otherRows=rowGraph(...rs,ba,bb,B),otherRowsValid=valid(otherRows,xa,xb,m);
const digitDiff=unequalDigits(n,da,db,ba,bb);
const digitEqByNoDiff=gens([j,g,h],intros(3,cases(eq(g,h),eq(g,h),'hyp',absurd(mp(digitDiff,'hyp',witnesses([j,g,h],pack('hyp','hyp','hyp','hyp')))))));
const explicitDiff=cases(digitDiff,digitDiff,'hyp',absurd(mp(eq(x,u),'hyp',sameRadixValue(rad,n,da,db,ba,bb,ea,eb,bc,bd,x,u,'hyp','hyp',digitEqByNoDiff))));
const rowsAgree=sameRadixDigits(outRad,m,ra,rb,xa,xb,fa,fb,xc,xd,y,y,'hyp','hyp','ring');
const atRowEq=agreeAt(m,ra,rb,xa,xb,i,g,h,'hyp','hyp','hyp',rowsAgree);
const rowShared=gen(i,intro(obtain(g,entry(ra,rb,i,g),readEntry(ra,rb,i),obtain(h,entry(xa,xb,i,h),readEntry(xa,xb,i),witness(g,both(readValid(rowAt,ra,rb,m,i,g,'hyp','hyp','hyp'),change(t=>otherRows(i,t),h,g,sym(atRowEq),readValid(otherRows,xa,xb,m,i,h,'hyp','hyp','hyp'))))))));
const outputWitness=witnesses([da,db,ba,bb],pack(apply('siegel_radix_digits_bounded',[rad,n,da,db,ea,eb,x]),apply('siegel_radix_digits_bounded',[rad,n,ba,bb,bc,bd,u]),explicitDiff,rowShared));
const twoImg=obtainAll([da,db,ea,eb,ra,rb,fa,fb],conj(...ips(x,y)),'hyp',unpack(ips(x,y),'hyp',obtainAll([ba,bb,bc,bd,xa,xb,xc,xd],conj(...otherParts(u,y)),'hyp',unpack(otherParts(u,y),'hyp',outputWitness))));
lemma('siegel_image_collision',[...params,x,u,y],[img(x,y),img(u,y),neg(eq(x,u))],collidingVectors(pa,pb,qa,qb,m,n,B),twoImg);
const fromCollision=apply('siegel_image_collision',[...params,x,u,y],[right(lt(y,E),readValid(imageAt,L,K,D,x,y,'hyp','hyp','hyp')),right(lt(y,E),readValid(imageAt,L,K,D,u,y,'hyp','hyp','hyp')),'hyp']);
lemma('siegel_collision_extract',[...params,D,E,L,K,x,u,y],[fullMap,...collisionParts(x,u,y)],collidingVectors(pa,pb,qa,qb,m,n,B),fromCollision);
lemma('siegel_collision_exists',[...params,D,E],[matrixBound(...mat),P(rad,n,D),P(outRad,m,E),lt(E,D)],collidingVectors(pa,pb,qa,qb,m,n,B),obtainAll([L,K],fullMap,apply('siegel_image_map_total',[...params,D,E]),obtainAll([x,u,y],conj(...collisionParts(x,u,y)),apply('siegel_image_pigeonhole',[...params,D,E,L,K]),unpack(collisionParts(x,u,y),'hyp',apply('siegel_collision_extract',[...params,D,E,L,K,x,u,y])))));
// Complete first-order Siegel statement. H is every positive common bound on
// magnitudes, not a special value of the matrix, and all dimensions quantified.
const [d,T0,B0,lo,hi,pb0,pin,pout,rem]=vars('dimensionGap threshold rootValue lowerPower upperPower baseRowsPower inputPower outputPower gapWitness');
export function siegelTargetParts(pa,pb,qa,qb,m,n,H,d,T,B){return [lt(0,d),eq(add(m,d),n),P(mul(n,H),m,T),rootGraph(d,T,B),collidingVectors(pa,pb,qa,qb,m,n,B)]}
export function siegelTarget(pa,pb,qa,qb,m,n,H){const [d,T,B]=vars('dimGap threshold digitMax');return exists([d,T,B],conj(...siegelTargetParts(pa,pb,qa,qb,m,n,H,d,T,B)))}
const output=collidingVectors(pa,pb,qa,qb,m,n,B0),rootRad=s(B0),outR=s(mul(C,B0));
const countStrict=apply('siegel_counting_inequality',[C,B0,m,n,d,T0,pb0,hi,pout,pin],['hyp','hyp','hyp','hyp','hyp','hyp','hyp','hyp']);
const done=witnesses([d,T0,B0],pack('hyp','hyp','hyp','hyp',apply('siegel_collision_exists',[...mat,B0,pin,pout],['hyp','hyp','hyp',countStrict])));
const powerCounts=readPower(rootRad,m,pb0,readPower(rootRad,n,pin,readPower(outR,m,pout,done)));
const withRoot=readPower(C,m,T0,obtain(B0,rootGraph(d,T0,B0),apply('siegel_integer_root_total',[d,T0]),obtainAll([lo,hi],conj(...rootParts(d,T0,B0,lo,hi)),'hyp',unpack(rootParts(d,T0,B0,lo,hi),'hyp',powerCounts))));
const Cpos=convert(1,C,mul(1,1),mul(n,H),times(1,n,1,H,trans(1,m,n,'hyp',weaken(m,n)),'hyp'));
// The proof uses d=rem+1; transport by an explicit local assignment rather than
// treating subtraction as a primitive operation.
const [gvar]=vars('gap substitution');const gapClean=gap(rem,s(m),n,have(eq(add(m,s(rem)),n),via(add(s(m),rem),'ring','hyp'),obtain(d,eq(s(rem),d),witness(s(rem),'ring'),have(lt(0,d),change(t=>lt(0,t),s(rem),d,'hyp',posSucc(rem)),have(eq(add(m,d),n),via(add(m,s(rem)),congr(gvar,add(m,gvar),d,s(rem),sym()),'hyp'),withRoot)))), 'hyp');
lemma('siegel_matrix_kernel_bound',mat,[lt(0,m),lt(m,n),le(1,H),matrixBound(...mat)],siegelTarget(...mat),have(le(1,C),Cpos,gapClean));
