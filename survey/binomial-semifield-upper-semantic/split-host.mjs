import fs from 'node:fs';
const base='.work/nat-choose-semi139/';
const s=fs.readFileSync(base+'GraphSemantic.lean','utf8'),head=s.slice(0,s.indexOf('theorem codedUpper :'));
const names={upper:['Upper','upper'],strict:['Strict','strict'],lower:['Lower','lower']};
for(const [mode,[cap,lc]] of Object.entries(names)){
 const start=s.indexOf('theorem raw'+cap+'ToCoded'),end=s.indexOf(mode==='upper'?'theorem rawStrictToCoded':mode==='strict'?'theorem rawLowerToCoded':'end Peanlib.ChooseSemifield',start);
 const text=head+`theorem coded${cap} : Coded${cap} := by\n  apply Stable.take\n  intro no\n  exact Replay.exportedNegative (fun _ x=>no x)\n\n`+s.slice(start,end)+'end Peanlib.ChooseSemifield\n'+['app','coded'+cap,'raw'+cap+'ToCoded','coded'+cap+'ToRaw',lc+'Equivalence'].map(n=>'#print axioms Peanlib.ChooseSemifield.'+n).join('\n')+'\n';
 fs.mkdirSync(base+mode,{recursive:true});fs.writeFileSync(base+mode+'/GraphSemantic.lean',text);
}
