
/* Conservative clean-source renderer. Original telescope order/modes and
   source arithmetic AST are supplied by the Lean scanner. No tactics with
   axiom-bearing arithmetic oracle proofs are used for Fin constructor bounds. */
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b)
const succ=x=>['succ',x],isSucc=x=>Array.isArray(x)&&x[0]==='succ'
function sym(t,env){
 if(t[0]==='num')return Number(t[1])
 if(t[0]==='boolLit')return t
 if(t[0]==='v'){const v=env[env.length-1-t[1]];if(!v)throw Error('unbound value');return ['var',v.kind==='fin'?v.name+'.val':v.name]}
 if(t[0]==='s')return succ(sym(t[1],env))
 if(['boolNat','bit','bodd','div2','shiftRight','shiftLeft','testBit','boolAnd','boolOr','boolXor','boolNot','shiftLeftFill','size'].includes(t[0]))return [t[0],...t.slice(1).map(x=>sym(x,env))]
 if(['factorial','sqrt','fib','log2','centralBinom','minFac','primeCounting','primeCountingBelow','totient'].includes(t[0]))return [t[0],sym(t[1],env)]
 const x=sym(t[1],env),y=sym(t[2],env)
 if(t[0]==='+'&&Number.isInteger(y)&&y<=8){let r=x;for(let i=0;i<y;i++)r=succ(r);return r}
 return [t[0],x,y]
}
function lean(t){
 if(typeof t==='number')return '('+t+':Nat)'
 if(t[0]==='var')return t[1]
 if(t[0]==='boolLit')return t[1]==='0'?'Bool.false':'Bool.true'
 const bitFns={boolNat:'Bool.toNat',bit:'Nat.bit',bodd:'Peanlib.BitView.cleanBodd',div2:'Nat.div2',shiftLeft:'Nat.shiftLeft',shiftRight:'Nat.shiftRight',testBit:'Peanlib.BitView.cleanTestBit',boolAnd:'Bool.and',boolOr:'Bool.or',boolXor:'Bool.xor',boolNot:'Bool.not',shiftLeftFill:"Nat.shiftLeft'",size:'Peanlib.BitView.cleanSize'};if(bitFns[t[0]])return '('+bitFns[t[0]]+' '+t.slice(1).map(lean).join(' ')+')'
 if(t[0]==='succ')return '(Nat.succ '+lean(t[1])+')'
 if(['factorial','fib','centralBinom'].includes(t[0]))return '(Peanlib.Compare.'+{factorial:'facNat',fib:'fibNat',centralBinom:'centralNat'}[t[0]]+' '+lean(t[1])+')'
 if(['primeCounting','primeCountingBelow'].includes(t[0]))return '(Peanlib.PrimeCountingView.'+(t[0]==='primeCounting'?'countLE':'countBelow')+' '+lean(t[1])+')'
 if(t[0]==='totient')return '(Peanlib.Compare.phiNat '+lean(t[1])+')'
 if(t[0]==='minFac')return '(Peanlib.ScopeListSum.cleanMinFac '+lean(t[1])+')'
 if(['sqrt','log2'].includes(t[0]))return '(Nat.'+t[0]+' '+lean(t[1])+')'
 if(t[0]==='factorization')return '(Peanlib.FactorizationView.scalarFactor '+lean(t[1])+' '+lean(t[2])+')'
 if(t[0]==='valuation'||t[0]==='strip')return '('+(t[0]==='valuation'?'Peanlib.ValuationView.padicValNat':'Peanlib.ValuationView.divMaxPow')+' '+lean(t[1])+' '+lean(t[2])+')'
 if(t[0]==='pow')return '(Nat.pow '+lean(t[1])+' '+lean(t[2])+')'
 const op={'+':'+','*':'*',sub:'-',mod:'%',div:'/'}[t[0]]
 if(op)return '('+lean(t[1])+' '+op+' '+lean(t[2])+')'
 if(['choose','log','clog','ascFactorial','descFactorial','multichoose'].includes(t[0]))return '(Peanlib.Compare.'+{choose:'chooseNat',log:'floorLog',clog:'ceilLog',ascFactorial:'ascend',descFactorial:'descend',multichoose:'multiNat'}[t[0]]+' '+lean(t[1])+' '+lean(t[2])+')'
 if(['gcd','lcm','min','max'].includes(t[0]))return '('+(t[0]==='gcd'||t[0]==='lcm'?'Nat.':'')+t[0]+' '+lean(t[1])+' '+lean(t[2])+')'
 throw Error('unsupported source term '+JSON.stringify(t))
}
const term=(t,env)=>lean(sym(t,env))
const fact=(facts,op,x,y)=>facts.find(f=>f.op===op&&same(f.x,x)&&same(f.y,y))?.proof
function proveLe(x,y,facts,d=0){
 if(d>8)return null
 const h=fact(facts,'le',x,y);if(h)return h
 if(same(x,y))return '(Nat.le_refl '+lean(x)+')'
 if(x===0)return '(Nat.zero_le '+lean(y)+')'
 if(typeof x==='number'&&typeof y==='number'&&x<=y)return '(by decide)'
 if(isSucc(x)&&isSucc(y)){const p=proveLe(x[1],y[1],facts,d+1);if(p)return '(Nat.succ_le_succ '+p+')'}
 if(isSucc(y)){const p=proveLe(x,y[1],facts,d+1);if(p)return '(Nat.le_trans '+p+' (Nat.le_succ '+lean(y[1])+'))'}
 const lt=fact(facts,'lt',x,y);if(lt)return '(Nat.le_of_lt '+lt+')'
 const below=fact(facts,'lt',x,succ(y));if(below)return '(Nat.le_of_lt_succ '+below+')'
 if(x?.[0]==='sub'){const p=proveLe(x[1],y,facts,d+1);if(p)return '(Nat.le_trans (Nat.sub_le '+lean(x[1])+' '+lean(x[2])+') '+p+')'}
 for(const f of facts)if(same(f.x,x)&&f.op==='le'&&!same(f.y,x)){const p=proveLe(f.y,y,facts,d+1);if(p)return '(Nat.le_trans '+f.proof+' '+p+')'}
 return null
}
function proveLt(x,y,facts,d=0){
 if(d>8)return null
 const h=fact(facts,'lt',x,y);if(h)return h
 if(typeof x==='number'&&typeof y==='number'&&x<y)return '(by decide)'
 if(x===0&&isSucc(y))return '(Nat.succ_pos '+lean(y[1])+')'
 if(isSucc(x)&&isSucc(y)){const p=proveLt(x[1],y[1],facts,d+1);if(p)return '(Nat.succ_lt_succ '+p+')'}
 if(isSucc(y)){const p=proveLe(x,y[1],facts,d+1);if(p)return '(Nat.lt_succ_of_le '+p+')'}
 if(x?.[0]==='mod'&&same(x[2],y)){const p=proveLt(0,y,facts,d+1);if(p)return '(Nat.mod_lt '+lean(x[1])+' '+p+')'}
 if(x?.[0]==='sub'){const p=proveLt(x[1],y,facts,d+1);if(p)return '(Nat.lt_of_le_of_lt (Nat.sub_le '+lean(x[1])+' '+lean(x[2])+') '+p+')'}
 if(x===0){const f=facts.find(q=>q.op==='lt'&&same(q.y,y));if(f)return '(Nat.lt_of_le_of_lt (Nat.zero_le '+lean(f.x)+') '+f.proof+')'}
 const ne=fact(facts,'ne',x,y);if(ne){const p=proveLe(x,y,facts,d+1);if(p)return '(Nat.lt_of_le_of_ne '+p+' '+ne+')'}
 for(const f of facts)if(same(f.x,x)&&f.op==='lt'&&!same(f.y,x)){const p=proveLe(f.y,y,facts,d+1);if(p)return '(Nat.lt_of_lt_of_le '+f.proof+' '+p+')'}
 return null
}
function finTerm(t,n,env,facts){
 if(t[0]==='v'){const v=env[env.length-1-t[1]];if(v?.kind==='fin'&&same(sym(n,env),v.bound))return v.name}
 const value=sym(t,env),bound=sym(n,env),proof=proveLt(value,bound,facts)
 if(!proof)throw Error('no constructive constructor bound '+JSON.stringify([value,bound]))
 return '(⟨'+lean(value)+', '+proof+'⟩ : Fin '+lean(bound)+')'
}
function proposition(t,c,env,facts){
 if(c==='boolEq')return '('+term(t[1],env)+' = '+term(t[2],env)+')'
 if(c==='id'){
  if(t[0]==='bot')return 'False'
  if(t[0]==='true')return 'True'
  const op={'=':'=',le:'≤',lt:'<'}[t[0]]
  if(!op)throw Error('unsupported source atom '+JSON.stringify(t))
  return '('+term(t[1],env)+' '+op+' '+term(t[2],env)+')'
 }
 if(c==='pairEq')return '(('+term(t[1][1],env)+', '+term(t[2][1],env)+') = ('+term(t[1][2],env)+', '+term(t[2][2],env)+'))'
 if(c==='prime')return '(Peanlib.MathlibView.prime '+term(t[1],env)+')'
 if(c==='coprime')return '(Nat.Coprime '+term(t[1],env)+' '+term(t[2],env)+')'
 if(c==='modEq')return '(Nat.ModEq '+term(t[1],env)+' '+term(t[2],env)+' '+term(t[3],env)+')'
 if(c==='dvd')return '('+term(t[1],env)+' ∣ '+term(t[2],env)+')'
 if(c==='notLe'||c==='notLt')return '(¬ ('+term(t[2],env)+' '+(c==='notLe'?'≤':'<')+' '+term(t[1],env)+'))'
 if(c==='true')return 'True'
 if(c[0]==='finEq')return '('+finTerm(t[1],c[1],env,facts)+' = '+finTerm(t[2],c[1],env,facts)+')'
 if(c[0]==='forallNat'||c[0]==='existsNat'){const name='_u'+env.length;return '('+(c[0]==='forallNat'?'∀':'∃')+' ('+name+' : Nat), '+proposition(t[1],c[1],[...env,{name,kind:'nat'}],facts)+')'}
 if(c[0]==='not')return '(¬ '+proposition(t[1],c[1],env,facts)+')'
 if(['iff','and','imp','or'].includes(c[0]))return '('+proposition(t[1],c[1],env,facts)+' '+{iff:'↔',and:'∧',imp:'→',or:'∨'}[c[0]]+' '+proposition(t[2],c[2],env,facts)+')'
 throw Error('unsupported conversion '+JSON.stringify(c))
}
function collectFact(q,c,name,env,facts){
 if((q[0]==='lt'||q[0]==='le')&&c==='id')facts.push({op:q[0],x:sym(q[1],env),y:sym(q[2],env),proof:name})
 if(c==='notLe'||c==='notLt')facts.push({op:q[0],x:sym(q[1],env),y:sym(q[2],env),proof:c==='notLe'?'(Nat.lt_of_not_ge '+name+')':'(Nat.le_of_not_gt '+name+')'})
 if(c?.[0]==='not'&&q[1]?.[0]==='='){
  const a=q[1][1],b=q[1][2],proof=c[1]?.[0]==='finEq'?'(fun h => '+name+' (Fin.eq_of_val_eq h))':name
  facts.push({op:'ne',x:sym(a,env),y:sym(b,env),proof})
 }
 if(c?.[0]==='and'){collectFact(q[1],c[1],'('+name+').1',env,facts);collectFact(q[2],c[2],'('+name+').2',env,facts)}
}
export function cleanSignature(signature){
 const [specs,[goal,conv]]=signature,env=[],facts=[],bind=[]
 for(const [kind,raw,mode,a,c]of specs){
  const name='_'+raw;let type,bound
  if(kind==='nat')type='Nat'
  else if(kind==='bool')type='Bool'
  else if(kind==='fin'){bound=sym(a,env);type='Fin '+lean(bound)}
  else if(kind==='nezero')type='NeZero '+term(a,env)
  else if(kind==='fact')type='Fact '+proposition(a,c,env,facts)
  else if(kind==='prop')type=proposition(a,c,env,facts)
  else throw Error('unexpected source binder '+kind)
  const pair=mode==='implicit'?['{','}']:mode==='instance'?['[',']']:['(',')']
  bind.push(pair[0]+name+' : '+type+pair[1])
  if(kind==='nat'||kind==='fin'||kind==='bool')env.push({name,kind,...(kind==='fin'?{bound}:{})})
  if(kind==='fin')facts.push({op:'lt',x:['var',name+'.val'],y:bound,proof:name+'.isLt'})
  if(kind==='prop')collectFact(a,c,name,env,facts)
  if(kind==='fact')collectFact(a,c,name+'.out',env,facts)
  if(kind==='nezero')facts.push({op:'lt',x:0,y:sym(a,env),proof:'(Nat.pos_of_ne_zero '+name+'.ne)'})
 }
 return (bind.length?'∀ '+bind.join(' ')+', ':'')+proposition(goal,conv,env,facts)
}





