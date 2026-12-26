import assert from 'node:assert/strict'
const resultNs=id=>'V2Aux_'+id
const graphFns={
  multichoose:['multiNat','nMultiIff','factorial_total'],
  centralBinom:['centralNat','nCentralIff','factorial_total'],
  ascFactorial:['ascend','nAscIff','factorial_total'],
  descFactorial:['descend','nDescIff','factorial_total'],
  totient:['phiNat','nTotientIff','totient_total'],
  choose:['chooseNat','nChooseIff','factorial_total'],
  fib:['fibNat','nFibIff','fib_total'],
  pred:['Nat.pred','npredIff'],
  clog:['ceilLog','nClogIff','power_total'],log:['floorLog','nLogIff','power_total'],
  sqrt:['Nat.sqrt','nSqrtIff'],log2:['Nat.log2','nLog2Iff','power_total'],
  pow:['^','nPowerIff','power_total'],factorial:['facNat','nFactorialIff','factorial_total'],
  gcd:['Nat.gcd','nGcdIff'],lcm:['Nat.lcm','nLcmIff'],div:['/','ndivIff'],mod:['%','nmodIff'],dist:['delta','distIff'],sub:['-','nsubIff'],min:['min','nminIff'],max:['max','nmaxIff']
}
const infix=(sym,x,y)=>'('+x+' '+sym+' '+y+')'
function call(f,args){
  if(['+','*','^','/','%','-','=','≤','<','∣','→','↔','∧','∨'].includes(f))return infix(f,...args)
  return '('+[f,...args].join(' ')+')'
}
function proofTerm(tree,env=[],aux=[]){
  const [op,...args]=tree
  if(op==='v'){assert.ok(env[args[0]]);return [env[args[0]],env[args[0]]]}
  if(op==='num')return [args[0],args[0]]
  const pairs=args.map(a=>proofTerm(a,env,aux))
  const actual=pairs.map(p=>p[0]),bound=pairs.map(p=>p[1])
  if(['s','+','*'].includes(op)){
    const f=op==='s'?'Nat.succ':op
    return [call(f,actual),call(f,bound)]
  }
  assert.ok(Object.hasOwn(graphFns,op),'A comparison lemma is required for '+op)
  const [f,name,support]=graphFns[op]
  const lemma=support?name+' '+resultNs(support)+'.exportedNegative':name
  const result=call(f,actual),z='g'+aux.length
  aux.push({result,z,at:call(lemma,[...actual,result]),atVar:call(lemma,[...bound,z])})
  return [result,z]
}

export function proposition(t,env=[]){
  const [op,...args]=t
  if(op==='all'||op==='ex'){
    const x='a'+env.length
    const [body,pr]=proposition(args[0],[x,...env])
    const all=op==='all'
    return ['('+(all?'∀ ':'∃ ')+x+' : Nat, '+body+')',call(all?"forall_congr'":'nExistsIff',['(fun '+(pr.includes(x)?x:'_')+' : Nat => '+pr+')'])]
  }
  if(op==='true')return ['True','nTrueIff']
  if(op==='bot')return ['False','Iff.rfl']
  if(op==='not'){
    const [p,pr]=proposition(args[0],env)
    return ['(¬ '+p+')',call('imp_congr',[pr,'Iff.rfl'])]
  }
  const logic={imp:['→','imp_congr'],iff:['↔','nBiIff'],and:['∧','nAndIff'],or:['∨','nOrIff']}
  if(Object.hasOwn(logic,op)){
    const [a,x]=proposition(args[0],env),[b,y]=proposition(args[1],env)
    return [infix(logic[op][0],a,b),call(logic[op][1],[x,y])]
  }
  const prim={'=':['=',null],le:['≤','nleIff'],lt:['<','nltIff'],dvd:['∣','nDvdIff'],modEq:['sameMod','nModEqIff'],even:['twiceNat','nEvenIff'],
    odd:['oddNat','nOddIff'],prime:['primeNat','nPrimeIff'],
    coprime:['Nat.Coprime','nCoprimeIff']}
  assert.ok(Object.hasOwn(prim,op),'Unsupported comparison relation '+op)
  const [rel,proof]=prim[op],aux=[]
  const actual=args.map(arg=>proofTerm(arg,env,aux)[0])
  const result=call(rel,actual),base=proof?call(proof,actual):'Iff.rfl'
  if(!aux.length)return [result,base]
  const inst=call('source',[...aux.map(x=>x.result),...aux.map(x=>'('+x.at+'.mpr rfl)')])
  const rev=aux.map(x=>x.z).concat(aux.map(x=>'h'+x.z)).join(' ')
  // Substitution proceeds in graph dependency order. A proof involving
  // max or min under subtraction really checks the dependent graph too.
  const body=['(by','    constructor','    · intro source','      exact '+base+'.mp '+inst,
    '    · intro source '+rev,
    ...aux.map(({z,atVar})=>'      have e'+z+' := '+atVar+'.mp h'+z),
    ...aux.map(({z})=>'      subst '+z),
    '      exact '+base+'.mpr source)'].join('\n')
  return [result,body]
}
