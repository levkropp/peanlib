const num=n=>['num',String(n)],add=(a,b)=>['+',a,b],mul=(a,b)=>['*',a,b],sub=(a,b)=>['sub',a,b],pow=(a,b)=>['pow',a,b],div=(a,b)=>['div',a,b],mod=(a,b)=>['mod',a,b],two=num(2),one=num(1)
export function lowerBits(x){
 if(!Array.isArray(x))return x
 const [tag,...a]=x
 if(tag==='boolLit')return ['num',a[0]]
 if(tag==='size')throw Error('size requires separate clean total graph')
 const args=a.map(lowerBits),[b,n,k]=args
 switch(tag){
 case 'boolNat':return b
 case 'beq':return ['=',b,n]
 case 'bit':return add(mul(two,n),b)
 case 'bodd':return mod(b,two)
 case 'div2':return div(b,two)
 case 'shiftRight':return div(b,pow(two,n))
 case 'shiftLeft':return mul(b,pow(two,n))
 case 'testBit':return mod(div(b,pow(two,n)),two)
 case 'boolAnd':return mul(b,n)
 case 'boolOr':return ['max',b,n]
 case 'boolXor':return mod(add(b,n),two)
 case 'boolNot':return sub(one,b)
 case 'shiftLeftFill':return sub(mul(add(n,b),pow(two,k)),b)
 default:return [tag,...args]
 }
}
