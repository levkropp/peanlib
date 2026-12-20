// Reject lexemes such as 1e0 or 1.0000000000000001 before a rounded
// Number could reach an immutable PA goal or a proof trial. Requires Node 22+.
export function parse(text){
  return JSON.parse(text,function(key,value,info){
    if(Array.isArray(this)&&typeof value==='number'&&
      (!Number.isSafeInteger(value)||value<0||info?.source!==String(value)))
      throw Error('Expected decimal digits for a nonnegative safe integer')
    return value
  })
}
