import assert from 'node:assert/strict'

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
export function tree(value){
  const todo=[value]
  while(todo.length){
    const x=todo.pop()
    if(Array.isArray(x)){
      for(const child of x)todo.push(child)
    }else if(typeof x!=='string'&&!(Number.isSafeInteger(x)&&x>=0&&!Object.is(x,-0)))
      throw Error('Peanis syntax contains only arrays, strings and nonnegative integer literals')
  }
}
export function pinTask(task){
  assert.ok(Array.isArray(task)&&task.length===3&&task[0]==='pa'&&task[2]==='?',
    'Expected the original closed PA task ["pa",goal,"?"]')
  tree(task)
}
export function pinDraft(task,draft){
  pinTask(task)
  assert.ok(Array.isArray(draft)&&draft.length===3&&draft[0]==='pa','Expected a PA submission')
  tree(draft)
  assert.deepEqual(draft[1],task[1],'The submission changed the requested goal')
}
