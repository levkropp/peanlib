import assert from 'node:assert/strict'

export {parse} from './parse.mjs'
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
