import {json,save} from '../../tools/environment.mjs'
const p=json('.work/fin-functions/plans-find.json')[0],rows=[],ns='Peanlib.ListFirstShape.'
function add(name,binders,host){rows.push({...p,name:'List.'+name,binders,normalizedType:null,host:ns+host,countSupport:true,natCountSupport:true,natCountExtra:true,listBoolSupport:true,shapeSupport:true,rawFirst:true,polymorphic:true})}
add('length_eraseP_add_one',['α','p','l','a','ha','hp'],'eraseLen certificate p l a ha hp')
add('length_erase_add_one',['α','inst','inst2','a','l','ha'],'eraseElemLen certificate l a ha')
add('length_dropWhile_le',['α','p','l'],'dropWhileBound certificate p l')
save('.work/fin-functions/plans-listshape.json',JSON.stringify(rows));console.log('planned',rows.length)
