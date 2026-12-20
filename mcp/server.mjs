#!/usr/bin/env node
// Local line-delimited JSON-RPC. No tool accepts a filesystem path.
// Serial dispatch keeps each serve reply paired with its own proof trial.
import {createInterface} from 'node:readline'
import {client,validate} from '../tools/client.mjs'
import {line} from '../tools/environment.mjs'
import {parse} from '../tools/validate.mjs'
import {tools,resources,protocols,serverInfo,instructions} from './contract.mjs'

const api=client()
const fail=(code,message)=>({error:{code,message}})
const object=x=>x!==null&&typeof x==='object'&&!Array.isArray(x)
async function dispatch({method,params={}}){
  if(!object(params))return fail(-32602,'Named parameters are required')
  if(method==='initialize'){
    const protocolVersion=protocols.includes(params.protocolVersion)?params.protocolVersion:protocols[0]
    return {result:{protocolVersion,capabilities:{tools:{},resources:{}},serverInfo,instructions}}
  }
  if(method==='ping')return {result:{}}
  if(method==='tools/list')return {result:{tools}}
  if(method==='resources/list')return {result:{resources}}
  if(method==='resources/templates/list')return {result:{resourceTemplates:[]}}
  if(method==='resources/read'){
    if(!resources.some(({uri})=>uri===params.uri))return fail(-32002,'Unknown Peanlib resource')
    return {result:{contents:[api.resource(params.uri)]}}
  }
  if(method!=='tools/call')return fail(-32601,'Method not found')
  const args=params.arguments??{}
  try{validate(params.name,args)}catch(e){return fail(-32602,e.message)}
  let body
  try{body=await api.call(params.name,args)}catch(e){body={ok:false,kernel:false,error:e.message}}
  const result={content:[{type:'text',text:JSON.stringify(body)}],isError:body.ok===false}
  return {result}
}
async function handle(text){
  let msg
  try{msg=parse(text)}catch(e){
    return {jsonrpc:'2.0',id:null,...fail(e instanceof SyntaxError?-32700:-32602,e.message)}
  }
  if(!object(msg)||msg.jsonrpc!=='2.0'||typeof msg.method!=='string'||
    (Object.hasOwn(msg,'id')&&!(typeof msg.id==='string'||Number.isSafeInteger(msg.id))))
    return {jsonrpc:'2.0',id:null,...fail(-32600,'Invalid JSON-RPC request')}
  if(!Object.hasOwn(msg,'id'))return null
  const response={jsonrpc:'2.0',id:msg.id}
  try{return {...response,...await dispatch(msg)}}catch(e){return {...response,...fail(-32603,e.message)}}
}
try{
  const stream=createInterface({input:process.stdin,crlfDelay:Infinity})
  for await(const text of stream){
    if(!text.trim())continue
    const reply=await handle(text)
    if(reply)process.stdout.write(line(reply))
  }
}finally{await api.close()}
