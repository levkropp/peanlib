'use strict'
globalThis.PeanlibUI=(()=>{
  const $=id=>document.getElementById(id)
  const esc=s=>String(s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'})[c])
  const fmt=n=>Number(n).toLocaleString('en-US')
  const percent=s=>(Math.floor(Number(s)*100)/100).toFixed(2).replace(/\.?0+$/,'')+'%'
  const packed=path=>Object.hasOwn(globalThis.PeanlibArtifactStorage||{},path)
  const artifact=path=>{const target=packed(path)?path+'.pnc':path;return location.protocol==='file:'?'../'+target:'https://github.com/levkropp/peanlib/blob/main/'+target}
  const link=(href,title,cls='')=>'<a class="'+esc(cls)+'" href="'+esc(href)+'">'+esc(title)+'</a>'
  const historic=path=>{const v=(globalThis.PeanlibArtifactStorage||{})[path];const rev=v===1?globalThis.PeanlibArtifactHistoricRevision:v;return packed(path)&&typeof rev==='string'&&/^[0-9a-f]{40}$/.test(rev)?'https://github.com/levkropp/peanlib/blob/'+rev+'/'+path:null}
  const file=(path,title)=>link(artifact(path),packed(path)?title+' (compressed)':title)+(packed(path)?link('guide.html#compressed-artifacts','Unpack')+(historic(path)?link(historic(path),'Raw archive'): ''): '')
  const pre=(x,caption='Copy')=>'<div class="sample"><pre><code>'+esc(x)+'</code></pre><button class="copy" type="button">'+caption+'</button></div>'
  const source=(path,line)=>'https://github.com/leanprover-community/mathlib4/blob/'+Peanlib_header.summary.revision+
    '/Mathlib/'+path.split('/').map(encodeURIComponent).join('/')+'.lean'+(line?'#L'+line:'')
  const icons={matched:'All matched',partial:'Partial',ready:'Open arithmetic',nat:'Nat translation needed',outside:'Encoding review needed',other:'No theorem slots',
    verified:'Verified',scopeExact:'Supplementary exact',scopePending:'Awaiting match',semantic:'Verified PA equivalence',counterpart:'Awaiting match',open:'Open',unknown:'Unresolved',definition:'Other declaration'}
  const statusHelp={
    matched:'Every indexed theorem in this file has an exact source-type PA proof, with no unresolved theorem slots.',
    partial:'Some indexed theorem slots are verified exactly, but the file is not completely matched.',
    counterpart:'A PA certificate and standalone Lean replay exist; an exact source-type port is still unverified. Some entries also have a separately verified full PA equivalence. This does not count toward exact coverage.',
    ready:'A direct arithmetic translation exists, but its PA proof is still open. A proposed target earns no exact proof credit.',
    nat:'A first-order statement about natural numbers that the current direct grammar does not yet represent. A PA encoding may exist; this is not a proof of impossibility.',
    outside:'The original type needs broader encoding review, for example because it uses other data types, functions or abstract structures. A PA formulation may exist.',
    other:'This file has no indexed theorem slots; definitions and infrastructure are available for context but not counted in coverage.',
    verified:'The exact original source type has an independently checked PA certificate, standalone Lean replay and kernel-checked source assignment.',
    scopeExact:'A supplementary encoding has an independently checked PA certificate and standalone proof at the exact original source type. It counts once toward exact coverage.',
    scopePending:'A supplementary PA certificate and standalone replay exist; its exact original source-type comparison is still open.',
    semantic:'The whole source proposition is verified equivalent to a proven PA formulation. Host axioms are disclosed separately and it earns no exact-port credit.',
    open:'A proposed direct arithmetic target exists; no verified exact PA port yet.',
    unknown:'The source name is indexed but its declaration kind or definition remains unresolved. It is not a claim of nonexpressibility.',
    definition:'An indexed definition or other declaration, not a theorem slot.'
  }
  const badge=s=>'<span class="tag '+esc(s)+'" title="'+esc(statusHelp[s]||'')+'"><i class="mark '+esc(s)+'"></i>'+esc(icons[s])+'</span>'
  const buttons=id=>'<div class="links">'+[file('tasks/'+id+'.json','Task'),file('proofs/'+id+'.json','Proof'),
    file('replays/'+id+'.lean','Lean replay'),file('evidence/'+id+'.json','Evidence')].join('')+'</div>'
  const preview=s=>s.length>330?s.slice(0,328)+'…':s
  const norm=s=>s.toLowerCase().replace(/[./_]+/g,' ').replace(/\s+/g,' ').trim()
  function page(container,at,max,fn){
    const count=Math.max(1,max)
    container.innerHTML='<button data-step="-1" '+(at===0?'disabled':'')+'>Previous</button><span>'+fmt(at+1)+' / '+fmt(count)+'</span><button data-step="1" '+(at>=max-1?'disabled':'')+'>Next</button>'
    container.querySelectorAll('button').forEach(b=>b.onclick=()=>fn(at+Number(b.dataset.step)))
  }
  document.addEventListener('click',async e=>{
    const b=e.target.closest('.copy')
    if(!b)return
    const node=b.parentElement.querySelector('code')
    const plain=node.textContent
    let ok=false
    try{await navigator.clipboard.writeText(plain);ok=true}catch{
      const range=document.createRange()
      range.selectNodeContents(node)
      getSelection().removeAllRanges()
      getSelection().addRange(range)
      try{ok=document.execCommand('copy')}catch{}
      if(ok)getSelection().removeAllRanges()
    }
    const before=b.dataset.label||b.textContent
    b.dataset.label=before
    b.textContent=ok?'Copied':'Select & copy'
    setTimeout(()=>{b.textContent=before},1600)
  })
  addEventListener('keydown',e=>{
    if(!e.altKey&&!e.metaKey&&!e.ctrlKey&&e.key==='/'&&$('query')&&!e.target.matches('input,textarea,select')){
      e.preventDefault();$('query').focus()
    }
  })
  return {$,esc,fmt,percent,artifact,file,link,pre,source,badge,buttons,preview,norm,page,statusHelp}
})()
