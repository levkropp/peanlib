'use strict'
globalThis.PeanlibUI=(()=>{
  const $=id=>document.getElementById(id)
  const esc=s=>String(s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'})[c])
  const fmt=n=>Number(n).toLocaleString('en-US')
  const percent=s=>(Math.floor(Number(s)*100)/100).toFixed(2).replace(/\.?0+$/,'')+'%'
  const artifact=path=>location.protocol==='file:'?'../'+path:'https://github.com/levkropp/peanlib/blob/main/'+path
  const link=(href,title,cls='')=>'<a class="'+esc(cls)+'" href="'+esc(href)+'">'+esc(title)+'</a>'
  const file=(path,title)=>link(artifact(path),title)
  const pre=(x,caption='Copy')=>'<div class="sample"><pre><code>'+esc(x)+'</code></pre><button class="copy" type="button">'+caption+'</button></div>'
  const source=(path,line)=>'https://github.com/leanprover-community/mathlib4/blob/'+Peanlib_header.summary.revision+
    '/Mathlib/'+path.split('/').map(encodeURIComponent).join('/')+'.lean'+(line?'#L'+line:'')
  const icons={matched:'All matched',partial:'Partial',ready:'Open arithmetic',nat:'Nat outside grammar',outside:'Outside Nat fragment',other:'No theorem slots',
    verified:'Verified',scopeExact:'Supplementary exact',scopePending:'Awaiting match',semantic:'Verified PA equivalence',counterpart:'Awaiting match',open:'Open',unknown:'Unresolved',definition:'Other declaration'}
  const badge=s=>'<span class="tag '+s+'"><i class="mark '+s+'"></i>'+esc(icons[s])+'</span>'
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
  return {$,esc,fmt,percent,artifact,file,link,pre,source,badge,buttons,preview,norm,page}
})()
