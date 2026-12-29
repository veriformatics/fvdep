'use strict';
const {operations, measured} = window.STEPS;
const $ = q => document.querySelector(q);
const $$ = q => [...document.querySelectorAll(q)];
const esc = s => String(s).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');
const number = x => x.toLocaleString('en-US');
const round = x => x.toLocaleString('en-US', {maximumFractionDigits:2});
const narrow = matchMedia('(max-width: 799px)');
const dialog = $('dialog');
let op, place, sizes, input, frame;
const hash = n => '#' + op.id + '/' + n;
const arrow = dir => `<svg width="18" height="18" viewBox="0 0 20 20" aria-hidden="true" class="${dir}"><path fill="none" stroke="currentColor" stroke-width="1.7" d="m7 3 7 7-7 7"/></svg>`;
const folio = (n, title, label='') => `<a href="${hash(n)}" ${label ? `aria-label="${label}" title="${label}"` : ''}>${title}</a>`;
function menu() {
  const thread = [0,1,2,3].map(i=>`<path d="M${4+i*3} 1 C${4+i*3} 19,${18+i*3} 9,${18+i*3} 27"/>`).join('');
  return `<a href="${hash(0)}" class="mark" aria-label="fvdep, return to the statement"><svg viewBox="0 0 31 28" width="32" height="29" fill="none" stroke="currentColor" stroke-width="2" aria-hidden="true">${thread}</svg>fvdep</a>
  <label class="pick"><select aria-label="Choose an operation">${operations.map(o=>`<option ${op===o?'selected':''}>${esc(o.id)}</option>`).join('')}</select>${arrow('down')}</label>
  <div class="parts">${folio(0,'Statement')}${op.steps.map(s=>folio(s.number,s.number,esc(`Step ${s.number}: ${s.title}`))).join('')}${sizes.length?folio('compare','Compare'):''}</div>
  <div class="turn"><button data-prev aria-label="Previous section">${arrow('left')}</button><button data-next aria-label="Next section">${arrow('right')}</button></div>`;
}
// Each ribbon joins the same bit in the two rows. Its width encodes the bit.
function plate() {
  const {bytes,input,result}=op.example;
  let body='', caption='';
  if (bytes) {
    const text=String.fromCharCode(...bytes), encoding=text===input;
    const row=bytes.map(b=>b.toString(2).padStart(8,'0')).join('').padEnd(Math.ceil(bytes.length*8/6)*6,'0');
    const [upper,lower]=encoding?[8,6]:[6,8];
    const center=(size,g)=>310+(g-(Math.ceil(row.length/size)-1)/2)*(size===8?184:150);
    const pos=(size,i)=>center(size,Math.floor(i/size))+(i%size-(size-1)/2)*(size===8?15:16);
    body=[...row].map((bit,i)=>{
      const x=pos(upper,i), y=pos(lower,i);
      return `<path d="M${x} 113 C${x} 197 ${y} 141 ${y} 225" stroke-width="${bit==='1'?10:2}"/><text x="${x}" y="102">${bit}</text><text x="${y}" y="251">${bit}</text>`;
    }).join('');
    for (const [top,group,word] of [[true,upper,input],[false,lower,result]]) {
      body += [...word].map((ch,i)=>{
        const x=center(group,i);
        return `<text class="glyph" x="${x}" y="${top?54:342}">${esc(ch)}</text><text class="index" x="${x}" y="${top?76:276}">${parseInt(row.slice(group*i,group*(i+1)),2)}</text>`;
      }).join('');
    }
    caption=`${input} to ${result}. The same bits in groups of ${upper} and ${lower}.`;
  } else {
    const [a,b]=input.split(' and ');
    const c=[...a].findIndex((v,i)=>v!==b[i]);
    const w=470/c;
    const line=(word,y)=>[...word.slice(0,c)].map((char,i)=>`<text x="${35+i*w}" y="${y}" class="version">${esc(char)}</text>`).join('')+`<text class="version different" x="544" y="${y}">${esc(word.slice(c))}</text>`;
    body=line(a,109)+line(b,304)+[...a.slice(0,c)].map((_,i)=>`<path d="M${35+i*w} 135v89" class="matching"/>`).join('')+`<path d="M544 135v89" stroke-width="8"/>`;
    caption=`${input}. Result: ${result}.`;
  }
  return `<figure class="plate"><svg aria-hidden="true" viewBox="0 0 620 352" text-anchor="middle">${body}</svg><figcaption><i>Fig. 1</i> ${esc(caption)}</figcaption></figure>`;
}
function highlight(source) {
  const token=/\/\-[\s\S]*?\-\/|--[^\n]*|"[^"\n]*"|'[^'\n]'|\w+|[^]/g;
  return source.match(token)?.map(t=>{
    if(/^(?:\/-|--)/.test(t))return `<span class="comment">${esc(t)}</span>`;
    if(/^(?:[\d'"]|(?:false|true|none|some)$)/.test(t))return `<span class="literal">${esc(t)}</span>`;
    if(/^(?:def|if|then|else|by|match|with|let|fun|theorem|termination_by|decreasing_by|do|using|show|simp|simpa|only|decide|omega)$/.test(t))return `<span class="keyword">${t}</span>`;
    return esc(t);
  }).join('')||'';
}
const lean=(source, label='Lean code')=>`<pre tabindex="0" aria-label="${label}"><code>${highlight(source)}</code></pre>`;
function status(p) {
  const proven=p.status==='proven';
  return `<span class="status ${proven?'ok':''}"><svg viewBox="0 0 20 20" width="18" height="18" fill="none" stroke="currentColor" stroke-width="1.6" aria-hidden="true"><circle cx="10" cy="10" r="8.5"/><path d="${proven?'M5 10l3 3 6-6':'M10 4v8m0 2v2'}"/></svg>${proven?'Proven':esc(p.status)}</span>`;
}
function statement() {
  const {statement:s}=op;
  return `<section class="opening" data-at="0" tabindex="-1">
    <div class="front"><div class="lead"><p class="standard">${esc(op.standard)}</p><h1>${esc(op.title)}</h1>
    <p class="short">${esc(s.short)}</p><p>${esc(s.says)}</p>${op.note?`<p>${esc(op.note)}</p>`:''}</div>${plate()}</div>
    <div class="pair legend"><h2>The statement</h2><div class="tools"><h2>In Lean</h2><button data-show="statement">Full statement</button><button data-show="helpers">Helpers</button></div></div>
    ${s.clauses.map(c=>`<div class="pair clause"><p>${esc(c.plain)}</p>${lean(c.lean,'Matching clause')}</div>`).join('')}
        <div class="pair conclusion"><h2>One correct result</h2><div><p>${esc(s.only.plain)}</p><button data-show="only">${status(s.only)}<span>See the theorem</span></button></div></div>
    ${s.library?`<div class="pair conclusion"><h2>${esc(s.library.id)}</h2><div><p>${esc(s.library.plain)}</p><button data-show="library">${status(s.library)}<span>See the theorem</span></button></div></div>`:''}
  </section>`;
}
function step(s) {
  const n=s.number;
  return `<section class="chapter" data-at="${n}" tabindex="-1">
    <div class="chapter-body"><div class="folio"><em>${n}</em><span>of ${op.steps.length}</span></div>
    <h2>${esc(s.title)}</h2><p>${esc(s.idea)}</p><p>${esc(s.why)}</p>
    <p class="learn"><i>What to know:</i> ${esc(s.learn)}</p>
    <button class="proof" data-proof="${n}">${status(s.proof)} <span>See the theorem</span></button>
    <button class="skip" data-read="${n}">Focus program ${n}</button></div>
    <div class="inset" data-n="${n}"></div>
  </section>`;
}

const speed=s=>s?.speed[input]?.megabytesPerSecond;
const choose=()=>`<label class="pick"><select aria-label="Input in bytes" class="size">${sizes.map(k=>`<option value="${k}" ${k===input?'selected':''}>${number(+k)} bytes</option>`).join('')}</select>${arrow('down')}</label>`;
function comparison() {
  const best=op.steps.filter(speed).sort((a,b)=>speed(b)-speed(a))[0];
  const rows=op.steps.map(s=>{
    const m=s.speed[input];
    return `<tr><th scope="row">${folio(s.number,s.number+'. '+esc(s.title))}</th><td>${s.lines}</td><td>${m?round(speed(s)):'—'}</td><td>${m?number(m.milliseconds):'—'}</td><td>${m?round(m.memoryMiB):'—'}</td></tr>`;
  });
  return `<div class="table" tabindex="0"><table><thead><tr><th>Step</th><th>Lines</th><th>MB/s</th><th>ms</th><th>MiB</th></tr></thead><tbody>${rows.join('')}</tbody></table></div>
    <p class="topspeed"><i>Fastest measured:</i> step ${best.number} at ${round(speed(best))} MB/s</p>
    <p class="fine">Lines exclude comments and blank lines. MiB = memory for the whole process.${op.steps.some(s=>!speed(s))?' A dash means no measurement.':''}</p>
    <p class="fine">${esc(measured.processor)}<br>${esc(measured.date)}</p>`;
}
function chart(n) {
  const total=op.steps.length;
  const ceiling=Math.ceil(Math.max(...op.steps.map(s=>s.lines))/10)*10;
  const all=op.steps.flatMap(s=>Object.values(s.speed).map(m=>m.megabytesPerSecond));
  const lo=Math.floor(Math.log10(Math.min(...all))), hi=Math.ceil(Math.log10(Math.max(...all)));
  let path='',move=true;
  const cells=op.steps.map(s=>{
    const v=speed(s), x=(s.number-.5)/total*100, y=v?100-(Math.log10(v)-lo)/(hi-lo)*100:null;
    if(v) path+=(move?'M':'L')+x+' '+y;
    move=!v;
    const label=`Step ${s.number}: ${s.lines} lines, ${v?round(v)+' MB/s':'speed not measured'}`;
    return `<a href="${hash(s.number)}" title="${label}" aria-label="${label}" class="column ${n===s.number?'here':''}">
      <span>${s.number}</span><span class="bars"><b style="height:${100*s.lines/ceiling}%"></b></span>
      <span class="trace">${v?`<b style="top:${y}%"></b>`:'—'}</span></a>`;
  });
  return `<div class="graph" style="--count:${total}"><div class="axes"><span>Step</span>
    <span class="bars"><em>Lines</em><small>${ceiling}</small><small>0</small></span>
    <span class="trace"><em>MB/s<br><i>log</i></em><small>10<sup>${hi}</sup></small><small>${10**lo}</small></span>
    </div><div class="plot"><svg aria-hidden="true" viewBox="0 0 100 100" preserveAspectRatio="none"><path d="${path}" vector-effect="non-scaling-stroke" fill="none" stroke-width="2.4"/></svg>${cells.join('')}</div></div>`;
}
function reading(n) {
  const s=op.steps[n-1], v=speed(s), prev=speed(op.steps[n-2]);
  let delta='';
  if(v && prev) delta=v===prev?'Same speed as':v<prev?`${round((1-v/prev)*100)}% slower than`:`${round(v/prev)}× as fast as`;
  return `<div class="bar"><strong>${s.lines} lines${sizes.length?' / '+(v?round(v)+' MB/s':'No measurement'):''}</strong>${sizes.length?choose():'Speed not measured'}</div>
    ${sizes.length?chart(n)+`<div class="bar foot"><span>${delta?delta+' step '+(n-1):'Speed on a log scale'}</span><button data-table>Table</button></div>`:''}`;
}
function summary() {
  return `<section class="summary" data-at="compare" tabindex="-1"><div class="bar"><h2>Length and speed</h2><div class="choices" role="group" aria-label="Bytes in the input">${sizes.map(k=>`<button data-pick="${k}" aria-pressed="${k===input}">${number(+k)} bytes</button>`).join('')}</div></div>
    <div class="spread"><figure><div id="bigchart">${chart(0)}</div><figcaption><i>Fig. 2</i> Lines on a linear scale. Speed on a logarithmic scale: equal distances mean equal factors.</figcaption></figure><div id="table">${comparison()}</div></div>
    <p class="return">${folio(0,'Return to the statement')}</p></section>`;
}
function diff(s) {
  return `<pre tabindex="0" aria-label="Changes from step ${s.number-1}"><code>${s.change.map(row=>`<span class="patch ${row.kind}">${({same:'  ',added:'+ ',removed:'− '})[row.kind]}${highlight(row.text)}</span>`).join('\n')}</code></pre>`;
}
function program(s) {
  return `<div data-program="${s.number}"><div class="bar actions"><button aria-pressed="true" data-view="program">Program ${s.number}</button>${s.change?`<button aria-pressed="false" data-view="diff">Changes from ${s.number-1}</button>`:''}<button data-expand>Enlarge</button></div>
    <div class="listing">${lean(s.code,'Program '+s.number)}</div></div>`;
}
function companion(s) {
  const metrics=`<div class="metrics" data-metrics="${s.number}">${reading(s.number)}</div>`;
  return narrow.matches?metrics+program(s):program(s)+metrics;
}
function resizeFigures() {
  $$('.size').forEach(el=>el.value=input);
  $$('[data-pick]').forEach(el=>el.setAttribute('aria-pressed',el.dataset.pick===input));
  $$('.metrics').forEach(el=>{
    const focused=el.contains(document.activeElement);
    el.innerHTML=reading(+el.dataset.metrics);
    if(focused)el.querySelector('select').focus({preventScroll:true});
  });
  $('#table').innerHTML=comparison();
  $('#bigchart').innerHTML=chart(0);
}

function popup(title, content) {
  $('#window-title').textContent=title;
  $('.content').innerHTML=content;
  dialog.showModal();
  dialog.scrollTop=0;
  $('.close').focus();
}
function theorem(p,title) {
  popup(title,`<p>${status(p)} ${p.status==='proven'?'A machine checked this proof.':''}</p>
    ${p.plain?`<p>${esc(p.plain)}</p>`:''}${lean(p.theorem+' :\n  '+p.statement)}
    ${p.lines?`<p>${p.lines} lines of proof</p>`:''}
    ${p.statement.includes(op.statement.correct)?lean(op.statement.correctLean):''}`);
}
function act(btn) {
  const d=btn.dataset, s=op.statement;
  if(btn.classList.contains('close'))return dialog.close();
  if('next' in d||'prev' in d) {
    const links=$$('.parts a');
    const i=links.findIndex(a=>a.hash===hash(place));
    return links[i+('next' in d?1:-1)]?.click();
  }
  if(d.pick){input=d.pick;return resizeFigures()}
  if(d.read) {
    go(hash(d.read),false);
    $('aside [data-view=program]').focus({preventScroll:true});
    return;
  }
  if(d.show==='statement')return popup('The full statement',lean(s.lean)+lean(s.correctLean));
  if(d.show==='helpers')return popup('Helper definitions',s.helpers.map(h=>lean(h.lean)).join(''));
  if(d.show==='library')return theorem(s.library,s.library.id);
  if(d.show==='only')return theorem(s.only,'One correct result');
  if(d.proof)return theorem(op.steps[d.proof-1].proof,'Correctness of step '+d.proof);
  if('table' in d)return popup('Measurements for '+number(+input)+' bytes',comparison());
  const block=btn.closest('[data-program]');
  if(!block)return;
  const step=op.steps[block.dataset.program-1];
  if('expand' in d) {
    popup(step.title,program(step));
    if(block.querySelector('[data-view=diff][aria-pressed=true]'))dialog.querySelector('[data-view=diff]').click();
    return;
  }
  if(d.view) {
    block.querySelectorAll('[data-view]').forEach(el=>el.setAttribute('aria-pressed',el===btn));
    block.querySelector('.listing').innerHTML=d.view==='diff'?diff(step):lean(step.code);
    if(d.view==='diff') {
      const changed=block.querySelector('.added,.removed'), pre=block.querySelector('pre');
      if(changed) {
        pre.scrollTop=Math.max(0,changed.offsetTop-pre.offsetTop-40);
        if(dialog.open && changed.getBoundingClientRect().bottom>dialog.getBoundingClientRect().bottom)changed.scrollIntoView({block:'center'});
      }
    }
  }
}
function display(n) {
  if(n===place)return;
  place=n;
  const k=n==='compare'?op.steps.length:Number(n)||1;
  if(!narrow.matches && (k===1||op.steps[k-1]) && $('aside').dataset.n!==String(k)) {
    $('aside').dataset.n=k;
    $('aside').innerHTML=companion(op.steps[k-1]);
  }
  const links=$$('.parts a');
  links.forEach(a=>{
    if(a.hash===hash(n))a.setAttribute('aria-current','location');
    else a.removeAttribute('aria-current');
  });
  $('[data-prev]').disabled=n==='0';
  $('[data-next]').disabled=links.at(-1).hash===hash(n);
  document.title=op.id+' / '+(n==='0'?'Statement':n==='compare'?'Compare':'Step '+n)+' / fvdep';
}
function build(o) {
  op=o;
  sizes=[...new Set(op.steps.flatMap(s=>Object.keys(s.speed)))].sort((a,b)=>a-b);
  if(!sizes.includes(input)) input=sizes[Math.floor(sizes.length/2)];
  $('nav').innerHTML=menu();
  $('main').innerHTML=statement()+`<div class="journey"><article>${op.steps.map(step).join('')}</article><aside aria-label="Program and measurements"></aside></div>`+(sizes.length?summary():'');
  if(narrow.matches)$$('.inset').forEach(el=>el.innerHTML=companion(op.steps[el.dataset.n-1]));
  place=null;
}
function locate(target, focus=false, y) {
  const [id,n]=target.slice(1).split('/');
  const o=operations.find(x=>x.id===id)||operations[0];
  if(op!==o)build(o);
  const section=$$('[data-at]').find(el=>el.dataset.at===n)||$('.opening');
  display(section.dataset.at);
  const top=section.getBoundingClientRect().top+scrollY-$('header').offsetHeight;
  scrollTo({top:y??Math.round(top),behavior:'instant'});
  if(focus)section.focus({preventScroll:true});
}
function observe() {
  frame=0;
  const point=$('header').offsetHeight+.23*(innerHeight-$('header').offsetHeight);
  const section=$$('[data-at]').filter(el=>el.getBoundingClientRect().top<=point).at(-1);
  if(!section)return;
  const n=section.dataset.at;
  if(n===place)return;
  display(n);
  history.replaceState({y:scrollY},'',hash(n));
}
function go(h,focus) {
  if(dialog.open)dialog.close();
  history.replaceState({y:scrollY},'',location.href);
  if(h!==location.hash)history.pushState({},'',h);
  locate(h,focus);
}
history.scrollRestoration='manual';
window.addEventListener('popstate',event=>{
  if(dialog.open)dialog.close();
  locate(location.hash,false,event.state?.y);
});
window.addEventListener('scroll',()=>{if(!frame)frame=requestAnimationFrame(observe)},{passive:true});
narrow.addEventListener('change',()=>{build(op);locate(location.hash)});
document.addEventListener('change',e=>{
  if(e.target.matches('.size')) {input=e.target.value;resizeFigures()}
  else if(e.target.matches('.pick select'))go('#'+e.target.value+'/0',true);
});
document.addEventListener('click',e=>{
  if(e.target===dialog)dialog.close();
  const a=e.target.closest('a');
  if(a&&!e.ctrlKey&&!e.shiftKey&&!e.metaKey&&!e.altKey) {
    e.preventDefault();
    if(a.matches('.skip'))return $('[data-at="'+place+'"]').focus({preventScroll:true});
    return go(a.hash,!a.closest('nav') || (e.detail===0 && document.activeElement===a));
  }
  const btn=e.target.closest('button');
  if(btn)act(btn);
});
const start=location.hash;
locate(start);
document.fonts.ready.then(()=>{if(location.hash===start)locate(start)});

