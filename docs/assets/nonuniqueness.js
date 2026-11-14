(() => {
  'use strict';
  const $ = id => document.getElementById(id);
  const NS = 'http://www.w3.org/2000/svg';
  function el(tag, attrs={}, text) {
    const node = document.createElementNS(NS,tag);
    Object.entries(attrs).forEach(([k,v])=>node.setAttribute(k,v));
    if(text!==undefined)node.textContent=text;
    return node;
  }
  function add(svg,tag,attrs,text){const n=el(tag,attrs,text);svg.append(n);return n;}
  const radial=$('ns-radial-svg'),radialX=x=>70+(x+6)/6*695,radialY=y=>175-y/6*118;
  for(const x of [-6,-4,-2,0]){add(radial,'line',{x1:radialX(x),x2:radialX(x),y1:40,y2:302,class:'ns-grid'});add(radial,'text',{x:radialX(x),y:328,'text-anchor':'middle'},x);}
  for(const y of [-6,-3,0,3,6]){add(radial,'line',{x1:70,x2:765,y1:radialY(y),y2:radialY(y),class:'ns-grid'});add(radial,'text',{x:55,y:radialY(y)+5,'text-anchor':'end'},y);}
  add(radial,'text',{x:70,y:22,class:'ns-axis-label'},'Log₁₀ of normalized contribution per log-radius interval');
  add(radial,'text',{x:765,y:357,'text-anchor':'end',class:'ns-axis-label'},'Log₁₀(r)  →  radius 1');
  const radialPath=add(radial,'path',{fill:'none',stroke:'var(--green)','stroke-width':3});
  const radialCursor=add(radial,'line',{y1:40,y2:302,class:'ns-mode-cursor'});
  function updateRadial(){
    const q=+$('ns-radial-q').value/10,logEps=-$('ns-radial-cutoff').value/10,lnEps=logEps*Math.LN10;
    $('ns-radial-q-value').textContent=q.toFixed(1);$('ns-radial-cutoff-value').textContent='10^('+logEps.toFixed(1)+')';
    radialPath.setAttribute('d',`M${radialX(-6)} ${radialY((3-q)*-6)} L${radialX(0)} ${radialY(0)}`);
    radialCursor.setAttribute('x1',radialX(logEps));radialCursor.setAttribute('x2',radialX(logEps));
    const truncated=Math.abs(3-q)<1e-12?-lnEps:-Math.expm1((3-q)*lnEps)/(3-q);
    $('ns-radial-status').textContent=`q = ${q.toFixed(1)}: the normalized integral from ε to 1 is ${truncated.toPrecision(6)}. ${q<3?'As ε tends to zero it converges to '+(1/(3-q)).toPrecision(6)+'.':q===3?'Each logarithmic shell contributes equally, so the full integral diverges logarithmically.':'The full integral diverges as a power of the inner cutoff.'}`;
  }
  ['ns-radial-q','ns-radial-cutoff'].forEach(id=>$(id).addEventListener('input',updateRadial));updateRadial();
  const mode=$('ns-mode-svg');
  const colors=['#6f6d9b','#a05b56','#8d8d7c','#6f9164','#28705b'];
  const mx=t=>65+(t+8)/8*700, my=a=>160-a*115;
  for(let t=-8;t<=0;t+=2){add(mode,'line',{x1:mx(t),x2:mx(t),y1:36,y2:285,class:'ns-grid'});add(mode,'text',{x:mx(t),y:310,'text-anchor':'middle'},t);}
  for(const a of [-1,0,1]){add(mode,'line',{x1:65,x2:765,y1:my(a),y2:my(a),class:'ns-grid'});add(mode,'text',{x:50,y:my(a)+5,'text-anchor':'end'},a);}
  add(mode,'text',{x:65,y:20,class:'ns-axis-label'},'Mode amplitude a e^(μτ)');
  add(mode,'text',{x:765,y:338,'text-anchor':'end',class:'ns-axis-label'},'τ = log(t)  →  physical time 1');
  const paths=[],dots=[];
  for(const [i,a] of [-1,-.5,0,.5,1].entries()){
    paths.push([a,add(mode,'path',{class:'ns-mode-path',stroke:colors[i]})]);
    dots.push([a,add(mode,'circle',{r:5,class:'ns-point',fill:colors[i]})]);
  }
  const cursor=add(mode,'line',{y1:36,y2:285,class:'ns-mode-cursor'});
  function updateMode(){
    const mu=+$('ns-mu').value/100,tau=+$('ns-tau').value/10,t=Math.exp(tau);
    $('ns-mu-value').textContent=mu.toFixed(2);$('ns-tau-value').textContent=tau.toFixed(1);
    paths.forEach(([a,p])=>{let d='';for(let i=0;i<=160;i++){const z=-8+i/20;d+=(i?'L':'M')+mx(z).toFixed(2)+' '+my(a*Math.exp(mu*z)).toFixed(2)+' ';}p.setAttribute('d',d);});
    dots.forEach(([a,p])=>{p.setAttribute('cx',mx(tau));p.setAttribute('cy',my(a*Math.exp(mu*tau)));});
    cursor.setAttribute('x1',mx(tau));cursor.setAttribute('x2',mx(tau));
    $('ns-mode-readout').textContent=`At t = ${t.toFixed(5)}, the a = 1 branch has similarity amplitude ${Math.exp(mu*tau).toFixed(5)}. Its physical L² mode factor is t^(μ + 1/4) = ${Math.exp((mu+.25)*tau).toFixed(5)}.`;
  }
  ['ns-mu','ns-tau'].forEach(id=>$(id).addEventListener('input',updateMode));
  $('ns-mode-reset').addEventListener('click',()=>{$('ns-mu').value=50;$('ns-tau').value=-30;updateMode();});updateMode();

  // Only this rational comparison uses the slider. It does not validate input data.
  const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
  const Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);const g=gcd(n,d);return {n:n/g,d:d/g};};
  const plus=(a,b)=>Q(a.n*b.d+b.n*a.d,a.d*b.d);
  const times=(a,b)=>Q(a.n*b.n,a.d*b.d);
  const minus=(a,b)=>plus(a,Q(-b.n,b.d));
  const num=a=>Number(a.n)/Number(a.d);
  const fraction=a=>`${a.n} / ${a.d}`;
  async function initBudget(){
    try{
      const response=await fetch('assets/hwy-budget.json');if(!response.ok)throw Error();
      const {values}=await response.json();
      const get=key=>Q(values[key].n,values[key].d);
      const eps=get('epsU'),nonlinear=times(get('m3'),times(get('r0'),get('r0'))),limit=get('allowance');
      function update(){
        const factor=Q($('ns-residual-factor').value,10000),residual=times(eps,factor),used=plus(residual,nonlinear),margin=minus(limit,used),pass=margin.n>=0n;
        $('ns-residual-factor-value').textContent=(+$('ns-residual-factor').value/10000).toFixed(4);
        $('ns-residual-bar').style.width=(num(residual)/num(limit)/1.03*100)+'%';
        $('ns-nonlinear-bar').style.width=(num(nonlinear)/num(limit)/1.03*100)+'%';
        $('ns-budget-status').dataset.state=pass?'pass':'fail';
        $('ns-budget-status').textContent=`${pass?'The inequality closes':'The sufficient inequality fails'}. Used ${num(used).toExponential(9)} of ${num(limit).toExponential(9)}; ${pass?'remaining margin':'deficit'} ${Math.abs(num(margin)).toExponential(9)}.${factor.n===factor.d?' These are the frozen bounds.':' This setting is a hypothetical bound.'}`;
        $('ns-budget-exact').textContent=`a r₀ − (multiplier × εᵤ + C₊ r₀²) = ${fraction(margin)} ${pass?'≥':'<'} 0.`;
      }
      $('ns-residual-factor').addEventListener('input',update);$('ns-budget-reset').addEventListener('click',()=>{$('ns-residual-factor').value=10000;update();});update();
      const capture=get('oddCapture'),delta=get('detResidualMax'),profileLoss=times(get('epsDet'),get('tGMax'));
      function updateSpectral(){
        const factor=Q($('ns-profile-factor').value,1000),loss=times(profileLoss,factor),margin=minus(minus(capture,delta),loss),pass=margin.n>0n;
        $('ns-profile-factor-value').textContent=(+$('ns-profile-factor').value/1000).toFixed(3);
        $('ns-spectral-residual-bar').style.width=(num(delta)/num(capture)/1.5*100)+'%';
        $('ns-spectral-profile-bar').style.width=(num(loss)/num(capture)/1.5*100)+'%';
        $('ns-spectral-status').dataset.state=pass?'pass':'fail';
        $('ns-spectral-status').textContent=`Residual loss ${num(delta).toFixed(5)} + profile loss ${num(loss).toFixed(5)} leaves ${pass?'a positive gap of':'a gap of'} ${num(margin).toFixed(11)}. ${pass?'The protected homotopy condition holds.':'The strict protected-gap condition fails.'}${factor.n===factor.d?' These are the frozen bounds.':''}`;
        $('ns-spectral-exact').textContent=`1 − θ − δ − multiplier × εtG = ${fraction(margin)} ${pass?'>':'≤'} 0.`;
      }
      $('ns-profile-factor').addEventListener('input',updateSpectral);$('ns-spectral-reset').addEventListener('click',()=>{$('ns-profile-factor').value=1000;updateSpectral();});updateSpectral();
      document.body.dataset.budgetReady='true';
    }catch{$('ns-budget-status').textContent='The numerical data could not be loaded. The exact frozen inequality is displayed in the text above.';$('ns-spectral-status').textContent='The frozen protected gap is displayed in the text above.';}
  }
  initBudget();

  const region=$('ns-integrability-svg'),rx=a=>75+a/1.5*595,ry=b=>315-b/2*265;
  add(region,'polygon',{points:[[0,1],[1,0],[1.5,0],[1.5,2],[0,2]].map(([a,b])=>rx(a)+','+ry(b)).join(' '),fill:'var(--pale)'});
  for(const a of [0,.5,1,1.5]){add(region,'line',{x1:rx(a),x2:rx(a),y1:ry(0),y2:ry(2),class:'ns-grid'});add(region,'text',{x:rx(a),y:342,'text-anchor':'middle'},a);}
  for(const b of [0,.5,1,1.5,2]){add(region,'line',{x1:rx(0),x2:rx(1.5),y1:ry(b),y2:ry(b),class:'ns-grid'});add(region,'text',{x:57,y:ry(b)+5,'text-anchor':'end'},b);}
  add(region,'line',{x1:rx(0),y1:ry(1),x2:rx(1),y2:ry(0),stroke:'var(--green)','stroke-dasharray':'7 5','stroke-width':2});
  add(region,'text',{x:rx(.88),y:ry(1.35),'text-anchor':'middle',fill:'var(--green)'},'3/q + 2/s > 1');
  add(region,'text',{x:75,y:27,class:'ns-axis-label'},'2/s');add(region,'text',{x:670,y:374,'text-anchor':'end',class:'ns-axis-label'},'3/q');
  const point=add(region,'circle',{r:7,class:'ns-point',fill:'var(--green)'});
  function updateRegion(){const q=+$('ns-q').value,s=+$('ns-s').value,a=3/q,b=2/s,sum=a+b,pass=sum>1+1e-12,boundary=Math.abs(sum-1)<1e-12;
    point.setAttribute('cx',rx(a));point.setAttribute('cy',ry(b));point.setAttribute('fill',pass?'var(--green)':'#a96949');
    const qs=q===Infinity?'∞':q,ss=s===Infinity?'∞':s;
    $('ns-integrability-status').dataset.state=pass?'pass':'fail';
    $('ns-integrability-status').textContent=`q = ${qs}, s = ${ss}: 3/q + 2/s = ${+sum.toFixed(6)}. ${pass?'This pair is covered by the theorem.':boundary?'This pair lies on the excluded critical line.':'This pair is outside the stated theorem range.'}`;
  }
  ['ns-q','ns-s'].forEach(id=>$(id).addEventListener('change',updateRegion));updateRegion();

  async function initGraph(){
    if ($('ns-proof-svg')?.closest('[data-proof-map]')) return;
    try{
      const response=await fetch('assets/ns-proof-graph.json');if(!response.ok)throw Error();
      const data=await response.json(),nodes=new Map(data.nodes.map(n=>[n.id,n])),select=$('ns-proof-select'),graph=$('ns-proof-svg');
      data.nodes.forEach(n=>{const o=document.createElement('option');o.value=n.id;o.textContent=n.label;select.append(o);});
      function closure(key,reverse){const found=new Set([key]),pending=[key];while(pending.length){const current=pending.pop();data.edges.forEach(([a,b])=>{const next=reverse?(b===current?a:null):(a===current?b:null);if(next&&!found.has(next)){found.add(next);pending.push(next);}});}return found;}
      function choose(key,scroll=false){
        const n=nodes.get(key);if(!n)return;
        select.value=key;const before=closure(key,true),after=closure(key,false),visible=new Set([...before,...after]);
        graph.querySelectorAll('.ns-node').forEach(g=>{g.setAttribute('aria-pressed',String(g.dataset.node===key));g.classList.toggle('is-muted',!visible.has(g.dataset.node));});
        graph.querySelectorAll('.ns-edge').forEach(e=>{const a=e.dataset.from,b=e.dataset.to;e.classList.toggle('is-muted',!((before.has(a)&&before.has(b))||(after.has(a)&&after.has(b))));});
        const panel=$('ns-proof-detail');panel.replaceChildren();
        const h=document.createElement('h5');h.textContent=n.label;
        const p=document.createElement('p');p.textContent=n.description;
        const io=document.createElement('dl');io.className='ns-proof-io';
        for(const [label,value] of [['Uses',n.uses],['Gives',n.gives]]){const dt=document.createElement('dt'),dd=document.createElement('dd');dt.textContent=label;dd.textContent=value;io.append(dt,dd);}
        const a=document.createElement('a');a.href='#'+n.anchor;a.textContent='Read this part of the proof →';
        const source=document.createElement('button');source.type='button';source.className='lean-button';source.dataset.source=n.source;source.innerHTML='<span class="lean-check" aria-hidden="true">✓</span> Lean declaration';
        panel.append(h,p,io,a,source);
        if(scroll){const node=graph.querySelector(`[data-node="${key}"]`),box=node.getBoundingClientRect(),frame=graph.parentElement,outer=frame.getBoundingClientRect();frame.scrollTop+=box.top-outer.top-frame.clientHeight/2+box.height/2;frame.scrollLeft+=box.left-outer.left-frame.clientWidth/2+box.width/2;}
      }
      graph.querySelectorAll('.ns-node').forEach(g=>{g.addEventListener('click',()=>choose(g.dataset.node));g.addEventListener('keydown',e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();choose(g.dataset.node);}});});
      select.addEventListener('change',()=>choose(select.value,true));choose('main');graph.parentElement.scrollLeft=(graph.parentElement.scrollWidth-graph.parentElement.clientWidth)/2;document.body.dataset.graphReady='true';
    }catch{$('ns-proof-detail').textContent='The dependency data could not be loaded. The static graph and SVG download remain available.';}
  }
  initGraph();
})();
