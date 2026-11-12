window.MathJax = {
  tex: {inlineMath:[['\\(','\\)']], displayMath:[['\\[','\\]']], tags:'none',
    processEscapes:true, packages:{'[+]':['ams']}},
  chtml:{fontURL:'assets/mathjax/output/chtml/fonts/woff-v2'},
  options:{enableMenu:false, renderActions:{addMenu:[]}},
  startup:{ready(){MathJax.startup.defaultReady();MathJax.startup.promise.then(()=>{
    document.querySelectorAll('mjx-container[display="true"]').forEach(el=>el.setAttribute('tabindex','0'));
    window.dispatchEvent(new Event('reader-math-ready'));
    requestAnimationFrame(()=>document.documentElement.dataset.mathReady='true');
  });}}
};
