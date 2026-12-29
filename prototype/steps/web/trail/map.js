'use strict';
// The illustration has its own coordinates. Only the outlined route and its survey pins carry values.
window.TrailMap = (() => {
  const ink = '#103e40', light = '#fffdf4', fir = '#287b73', gold = '#ffbc35', red = '#bc3818';
  function panorama() {
    let seed = 1930;
    const random = () => (seed = seed * 16807 % 2147483647) / 2147483647;
    const stand = (x1,x2,y1,y2,n,h,color,opacity=1) => {
      let svg = `<g fill="${color}" opacity="${opacity}">`;
      for (let i = 0; i < n; i++) {
        const fraction = (i + random()) / n, x = x1 + (x2-x1)*fraction;
        const y = y1 + (y2-y1)*fraction, height = h * (.35+random()*.74);
        svg += `<use href="#spruce" transform="translate(${x.toFixed(1)} ${y.toFixed(1)}) scale(${(height/100*(.76+random()*.34)).toFixed(2)} ${(height/100).toFixed(2)})"/>`;
      }
      return svg + '</g>';
    };
    return `<svg class="panorama" aria-hidden="true" viewBox="0 0 1440 400" preserveAspectRatio="none">
      <defs>
        <linearGradient id="altitude" x1="0" y1="0" x2="0" y2="1">
          <stop stop-color="#d7f0ec"/><stop offset=".75" stop-color="${light}"/>
        </linearGradient>
        <pattern id="shade" width="6" height="9" patternUnits="userSpaceOnUse" patternTransform="rotate(37)">
          <path stroke="${ink}" opacity=".24" d="M0 0v9"/>
        </pattern>
        <path id="spruce" d="M-1 0l-.7-12 -18 6 7-7 -10 3 10-9 -6 1 5-6 -9 3 11-10 -5 1 5-6 -8 2 8-8 -5 1 8-10 -7 3 7-9 -5 2 8-12 -5 2 6-9 -3 1 5-11 -2 1 5-17 3 16 -1-1 5 11 -3-1 6 10 -5-2 8 12 -5-2 8 10 -8-4 10 13 -5-1 8 9 -10-4 7 7 -4-1 9 9 -9-2 6 6 -5-1 11 10 -10-3 8 7 -19-6 -1 12Z"/>
      </defs>
      <path fill="url(#altitude)" d="M0 0h1440v400H0z"/>
      <g fill="none" stroke="${fir}" stroke-width="1" opacity=".13">
        ${Array.from({length:23},(_,i)=>`<path transform="translate(${i*8} ${-i*6})" d="M1118 -85 C1100 -24 1210 -46 1230 -5 S1245 50 1306 51 S1330 110 1385 122 S1440 122 1490 180"/>`).join('')}
      </g>
      <ellipse id="sun" cx="909" cy="112" rx="74" ry="74" fill="${gold}"/>
      <g fill="${light}">
        <path d="M708 116l47-5 7-5 44-2 18-6 19 1 12 7 33 2 29 8zM821 123h46l15 4h-70zM797 92l14-5h25l5 5z"/>
        <path d="M1123 87l49-5 14-9 10 2 18-9 24 4 12 8 36 3 16 6zM1208 93h59l10 4h-89z"/>
      </g>
      <g stroke="${ink}" stroke-width="2.5" stroke-linecap="round" fill="none">
        <path d="M749 62q7 1 11 7 3-6 12-8M775 51q5 1 7 5 3-4 8-5M727 80q5 0 8 4 2-4 6-5"/>
      </g>
      <!-- Distant passes. -->
      <path fill="#bddfd7" d="M0 239l75 26 43-8 80 33 61-4 92-24 22-12 9 2 19-6 14 3 55-19 27 10 38-9 44 9 46-16 64-24 14 3 19-11 40-11 26 2 48-20 42 17 65-34 96 32 71-20 100-27 30 16 44-8 49-28 10 5 45-10 55-25v320H0z"/>
      <path fill="#92c8bf" d="M0 235l62 17 59 24 60 13 118 40 119-27 55-16 46-10 98-26 41-19 33-4 53-24 9 1 51-28 28-1 18-6 17 7 29-19 22-17 22 7 22 17 40 18 162 42 102-41 18 5 28-11 47-21 44-10 37-27v280H0z"/>
      <path fill="${light}" d="M744 203l60-27 28-1 18-6-40 20 6-6-28 10 8-8zM867 176l29-19 22-17 22 7-24-1-12 14-8-2z"/>
      <!-- Three ink separations form the face of the peak. -->
      <path fill="#66a99f" d="M492 333l173-86 56-14 68-35 34-12 16-18 29-9 45-27 33-35 15-4 18-23 9 1 32-37 10 1 26 22 15 4 23 33 24 15 21 23 38 16 31 33 51 8 37 20 32 8 91 37v146H492z"/>
      <path fill="${light}" d="M744 228l45-30 34-12 16-18 29-9 45-27 33-35 15-4 18-23 9 1 32-37 10 1 26 22 15 4 23 33 24 15 21 23 38 16 31 33-54-23-27-19-23-6-26-26 9 20-18-6-20-22-6-1 1 13-20-25-8 21-10 3-37 50 10-32-22 11-4 13-50 29 19-26-21 11-9-2-19 25-20 9 15-21-23 15-13-4-24 19-2-7z"/>
      <path fill="#bcdfd7" d="M1021 35l-18 39 4-2-8 22-13 28-9 5 6-23-18 11-3 10-18 15 16-28-7 2-15 21-33 20 20-24-18 5 39-33 13-3 22-24 11 1zM1031 38l32 26 11 21-19-15-9 6-10-21zM1044 88l12 11 12 28-20-21-4 12-14 7z"/>
      <path fill="${fir}" d="M1028 42l8 15 8 26 21 32-24-21-13-22-4 18-7 3-29 68 9-6-43 50 4-14-13 2-11 24-40 26-85 42 45-42 23-16 10-21 14-15 18-8-14 25 34-23 7-21 30-40-7 23 28-29 15-33zM1062 64l12 9 18 27 21 13 16 19 36 22-45-14-15-18-14-4-16-21zM774 252l43-47 21-7-13 12 31-13-21 23z"/>
      <path fill="#368b82" d="M1027 71l14 23 50 51-18-33 48 36-8-14 52 32 26 15 43 47-128-12-46-25-26 26-62 45-96 16 44-30 45-16 39-39 18-24-24 9 19-31-12 8 19-38-8 1z"/>
      <path fill="url(#shade)" d="M1024 75l-21 52-34 44-3 15-84 73 61-14 64-46 29-26 1-44zM1046 101l36 64 107 33-31-29-48-26z"/>
      <path fill="#d7f0ec" d="M1026 105l-12 41 11-10-7 18 9-4 5-27zM1057 120l17 23 39 28-18-21 38 16-43-30 9 14zM967 157l-17 25 8-2zM861 213l39-39-14 24zM1091 195l36-21 58 17-25-2-12 3-18-10z"/>
      <path fill="#448f82" d="M0 260l54 7 78 20 81 12 76 22 124-21 80-5 152-34 63-22 41-1 15 5 65-16 49 29 44 18 96-25 67-8 94-37 41-27 47-8 26-19 23-1 13 12 39 6 46 26 87 2v205H0z"/>
      ${stand(25,350,279,339,70,22,'#448f82')}
      ${stand(408,685,312,259,76,20,'#448f82')}
      ${stand(1190,1440,206,121,130,32,'#448f82')}
      <path fill="${fir}" d="M0 288l203 55 89-26 126 9 217-37 167-29 75 17 88-3 139-60 83 22 158-82 115-30v290H0z"/>
      ${stand(0,230,273,340,110,42,fir)}${stand(680,810,291,263,40,34,fir)}${stand(1225,1440,222,133,75,49,fir)}
      <path fill="#195c59" d="M0 292l120 30 87 20 264-15 163 18 218-51 172-18 171-7 110-44 135-56v231H0z"/>
      ${stand(0,223,300,360,60,75,'#195c59')}${stand(1268,1440,257,185,68,72,'#195c59')}
      <path fill="${ink}" d="M0 315l110 41 92 19 207 10 395-27 280-12 161-55 195-71v180H0z"/>
      ${stand(-20,80,323,350,15,141,ink)}${stand(75,220,355,389,42,60,ink)}${stand(1290,1455,297,227,28,133,ink)}
    </svg>`;
  }

  function survey(width,height,operation,size,current,caption,overview) {
    const steps = operation.steps, compact = width < 700;
    if (!steps.some(s => s.speed[size])) return '';
    const left = Math.max(20,(width-1280)/2, width*.058), right = width-left-(compact?36:12);
    const base = height-29, maxLines = Math.ceil(Math.max(...steps.map(s=>s.lines))/10)*10;
    const all = steps.flatMap(s => Object.values(s.speed).map(m=>m.megabytesPerSecond));
    const decades = Math.floor(Math.log10(Math.min(...all)));
    const ticks = Array.from({length:24},(_,i)=>[1,2,5][i%3]*10**(decades+Math.floor(i/3)));
    const low = ticks.filter(t=>t <= Math.min(...all)).at(-1), high = ticks.find(t=>t >= Math.max(...all));
    const x = m => left + (right-left)*Math.log(m/low)/Math.log(high/low);
    const top = compact ? 36 : Math.max(48,...steps.flatMap(s => {
      const nearText=Object.values(s.speed).some(m=>x(m.megabytesPerSecond)<width*.59);
      return nearText?[base-(base-(height-(overview?182:208)+56))*maxLines/s.lines]:[];
    }));
    const y = v => base - v/maxLines*(base-top);
    const points = steps.flatMap(s => s.speed[size] ? [{x:x(s.speed[size].megabytesPerSecond),y:y(s.lines),s}] : []);
    const route = points.map((p,i)=>`${!i || points[i-1].s.number+1 !== p.s.number?'M':'L'}${p.x} ${p.y}`).join(' ');
    // No closing slope across an unmeasured part of the trail.
    const first=points[0];
    const slope=points.filter((p,i)=>!i||p.x>=points[i-1].x);
    const apron=first.s.number===1?`L0 ${first.y+41}`:`L${first.x-35} ${base}`;
    const under=`M0 ${base+1} ${apron} ${slope.map(p=>`L${p.x} ${p.y+8}`).join(' ')} L${width} ${slope.at(-1).y+56} V${height}H0Z`;
    // Keep huts off the caption, pins, route and one another. Never displace the data.
    const sites=[],radius=compact?15.5:19;
    const samples=[];
    for(let i=1;i<points.length;i++) {
      const p=points[i-1],q=points[i];
      if(q.s.number!==p.s.number+1) continue;
      const count=Math.ceil(Math.hypot(p.x-q.x,p.y-q.y)/4);
      for(let j=0;j<=count;j++) samples.push({x:p.x+(q.x-p.x)*j/count,y:p.y+(q.y-p.y)*j/count});
    }
    const hit=(x,y,list,w,h)=>list.some(q=>Math.abs(q.x-x)<w && Math.abs(q.y-y)<h);
    const clear=(x,y)=>x>radius+2 && x<width-(compact?65:70) && y>=radius+2 && y<base-radius-1 && (compact || x>width*.56 || y>caption+radius+8);
    for (const p of points) {
      let cost=Infinity,site;
      for (const distance of [radius+12,radius+19,radius+28,radius+40,radius+54]) {
        for(let i=0;i<24;i++) {
          const a=i*Math.PI/12,x=p.x+distance*Math.sin(a),y=p.y-distance*Math.cos(a);
          let score=distance+3*(1-Math.cos(a));
          if (!clear(x,y)) score+=300;
          if (hit(x,y,points,radius+7,radius+7)) score+=250;
          if (hit(x,y,sites,2*radius+3,2*radius+2)) score+=200;
          if (hit(x,y,samples,radius+4,radius+3)) score+=60;
          for (const fraction of [.25,.5,.75]) {
            const lx=p.x+(x-p.x)*fraction,ly=p.y+(y-p.y)*fraction;
            if(hit(lx,ly,sites,radius+2,radius+2))score+=70;
            if(hit(lx,ly,points.filter(q=>q!==p),9,9)) score+=40;
          }
          if(score<cost){cost=score;site={x,y};}
        }
      }
      sites.push(site);
    }
    const alt = width - Math.max(compact?25:38,(width-1370)/2);
    const pins = points.map((p,i) => {
      const {s}=p,sign=s.number===current,{x:cx,y:cy}=sites[i];
      const flag=sign&&!compact && clear(cx,cy-26) && !hit(cx+8,cy-29,sites,31,26) && !hit(cx+8,cy-29,samples,16,11);
      const scale=compact?.84:1, shape='M-17 -4 L0 -18 7 -12.5 V-16 H12 V-8.5 L17 -4 V-1 H13 V13 H-13 V-1 H-17Z';
      return `<a class="hut" href="#${operation.id}/${s.number}" data-num="${s.number}" ${sign?'aria-current="step"':''}>
        <g class="projection" fill="none" stroke-width="1.5" stroke-dasharray="4 4">
          <path d="M${p.x} ${base}V${p.y}H${alt-2}" stroke="${ink}"/>
          <path d="M${p.x} ${base}V${p.y}H${alt-2}" stroke="${light}" stroke-dashoffset="4"/>
        </g>
        <path d="M${p.x} ${p.y}L${cx} ${cy}" stroke="${light}" stroke-width="4"/><path d="M${p.x} ${p.y}L${cx} ${cy}" stroke="${ink}" stroke-width="1.5"/>
        <circle cx="${p.x}" cy="${p.y}" r="6" fill="${red}" stroke="${light}" stroke-width="2.3"/><circle cx="${p.x}" cy="${p.y}" r="2.3" fill="${sign?gold:light}"/>
        <g class="marker" transform="translate(${cx} ${cy}) scale(${scale})">
          <rect width="41" height="41" x="-20" y="-21" fill="transparent"/>
          ${flag?`<path d="M-1-16v-20" stroke="${ink}" stroke-width="2.5"/><path d="M-1-37l22 3-5 5 5 4-22-2Z" fill="${gold}" stroke="${ink}" stroke-width="1.7"/>`:''}
          <path d="${shape}" stroke="${light}" stroke-linejoin="round" stroke-width="6"/>
          <path class="hut-face" d="${shape}" stroke="${ink}" fill="${sign?gold:ink}" stroke-linejoin="round" stroke-width="2"/>
          <text x="0" y="9" fill="${sign?ink:light}" text-anchor="middle">${s.number}</text>
        </g></a>`;
    });
    const xTicks=ticks.filter(v=>v>=low && v<=high).map((v,i,a)=>{
      const major = !compact || !i || i===a.length-1 || (Math.log10(v)%1===0 && x(high)-x(v)>46 && x(v)-x(low)>34);
      return `<path d="M${x(v)} ${base}v${major?7:4}" stroke="${light}"/>${major?`<text x="${x(v)}" y="${base+23}" text-anchor="middle">${v.toLocaleString('en-US')}</text>`:''}`;
    });
    const yTicks = Array.from({length:maxLines/5+1},(_,i)=>`<path d="M${alt-1} ${y(i*5)}h${i%2?-4:-8}" stroke="${ink}" stroke-width="1.5"/>${i%2?'':`<text x="${alt+2}" y="${y(i*5)+5}">${i*5}</text>`}`);
    return `<svg class="survey" width="${width}" height="${height}" aria-label="Program size in lines against speed in megabytes per second on a logarithmic scale. Each numbered hut links to a step.">
      <defs><clipPath id="ridge"><path d="${under}"/></clipPath></defs>
      <path d="${under}" fill="${ink}" opacity=".91"/>
      <g clip-path="url(#ridge)" fill="none" stroke="#9fdfc8" opacity=".22">
        ${Array.from({length:36},(_,i)=>`<path transform="translate(${i*5} ${i*7}) scale(${width/1440} ${height/400})" d="M-320 261C61 280 36 399 231 345S485 343 630 329S691 268 806 281S870 317 978 284S962 220 1102 215S1120 182 1179 161S1226 223 1269 180S1358 120 1502 178"/>`).join('')}
      </g>
      <path d="${route}" fill="none" stroke="${light}" stroke-width="8" stroke-linejoin="round"/>
      <path d="${route}" fill="none" stroke="${red}" stroke-width="4" stroke-linejoin="round"/>
      <path d="M0 ${base}H${width}V${height}H0Z" fill="${ink}"/>
      <path d="M${left} ${base}H${right}" stroke="${light}" opacity=".75"/>
      <g fill="${light}">${xTicks.join('')}</g>
      <g class="altimeter" fill="${ink}">
        <rect x="${alt-(compact?19:22)}" y="${top-28}" width="${compact?40:46}" height="${base-top+37}" rx="4" fill="${light}" opacity=".9"/>
        <path d="M${alt-1} ${top}V${base}" stroke="${ink}" stroke-width="1.5"/>
        <text x="${alt}" y="${top-12}" text-anchor="middle">Lines</text>${yTicks.join('')}
      </g>${pins.join('')}</svg>`;
  }
  return {panorama,survey};
})();
