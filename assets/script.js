const PAGES=[['dash','Dashboard'],['data','Data Editor'],['desc','Statistik Deskriptif'],['freq','Distribusi Frekuensi'],['valid','Uji Validitas'],['rel','Uji Reliabilitas'],['norm','Uji Normalitas',1],['homo','Uji Homogenitas',1],['hypo','Uji Hipotesis',1],['corr','Analisis Korelasi'],['reg','Analisis Regresi',1],['nonp','Uji Nonparametrik',1],['guide','Panduan Statistik'],['hist','Riwayat Analisis']];
const IC={dash:'layout-dashboard',data:'table',desc:'sigma',freq:'chart-column',valid:'circle-check',rel:'shield-check',norm:'chart-spline',homo:'equal',hypo:'flask-conical',corr:'chart-scatter',reg:'trending-up',nonp:'shuffle',guide:'book-open',hist:'history'};
const $=s=>document.querySelector(s),esc=s=>String(s??'').replace(/[&<>"']/g,c=>'&#'+c.charCodeAt(0)+';');
const mkVar=n=>({name:n,type:'Numerik',label:'',dec:2,values:'',missing:'',measure:'Scale'});
const blank=()=>({vars:[1,2,3,4].map(i=>mkVar('VAR'+i)),rows:Array.from({length:10},()=>Array(4).fill(''))});
let S={...blank(),history:[]},page='dash',view='data',undo=[],redo=[],result=null,dl=null,db=null,q='';

const save=()=>{try{db&&db.transaction('s','readwrite').objectStore('s').put(S,'state')}catch(e){}};
const snap=()=>{redo=[];undo.push(JSON.stringify([S.vars,S.rows]));if(undo.length>30)undo.shift()};
/* --- mesin statistik --- */
const sum=a=>a.reduce((x,y)=>x+y,0),mean=a=>sum(a)/a.length;
const vari=(a,p)=>{const m=mean(a);return sum(a.map(x=>(x-m)**2))/(a.length-(p?0:1))};
const pct=(s,p)=>{const h=Math.max(0,Math.min(s.length-1,(s.length+1)*p-1)),l=Math.floor(h);return s[l]+(h-l)*((s[l+1]??s[l])-s[l])};
function lg(x){const c=[76.18009172947146,-86.50532032941677,24.01409824083091,-1.231739572450155,.001208650973866179,-.000005395239384953];let y=x,t=x+5.5;t-=(x+.5)*Math.log(t);let s=1.000000000190015;for(const k of c)s+=k/++y;return -t+Math.log(2.5066282746310005*s/x)}
function cf(a,b,x){const f=v=>Math.abs(v)<1e-30?1e-30:v;let c=1,d=1/f(1-(a+b)*x/(a+1)),h=d;for(let m=1;m<=200;m++){for(const n of[m*(b-m)*x/((a+2*m-1)*(a+2*m)),-(a+m)*(a+b+m)*x/((a+2*m)*(a+2*m+1))]){d=1/f(1+n*d);c=f(1+n/c);h*=d*c}}return h}
const ib=(x,a,b)=>{if(x<=0)return 0;if(x>=1)return 1;const t=Math.exp(lg(a+b)-lg(a)-lg(b)+a*Math.log(x)+b*Math.log(1-x));return x<(a+1)/(a+b+2)?t*cf(a,b,x)/a:1-t*cf(b,a,1-x)/b};
const pr=(r,n)=>Math.abs(r)>=1-1e-12?0:ib(1-r*r,(n-2)/2,.5);
function rcrit(n,al){let l=0,h=1;for(let i=0;i<60;i++){const m=(l+h)/2;pr(m,n)>al?l=m:h=m}return l}
function pearson(x,y){const a=mean(x),b=mean(y),d=Math.sqrt(sum(x.map(v=>(v-a)**2))*sum(y.map(v=>(v-b)**2)));return d?sum(x.map((v,i)=>(v-a)*(y[i]-b)))/d:NaN}
const rank=a=>a.map(v=>a.filter(u=>u<v).length+(a.filter(u=>u===v).length+1)/2);
/* --- data --- */
const miss=(v,j)=>{v=String(v??'').trim();return v===''||S.vars[j].missing.split(';').map(s=>s.trim()).includes(v)};
const num=(v,j)=>{if(miss(v,j))return null;const n=Number(String(v).trim().replace(',','.'));if(!isFinite(n))throw Error(`Nilai "${v}" pada ${S.vars[j].name} bukan angka.`);return n};
const col=j=>S.rows.map(r=>num(r[j],j)).filter(v=>v!==null);
const listwise=js=>S.rows.map(r=>js.map(j=>num(r[j],j))).filter(r=>!r.includes(null));
const f=(v,d=3)=>isFinite(v)?(+v).toFixed(d):'–',fp=p=>p<.001?'< 0.001':f(p);

function describe(values){const a=[...values].sort((x,y)=>x-y),n=a.length;if(!n)return null;const c=new Map;a.forEach(x=>c.set(x,(c.get(x)||0)+1));const mx=Math.max(...c.values()),sv=n>1?vari(a):NaN,pv=vari(a,1);
 return{n,sum:sum(a),mean:mean(a),median:pct(a,.5),mode:mx>1?[...c].filter(e=>e[1]===mx).map(e=>e[0]):[],min:a[0],max:a[n-1],range:a[n-1]-a[0],varS:sv,sdS:Math.sqrt(sv),varP:pv,sdP:Math.sqrt(pv),se:Math.sqrt(sv/n),q1:pct(a,.25),q3:pct(a,.75),sorted:a}}
function descTable(js,pc){if(!(pc>0&&pc<100))throw Error('Persentil harus di antara 0 dan 100.');const head=['Variabel','N','Hilang','Sum','Mean','Median','Mode','Minimum','Maximum','Range','Variance (sampel)','Std. Dev (sampel)','Variance (populasi)','Std. Dev (populasi)','Std. Error','Q1','Q3','P'+pc],body=[],errs=[];
 for(const j of js){const v=S.vars[j];try{if(v.type==='Teks'){const a=S.rows.filter(r=>!miss(r[j],j)).map(r=>String(r[j]).trim()),c={};a.forEach(x=>c[x]=(c[x]||0)+1);const mx=Math.max(...Object.values(c));body.push([v.name,a.length,S.rows.length-a.length,'–','–','–',mx>1?Object.keys(c).filter(k=>c[k]===mx).join(', '):'tidak ada',...Array(11).fill('–')]);continue}
   const d=describe(col(j));if(!d){errs.push(v.name+' belum berisi data.');continue}const g=x=>f(x,Math.min(10,Math.max(0,parseInt(v.dec)||0)));
   body.push([v.name,d.n,S.rows.length-d.n,g(d.sum),g(d.mean),g(d.median),d.mode.length?d.mode.join(', '):'tidak ada',d.min,d.max,g(d.range),g(d.varS),g(d.sdS),g(d.varP),g(d.sdP),g(d.se),g(d.q1),g(d.q3),g(pct(d.sorted,pc/100))])}catch(e){errs.push(e.message)}}
 return{head,body,errs}}
const filledCols=()=>S.vars.map((v,j)=>j).filter(j=>S.rows.some(r=>!miss(r[j],j)));
function live(){const el=$('#live');if(!el)return;try{let js,pc=90;if(page==='desc'){js=[...document.querySelectorAll('.v:checked')].map(e=>+e.value);pc=+$('#pc').value}else js=filledCols();
 if(!js.length){el.innerHTML='<div class="c">Isi data atau pilih variabel untuk melihat statistik.</div>';return}const t=descTable(js,pc);el.innerHTML=(t.body.length?table(t.head,t.body):'')+t.errs.map(x=>`<div class="c" role="alert">${esc(x)}</div>`).join('')}catch(e){el.innerHTML=`<div class="c" role="alert">${esc(e.message)}</div>`}}
function run(){
 const js=[...document.querySelectorAll('.v:checked')].map(e=>+e.value),al=+($('#al')?.value||.05);
 try{
  if(!js.length)throw Error('Pilih variabel terlebih dahulu.');
  let head,body,text,note='';
  if(page==='desc'){const t=descTable(js,+$('#pc').value);if(!t.body.length)throw Error(t.errs.join(' '));head=t.head;body=t.body;
   text=['Statistik deskriptif menggambarkan data dan tidak menguji hipotesis.',...t.errs].join(' ');note='Varians sampel dibagi n−1, populasi dibagi n. SE = SD/√n. Kuartil dan persentil memakai posisi (n+1)p.';
  }else if(page==='freq'){
   head=['Variabel','Nilai','Frekuensi','Persen valid','Kumulatif','Persen kumulatif','Grafik'];body=[];
   for(const j of js){const a=S.rows.filter(r=>!miss(r[j],j)).map(r=>String(r[j]).trim());if(!a.length)throw Error(S.vars[j].name+' kosong.');const c=new Map;a.forEach(x=>c.set(x,(c.get(x)||0)+1));const lab=Object.fromEntries(S.vars[j].values.split(';').map(s=>s.split('=').map(t=>t.trim())));let k=0;
    [...c].sort((x,y)=>x[0].localeCompare(y[0],'id',{numeric:true})).forEach(([v,n])=>{k+=n;body.push([S.vars[j].name,lab[v]?`${v} (${lab[v]})`:v,n,f(n/a.length*100,1),k,f(k/a.length*100,1),'█'.repeat(Math.max(1,Math.round(n/a.length*25)))])})}
   text='Persentase dihitung dari data valid (nilai hilang tidak disertakan).';
  }else if(page==='corr'){
   if(js.length<2)throw Error('Pilih minimal 2 variabel.');const sp=$('#me').value==='Spearman';
   head=['Pasangan','n','r','p (2 sisi)','Arah','Kekuatan','Keputusan'];body=[];const t=[];
   js.forEach((a,i)=>js.slice(i+1).forEach(b=>{const d=listwise([a,b]),n=d.length;if(n<3)throw Error('Minimal 3 pasangan data.');let x=d.map(r=>r[0]),y=d.map(r=>r[1]);if(sp){x=rank(x);y=rank(y)}const r=pearson(x,y);if(isNaN(r))throw Error('Variabel konstan (varians nol).');const p=pr(r,n),m=Math.abs(r),k=m<.2?'sangat lemah':m<.4?'lemah':m<.6?'sedang':m<.8?'kuat':'sangat kuat',ar=r>0?'positif':r<0?'negatif':'tidak ada',pair=S.vars[a].name+' – '+S.vars[b].name;
    body.push([pair,n,f(r),fp(p),ar,k,p<al?'Tolak H0':'Gagal tolak H0']);t.push(`${pair}: p ${p<al?'<':'≥'} ${al}, sehingga ${p<al?'terdapat':'tidak terdapat cukup bukti adanya'} hubungan yang signifikan (arah ${ar}, ${k}).`)}));
   text=t.join(' ')+' Korelasi tidak membuktikan sebab-akibat.';note=`H0: ρ = 0; H1: ρ ≠ 0. ${sp?'Spearman = korelasi Pearson pada peringkat; p-value memakai pendekatan t (kurang akurat untuk n kecil).':'r = Σ(x−x̄)(y−ȳ)/√(Σ(x−x̄)²Σ(y−ȳ)²); t = r√(n−2)/√(1−r²), df = n−2.'} Kategori kekuatan adalah pedoman umum.`;
  }else{
   if(js.length<2)throw Error('Pilih minimal 2 butir.');let d=listwise(js);const n=d.length,k=js.length;if(n<3)throw Error('Minimal 3 responden lengkap.');
   const rv=[...document.querySelectorAll('.rv:checked')].map(e=>+e.value);
   if(rv.length){const lo=+$('#lo').value,hi=+$('#hi').value;if(!(hi>lo))throw Error('Skala maksimum harus lebih besar dari minimum.');d=d.map(r=>r.map((x,i)=>rv.includes(js[i])?lo+hi-x:x))}
   const c=i=>d.map(r=>r[i]),tot=d.map(sum);
   if(page==='valid'){const rc=rcrit(n,al);head=['Butir','r hitung','r tabel','df','p','Keterangan'];
    body=js.map((j,i)=>{const r=pearson(c(i),tot);if(isNaN(r))throw Error('Butir atau skor total konstan.');const p=pr(r,n);return[S.vars[j].name,f(r),f(rc),n-2,fp(p),r>0&&p<al?'Valid':'Tidak valid']});
    text=`${body.filter(r=>r[5]==='Valid').length} dari ${k} butir valid (n = ${n}, α = ${al}). Butir valid jika r positif dan p < α.`;note='Korelasi Pearson antara skor butir dan skor total (total mencakup butir itu sendiri, seperti prosedur umum di SPSS). Uji dua sisi.';
   }else{const al_=ix=>{const t=d.map(r=>sum(ix.map(i=>r[i]))),vt=vari(t);return vt?ix.length/(ix.length-1)*(1-sum(ix.map(i=>vari(c(i))))/vt):NaN};
    const all=[...js.keys()],A=al_(all);if(isNaN(A))throw Error('Varians skor total nol.');head=['Butir','Mean','SD','r butir-total terkoreksi','Alpha jika butir dihapus'];
    body=js.map((j,i)=>{const rest=d.map((r,x)=>tot[x]-r[i]);return[S.vars[j].name,f(mean(c(i))),f(Math.sqrt(vari(c(i)))),f(pearson(c(i),rest)),k>2?f(al_(all.filter(x=>x!==i))):'–']});
    text=`Cronbach's Alpha = ${f(A)} dari ${k} butir dan ${n} kasus valid. ${A>=.7?'Memenuhi':'Belum memenuhi'} batas 0,70 yang lazim dipakai (batas ini konvensi, bukan aturan mutlak).`;note='α = k/(k−1) × (1 − Σs²butir / s²total). Butir negatif dibalik: min + maks − x.';}
  }
  result={title:PAGES.find(x=>x[0]===page)[1],head,body,text,note,info:`${S.rows.length} baris · ${js.map(j=>S.vars[j].name).join(', ')}`,time:new Date().toLocaleString('id-ID')};
  S.history.unshift(result);S.history=S.history.slice(0,30);save();$('#out').innerHTML=show(result);
 }catch(e){result=null;$('#out').innerHTML=`<div class="c" role="alert">${esc(e.message)}</div>`}
}
const table=(h,b)=>`<div class="w"><table><tr>${h.map(x=>`<th>${esc(x)}</th>`).join('')}</tr>${b.map(r=>`<tr>${r.map(x=>`<td>${esc(x)}</td>`).join('')}</tr>`).join('')}</table></div>`;
const show=r=>`<div class="c"><h3 style="margin:0">${esc(r.title)}</h3><small>${esc(r.info)} · ${esc(r.time)}</small>${table(r.head,r.body)}<h3>Interpretasi</h3><p>${esc(r.text)}</p><p class="m">${esc(r.note)}</p><div class="bar"><button data-a="copy">Salin hasil</button>${dl?'<button data-a="rx">Unduh Excel</button><button data-a="rc">Unduh CSV</button>':''}</div></div>`;

const aoa=()=>[S.vars.map(v=>v.name),...S.rows];
async function out(name,rows,type){const wb=XLSX.utils.book_new();XLSX.utils.book_append_sheet(wb,XLSX.utils.aoa_to_sheet(rows),'Hasil');if(name.startsWith('statisia-hasil'))XLSX.utils.book_append_sheet(wb,XLSX.utils.aoa_to_sheet(aoa()),'Data');
 const data=type==='csv'?new Blob(['\ufeff'+XLSX.utils.sheet_to_csv(wb.Sheets.Hasil)],{type:'text/csv'}):new Blob([XLSX.write(wb,{type:'array',bookType:'xlsx'})]);try{await dl.save({filename:name+'.'+type,data})}catch(e){}}
let book=null;
function load(name){const a=XLSX.utils.sheet_to_json(book.Sheets[name],{header:1,defval:'',raw:true});const note=$('#msg');if(a.length<2){note.textContent='Sheet kosong: butuh baris judul dan minimal satu baris data.';return}
 const w=Math.max(...a.map(r=>r.length));note.innerHTML=`<div class="c">Pratinjau (baris pertama = nama variabel), ${a.length-1} baris${table(Array.from({length:w},(_,j)=>a[0][j]||'VAR'+(j+1)),a.slice(1,6))}<button class="p" data-a="use">Pakai data ini</button></div>`;book.pending={w,a}}
function use(){snap();const{w,a}=book.pending,rows=a.slice(1).map(r=>Array.from({length:w},(_,j)=>String(r[j]??'')));S.rows=rows;S.vars=Array.from({length:w},(_,j)=>{const v=mkVar(String(a[0][j]||'VAR'+(j+1)));if(rows.some(r=>r[j]!==''&&isNaN(Number(r[j].replace(',','.'))))){v.type='Teks';v.measure='Nominal'}return v});save();render()}

const alertMsg=m=>{const el=$('#msg');if(el)el.innerHTML=`<div class="c" role="alert">${esc(m)}</div>`};
const picks=c=>S.vars.map((v,j)=>`<label class="k"><input type="checkbox" class="${c}" value="${j}"> ${esc(v.name)}</label>`).join('');
const GUIDE=[['Deskriptif','Meringkas pemusatan dan sebaran data. Contoh: 2, 4, 6 → mean 4, SD sampel 2. Kesalahan umum: merata-ratakan data nominal.'],['Frekuensi','Menghitung kemunculan tiap nilai. Persen = f/n × 100. Cocok untuk data nominal dan ordinal.'],['Validitas','Menguji apakah skor butir sejalan dengan skor total. Valid jika r positif dan signifikan. Asumsi: data minimal interval (skala Likert sering diperlakukan demikian).'],['Reliabilitas','Konsistensi internal butir, Cronbach’s Alpha. Balik dulu butir negatif. Alpha tinggi tidak membuktikan instrumen valid.'],['Pearson','Hubungan linear dua variabel skala; perhatikan pencilan. r berkisar −1 sampai 1.'],['Spearman','Hubungan monoton berdasarkan peringkat; untuk data ordinal atau tidak normal.']];
function render(){
 $('#nav').innerHTML='<b>STATISIA Student</b>'+PAGES.map(([k,n])=>`<a href="#${k}" class="${k===page?'on':''}"><i data-lucide="${IC[k]}"></i>${n}</a>`).join('');
 const P=PAGES.find(x=>x[0]===page),filled=S.rows.filter(r=>r.some(x=>x!=='')).length;let h=`<h1>${P[1]}</h1>`;
 if(P[2])h+='<div class="c">Segera hadir. Modul ini belum menghitung apa pun.</div>';
 else if(page==='dash'){const link=k=>{const p=PAGES.find(x=>x[0]===k);return`<a href="#${k}"><i data-lucide="${IC[k]}"></i>${p[1]}</a>`};
  h=`<div class="c hero"><div><h1>STATISIA Student</h1><p class="m">Analisis Statistik Menjadi Lebih Mudah. Selamat datang, mulai dari data penelitian Anda.</p></div><button class="p" data-a="new">Mulai analisis baru</button></div>
  <h3>Dataset tersimpan</h3><div class="c">${filled?`${filled} baris terisi, ${S.vars.length} variabel: ${esc(S.vars.map(v=>v.name).join(', '))}<div class="bar"><a href="#data">Buka di Data Editor</a></div>`:'Belum ada data. Ketik manual atau impor CSV/Excel di Data Editor.'}</div>
  <h3>Metode populer</h3><div class="g">${['desc','freq','valid','rel','corr'].map(link).join('')}</div>
  <h3>Kategori metode</h3><div class="g">${[['Deskripsi data','desc, freq'],['Instrumen kuesioner','valid, rel'],['Hubungan variabel','corr, reg'],['Uji beda dan asumsi','norm, homo, hypo, nonp']].map(([n,k])=>`<div class="c"><b>${n}</b><br>${k.split(', ').map(x=>`<a href="#${x}" style="color:inherit">${PAGES.find(p=>p[0]===x)[1]}</a>`).join('<br>')}</div>`).join('')}</div>
  <h3>Riwayat analisis</h3><div class="c">${S.history.slice(0,3).map(r=>esc(r.title+' – '+r.time)).join('<br>')||'Belum ada analisis.'}</div>
  <h3>Tips</h3><p class="m">Gunakan median bila ada nilai ekstrem. Periksa nilai hilang sebelum menganalisis.</p><p class="m">Privasi: data hanya disimpan di browser ini dan bisa hilang jika penyimpanan browser dibersihkan.</p>`}
 else if(page==='data'){h+=`<div class="bar"><button data-a="tab" data-v="data" class="${view==='data'?'p':''}">Data View</button><button data-a="tab" data-v="var" class="${view==='var'?'p':''}">Variable View</button></div><div class="bar"><button data-a="ar">Tambah baris</button><button data-a="ac">Tambah kolom</button><button data-a="undo">Urungkan</button><button data-a="redo">Ulangi</button><button data-a="clear">Kosongkan dataset</button>${dl?'<button data-a="ex">Ekspor XLSX</button><button data-a="ec">Ekspor CSV</button>':''}<label>Impor CSV/XLSX <input type="file" id="file" accept=".csv,.xlsx"></label></div><div id="msg"></div>`;
  if(view==='data')h+=`<div class="bar"><input id="q" placeholder="Cari data" value="${esc(q)}"></div><p class="m">Salin sel dari Excel lalu tempel di sel awal.</p><div class="w"><table><tr><th>#</th>${S.vars.map((v,j)=>`<th>${esc(v.name)} <button data-a="dc" data-v="${j}" aria-label="Hapus kolom">×</button></th>`).join('')}</tr>${S.rows.map((r,i)=>`<tr data-row="${i}" ${q&&!r.join(' ').toLowerCase().includes(q.toLowerCase())?'hidden':''}><td>${i+1} <button data-a="dr" data-v="${i}" aria-label="Hapus baris">×</button></td>${r.map((x,j)=>`<td><input data-r="${i}" data-c="${j}" value="${esc(x)}"></td>`).join('')}</tr>`).join('')}</table></div><h3>Statistik deskriptif (otomatis)</h3><div id="live"></div>`;
  else{const K={name:'Nama',type:'Tipe',label:'Label',dec:'Desimal',values:'Label nilai (1=Ya;2=Tidak)',missing:'Nilai hilang (pisah ;)',measure:'Pengukuran'},O={type:['Numerik','Teks'],measure:['Nominal','Ordinal','Scale']};
   h+=`<div class="w"><table><tr>${Object.values(K).map(x=>`<th>${x}</th>`).join('')}</tr>${S.vars.map((v,j)=>`<tr>${Object.keys(K).map(k=>`<td>${O[k]?`<select data-j="${j}" data-k="${k}">${O[k].map(o=>`<option ${o===v[k]?'selected':''}>${o}</option>`).join('')}</select>`:`<input data-j="${j}" data-k="${k}" value="${esc(v[k])}">`}</td>`).join('')}</tr>`).join('')}</table></div>`}}
 else if(page==='guide')h+=GUIDE.map(g=>`<div class="c"><b>${g[0]}</b><br>${g[1]}</div>`).join('');
 else if(page==='hist')h+=S.history.length?'<button data-a="ch">Hapus riwayat</button>'+S.history.map(r=>`<details class="c"><summary>${esc(r.title+' – '+r.time)}</summary>${table(r.head,r.body)}<p>${esc(r.text)}</p></details>`).join(''):'<div class="c">Belum ada analisis.</div>';
 else{const item=page==='valid'||page==='rel';h+=`<div class="c"><b>Pilih variabel</b><br>${picks('v')}<div class="bar">${page==='desc'?'<label>Persentil <input id="pc" type="number" value="90"></label>':''}${page==='corr'?'<select id="me"><option>Pearson</option><option>Spearman</option></select>':''}${page==='corr'||page==='valid'?'<label>α <select id="al"><option>0.05</option><option>0.01</option><option>0.10</option></select></label>':''}</div>${item?`<details><summary>Butir pernyataan negatif (dibalik)</summary>${picks('rv')}<br>Skala <input id="lo" type="number" value="1"> sampai <input id="hi" type="number" value="5"></details>`:''}<button class="p" data-a="run">${page==='desc'?'Simpan ke riwayat':'Jalankan analisis'}</button></div>${page==='desc'?'<div id="live"></div>':''}<div id="out"></div>`}
 $('#app').innerHTML=h;
 if(page==='desc'){const ok=filledCols();document.querySelectorAll('.v').forEach(c=>c.checked=ok.includes(+c.value))}
 live();window.lucide?.createIcons()}
document.addEventListener('click',e=>{const b=e.target.closest('[data-a]');if(!b)return;const a=b.dataset.a,v=b.dataset.v;
 if(a==='run')return run();if(a==='new'){if(S.rows.some(r=>r.some(x=>x!==''))){snap();Object.assign(S,blank());save()}location.hash='data';return}if(a==='use')return use();
 if(a==='copy'){navigator.clipboard?.writeText([result.head,...result.body].map(r=>r.join('\t')).join('\n')+'\n'+result.text).then(()=>b.textContent='Tersalin').catch(()=>b.textContent='Gagal menyalin');return}
 if(a==='rx'||a==='rc')return out('statisia-hasil',[result.head,...result.body,[],[result.text]],a==='rx'?'xlsx':'csv');
 if(a==='ex'||a==='ec')return out('statisia-data',aoa(),a==='ex'?'xlsx':'csv');
 if(a==='tab')view=v;else if(a==='ch')S.history=[];else if(a==='undo'||a==='redo'){const u=(a==='undo'?undo:redo).pop();if(!u)return;(a==='undo'?redo:undo).push(JSON.stringify([S.vars,S.rows]));[S.vars,S.rows]=JSON.parse(u)}else{snap();
  if(a==='ar')S.rows.push(S.vars.map(()=>''));if(a==='ac'){let i=S.vars.length+1;while(S.vars.some(x=>x.name==='VAR'+i))i++;S.vars.push(mkVar('VAR'+i));S.rows.forEach(r=>r.push(''))}
  if(a==='dr')S.rows.splice(+v,1);if(a==='dc'&&S.vars.length===1)return alertMsg('Dataset harus punya minimal satu kolom.');if(a==='dc'){S.vars.splice(+v,1);S.rows.forEach(r=>r.splice(+v,1))}if(a==='clear')Object.assign(S,blank())}
 save();render()});
document.addEventListener('change',e=>{const t=e.target,d=t.dataset;
 if(t.id==='file'){const file=t.files[0];if(!file)return;const csv=/\.csv$/i.test(file.name);(csv?file.text():file.arrayBuffer()).then(x=>{book=XLSX.read(x,{type:csv?'string':'array',raw:csv});load(book.SheetNames[0]);if(book.SheetNames.length>1)$('#msg').insertAdjacentHTML('afterbegin',`<select id="sheet">${book.SheetNames.map(n=>`<option>${esc(n)}</option>`).join('')}</select>`)}).catch(()=>$('#msg').textContent='File tidak bisa dibaca.')}
 else if(t.id==='sheet'){const n=t.value,sel=t.outerHTML;load(n);$('#msg').insertAdjacentHTML('afterbegin',sel);$('#sheet').value=n}
 else if(t.matches('.v,#pc')&&page==='desc')live();
 else if(d.r){snap();S.rows[d.r][d.c]=t.value;save();live()}
 else if(d.k){if(d.k==='name'&&(!t.value.trim()||S.vars.some((v,i)=>i!=d.j&&v.name===t.value.trim()))){t.value=S.vars[d.j].name;return}snap();S.vars[d.j][d.k]=t.value;save()}});
document.addEventListener('input',e=>{if(e.target.id!=='q')return;q=e.target.value;document.querySelectorAll('[data-row]').forEach(tr=>tr.hidden=!S.rows[tr.dataset.row].join(' ').toLowerCase().includes(q.toLowerCase()))});
document.addEventListener('paste',e=>{const d=e.target.dataset;if(!d||d.r===undefined)return;const txt=e.clipboardData.getData('text');if(!/[\t\n]/.test(txt))return;e.preventDefault();snap();
 txt.replace(/\r/g,'').replace(/\n$/,'').split('\n').forEach((line,i)=>line.split('\t').forEach((v,k)=>{const r=+d.r+i,c=+d.c+k;while(c>=S.vars.length){S.vars.push(mkVar('VAR'+(S.vars.length+1)));S.rows.forEach(x=>x.push(''))}while(r>=S.rows.length)S.rows.push(S.vars.map(()=>''));S.rows[r][c]=v}));save();render()});
const route=()=>{const h=location.hash.slice(1);page=PAGES.some(p=>p[0]===h)?h:'dash';result=null;render()};
addEventListener('hashchange',route);route();
try{const o=indexedDB.open('statisia',1);o.onupgradeneeded=()=>o.result.createObjectStore('s');o.onsuccess=()=>{db=o.result;const g=db.transaction('s').objectStore('s').get('state');g.onsuccess=()=>{if(g.result){S=g.result;render()}}}}catch(e){}
window.claude?.use('downloads').then(d=>{if(d){dl=d;if(page==='data')render()}});

/* unduhan untuk versi lokal */
if(!window.claude){dl={save:async({filename,data})=>{const a=document.createElement('a');a.href=URL.createObjectURL(data);a.download=filename;a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1000)}};render()}
