import{mkdirSync as mk,readdirSync as rd,readFileSync as rf,writeFileSync as wf}from'fs';
const{MAKEFUN_INPUT_DIR:I='/input',MAKEFUN_OUTPUT_DIR:O='/output'}=process.env,E=x=>({e:x}),q=v=>v&&v.e,[DV,VL,RF,NM,NA,NU,CI]=['#DIV/0!','#VALUE!','#REF!','#NAME?','#N/A','#NUM!','#CIRC!'].map(E),F=Math.floor,TR=Math.trunc,FI=r=>isFinite(r)?r:NU,nn=v=>typeof v=='number',ss=v=>typeof v=='string',bb=v=>typeof v=='boolean',EP=Date.UTC(1899,11,30);
const TN=x=>{if(q(x))return x;if(nn(x))return x;if(bb(x))return x?1:0;if(x===null)return 0;const m=/^([+-]?(?:\d+(?:\.\d+)?|\.\d+)(?:[eE][+-]?\d+)?)(%)?$/.exec(x.trim());return m?m[2]?+m[1]/100:+m[1]:VL};
const TS=x=>q(x)?x:ss(x)?x:x===null?'':bb(x)?(x?'TRUE':'FALSE'):''+(+x.toPrecision(15));
const TB=x=>{if(q(x))return x;if(bb(x))return x;if(nn(x))return x!==0;if(x===null)return false;return{true:1,false:0}[x.toLowerCase()]??VL};
const TY=x=>x===null?-1:nn(x)?0:ss(x)?1:2;
const CP=(a,b)=>{if(q(a))return a;if(q(b))return b;if(a===null&&b===null)return 0;if(a===null)a=[0,'',false][TY(b)];if(b===null)b=[0,'',false][TY(a)];const x=TY(a),y=TY(b);if(x!==y)return x<y?-1:1;if(x===0)return a<b?-1:a>b?1:0;if(x===1)return(a=a.toLowerCase())<(b=b.toLowerCase())?-1:a>b?1:0;return a===b?0:a?1:-1};
const RX=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?\d+(?::\$?[A-Z]\$?\d+)?)|([\w.]+)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
function PS(s){const T=[],H=[x=>['l',+x],x=>['l',x.slice(1,-1).replaceAll('""','"')],x=>['r',x],x=>['w',x],x=>['o',x]];let m;RX.lastIndex=0;while(m=RX.exec(s)){let g=1;while(m[g]===undefined)g++;T.push(H[g-1](m[g]))}let i=0;const o=e=>T[i]?.[0]=='o'&&T[i][1]==e,j=e=>o(e)&&(i++,1),g=s=>[s.charCodeAt(0)-64,+s.slice(1)],P=()=>{const t=T[i++]||['l',VL];if(t[0]=='l')return t;if(t[0]=='r'){const p=t[1].replaceAll('$','').split(':'),a=g(p[0]),b=p[1]?g(p[1]):a;return['r',a[0],a[1],b[0],b[1]]}if(t[0]=='w'){const w=t[1].toUpperCase();if(o('(')){i++;const a=[];while(!o(')')){a.push(Z());j(',')}j(')');return['f',w,a]}return['l',{TRUE:true,FALSE:false}[w]??NM]}if(t[0]=='o'&&t[1]=='('){const e=Z();j(')');return e}return['l',VL]},W=()=>{let a=o('-')||o('+')?['u',T[i++][1],W()]:P();while(o('%')){i++;a=['p',a]}return a},K=(nx,op)=>()=>{let a=nx();while(T[i]?.[0]=='o'&&op.includes(T[i][1]))a=['b',T[i++][1],a,nx()];return a},Z=K(K(K(K(K(W,'^'),'*/'),'+-'),'&'),'=<><><=>=');return Z()}
function WB(t){const CL=new Map(),OD=[];for(const l of t.split('\n')){if(!l)continue;const[s,w]=l.split('\t'),c=s.charCodeAt(0)-64,r=+s.slice(1),k=r*32+c;if(w[0]=='='){CL.set(k,{a:PS(w.slice(1))});OD.push([s,c,r])}else CL.set(k,{v:w[0]=="'"?w.slice(1):{TRUE:true,FALSE:false}[w]??(w&&+w==w?+w:w)});}
const RW=n=>{const s=new Set(),f=x=>{if(!Array.isArray(x))return;if(x[0]=='r'){for(let r=x[2];r<=x[4];r++)for(let c=x[1];c<=x[3];c++){const k=r*32+c,y=CL.get(k);if(y&&'a'in y)s.add(k)}}else for(const y of x)if(Array.isArray(y))f(y)};f(n);return s};
const DF=(o,k,e)=>{for(const y of RW(CL.get(k).a)){if(y===o)return 1;if(!e.has(y)){e.add(y);if(DF(o,y,e))return 1}}return 0};
const CY=new Set();for(const[k,x]of CL)if('a'in x&&DF(k,k,new Set([k])))CY.add(k);
const GT=(c,r)=>{const k=r*32+c,x=CL.get(k);return!x?null:'v'in x?x.v:CY.has(k)?CI:x.v=EV(x.a)};
const LK=(v,a,b,c,d,t)=>{let f=-1;const w=c-a+1,n=(d-b+1)*w;for(let i=0;i<n;i++){const x=GT(a+i%w,b+(i/w|0));if(x===null||q(x)||TY(x)!==TY(v))continue;const z=CP(x,v);if(t===0){if(z===0)return i}else if(t>0?z>0:z<0)break;else f=i}return f};
const TH=v=>{if(q(v))throw v;return v};
const GV=a=>{const v=EV(a[0]);if(q(v))throw v;return v??NA};
const RR=t=>{if(t[0]!='r')throw VL;return t};
const CO=n=>{if(n[0]!='r')return null;const o=[];for(let r=n[2];r<=n[4];r++)for(let c=n[1];c<=n[3];c++)o.push(GT(c,r));return o};
const NO=a=>{const s=[];for(const n of a){const cs=CO(n);if(cs){for(const v of cs){if(q(v))return v;nn(v)&&s.push(v)}}else s.push(TH(TN(EV(n))))}return s};
const SM=a=>{const s=NO(a);if(q(s))return s;return[FI(s.reduce((p,x)=>p+x,0)),s.length]};
function EV(n){try{return ev2(n)}catch(e){if(e&&e.e)return e;throw e}}
function ev2(n){if(!n)return VL;const k=n[0];if(k=='l')return n[1];if(k=='r')return n[1]==n[3]&&n[2]==n[4]?GT(n[1],n[2]):VL;if(k=='u'){const v=EV(n[2]);if(n[1]=='+')return v;return-TH(TN(v))}if(k=='p')return TH(TN(EV(n[1])))/100;if(k=='b'){const o=n[1];if(o=='&'){const a=TH(TS(EV(n[2]))),b=TH(TS(EV(n[3])));return a+b}if(o>='<'&&o<'^'){const c=CP(EV(n[2]),EV(n[3]));if(q(c))return c;return o=='='?c===0:o=='<>'?c!==0:o=='<'?c<0:o=='>'?c>0:o=='<='?c<=0:c>=0}const a=TH(TN(EV(n[2]))),b=TH(TN(EV(n[3])));if(o=='/')return b===0?DV:FI(a/b);if(o!='^')return FI({'+':a+b,'-':a-b,'*':a*b}[o]);if(a===0)return b===0?NU:b<0?DV:0;return FI(a**b)}return CA(n[1],n[2])}
function CA(w,a){switch(w){
case 'SUM':{const s=SM(a);return q(s)?s:s[0]}
case 'AVERAGE':{const s=SM(a);if(q(s))return s;if(!s[1])return DV;return q(s[0])?s[0]:s[0]/s[1]}
case 'MIN':case 'MAX':{const s=NO(a);if(q(s))return s;return s.length?Math[w.toLowerCase()](...s):0}
case 'COUNT':{let c=0;for(const n of a){const s=CO(n);if(s){for(const v of s)if(nn(v))c++}else{const v=EV(n);if(!q(v)&&(nn(v)||bb(v)||ss(v)&&!q(TN(v))))c++}}return c}
case 'IF':{const c=TH(TB(EV(a[0])));return c?EV(a[1]):a.length>2?EV(a[2]):false}
case 'VLOOKUP':{const v=GV(a),t=RR(a[1]),ci=TR(TH(TN(EV(a[2]))));let ap=true;if(a.length>3)ap=TH(TB(EV(a[3])));if(ci<1)throw VL;if(ci>t[3]-t[1]+1)throw RF;const k=LK(v,t[1],t[2],t[1],t[4],ap?1:0);return k<0?NA:GT(t[1]+ci-1,t[2]+k)}
case 'INDEX':{const t=RR(a[0]),h=t[4]-t[2]+1,wd=t[3]-t[1]+1;let r,c;if(a.length==2){const xi=TR(TH(TN(EV(a[1]))));if(h==1&&wd>1){r=1;c=xi}else{r=xi;c=1}}else{r=TR(TH(TN(EV(a[1]))));c=TR(TH(TN(EV(a[2]))))}if(r<1||c<1)throw VL;if(r>h||c>wd)throw RF;return GT(t[1]+c-1,t[2]+r-1)}
case 'MATCH':{const v=GV(a),t=RR(a[1]);let ty=1;if(a.length>2)ty=Math.sign(TR(TH(TN(EV(a[2])))));const h=t[4]-t[2]+1,wd=t[3]-t[1]+1;if(h>1&&wd>1)return NA;const k=LK(v,t[1],t[2],t[3],t[4],ty);return k<0?NA:k+1}
case 'CONCAT':{let s='';for(const n of a){const cs=CO(n);if(cs){for(const v of cs)s+=TH(TS(v))}else s+=TH(TS(EV(n)))}return s}
case 'LEFT':case 'RIGHT':{const t=TH(TS(EV(a[0])));let m=1;if(a.length>1)m=TR(TH(TN(EV(a[1]))));if(m<0)throw VL;return w=='LEFT'?t.slice(0,m):m?t.slice(-m):''}
case 'LEN':{const t=TH(TS(EV(a[0])));return t.length}
case 'DATE':{const yi=TR(TH(TN(EV(a[0])))),mi=TR(TH(TN(EV(a[1])))),di=TR(TH(TN(EV(a[2]))));if(yi<1900||yi>9999)return NU;const tot=yi*12+mi-1,yy=F(tot/12),mm=tot-yy*12+1,d=new Date(0);d.setUTCFullYear(yy,mm-1,1);const s=(d.getTime()+(di-1)*864e5-EP)/864e5;return s>=61&&s<=2958465?s:NU}
case 'YEAR':case 'MONTH':case 'DAY':{const s=F(TH(TN(EV(a[0]))));if(s<61||s>2958465)return NU;const d=new Date(EP+s*864e5);return w=='YEAR'?d.getUTCFullYear():w=='MONTH'?d.getUTCMonth()+1:d.getUTCDate()}
default:return NM}}
const FM=v=>v===null?'0':q(v)?v.e:ss(v)?JSON.stringify(v):bb(v)?(v?'TRUE':'FALSE'):''+v;
return OD.map(([s,c,r])=>`${s}\t${FM(GT(c,r))}\n`).join('')}
for(const id of rd(I).sort()){const o=O+'/'+id;mk(o,{recursive:true});wf(o+'/values.txt',WB(rf(I+'/'+id+'/workbook.txt','utf8')))}
