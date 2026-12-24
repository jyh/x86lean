/* Row 504 (a), D742: the statement about SoftFloat.roundPack that the rows of rule STICKY want, and those rows themselves, at every small format. No Lean, no proof.
   clang -O2 -o sticky lab/sticky.c;  ./sticky lemma EW (0..6: the statement, its condition both ways, fractions 0 to 5 bits);  ./sticky rows LIM2 LIM3 K (K = 0..22, one moved number; formats up to LIM2 bits, LIM3 for ffma)
   A mirror of X86/SoftFloat.lean's finite, non-zero paths at e17bac80, each moved number a parameter; exhaustive over small formats. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u; typedef __int128 s;
static int EW,MW; static long B;               // the format, its bias
enum {CLAMP,HALF0,DIVA,DIVB,ADDK,ADDY1,ADDY2,FK1,FB1,FA,FK2,FA2,CVZ,ISQ,N};
static const char*nm[N]={"2109 shiftOut clamp","2113 shiftOut (0,0,h)","2041 fdiv A*mw","2043 fdiv +B","2207 faddsub K","2211 faddsub y","2215 faddsub x","4823 ffma +4","4827 ffma b","4831 ffma A*mw","4833 ffma +5","4835 ffma a","2441 cvtToInt 0","2609 isqrtGo 1<<<k"};
static const int def[N]={2,0,2,4,3,1,1,4,1,2,5,1,0,1}; static int P[N];
static int lg(u m){int r=0; while(m>>=1) r++; return r;}
typedef struct{u q,r,h;} T3;
static T3 so(u m,long sh){T3 t; if(sh<=0){t.q=m<<(-sh);t.r=0;t.h=P[HALF0];return t;} long c=lg(m)+P[CLAMP]; long k=sh<c?sh:c; t.q=m>>k; t.r=m&((((u)1)<<k)-1); t.h=((u)1)<<(k-1); return t;}
static int up(int rc,int neg,u q,u r,u h){ if(!r) return 0; if(rc==0) return r>h||(r==h&&(q&1)); if(rc==1) return neg; if(rc==2) return !neg; return 0;}
typedef struct{unsigned long long v; unsigned f;} R;
static R rp(int rc,int neg,u m,long e){
  long n=lg(m)+1, sN=n-(MW+1), sS=1-B-MW-e; T3 a=so(m,sN>sS?sN:sS); u q1=up(rc,neg,a.q,a.r,a.h)?a.q+1:a.q;
  long k=0; if(sS<=sN){k=e+sN+MW+B-1; if(k<0)k=0;}
  u bits=((u)k<<MW)+q1, sg=neg?((u)1<<(EW+MW)):0, top=((((u)1)<<EW)-1)<<MW; R o;
  if(bits<top){T3 b=so(m,sN); u qn=up(rc,neg,b.q,b.r,b.h)?b.q+1:b.q; long lead=e+sN+(qn==((u)1<<(MW+1))?MW+1:MW);
    o.f=lead<1-B?(a.r==0?0x10000:0x30):(a.r==0?0:0x20); o.v=(unsigned long long)(sg+bits); return o;}
  int aw=rc==0?1:rc==1?neg:rc==2?!neg:0; o.v=(unsigned long long)(sg+(aw?top:top-1)); o.f=0x28; return o;}
static void sig(int ex,int mt,u*m,long*e){ if(ex==0){*m=mt;*e=1-B-MW;} else {*m=mt+((u)1<<MW);*e=ex-B-MW;} }
static R fdiv(int rc,int neg,u ma,long ea,u mb,long eb){long kk=P[DIVA]*MW+P[DIVB]; u n=ma<<kk,q=n/mb; return rp(rc,neg,2*q+(n%mb!=0),ea-eb-kk-1);}
static R fin(int rc,int sa,int sb,u x,u y,long e){ s v=(sa?-(s)x:(s)x)+(sb?-(s)y:(s)y); if(v==0){R o={rc==1?(1ull<<(EW+MW)):0,0};return o;} return rp(rc,v<0,v<0?(u)-v:(u)v,e);}
static R fadd(int rc,int sa,int sb,u ma,long ea,u mb,long eb){long d=ea-eb,ad=d<0?-d:d; if(ad<=MW+P[ADDK]) return d>=0?fin(rc,sa,sb,ma<<d,mb,eb):fin(rc,sa,sb,ma,mb<<ad,ea);
  return d>0?fin(rc,sa,sb,ma<<3,P[ADDY1],ea-3):fin(rc,sa,sb,P[ADDY2],mb<<3,eb-3);}
static R ffma(int rc,int sp,int sz,u p,long ep,u mz,long ez){
  if(MW+P[FK1]<=ep-ez) return fin(rc,sp,sz,p<<3,P[FB1],ep-3);
  if(P[FA]*MW+P[FK2]<=ez-ep) return fin(rc,sp,sz,P[FA2],mz<<3,ez-3);
  if(ep<=ez) return fin(rc,sp,sz,p,mz<<(ez-ep),ep);
  return fin(rc,sp,sz,p<<(ep-ez),mz,ez);}
static R cvt(int w,int rc,int neg,int ex,int mt){R bad={1ull<<(w-1),1}; if(ex==(1<<EW)-1||B+w<=ex) return bad; u m=mt+(ex==0?(u)P[CVZ]:(u)1<<MW); T3 t=so(m,B+MW-(ex>1?ex:1)); u n=up(rc,neg,t.q,t.r,t.h)?t.q+1:t.q;
  if(neg?n<=((u)1<<(w-1)):n<((u)1<<(w-1))){R o={(unsigned long long)(neg?-(s)n:(s)n)&((w<64?1ull<<w:0)-1),t.r?0x20:0};return o;} return bad;}
static u isq(int k,u n){u r=0; for(int i=k-1;i>=0;i--){u c=r|((u)P[ISQ]<<i); if(c*c<=n) r=c;} return r;}
static R fsq(int rc,u m,long e){long b=2*MW+5; long z=e-b; long sh=b+((z%2+2)%2==0?0:1); u n=m<<sh,q=isq(lg(n)/2+1,n); long h=e-sh; h=h>=0?h/2:-((-h+1)/2); return rp(rc,0,2*q+(q*q!=n),h-1);}
static int ne(R a,R b){return a.v!=b.v||a.f!=b.f;}
static int C(u m,long e){ return (m&&lg(m)>=MW+1)||e<-B-MW||(e==-B-MW&&m+1<((u)1<<(MW+1))); }
static int lemma(int c,char**v){ memcpy(P,def,sizeof P); EW=atoi(v[1]); B=EW?(1L<<(EW-1))-1:0; long as=0,a1=0,a2=0,f0=0,f1=0,f2=0,nec=0,slack=0,slo=0; char fs[160]="";
 for(MW=0;MW<=5;MW++) for(long e=-B-MW-7;e<=B+5;e++) for(int rc=0;rc<4;rc++) for(int ng=0;ng<2;ng++){
  for(u m=0;m<((u)1<<(MW+4));m++){
   if(m){ R a=rp(rc,ng,m,e); for(int j=1;j<=6;j++){ as++; f0+=ne(a,rp(rc,ng,m<<j,e-j)); } }
  }
  if(rc==0&&!ng) for(u m=0;m<((u)1<<(MW+4));m++){ int k=C(m,e),mv=0,ov=1;
   for(int r=0;r<4;r++)for(int g=0;g<2;g++){ R a=rp(r,g,2*m+1,e-1); if(!(a.f==0x28)) ov=0; for(int j=1;j<=6;j++)for(u d=1;d<((u)1<<j);d++){ a1+=k; int x=ne(a,rp(r,g,(m<<j)+d,e-j)); mv|=x; if(k) f1+=x; } }
   if(!k){ if(mv) nec++; else { slack++; if(ov) slo++; else if(!*fs) snprintf(fs,160,"mw%d m%ld e%ld",MW,(long)m,e);} } }
  { u M=(u)8<<MW; a2++; f2+=ne(rp(rc,ng,M-2,e),rp(rc,ng,M-1,e)); } }
 printf("ew%d scale %ld/%ld red | sticky under C %ld/%ld red | outside C: moves %ld, same %ld (of them all overflow %ld; first other %s) | tie at 2^mw %ld/%ld red\n",EW,f0,as,f1,a1,nec,slack,slo,fs,f2,a2);  return f0+f1+f2!=0; }
static int rows(int c,char**v){int lim2=atoi(v[1]),lim3=atoi(v[2]);
 struct{int i,d;} mv[]={{CLAMP,1},{HALF0,1},{DIVA,1},{DIVA,-1},{DIVB,1},{DIVB,-1},{ADDK,1},{ADDK,-1},{ADDY1,1},{ADDY2,1},{ADDY1,-1},{ADDK,-2},{FK1,1},{FK1,-1},{FK1,-2},{FB1,1},{FA,1},{FA,-1},{FK2,1},{FK2,-1},{FA2,1},{CVZ,1},{ISQ,1}};
 for(unsigned z=0;z<sizeof mv/sizeof*mv;z++){ if(c>3&&(int)z!=atoi(v[3])) continue; printf("%-24s %+d :",nm[mv[z].i],mv[z].d); int bad=0; long asked=0; char first[200]="";
  for(EW=1;EW<=5;EW++)for(MW=0;MW<=5;MW++){ B=(1L<<(EW-1))-1; int w=1+EW+MW; if(w>lim2) continue; int E=(1<<EW)-1,M=1<<MW; long nb=0; int i=mv[z].i;
   #define CMP(call,...) do{ memcpy(P,def,sizeof P); R a=call; P[i]+=mv[z].d; R b=call; asked++; if(ne(a,b)){ if(!nb&&strlen(first)<90) snprintf(first,sizeof first,__VA_ARGS__); nb++; } }while(0)
   for(int rc=0;rc<4;rc++) for(int ea=0;ea<E;ea++) for(int ma=0;ma<M;ma++){ if(!ea&&!ma) continue; u Ma;long Ea; sig(ea,ma,&Ma,&Ea);
     if(i==ISQ||i<=HALF0) CMP(fsq(rc,Ma,Ea),"sqrt ew%d mw%d rc%d e%d m%d",EW,MW,rc,ea,ma);
     if(i==CVZ||i<=HALF0) for(int ng=0;ng<2;ng++) for(int wd=4;wd<=32;wd*=2) CMP(cvt(wd,rc,ng,ea,ma),"cvt ew%d mw%d w%d rc%d neg%d e%d m%d",EW,MW,wd,rc,ng,ea,ma);
     if(i==ISQ||i==CVZ) continue;
     for(int eb=0;eb<E;eb++) for(int mb=0;mb<M;mb++){ if(!eb&&!mb) continue; u Mb;long Eb; sig(eb,mb,&Mb,&Eb);
       if(i<=DIVB) for(int ng=0;ng<2;ng++) CMP(fdiv(rc,ng,Ma,Ea,Mb,Eb),"div ew%d mw%d rc%d (%d,%d)/(%d,%d)",EW,MW,rc,ea,ma,eb,mb);
       if(i<=HALF0||(i>=ADDK&&i<=ADDY2)) for(int sg=0;sg<4;sg++) CMP(fadd(rc,sg&1,sg>>1,Ma,Ea,Mb,Eb),"add ew%d mw%d rc%d s%d (%d,%d),(%d,%d)",EW,MW,rc,sg,ea,ma,eb,mb);
       if((i<=HALF0||i>=FK1)&&w<=lim3) for(int ez=0;ez<E;ez++) for(int mz=0;mz<M;mz++){ if(!ez&&!mz) continue; u Mz;long Ez; sig(ez,mz,&Mz,&Ez); for(int sg=0;sg<4;sg++) CMP(ffma(rc,sg&1,sg>>1,Ma*Mb,Ea+Eb,Mz,Ez),"fma ew%d mw%d rc%d s%d (%d,%d)*(%d,%d)+(%d,%d)",EW,MW,rc,sg,ea,ma,eb,mb,ez,mz); }
     }}
   if(nb){bad++; printf(" [ew%d mw%d: %ld]",EW,MW,nb);} }
  printf(" %s asked %ld%s%s\n",bad?"MOVES":"SAME",asked,bad?" first ":"",first); fflush(stdout);}  return 0; }
int main(int c,char**v){ if(c>2&&!strcmp(v[1],"lemma")) return lemma(c-1,v+1); if(c>3&&!strcmp(v[1],"rows")) return rows(c-1,v+1); return 2; }
