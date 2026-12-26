// value = sum over shapes of (3/4)^j (7/8)^h cc(k,w,b,m-shift), floating point
#include <bits/stdc++.h>
using namespace std;
typedef double D;
D cc[31][9][9][9]; // black own king: cc[k][w][b][m]; white own: cc[k][b][w][m]
enum{e_,w_,b_,o_,x_,m_};
static inline int I(int w,int b,int m,int k){return ((w*9+b)*9+m)*31+k;}
const int N=9*9*9*31; int LD=9,LH=9,LV=0;
typedef vector<D> P;
bool kn(int r,int i,int y){return (i==1&&(abs(y-r)==2))||(i==2&&abs(y-r)==1);}
// own king colour c (0 white,1 black)
bool okS(int c,int r,int i,int y,int a){
  if(a==o_)return false;
  if(a==w_||a==b_){ if(y<1||y>6)return false;
    if(i==1){ if(c==1&&a==w_&&y+1==r)return false; if(c==0&&a==b_&&y==r+1)return false;} return true;}
  if(a==x_) return !(i<=1&&abs(y-r)<=1);
  return true;}
typedef array<array<P,2>,8> S; // state bits u=4,h=2,d=1 ; x
S zero(){S s;return s;}
static void add(P&d,const P&s,D c,int dw,int db,int dm,int dk){ if(s.empty())return; if(d.empty())d.assign(N,0);
  for(int w=0;w+dw<9;w++)for(int b=0;b+db<9;b++)for(int m=0;m<=min(w,b)&&m+dm<9;m++){const D*p=&s[I(w,b,m,0)];D*q=&d[I(w+dw,b+db,m+dm,0)];for(int k=0;k+dk<31;k++)q[k+dk]+=c*p[k];}}
// one column at distance i (i=0 king file). al: allowed[y][6]
S col(int c,int r,int i,const S&in,const array<array<bool,6>,8>&al){
  vector<S> cur(8); cur[0]=in;
  for(int y=0;y<8;y++){ vector<S> nx(8);
    for(int u=0;u<7;u++)for(int s=0;s<8;s++)for(int x=0;x<2;x++){ const P&p=cur[u][s][x]; if(p.empty())continue;
      for(int a=0;a<6;a++){ if(!al[y][a])continue; if(i==0&&y==r){ if(a!=o_)continue; add(nx[u][s][x],p,1,0,0,0,0); continue;}
        if(!okS(c,r,i,y,a))continue; int s2=s; D wt=1;
        if(i>0){ int bit=0; if((s&4)&&y==r+i)bit=4; else if((s&2)&&y==r)bit=2; else if((s&1)&&y+i==r)bit=1;
          if(bit){ if(a!=e_){s2=s&~bit; if(a==m_)wt=.75;} } else if(kn(r,i,y)&&a==m_)wt=.875; }
        if(a==e_)add(nx[u][s2][x],p,wt,0,0,0,0);
        if(a==m_)add(nx[u][s2][x],p,wt,0,0,0,1);
        if(a==w_&&u<6)add(nx[u+1][s2][x],p,wt,1,0,0,0);
        if(a==b_){ if(u)add(nx[u-1][s2][x],p,wt,0,1,1,0); else add(nx[0][s2][x],p,wt,0,1,0,0);}
        if(a==x_&&x==0)add(nx[u][s2][1],p,wt,0,0,0,0);
      }}
    cur=nx;}
  S r2; for(int u=0;u<8;u++)for(int s=0;s<8;s++)for(int x=0;x<2;x++)if(!cur[u][s][x].empty())add(r2[s][x],cur[u][s][x],1,0,0,0,0);
  return r2;}
// king file with vertical rays: treat by brute: state bit 1 = down first man handled
S kcol(int c,int r,const array<array<bool,6>,8>&al,const S&in){ // sum over (d,u) position of first men
  S tot; 
  int D1=LV?1:r+1,U1=LV?1:8-r; for(int d=1;d<=D1;d++)for(int up=1;up<=U1;up++){ // guess
    vector<array<P,2>> cur(8); cur[0]=in[0];
    for(int y=0;y<8;y++){ vector<array<P,2>> nx(8);
      for(int u=0;u<7;u++)for(int x=0;x<2;x++){ const P&p=cur[u][x]; if(p.empty())continue;
        for(int a=0;a<6;a++){ if(!al[y][a])continue; D wt=1;
          if(y==r){ if(a!=o_)continue;} else { if(!okS(c,r,0,y,a))continue; int t=abs(y-r),f=y<r?d:up; if(t<f&&a!=e_)continue; if(t==f){if(a==e_&&!LV)continue; if(a==m_)wt=.75;} }
          if(a==e_||a==o_)add(nx[u][x],p,wt,0,0,0,0);
          if(a==m_)add(nx[u][x],p,wt,0,0,0,1);
          if(a==w_&&u<6)add(nx[u+1][x],p,wt,1,0,0,0);
          if(a==b_){ if(u)add(nx[u-1][x],p,wt,0,1,1,0); else add(nx[0][x],p,wt,0,1,0,0);}
          if(a==x_&&x==0)add(nx[u][1],p,wt,0,0,0,0);} }
      cur=nx;}
    for(int u=0;u<8;u++)for(int x=0;x<2;x++)if(!cur[u][x].empty())add(tot[0][x],cur[u][x],1,0,0,0,0);
  } return tot;}

typedef array<array<array<bool,6>,8>,8> Mask; // [file][rank][shape]
Mask full(){Mask M; for(auto&f:M)for(auto&y:f)y.fill(true); return M;}
void force(Mask&M,int f,int y,int a){M[f][y].fill(false);M[f][y][a]=true;}
D value(int c,int f,int r,const Mask&M,int shift){
  S s; s[0][0].assign(N,0); s[0][0][0]=1; s=kcol(c,r,M[f],s);
  for(int side=0;side<2;side++){ S t; int st=(LH>0?2:0)|(LD>0&&r+1<=7?4:0)|(LD>0&&r>=1?1:0); for(int x=0;x<2;x++){t[st][x]=s[0][x];}
    int n=side?f:7-f; for(int i=1;i<=n;i++){ S t2=col(c,r,i,t,M[side?f-i:f+i]); 
      // close rays that left the board: no effect
      t=S(); for(int q=0;q<8;q++){int q2=q; if(i>=LD)q2&=~5; if(i>=LH)q2&=~2; for(int x=0;x<2;x++)if(!t2[q][x].empty())add(t[q2][x],t2[q][x],1,0,0,0,0);} }
    S n2; for(int q=0;q<8;q++)for(int x=0;x<2;x++)if(!t[q][x].empty())add(n2[0][x],t[q][x],1,0,0,0,0); s=n2;}
  const P&p=s[0][1]; if(p.empty())return 0; D v=0; static bool sh=getenv("DIST"); D bm[9]={0};
  for(int w=0;w<9;w++)for(int b=0;b<9;b++)for(int m=0;m<=min(w,b);m++)for(int k=0;k<31;k++){int mm=max(0,m-shift); bm[m]+=p[I(w,b,m,k)]*(c==1?cc[k][w][b][mm]:cc[k][b][w][mm]); v+=p[I(w,b,m,k)]*(c==1?cc[k][w][b][mm]:cc[k][b][w][mm]);}
  if(sh){for(int i=0;i<9;i++)printf("m%d %.3g ",i,bm[i]);puts("");}
  return v;}
int main(int argc,char**argv){ {ifstream f("cc.txt");int k,a,b,m;string v;while(f>>k>>a>>b>>m>>v)cc[k][a][b][m]=strtod(v.c_str(),0);}
  string md=argv[1]; if(getenv("LV"))LV=atoi(getenv("LV")); if(getenv("LD"))LD=atoi(getenv("LD")); if(getenv("LH"))LH=atoi(getenv("LH"));
  if(md=="base"){ D t=0; for(int f=0;f<4;f++){D v=value(1,f,0,full(),0);t+=2*v;} printf("rank0 black %.10g (*2^40 %.10g)\n",t,t*pow(2,40)); }
  // colour: own king white c=0. Castling.
  if(md=="A"){ for(int q=0;q<3;q++){Mask M=full(); if(q!=1)force(M,7,0,e_); if(q!=0)force(M,0,0,e_); D v0=value(0,4,0,M,0),v1=value(0,4,0,M,q==2?2:1); printf("A %d noshift %.6g shift %.6g\n",q,v0,v1);} }
  if(md=="B"){ // own king black, white king e1 forced
    for(int q=0;q<3;q++){Mask M=full(); force(M,4,0,x_); if(q!=1)force(M,7,0,e_); if(q!=0)force(M,0,0,e_); D t=0; for(int r=0;r<8;r++){D tr=0; for(int f=0;f<8;f++){D v=value(1,f,r,M,q==2?2:1); tr+=v; printf("%.4g ",v);} printf(" | %.5g\n",tr); t+=tr;} printf("B %d %.6g\n",q,t);fflush(stdout);} }
  if(md=="E"){ // white just pushed on file p, black beside; own king white
    D tot=0; int only=argc>2?atoi(argv[2]):-1; for(int p=0;p<8;p++)for(int d=-1;d<2;d+=2){int g=p+d; if(g<0||g>7)continue; int id=p*2+(d>0); if(only>=0&&id!=only)continue; Mask M=full(); force(M,p,1,e_);force(M,p,2,e_);force(M,p,3,w_);force(M,g,3,b_); D t=0; printf("push %d side %d\n",p,g);
      for(int r=0;r<8;r++){D tr=0; for(int f=0;f<8;f++){D v=value(0,f,r,M,0); tr+=v; printf("%.4g ",v);} printf(" | %.5g\n",tr); t+=tr;} printf("E %d %d %.6g\n",p,g,t); fflush(stdout); tot+=t; } printf("tot %.6g\n",tot);}
}
