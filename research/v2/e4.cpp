// experiment 4: free windows (no king, guard, open square, knight square), linked component R; close every ray with d>=3 (or empty, length>=3) with own men from R
#define main main_
#include "e2.cpp"
#undef main
static u64 WM[200];static int nWM=0;static vector<int> LK[200];
static u64 slide(int k,int s,u64 pass){u64 d=0;if(k==3)return KNA[s];for(int e=(k==2?4:0);e<(k==1?4:8);e++){int x=s%8+dx8[e],y=s/8+dy8[e];while(x>=0&&y>=0&&x<8&&y<8){u64 b=1ull<<(y*8+x);if(!(b&pass))break;d|=b;x+=dx8[e];y+=dy8[e];}}return d;}
int main(int c,char**v){int N=atoi(v[1]);mt19937_64 s0(atoi(v[2]));for(auto&x:X)x=s0();ini();int ovl=atoi(v[3]);int zt=atoi(v[4]);
 for(int rot=0;rot<2;rot++){int W=rot?3:4,H=rot?4:3;for(int y=0;y+H<=8;y++)for(int x=0;x+W<=8;x++){u64 m=0;for(int i=0;i<W;i++)for(int j=0;j<H;j++)m|=1ull<<((y+j)*8+x+i);WM[nWM++]=m;}}
 for(int i=0;i<nWM;i++)for(int j=0;j<nWM;j++)if(i!=j&&pc(WM[i]&WM[j])>=ovl)LK[i].push_back(j);
 double n[3]={},hasw[3]={},st[3]={},sz[3]={},need[3]={},okk[3][5]={},supply[3][3]={},tot[3]={};
 for(int it=0;it<N;){Pos P;if(!sample(P))continue;int t=(zone(P.k[0])==0)+(zone(P.k[1])==0);if(zt>=0&&t!=zt)continue;it++;n[t]++;
  u64 G=0,O[2]={},D[2]={},K=1ull<<P.k[0]|1ull<<P.k[1];struct Ry{int i,d,s,o2;};vector<Ry> q;
  for(int i=0;i<2;i++)for(int d=0;d<8;d++){int x=P.k[i]%8+dx8[d],y=P.k[i]/8+dy8[d],l=0,g=0,sq[8];bool kb=false;while(x>=0&&y>=0&&x<8&&y<8){u64 b=1ull<<(y*8+x);if(b&K){kb=true;break;}l++;sq[l]=y*8+x;if(P.occ&b){G|=b;g=l;break;}(d<4?O:D)[i]|=b;x+=dx8[d];y+=dy8[d];}(void)kb;if(g?g>=3:l>=3)q.push_back({i,d,sq[1],sq[2]});}
  u64 op=O[0]|O[1]|D[0]|D[1],M=~(K|G|op|KNA[P.k[0]]|KNA[P.k[1]]);need[t]+=q.size();
  vector<char> fr(nWM,0),vis(nWM,0);bool any=false;for(int i=0;i<nWM;i++)if(!(WM[i]&~M))fr[i]=1,any=true;if(!any)continue;hasw[t]++;
  bool anyst=false;double bestsz=0;bool best[5]={};int bs=-1;int bw=0,bb=0;
  for(int i=0;i<nWM;i++)if(fr[i]&&!vis[i]){u64 R=0;bool start=false;vector<int> S={i};vis[i]=1;while(!S.empty()){int w=S.back();S.pop_back();R|=WM[w];int cn=0,b0=0,b1=0;for(u64 m=WM[w]&P.occ;m;m&=m-1){int s=__builtin_ctzll(m);cn++;if((P.b[s]&3)==2){if(DK>>s&1)b0++;else b1++;}}if(cn<=5&&b0<=3&&b1<=3)start=true;for(int j:LK[w])if(fr[j]&&!vis[j]){vis[j]=1;S.push_back(j);}}
    if(!start)continue;anyst=true;
    // closing
    int sup[2]={},sn[2]={};for(u64 m=R&P.occ;m;m&=m-1){int s=__builtin_ctzll(m);sup[P.b[s]>>2]++;if((P.b[s]&3)!=2)sn[P.b[s]>>2]++;}
    bool kk[4];for(int k=0;k<4;k++){ // all needed rays with men of kind k only (greedy order)
      u64 oa[2]={O[0]|D[0],O[1]|D[1]};vector<Ry> left=q;bool prog=true;u64 pass=op;while(prog&&!left.empty()){prog=false;for(size_t z=0;z<left.size();z++){Ry r=left[z];int i=r.i;u64 forb=(k<2?O[1-i]:0)|((k==0||k==2)?D[1-i]:0);if(k==3)forb=KNA[P.k[1-i]];
          u64 ok=(R|(oa[i]&~forb))&(R|pass);u64 seen=0;vector<int> st2;for(u64 m=R;m;m&=m-1)st2.push_back(__builtin_ctzll(m));seen=R;while(!st2.empty()){int s=st2.back();st2.pop_back();u64 d=slide(k,s,pass|R)&ok&~seen;seen|=d;for(;d;d&=d-1)st2.push_back(__builtin_ctzll(d));}
          int tg=-1;if(seen>>r.s&1)tg=r.s;else if(seen>>r.o2&1)tg=r.o2;if(tg<0)continue;u64 b=1ull<<tg;pass&=~b;left.erase(left.begin()+z);prog=true;
          // the ray is closed: its squares beyond are no longer lines of the king
          break;}}
      kk[k]=left.empty();}
    int na=0,nb=0;for(auto&r:q)(r.i?nb:na)++;
    int score=kk[0]+kk[1]+kk[2]+kk[3];bool all3=kk[0]&&kk[1]&&kk[3];if(pc(R)+100*all3+50*(sup[0]>=na&&sup[1]>=nb)>bs){bs=pc(R)+100*all3+50*(sup[0]>=na&&sup[1]>=nb);bestsz=pc(R);for(int k=0;k<4;k++)best[k]=kk[k];best[4]=all3&&sup[0]>=na+0&&sup[1]>=nb+0&&sup[0]>0&&sup[1]>0;bw=sn[0]>=na&&sn[1]>=nb;bb=1;}(void)score;(void)bb;}
  if(!anyst)continue;st[t]++;sz[t]+=bestsz;for(int k=0;k<5;k++)okk[t][k]+=best[k];supply[t][0]+=best[4]&&bw;}
 for(int t=0;t<3;t++)if(n[t])printf("interior %d: free window %.3f with start %.3f mean |R| %.1f rays to close %.2f; closable with only Q %.3f R %.3f B %.3f N %.3f; QRN and supply %.3f, supply without bishops %.3f\n",t,hasw[t]/n[t],st[t]/n[t],sz[t]/st[t],need[t]/n[t],okk[t][0]/n[t],okk[t][1]/n[t],okk[t][2]/n[t],okk[t][3]/n[t],okk[t][4]/n[t],supply[t][0]/n[t]);}
