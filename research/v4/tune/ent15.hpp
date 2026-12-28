// entries: good pawn sets for a representative king pair (a,b), from all images under the 8 board symmetries and the exchange of colours
#pragma once
#include "close15.hpp"
#include "e14.hpp"
#include "pt14.hpp"
#include "gf8.hpp"
struct Ent{float wt;u64 P;int pw;u64 lo,hi;int need,cov;};struct NeedT{u8 q[2][9],n8[2],n3[2];bool operator<(const NeedT&o)const{return memcmp(this,&o,sizeof *this)<0;}};
static vector<NeedT> ND_;static map<NeedT,int> NDI;static vector<map<int,int>> dummy_;
struct Good{Use u;u64 lo,hi;};static unordered_map<Key,Good,KH> GOOD;static map<array<u64,2>,array<array<array<u8,NPR>,NPR>,5>> COVR;static map<array<array<array<u8,NPR>,NPR>,5>,int> COVI;
static float shareT(const NeedT&);
static unordered_map<Key,vector<Good>,KH> GW;static string GF=getenv("GF")?getenv("GF"):"0123";
static void loadgood(int k){for(char ch:GF){ifstream f("good"+to_string(k)+"_"+string(1,ch)+".txt");string l;while(getline(f,l)){istringstream is(l);Key c;Good g;is>>hex>>c.w>>c.p>>dec>>c.a>>c.b>>hex>>g.lo>>g.hi>>dec;for(int q=0;q<2;q++){int x;for(int j=0;j<9;j++)is>>x,g.u.q[q][j]=x;is>>x;g.u.n8[q]=x;is>>x;g.u.n3[q]=x;}GOOD.emplace(c,g);for(int cc=0;cc<2;cc++)if(g.u.n8[cc]==0){g.u.n8[cc]=1;for(int i=0;i<9;i++)g.u.q[cc][i]++;}GW[c].push_back(g);}}}
static void loadcov(){ifstream f("../cnt/cover8.txt");int k;while(f>>k){u64 w,b;int n;f>>hex>>w>>b>>dec>>n;array<array<array<u8,NPR>,NPR>,5> A;for(auto&x:A)for(auto&y:x)y.fill(0);for(int i=0;i<n;i++){int nw,dw,db,lw,lb;f>>nw>>dw>>db>>lw>>lb;if(PI_[dw][db]<0||PI_[lw][lb]<0)continue;A[nw-12][PI_[dw][db]][PI_[lw][lb]]=1;}COVR[{w,b}]=A;}}
static u64 mapm(u64 m,int g){u64 r=0;FOR(z,m)r|=bb(symm(z,g));return r;}static int WPERM[8][200];static void wperm(){for(int g=0;g<8;g++)for(int i=0;i<nWM;i++){u64 m=mapm(WM[i],g);for(int j=0;j<nWM;j++)if(WM[j]==m)WPERM[g][i]=j;}}
static bool nodeinfo(Key c,Use&u,u64&lo,u64&hi,int nk){auto it=GOOD.find(c);if(it==GOOD.end())return false;u=it->second.u;/* one free knight more than the men in use is always asked: needed to permute the kinds on the neighbour squares (PROOF2, lemma T) */for(int c=0;c<2;c++)if(u.n8[c]==0){u.n8[c]=1;for(int i=0;i<9;i++)u.q[c][i]++;}lo=it->second.lo;hi=it->second.hi;return true;}
static int needid(const NeedT&n){auto it=NDI.find(n);if(it!=NDI.end())return it->second;NDI[n]=ND_.size();ND_.push_back(n);return ND_.size()-1;}
static int covid(const array<array<array<u8,NPR>,NPR>,5>&A){auto it=COVI.find(A);if(it!=COVI.end())return it->second;int i=COV.size();COV.push_back(A);COVI[A]=i;return i;}
static vector<array<u64,2>> psets(int k){vector<array<u64,2>> v;function<void(int,int,u64,u64)> go=[&](int fp,int left,u64 w,u64 b){if(!left){v.push_back({w,b});return;}if(fp==4)return;go(fp+1,left,w,b);for(int x=0;x<2;x++)for(int r=1;r<7;r++){u64 z=bb(r*8+fp*2+x);go(fp+1,left-1,w|z,b);go(fp+1,left-1,w,b|z);}};go(0,k,0,0);return v;}
static vector<Ent> entries(int a,int b,int k){static map<int,vector<array<u64,2>>> PS;auto&V=PS[k];if(V.empty())V=psets(k);vector<Ent> E;set<int> seen;int stab=0;for(int g=0;g<8;g++)for(int sw=0;sw<2;sw++){int p=symm(a,g),q=symm(b,g);if(sw)swap(p,q);stab+=p==a&&q==b;}for(int g=0;g<8;g++)for(int sw=0;sw<2;sw++){int p=symm(a,g),q=symm(b,g);if(sw)swap(p,q);seen.insert(p*64+q);/* all 16 images are taken with weight 1 / (number of images equal to the king pair itself) *//* image frame: white king p, black king q; square z of the representative goes to symm(z,g) */int inv=g;for(int h=0;h<8;h++){bool ok=true;for(int z=0;z<64;z++)if(symm(symm(z,g),h)!=z){ok=false;break;}if(ok)inv=h;}
   bool dl=(g&1)^(g>>1&1);for(auto&P:V){Key c{P[0],P[1],p,q};if((P[0]|P[1])&(bb(p)|bb(q)))continue;Use u;u64 lo,hi;if(!nodeinfo(c,u,lo,hi,k))continue;u64 hw=0,hp=0;FOR(z,P[0])hw|=bb(8+z%8);FOR(z,P[1])hp|=bb(48+z%8);auto ic=COVR.find({hw,hp});if(ic==COVR.end())continue;
     Ent e;e.wt=1.f/stab;e.P=mapm(P[0]|P[1],inv);e.pw=sw?pc(P[1]):pc(P[0]);e.lo=e.hi=0;for(int i=0;i<nWM;i++)if((i<64?lo:hi)>>(i&63)&1){int j=WPERM[inv][i];(j<64?e.lo:e.hi)|=1ull<<(j&63);}
     NeedT n;for(int cc=0;cc<2;cc++){int s=sw?1-cc:cc;for(int i=0;i<9;i++){int d=i/3,l=i%3;n.q[cc][i]=max<int>(0,u.q[s][dl?l*3+d:i]);}n.n8[cc]=u.n8[s];n.n3[cc]=u.n3[s];}e.need=needid(n);
     array<array<array<u8,NPR>,NPR>,5> A;for(int x=0;x<5;x++)for(int D=0;D<NPR;D++)for(int L=0;L<NPR;L++){int x0=x,D0=D,L0=L;if(sw){/* white men of the image = black men of the representative: nw' = 28 - nw */x0=4-x;D0=PI_[PB[D][1]][PB[D][0]];L0=PI_[PB[L][1]][PB[L][0]];}if(dl)swap(D0,L0);A[x][D][L]=ic->second[x0][D0][L0];}e.cov=covid(A);E.push_back(e);}}
 return E;}
