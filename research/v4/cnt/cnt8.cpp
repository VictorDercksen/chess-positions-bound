// count.  usage: cnt8 k outfile wmax wmin [step phase]   skeletons with weight in (wmin, wmax]
#include "ent8.hpp"
static double secs(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
// demand tables are replaced by the pattern max(b, b + 3 - i - j) with the least b that dominates them; thresholds are rounded up
static void patt(u8*q){int b=0;for(;;b++){bool ok=true;for(int i=0;i<9;i++)if(q[i]>max(b,b+3-i/3-i%3))ok=false;if(ok)break;}for(int i=0;i<9;i++)q[i]=max(b,b+3-i/3-i%3);}
static vector<array<int,3>> COVT;// images of the material tables under exchange of colours, of square colours, both
static int covx(int c,int how){while(COVT.size()<COV.size())COVT.push_back({-1,-1,-1});int&r=COVT[c][how-1];if(r>=0)return r;auto A=COV[c],B=A;for(int x=0;x<5;x++)for(int D=0;D<NPR;D++)for(int L=0;L<NPR;L++){int x0=x,D0=D,L0=L;if(how&1){x0=4-x;D0=PI_[PB[D][1]][PB[D][0]];L0=PI_[PB[L][1]][PB[L][0]];}if(how&2)swap(D0,L0);B[x][D][L]=A[x0][D0][L0];}int v=covid(B);while(COVT.size()<COV.size())COVT.push_back({-1,-1,-1});COVT[c][how-1]=v;return v;}
static Sig sigx(const Sig&s,int how){Sig r=s;bool cs=how&1,dl=how&2;if(cs)r.pw=s.k-s.pw;for(int i=0;i<2;i++)for(int j=0;j<2;j++)for(int c=0;c<2;c++){r.f[i][j][c]=s.f[cs?1-i:i][j][dl?1-c:c];r.dd[i][j][c]=cs?s.dd[j][i][dl?1-c:c]:s.dd[i][j][dl?1-c:c];}
 for(int i=0;i<2;i++){int o=cs?1-i:i;r.nu[i]=s.nu[o];r.nz[i]=s.nz[o];r.nuc[i]=s.nuc[o]^(dl?1:0);r.n8[i]=s.n8[o];r.n3[i]=s.n3[o];for(int j=0;j<8;j++){int q=j;if(dl&&(j<2||j>5))q=j^1;r.cl[i][j]=s.cl[o][q];}for(int j=0;j<9;j++)r.need[i][j]=s.need[o][dl?(j%3)*3+j/3:j];int z=dl?1-i:i;r.bz[i]=s.bz[z];r.A[i]=s.A[z];r.R[i]=s.R[z];}
 if(how)r.cov=covx(s.cov,how);for(int i=0;i<2;i++)if(!r.nu[i]&&!r.nz[i])r.nuc[i]=0;return r;}
// canonical form; the demand parameters b of the two sides are returned separately
static int bpar(const u8*q){int b=0;for(int i=0;i<9;i++)b=max(b,(int)q[i]-max(0,3-i/3-i%3));return b;}
static Sig canons(Sig s,int&key){int b0=bpar(s.need[0]),b1=bpar(s.need[1]);memset(s.need,0,18);for(int c=0;c<2;c++){s.n8[c]=max<int>(s.n8[c],1);/* rounded up */if(s.cl[c][5])s.cl[c][4]=max<int>(s.cl[c][4],1);}Sig b=sigx(s,0);int hb=0;for(int h=1;h<4;h++){Sig t=sigx(s,h);if(memcmp(&t,&b,sizeof t)<0)b=t,hb=h;}if(hb&1)swap(b0,b1);key=min(b0,BMX-1)*BMX+min(b1,BMX-1);if(b0>=BMX-1||b1>=BMX-1)key=-1;return b;}
int main(int ac,char**av){ini();wperm();gfinit("../win/t");int k=atoi(av[1]);double wmax=atof(av[3]),wmin=atof(av[4]);int step=ac>5?atoi(av[5]):1,phase=ac>6?atoi(av[6]):0;loadgood(k);if(k>1)loadgood(1);loadcov();
 typedef vector<pair<short,float>> VB;unordered_map<Sig,VB,SigH> M;double t0=secs(),wsum=0,wpass=0,wall=0;long items=0,tests=0,pass=0;
 for(auto&c:classes()){int a=c[0],b=c[1],K[2]={a,b};vector<Ent> E=entries(a,b,k);
  map<u64,vector<int>> G;for(size_t i=0;i<E.size();i++)G[E[i].P].push_back(i);
  vector<pair<u64,vector<int>*>> GV;for(auto&g:G)GV.push_back({g.first,&g.second});
  skel(a,b,c[2],wmin,[&](double w,u64 F,u64 S){if(w>wmax)return;if(step>1&&((items*2654435761u>>7)%step)!=phase){items++;return;}items++;wall+=w;u64 Z=~(bb(a)|bb(b)|F|S);
   Sig s0;memset(&s0,0,sizeof s0);s0.k=k;u64 fk[2]={0,0};int ty[64]={0};int tw[64],tb[64];FOR(z,F)tw[z]=tb[z]=-1;for(int i=0;i<2;i++)for(int e=0;e<8;e++)for(int j=0;j<RL[K[i]][e];j++){int z=RY[K[i]][e][j];if(z==K[1-i])break;if(F>>z&1){fk[i]|=bb(z);(i?tb:tw)[z]=e>=4;break;}}
   FOR(z,F){int cl=!(DARK>>z&1);if(tw[z]>=0&&tb[z]>=0)s0.dd[tw[z]][tb[z]][cl]++;else if(tw[z]>=0)s0.f[0][tw[z]][cl]++;else s0.f[1][tb[z]][cl]++;}
   u64 na=KNA[a]&Z,nbk=KNA[b]&Z,both=na&nbk;na&=~both;nbk&=~both;/* squares at knight's distance of both kings: counted only when empty */s0.nuc[0]=DARK>>a&1?1:0;s0.nuc[1]=DARK>>b&1?1:0;
   // singles that fail
   u64 badb=0;double got=0;
   for(auto&gv:GV){u64 B=gv.first;if(B&~Z)continue;
     St st;if(!startst(st,a,b,F,S,B,k,99))continue;int t=ucells(st,st.R)-9;if(t<4)continue;tests++;Pl p=closeTest(a,b,F,S,B,k,t);if(!p.ok)continue;pass++;
     u64 A=Z&~B&~both;if(p.puts)A&=p.Q;if(p.R0&~A&~both){A&=~0ull;}if(pc(Z&~B&~both&~A)>3)continue;u64 R0=p.R0&A;
     // disjoint windows without masked cells
     u64 mk=KNA[a]|KNA[b];vector<int> W;for(int i=0;i<nWM;i++)if(!(WM[i]&~R0)&&!(WM[i]&mk))W.push_back(i);int nwin=0;for(size_t i=0;i<W.size()&&nwin<3;i++){nwin=max(nwin,1);for(size_t j=i+1;j<W.size()&&nwin<3;j++)if(!(WM[W[i]]&WM[W[j]])){nwin=max(nwin,2);for(size_t l=j+1;l<W.size();l++)if(!(WM[W[l]]&(WM[W[i]]|WM[W[j]]))){nwin=3;break;}}}if(!nwin)continue;
     u64 rl=0,rh=0;for(int i=0;i<nWM;i++)if(!(WM[i]&~p.Rend))(i<64?rl:rh)|=1ull<<(i&63);
     Sig s=s0;s.nwin=nwin;s.A[0]=pc(A&DARK);s.A[1]=pc(A&~DARK);if(t>=26-k-pc(F))s.t=99,s.R[0]=s.R[1]=0;else if(t>=20)s.t=t,s.R[0]=s.A[0],s.R[1]=s.A[1];else{s.t=t;s.R[0]=min<int>(s.A[0],(pc(R0&DARK)+1)/2*2);s.R[1]=min<int>(s.A[1],(pc(R0&~DARK)+1)/2*2);}s.nu[0]=pc(na&A);s.nu[1]=pc(nbk&A);for(int q=0;q<2;q++){auto&m=p.m[q];s.cl[q][0]=p.mD[q];s.cl[q][1]=p.mL[q];s.cl[q][2]=m[1]+m[2]+m[3]+m[5];s.cl[q][3]=m[2];s.cl[q][4]=m[3]+m[5];s.cl[q][5]=m[5];s.cl[q][6]=p.bD[q];s.cl[q][7]=p.bL[q];}
     map<array<int,5>,int> H;// (pw, need, cov, dark pawns, -) entries
     for(int i:*gv.second){const Ent&e=E[i];if(e.P&~Z||!((e.lo&rl)|(e.hi&rh)))continue;u64 O=(Z&~A&~both)&~e.P;/* hidden squares that are not at hand */Sig q=s;q.pw=e.pw;q.cov=e.cov;const NeedT&n=ND_[e.need];memcpy(q.need,n.q,18);memcpy(q.n8,n.n8,2);memcpy(q.n3,n.n3,2);u64 z0=O&na,z1=O&nbk;q.nz[0]=pc(z0);q.nz[1]=pc(z1);O&=~(z0|z1);q.bz[0]=pc(O&DARK);q.bz[1]=pc(O&~DARK);int ky;Sig cs=canons(q,ky);if(ky<0)continue;VB&v=M[cs];bool f=false;for(auto&x:v)if(x.first==ky){x.second+=1;f=true;break;}if(!f)v.push_back({(short)ky,1.f});}
   }});
  fprintf(stderr,"class %s%s entries %zu groups %zu items %ld tests %ld pass %ld sigs %zu needs %zu covs %zu  %.0f s\n",nm(a).c_str(),nm(b).c_str(),E.size(),G.size(),items,tests,pass,M.size(),ND_.size(),COV.size(),secs()-t0);if(getenv("ONE"))break;}
 if(getenv("STAT")){printf("signatures %zu\n",M.size());set<string> f,g,h;for(auto&m:M){const Sig&q=m.first;string F((const char*)q.f,16);F.append((const char*)q.nz,2);F.append((const char*)q.bz,2);f.insert(F);string G((const char*)q.nu,4);G.append((const char*)q.A,2);g.insert(G);h.insert(string((const char*)q.cl,16)+string((const char*)q.n8,4)+char(q.pw)+char(q.t)+char(q.nwin));}printf("F parts %zu grids %zu plans %zu\n",f.size(),g.size(),h.size());return 0;}
 // evaluation, sorted by the cached part
 struct It{array<int,10> g;string p;const pair<const Sig,VB>*m;};vector<It> V;for(auto&m:M){const Sig&q=m.first;V.push_back({{q.A[0],q.A[1],q.nu[0],q.nuc[0],q.nu[1],q.nuc[1],min<int>(q.nwin,2),q.R[0],q.R[1],q.t},psikey(q),&m});}sort(V.begin(),V.end(),[](const It&x,const It&y){return x.g!=y.g?x.g<y.g:x.p<y.p;});double sum=0,t1=secs();fprintf(stderr,"signatures %zu after %.0f s\n",V.size(),t1-t0);for(size_t i=0;i<V.size();i++){if(i%20000==19999)fprintf(stderr,"%zu %.1f s grids %ld sum %.3e\n",i+1,secs()-t1,NG,2*sum);double H[BMX][BMX];evalTab(V[i].m->first,min<int>(V[i].m->first.nwin,2),H);for(auto&x:V[i].m->second)sum+=H[x.first/BMX][x.first%BMX]*x.second;}
 double tev=secs()-t0;(void)tev;printf("k %d weights (%.3g, %.3g] step %d/%d: skeletons %ld tests %ld passed %ld signatures %zu (grids %ld); placements %.6e, positions with side to move %.6e, times step %.4e  %.0f s\n",k,wmin,wmax,phase,step,items,tests,pass,M.size(),NG,sum,2*sum,2*sum*step,secs()-t0);
 FILE*o=fopen(av[2],"a");fprintf(o,"%d %.6g %.6g %d %d %.17g\n",k,wmax,wmin,step,phase,2*sum);fclose(o);}
