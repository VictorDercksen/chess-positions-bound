// complete search on small regions of linked windows. args: shape seed trials maxstates
// shape 0: 5x3 ; 1: 4x4 minus corner (3,3) ; 2: 4x4 ; 3: 6x3 minus nothing (18 cells -> too many bits, not used); 
#include "win.hpp"
int main(int ac,char**av){int shape=atoi(av[1]);mt19937_64 rng(atoi(av[2]));int trials=atoi(av[3]);size_t maxs=atol(av[4]);
 vector<pair<int,int>> cell;int W=shape==0?5:4,H=shape==0?3:4;map<pair<int,int>,int> ix;for(int x=0;x<W;x++)for(int y=0;y<H;y++){if(shape==1&&x==3&&y==3)continue;ix[{x,y}]=cell.size();cell.push_back({x,y});}
 int n=cell.size();auto L=allCon();map<Con,int> id;vector<size_t> off;size_t s=0;{ifstream f("tab0.txt");string l;size_t a,b;for(size_t i=0;i<L.size();i++){id[L[i]]=i;f>>l>>a>>b;off.push_back(s);s+=a;}}
 vector<u8> gd(s);{FILE*h=fopen("good0.bin","rb");if(fread(&gd[0],1,s,h)!=s)return 1;fclose(h);}
 // windows: list of 12 region cells in canonical order such that cell 0 is dark after possible type mirror; store mirror flag
 struct Win{int c[12];bool mir;};vector<Win> ws;
 for(int o=0;o<2;o++)for(int x=0;x<W;x++)for(int y=0;y<H;y++){int w=o?3:4,h=o?4:3;bool ok=true;Win q;for(int i=0;i<4;i++)for(int j=0;j<3;j++){int a=x+(o?j:i),b=y+(o?i:j);auto it=ix.find({a,b});if(it==ix.end()){ok=false;break;}q.c[i*3+j]=it->second;}(void)w;(void)h;if(!ok)continue;q.mir=(x+y)&1;ws.push_back(q);}
 printf("shape %d cells %d windows %zu\n",shape,n,ws.size());
 vector<vector<int>> ray(n*8),kn(n);int dx[8]={1,-1,0,0,1,1,-1,-1},dy[8]={0,0,1,-1,1,-1,1,-1};for(int i=0;i<n;i++){for(int d=0;d<8;d++){int a=cell[i].first+dx[d],b=cell[i].second+dy[d];while(ix.count({a,b})){ray[i*8+d].push_back(ix[{a,b}]);a+=dx[d];b+=dy[d];}}for(int j=0;j<n;j++){int p=abs(cell[i].first-cell[j].first),q=abs(cell[i].second-cell[j].second);if(p*q==2)kn[i].push_back(j);}}
 auto col=[&](int i){return (cell[i].first+cell[i].second)&1;};
 map<int,vector<u64>> pc;auto places=[&](int i)->vector<u64>&{auto it=pc.find(i);if(it!=pc.end())return it->second;if(pc.size()>60)pc.clear();auto&v=pc[i];enumP(L[i],v);return v;};
 static const int M[9]={0,1,3,2,4,5,7,6,8};
 auto valid=[](int a,int b){return !(a==b&&(a==1||a==2));};
 auto inCany=[&](const Con&c){if(tot(c)>6)return false;for(int w=0;w<4;w++)for(int b=4;b<8;b++)if(c[w]&&c[b]&&valid(w,b&3)){Con o=c;o[w]--;o[b]--;if(o[1]+o[5]>2||o[2]+o[6]>2)continue;if(w==3&&b==7&&tot(o)==o[3]+o[7])continue;return true;}return false;};
 long tested=0,badB=0,badOne=0,badA=0;
 for(int tr=0;tr<trials;tr++){ // content
  int m=min(n-8,5+(int)(rng()%3));if(ac>5)m=atoi(av[5]);Con c{};for(int i=0;i<m;i++)c[rng()%8]++;if(c[1]+c[5]>4||c[2]+c[6]>4||c[1]>3||c[2]>3||c[5]>3||c[6]>3){tr--;continue;}
  bool pr=false;for(int w=0;w<4;w++)for(int b=4;b<8;b++)if(c[w]&&c[b]&&valid(w,b&3)&&!(w==3&&b==7))pr=true;if(!pr){tr--;continue;}
  vector<u64> P;function<bool(int,Con&,int,u64)> en=[&](int i,Con&r,int left,u64 k)->bool{if(i==n){if(!left){P.push_back(k);if(P.size()>maxs)return false;}return true;}if(left>n-i)return true;if(!en(i+1,r,left,k))return false;for(int t=0;t<8;t++)if(r[t]&&((t&3)!=1||!col(i))&&((t&3)!=2||col(i))){r[t]--;bool z=en(i+1,r,left-1,k|((u64)(t+1)<<(4*i)));r[t]++;if(!z)return false;}return true;};
  Con r=c;if(!en(0,r,m,0)){continue;}size_t N=P.size();
  size_t Hs=16;while(Hs*3<4*N)Hs*=2;if(Hs<N*1.2)Hs*=2;vector<unsigned> ht(Hs,0);auto h=[&](u64 k){k^=k>>29;return ((k*0x9E3779B97F4A7C15ull)>>24)&(Hs-1);};for(size_t i=0;i<N;i++){size_t x=h(P[i]);while(ht[x])x=(x+1)&(Hs-1);ht[x]=i+1;}
  auto find=[&](u64 k){size_t x=h(k);while(P[ht[x]-1]!=k)x=(x+1)&(Hs-1);return ht[x]-1;};
  // R5 states
  vector<u8> r5(N,0),few(N,0);size_t nr=0;for(size_t i=0;i<N;i++)for(size_t w=0;w<ws.size();w++){u64 k=0;Con d{};for(int j=0;j<12;j++){int v=(P[i]>>(4*ws[w].c[j]))&15;if(ws[w].mir)v=M[v];if(v){d[v-1]++;k|=setn(j,v);}}if(!inCany(d))continue;int q=id[d];auto&pl=places(q);if(gd[off[q]+rankK(pl,k)]){r5[i]|=1<<w;nr++;if(tot(d)<=4)few[i]|=1<<w;}}
  vector<unsigned> st;for(size_t i=0;i<N;i++)if(r5[i])st.push_back(i);if(st.empty())continue;
  vector<u8> F(N,0);vector<unsigned> q;unsigned p=st[rng()%st.size()];
  for(int w=0;w<2;w++){q.clear();q.push_back(p*2+w);F[p]|=1<<(3*w);for(size_t i=0;i<q.size();i++){unsigned a=q[i]>>1;int sd=q[i]&1;u64 k=P[a];for(int x=0;x<n;x++){int v=(k>>(4*x))&15;if(!v||((v-1)>>2)!=sd)continue;int kd=(v-1)&3;u64 b=k&~((u64)15<<(4*x));auto push=[&](int e){unsigned z=find(b|((u64)v<<(4*e)));u8 bit=1<<(2*w+1-sd);if(!(F[z]&bit)){F[z]|=bit;q.push_back(z*2+1-sd);}};if(kd==3){for(int e:kn[x])if(!((k>>(4*e))&15))push(e);}else{int d0=kd==0?0:4;for(int d=d0;d<d0+4;d++)for(int e:ray[x*8+d]){if((k>>(4*e))&15)break;push(e);}}}}}
  bool sym=F[p]==15;u8 fw=0;size_t out=0;vector<char> A(n*0+ws.size()*8,0);for(size_t i=0;i<N;i++){if(F[i]==15){fw|=few[i];}else if(r5[i])out++;}
  tested++;bool B=fw==(1<<ws.size())-1;if(!B)badB++;if(out||!sym)badOne++;
  size_t in=0;for(size_t i=0;i<N;i++)in+=F[i]==15;
  printf("content ");for(int z:c)printf("%d",z);printf(" men %d placements %zu R5 %zu component %zu both sides %d (B) every window %d R5 outside component %zu\n",m,N,st.size(),in,sym,B,out);fflush(stdout);}
 printf("END shape %d tested %ld, (B) fails %ld, R5 not one component %ld\n",shape,tested,badB,badOne);}
