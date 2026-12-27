// referee: own membership test (own reading of the text, only the closing program skelTest of point 5 and the shape of A, C are the author's) and own Monte Carlo.
// usage: mc list draws seed out mode ; list: lines "file index value"; out: file index value draws members nogood ; compares with the author's member() on the way
#include "../v3/v3a/member3.hpp"
#include "../v3/v3a/good3.hpp"
#undef FOR
namespace ref{
#include "e.hpp"
}
#undef FOR
#define FOR(s,x) for(u64 _b##s=(x),s;_b##s&&(s=__builtin_ctzll(_b##s),true);_b##s&=_b##s-1)
static vector<u64> BAD;static void loadBad(){FILE*h=fopen("/home/claude/r3/tracks/check_v2/bad0.bin","rb");fseek(h,0,SEEK_END);size_t n=ftell(h)/8;rewind(h);BAD.resize(n);if(fread(&BAD[0],8,n,h)!=n)exit(1);fclose(h);}
static bool badp(const int*B,u64 W,u64 occ){int s0=__builtin_ctzll(W);bool wide=W>>(s0+3)&1;int x0=s0&7,y0=s0>>3;bool light=(x0+y0)&1;u64 key=0;FOR(q,W&occ){int dx=(q&7)-x0,dy=(q>>3)-y0;if(!wide)swap(dx,dy);if(light)dx=3-dx;int cell=dx*3+dy;int k=B[q]&3,ty=(k<2?0:k==3?3:((dx+dy)&1?2:1))+4*(B[q]>>2);key|=(u64)(ty+1)<<(4*(11-cell));}return binary_search(BAD.begin(),BAD.end(),key);}
// 0 member, 1 member but placement not good, else reason
struct PH{size_t operator()(const pair<u64,u64>&p)const{u64 h=p.first*0x9E3779B97F4A7C15ull;h^=h>>29;h+=p.second;h*=0xBF58476D1CE4E5B9ull;return h^(h>>31);}};static unordered_map<pair<u64,u64>,SkelRes,PH> CH;
static int mine(const Tr&q,const vector<Ln>&L,const int*B){using namespace ref;int a=q.a,b=q.b,x=q.x,K[2]={a,b};u64 occ=0;int n[2][5]={};for(int s=0;s<64;s++)if(B[s]>=0){occ|=BB(s);int k=B[s]&3;n[B[s]>>2][k==2?(ref::DARK>>s&1?2:4):k]++;}
 int w=2;for(int i=0;i<5;i++)w+=n[0][i];for(int c=0;c<2;c++)if(n[c][0]<1||n[c][1]<2||n[c][3]<2||n[c][2]<1||n[c][4]<1)return 2;if(n[0][2]+n[1][2]>4||n[0][4]+n[1][4]>4||w<12||w>16||(w==16&&n[1][2]==3&&n[1][4]==3))return 2;
 u64 F=0,seen=0;int sum=0;map<int,int> dist;for(int i=0;i<2;i++){FOR(s,ref::NA[K[i]]&occ)if(B[s]==(1-i)*4+3)return 3;for(int d=0;d<8;d++){int j=0;for(;j<ref::RN[K[i]][d];j++){int s=ref::RY[K[i]][d][j];if(s==x||s==K[1-i]){break;}if(B[s]>=0){int k=B[s]&3;if((B[s]>>2)!=i&&la(d,k))return 3;F|=BB(s);dist.emplace(s,j);break;}seen|=BB(s);}int s=j<ref::RN[K[i]][d]?ref::RY[K[i]][d][j]:-1;if(s<0||s==x||s==K[1-i])sum+=j;}}
 for(auto&e:dist)sum+=e.second;(void)sum;
 // sum of the distances: a first man of both kings counts once, with the first line in program order; only the bound 16 matters
 if(sum>16)return 4;
 S s=S();s.K[0]=a;s.K[1]=b;s.P=x;s.pc=0;s.F=F;vector<u64> c;comps(freeSq(s),c);u64 R0=0;for(u64 r:c)if(ref::pop(r)>ref::pop(R0))R0=r;if(ref::pop(R0)<16||25-ref::pop(F)>ref::pop(R0)-8)return 5;
 pair<u64,u64> key{F,seen};auto it=CH.find(key);if(it==CH.end()){SkelRes r;r.ok=skelTest(q,seen,F,L,r);if(CH.size()>200000)CH.clear();it=CH.emplace(key,r).first;}const SkelRes&r=it->second;if(!r.ok)return 6;if(r.R0!=R0)return 99;if(r.E&occ)return 7;
 Sig sg;setth(sg,q,r);for(int k=0;k<2;k++){int N=0,Q=0,b1[2]={},b2[2]={},q2=0;FOR(z,occ)if((B[z]>>2)==k){int kd=B[z]&3,l=!(ref::DARK>>z&1);if(!(F>>z&1)){if(kd==3)N++;else if(kd<2)Q++;else b1[l]++;}if(!((F&(ref::KG[K[1-k]]|q.lam))>>z&1)){if(kd==2)b2[l]++;else q2++;}}
  const Dem&D=r.D[k];int nt=q.nt[k]%10+q.nt[k]/10;if(N<1+D.n+nt||Q<1+D.qr||Q+N<D.o+D.qr+D.n+max(0,D.d-b1[0])+max(0,D.l-b1[1])+2+nt||b2[0]<1||b2[1]<1||q2<sg.t[k].nd[(min(b2[0],3)-1)*3+min(b2[1],3)-1]+2+nt)return 8;}
 u64 A=R0&~r.E;int w1=-1,w2=-1;for(size_t i=0;i<WI.size()&&w2<0;i++)if(!(WI[i]&~A)){if(w1<0)w1=i;for(size_t j=i+1;j<WI.size();j++)if(!(WI[j]&~A)&&!(WI[i]&WI[j])){w1=i;w2=j;break;}}
 for(int v:{w1,w2})if(v>=0){int m=0,d=0,l=0,o[2]={},nn=0;FOR(z,WI[v]&occ){m++;int k=B[z]&3;if(k==2)(ref::DARK>>z&1?d:l)++;else o[B[z]>>2]++,nn+=k!=3;}if(m<=6&&d<=2&&l<=2&&o[0]&&o[1]&&nn)return badp(B,WI[v],occ)?1:0;}return 9;}
static int his(const Tr&q,const int*B){MRes m=member(q,B,16);if(!m.ok)return 2;return GW::good(B,WM[m.w[m.which]])?0:1;}
int main(int c,char**v){ini();ref::init();loadBad();long N=atol(v[2]);mt19937_64 g(atoi(v[3]));vector<vector<Tr>> G(4);for(int f=0;f<4;f++)G[f]=readtr(("../v3/v3a/g1_"+to_string(f)+".txt").c_str(),"../v3/v3a/fin.txt",f);
 set<pair<int,int>> done;{ifstream i(v[4]);string l;while(getline(i,l)){int f,k;if(sscanf(l.c_str(),"%d %d",&f,&k)==2)done.insert({f,k});}}
 FILE*o=fopen(v[4],"a");ifstream in(v[1]);int f,k;double val;long df=0,cmp=0;int mode=c>5?atoi(v[5]):0;while(in>>f>>k>>val){if(done.count({f,k}))continue;Tr q=G[f][k];CH.clear();auto L=lines(q.a,q.b,q.x);vector<int> fs;for(int s=0;s<64;s++)if(s!=q.a&&s!=q.b&&s!=q.x)fs.push_back(s);long m=0,ng=0;map<int,long> why;for(long t=0;t<N;t++){int B[64];for(int&x:B)x=-1;u64 r=0;int left=0;for(int i=0;i<25;i++){int j=i+(g()>>32)%(61-i);swap(fs[i],fs[j]);if(!left){r=g();left=21;}B[fs[i]]=r&7;r>>=3;left--;}int a=mine(q,L,B);if(a==0)m++;if(a==1)ng++;why[a]++;
   if(a==99||(mode&&(a<2||a>=5))){cmp++;int h=his(q,B);if(min(a,2)!=h){df++;if(df<5)printf("DIFF %d %d mine %d his %d\n",f,k,a,h);}}}
  fprintf(o,"%d %d %.10e %ld %ld %ld\n",f,k,val,N,m,ng);fflush(o);if(mode){printf("%s%s%s N %ld m %ld |",nm(q.a).c_str(),nm(q.b).c_str(),nm(q.x).c_str(),N,m);for(auto&w:why)printf(" %d:%ld",w.first,w.second);puts("");}}
 printf("compared with the author's program %ld, differences %ld\n",cmp,df);}
