#include "tb5.hpp"
#include <sys/stat.h>
static TB tb;static TB5 T5;static vector<uint8_t> cur;static int CC;
static bool dec(const array<int,3>&q,size_t r,Pos&x){int s2=r%25;r/=25;int s1=r%25;r/=25;int s0=r%25;r/=25;int k1=r%25;r/=25;int k0=r%25;r/=25;memset(&x,0,sizeof x);x.t=r;auto put=[&](int a,int k,int z){if((x.o[0]|x.o[1])>>z&1||(k==P&&(z<5||z>=20)))return false;x.o[a]|=1u<<z;x.p[a][k]|=1u<<z;return true;};if(q[0]==q[1]&&s0>s1)return false;return put(0,K,k0)&&put(1,K,k1)&&put(0,q[0],s0)&&put(0,q[1],s1)&&put(1,q[2],s2)&&!chk(x,x.t^1);}
static int val(const Pos&y){if(TB::men(y)==5){int c;size_t i;TB5::loc(y,T5,c,i);return c==CC?cur[i]:T5.v[c][i>>2]>>(2*(i&3))&3;}return tb.get(y);}
static int eval(const Pos&x){Mv l[200];int n=gen(x,l),m=0,r=1;for(int j=0;j<n;j++){Pos y=mk(x,l[j]);if(chk(y,x.t))continue;m++;int g=val(y);if(g==1)return 3;if(g==2)r=2;}return m?r:(chk(x,x.t)?1:2);}
int main(int a,char**av){init();tb.layout(2);{ifstream f("tb.bin",ios::binary);for(auto&q:tb.v)f.read((char*)q.data(),q.size());}
 int part=atoi(av[1]);// 0/1: which half of the independent work; configs wait for their dependencies on disk
 mkdir("t5",0755);auto fn=[](int c){return "t5/"+to_string(c);};auto load=[&](int c){while(T5.v[c].empty()){ifstream f(fn(c),ios::binary);if(f){vector<uint8_t> d((TB5::NN+3)/4);f.read((char*)d.data(),d.size());T5.v[c]=d;}else sleep(2);}};
 for(size_t c=part;c<T5.cf.size();c+=2){{ifstream f(fn(c));if(f)continue;}auto q=T5.cf[c];CC=c;for(int i=0;i<3;i++)if(q[i]==P)for(int k=1;k<5;k++){auto z=q;z[i]=k;if(z[0]>z[1])swap(z[0],z[1]);load(T5.id[z[0]][z[1]][z[2]]);}
  time_t t0=time(0);cur.assign(TB5::NN,0);vector<uint32_t> qu;Pos x;for(size_t i=0;i<TB5::NN;i++)if(dec(q,i,x))cur[i]=2;
  for(size_t i=0;i<TB5::NN;i++)if(cur[i]==2){dec(q,i,x);int r=eval(x);if(r!=2){cur[i]=r;qu.push_back(i);}}
  for(size_t h=0;h<qu.size();h++){dec(q,qu[h],x);bool lost=cur[qu[h]]==1;int s=x.t^1;B32 occ=x.o[0]|x.o[1];for(int k=0;k<6;k++)for(B32 b=x.p[s][k];b;b&=b-1){int z=__builtin_ctz(b);B32 f;if(k==P){int d=z+(s?5:-5);f=(d>=5&&d<20)?1u<<d:0;}else f=k==N?NA[z]:k==K?KA[z]:k==B?slide(z,occ,4,8):k==R?slide(z,occ,0,4):slide(z,occ,0,8);for(f&=~occ;f;f&=f-1){B32 w=(f&-f)|1u<<z;Pos y=x;y.t=s;y.o[s]^=w;y.p[s][k]^=w;if(chk(y,s^1))continue;int cc;size_t i;TB5::loc(y,T5,cc,i);if(cur[i]!=2)continue;int r=lost?3:eval(y);if(r!=2){cur[i]=r;qu.push_back(i);}}}}
  vector<uint8_t> d((TB5::NN+3)/4);size_t n[4]={};for(size_t i=0;i<TB5::NN;i++){d[i>>2]|=cur[i]<<(2*(i&3));n[cur[i]]++;}{ofstream o(fn(c)+".tmp",ios::binary);o.write((char*)d.data(),d.size());}rename((fn(c)+".tmp").c_str(),fn(c).c_str());T5.v[c]=d;printf("%zu K%c%cvK%c loss %zu draw %zu win %zu  %lds\n",c,"PNBRQ"[q[0]],"PNBRQ"[q[1]],"PNBRQ"[q[2]],n[1],n[2],n[3],time(0)-t0);fflush(stdout);}
}
