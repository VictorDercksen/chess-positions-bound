// ckpt pack OUT IN...   merge 12-byte search checkpoints (8-byte hash, 4-byte move record); for a repeated hash the last file wins
// ckpt unpack IN OUT    back to the 12-byte records the solver reads (sorted by hash)
// packed: "CKP1", count, then hash differences as variable-length integers, then the four move bytes in four columns
#include <bits/stdc++.h>
using namespace std;typedef uint64_t U;
#pragma pack(push,4)
struct R{U h;uint8_t m[4];};
#pragma pack(pop)
static_assert(sizeof(R)==12);
static vector<R> rd(const char*f){ifstream i(f,ios::binary|ios::ate);size_t n=i.tellg();if(!i||n%12){fprintf(stderr,"%s: bad size %zu\n",f,n);exit(1);}vector<R> v(n/12);i.seekg(0);i.read((char*)v.data(),n);return v;}
int main(int a,char**v){string c=v[1];if(c=="pack"){vector<R> x;for(int i=3;i<a;i++){auto y=rd(v[i]);size_t st[256]={};for(auto&r:y)st[r.m[3]]++;
   stable_sort(y.begin(),y.end(),[](auto&p,auto&q){return p.h<q.h;});vector<R> z;z.reserve(x.size()+y.size()/4);size_t p=0,q=0,nw=0;while(p<x.size()||q<y.size()){if(q==y.size()||(p<x.size()&&x[p].h<y[q].h)){z.push_back(x[p++]);continue;}U h=y[q].h;while(q+1<y.size()&&y[q+1].h==h)q++;if(p<x.size()&&x[p].h==h)p++;else nw++;z.push_back(y[q++]);}
   x.swap(z);printf("%s records %zu new %zu total %zu |",v[i],y.size(),nw,x.size());for(int k=0;k<256;k++)if(st[k])printf(" st%d:%zu",k,st[k]);puts("");fflush(stdout);}
  ofstream o(v[2],ios::binary);o.write("CKP1",4);U n=x.size();o.write((char*)&n,8);string b;b.reserve(n*7);U l=0;for(auto&r:x){U d=r.h-l;l=r.h;while(d>127){b+=char(d|128);d>>=7;}b+=char(d);}for(int k=0;k<4;k++)for(auto&r:x)b+=char(r.m[k]);o.write(b.data(),b.size());return o?0:1;}
 ifstream i(v[2],ios::binary);char g[4];U n;i.read(g,4);i.read((char*)&n,8);if(memcmp(g,"CKP1",4))return puts("not a packed file"),1;string b((istreambuf_iterator<char>(i)),{});vector<R> x(n);size_t p=0;U l=0;for(auto&r:x){U d=0;for(int s=0;;s+=7){uint8_t c=b[p++];d|=U(c&127)<<s;if(c<128)break;}l+=d;r.h=l;}for(int k=0;k<4;k++)for(auto&r:x)r.m[k]=b[p++];ofstream o(v[3],ios::binary);o.write((char*)x.data(),n*12);return o&&p==b.size()?0:1;}
