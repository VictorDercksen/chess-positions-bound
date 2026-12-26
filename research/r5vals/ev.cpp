// ev F R ... : values of the evaluation of all pairs, same arithmetic as ev.py; prints "FR v0 .. v31 total". Data from dump.lean.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <string>
#include <fstream>
#include <sstream>
#include <array>
using namespace std; typedef unsigned long ul;
extern "C"{ struct Z{int a,s;ul*d;};
void __gmpz_init(Z*);void __gmpz_clear(Z*);void __gmpz_set(Z*,const Z*);void __gmpz_add(Z*,const Z*,const Z*);void __gmpz_mul_ui(Z*,const Z*,ul);
void __gmpz_addmul_ui(Z*,const Z*,ul);void __gmpz_mul(Z*,const Z*,const Z*);void __gmpz_mul_2exp(Z*,const Z*,ul);void __gmpz_fdiv_q_2exp(Z*,const Z*,ul);void __gmpz_and(Z*,const Z*,const Z*);
int __gmpz_set_str(Z*,const char*,int);char*__gmpz_get_str(char*,int,const Z*);void __gmpz_sub_ui(Z*,const Z*,ul);void __gmpz_cdiv_q(Z*,const Z*,const Z*);void __gmpz_set_ui(Z*,ul);void __gmpz_swap(Z*,Z*);}
struct I{Z z;I(){__gmpz_init(&z);}I(const I&o){__gmpz_init(&z);__gmpz_set(&z,&o.z);}I(I&&o){__gmpz_init(&z);__gmpz_swap(&z,&o.z);}I&operator=(const I&o){__gmpz_set(&z,&o.z);return*this;}I&operator=(I&&o){__gmpz_swap(&z,&o.z);return*this;}~I(){__gmpz_clear(&z);}
 I(ul x){__gmpz_init(&z);__gmpz_set_ui(&z,x);}};
I operator+(const I&a,const I&b){I r;__gmpz_add(&r.z,&a.z,&b.z);return r;}
I operator*(const I&a,ul b){I r;__gmpz_mul_ui(&r.z,&a.z,b);return r;}
I operator*(const I&a,const I&b){I r;__gmpz_mul(&r.z,&a.z,&b.z);return r;}
I operator<<(const I&a,ul b){I r;__gmpz_mul_2exp(&r.z,&a.z,b);return r;}
I operator>>(const I&a,ul b){I r;__gmpz_fdiv_q_2exp(&r.z,&a.z,b);return r;}
I operator&(const I&a,const I&b){I r;__gmpz_and(&r.z,&a.z,&b.z);return r;}
string str(const I&a){char*c=__gmpz_get_str(0,10,&a.z);string s=c;free(c);return s;}
const int W=176,R=8*W;const string D="/home/claude/r3/tracks/lean5/vals/";
I ones(ul k){I r=I(1)<<k;__gmpz_sub_ui(&r.z,&r.z,1);return r;}
I M[4],rep[41];
struct C{int k,t;ul e,o,w;int p;};
struct Row{int r;vector<pair<int,int>> q[28];};
vector<Row> rows[8];vector<I> top;
struct File{int kg,s;vector<C> c;};map<array<int,5>,File> cells;map<array<int,4>,I> ew;
I op(const C&c,const I&a,const I*b,const I*x){
 if(c.k==0){I y=(c.e==1&&c.o==8)?a+(a>>(R-3)):a*c.e+((a*c.o)>>R);if(c.p)__gmpz_addmul_ui(&y.z,&b->z,c.e);return y;}
 ul h=(ul)W<<c.t;const I&m=M[c.t];
 if(c.k==1||c.k==2){I l=a&m;I y=a*c.e+((l*c.o+((l*c.w)<<h))>>R);if(c.k==2)b=x;if(c.p){I g=(*b&m)*c.e;y=y+g+(g<<h);}return y;}
 if(c.k==3||c.k==4){I y=a*c.e+(((a&m)*c.o+((a>>h)&m)*c.w)>>R);if(c.k==4)b=x;if(c.p)y=y+((*b&m)+((*b>>h)&m))*c.e;return y;}
 if(c.k==5)return a; if(c.k==6){I l=a&m;return l+(l<<h);} if(c.k==7)return (a&m)+((a>>h)&m);
 return ((a>>W)&M[3])<<W;}
// need: number of entries wanted
vector<I> run(const vector<C>&cs,size_t i,const vector<I>&S,const vector<vector<I>>&X,size_t want){
 if(i==cs.size()){return vector<I>(S.begin(),S.begin()+min(want,S.size()));}
 const C&c=cs[i];bool ux=c.k==2||c.k==4,ub=(c.k==0||c.k==1||c.k==3)&&c.p;
 vector<I> v=run(cs,i+1,S,X,want+(ub?1:0));vector<I> r;
 for(size_t j=0;j<want;j++){ if(ux){vector<I> x=run(cs,i+1,X.at(j),{},1);r.push_back(op(c,v.at(j),0,&x[0]));} else r.push_back(op(c,v.at(j),ub?&v.at(j+1):0,0));}
 return r;}
vector<I> step(int d,const File&f,const vector<I>&V,int mr){
 bool sp=false;for(auto&c:f.c)if(c.k==2||c.k==4)sp=true;int u=5-mr;
 I hi=rep[40]*ones(W-f.s);vector<I> rp;for(int r=0;r<41;r++)rp.push_back(rep[r]*ones(f.s));
 vector<I> out;out.reserve(rows[d].size());
 for(auto&r:rows[d]){auto sm=[&](const vector<pair<int,int>>&l){I s;for(auto&y:l)if(y.first==1)__gmpz_add(&s.z,&s.z,&V[y.second].z);else __gmpz_addmul_ui(&s.z,&V[y.second].z,y.first);return s;};
  vector<I> S;for(int j=0;j<7;j++){I a=sm(r.q[j]);if(f.kg){I b=(a>>(7*W))&M[3];a=b+(b<<W);}S.push_back(move(a));}
  vector<vector<I>> X;if(sp)for(int j=0;j<=mr;j++){int o=7;for(int i=0;i<j;i++)o+=6-i;X.emplace_back();for(int t=0;t<=u;t++)X[j].push_back(sm(r.q[o+t]));}
  I y=run(f.c,0,S,X,1)[0];if(f.kg)y=((y&M[3])+((y>>W)&M[3]))<<(7*W);
  out.push_back(((y+rp[r.r])>>f.s)&hi);}
 return out;}
int main(int ac,char**av){
 for(int t=0;t<4;t++)for(int i=0;i<320;i++)if(t<3?((i>>t)&1)==0:i%8==0)M[t]=M[t]+(ones(W)<<(W*i));
 for(int r=0;r<41;r++)for(int j=0;j<8*r;j++)rep[r]=rep[r]+(I(1)<<(W*j));
 string l;for(int d=0;d<8;d++){ifstream f(D+"rows"+to_string(d)+".txt");while(getline(f,l)){Row r;stringstream s(l);string p;getline(s,p,';');r.r=stoi(p);int i=0;while(getline(s,p,';')){stringstream q(p);int a,b;while(q>>a>>b)r.q[i].push_back({a,b});i++;}rows[d].push_back(r);}}
 {ifstream f(D+"top.txt");while(f>>l){I a;__gmpz_set_str(&a.z,l.c_str(),10);top.push_back(a);}}
 {ifstream f(D+"cells.txt");while(getline(f,l)){stringstream s(l);string p;getline(s,p,';');stringstream h(p);char c;int F,Rk,a,b;h>>c>>F>>Rk>>a>>b;if(c=='E'){string z;h>>z;I e;__gmpz_set_str(&e.z,z.c_str(),10);ew[{F,Rk,a,b}]=e;}
  else{int d;File x;h>>d>>x.kg>>x.s;while(getline(s,p,';')){stringstream q(p);C c;q>>c.k>>c.t>>c.e>>c.o>>c.w>>c.p;x.c.push_back(c);}cells[{F,Rk,a,b,d}]=x;}}}
 for(int i=1;i<ac;i++){int F=av[i][0]-'0',Rk=av[i][1]-'0';map<int,pair<vector<I>,int>> V;vector<I> v=top;int e=0;
  for(int d=7;d>2;d--){File&c=cells.at({F,Rk,100,0,d});v=step(d,c,v,Rk);e+=c.s;V[d]={v,e};}
  I tot;string o;for(int df=0;df<4;df++)for(int dr=0;dr<8;dr++){auto it=ew.find({F,Rk,df,dr});if(it==ew.end()){o+=" 0";continue;}
   v=V[df+3].first;e=V[df+3].second;for(int d=df+2;d>=0;d--){File&c=cells.at({F,Rk,df,dr,d});v=step(d,c,v,Rk);e+=c.s;}
   I z;for(int j=0;j<8;j++)z=z+((v[0]>>(W*j))&ones(W));o+=" "+str(z);I E=it->second<<24;I c;I n=z<<e;__gmpz_cdiv_q(&c.z,&n.z,&E.z);tot=tot+(c>>88);}
  printf("%c%c%s %s\n",av[i][0],av[i][1],o.c_str(),str(tot).c_str());fflush(stdout);}
}
