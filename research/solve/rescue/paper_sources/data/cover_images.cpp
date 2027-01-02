// share of test positions decided by a box library (4 symmetries). args: k test boxes...
// a position counts if it lies in the box and every move of the winner in the box's strategy is legal there.
#include "box.hpp"
struct L{Bx b;int mode,c,t,id;T w;vector<pair<Mv,T>>r;};
static bool conc(const Bx&p,int c,const T&w);
static Bx mv(const Bx&p,Mv m,int c){Bx x=p;M q=p.m[m.s];x.m[m.s]=E0;x.m[m.d]=m.p?bit(c,m.p):q;if(m.s==p.k[c])x.k[c]=m.d;return x;}
static bool concL(const Bx&p,int l,const vector<pair<Mv,T>>&r){for(auto&e:r){M q=p.m[e.first.s];if(!SUB(q,all(l)))continue; // the reply may not exist on this board
  int kd=__builtin_ctz(q)-6*l; // geometry of the reply: path must be open
  int dx=e.first.d%8-e.first.s%8,dy=e.first.d/8-e.first.s/8;if(kd!=N){int g=max(abs(dx),abs(dy));bool ok=true;for(int i=1;i<g;i++)ok&=p.m[e.first.s+i*(8*dy/g+dx/g)]==E0;if(!ok)continue;if(kd==R&&dx&&dy)continue;if(kd==B&&!(dx&&dy))continue;if(kd==P&&dx==0&&p.m[e.first.d]!=E0)continue;}
  if(p.m[e.first.d]&all(l))continue;Bx x=mv(p,e.first,l);if(!defSafe(x,l^1,x.k[l]))continue;if(!conc(x,l^1,e.second))return false;}return true;}
static bool conc(const Bx&p,int c,const T&w){Bx x=mv(p,w->w,c);if(!defSafe(x,c^1,x.k[c]))return false;return concL(x,c^1,w->r);}
static int bad=0;
int main(int a,char**v){tab();int k=atoi(v[1]);vector<vector<L>>I(64*4);int n=0;vector<string>lines;for(int z=3;z<a;z++){ifstream f(v[z]);string s;while(getline(f,s)){lines.push_back(s);istringstream i(s);int t,md,kw,kb;double p;i>>t>>md>>kw>>kb>>p>>hex;Bx b;for(auto&m:b.m){unsigned x;i>>x;m=x;}int id=n++;
  for(int h=0;h<IM;h++)for(int c=0;c<IM;c++){L y;y.id=id;y.mode=md;int f=(h?7:0)^(c?56:0);for(int q=0;q<64;q++){M m=b.m[q];if(c)m=(m&1)|(m>>6&0x7e)|(m&0x7e)<<6;y.b.m[q^f]=m;}
   y.t=t^c;int w=kw<0?-1:kw^f,B=kb<0?-1:kb^f;if(c)swap(w,B);y.b.k[0]=w;y.b.k[1]=B;y.c=md?y.t^1:y.t;cnt=0;capn=100000;
   if(md){if(!lost(y.b,y.t,k,&y.r)){bad++;continue;}}else{y.w=win(y.b,y.t,k);if(!y.w){bad++;continue;}}
   I[(y.t*2+md)*64+y.b.k[y.c^1]].push_back(y);}}}
 ifstream f(v[2]);string s;double W=0,H=0,V=0;long N=0;vector<double>hit(n);while(getline(f,s)){Bx b;int t;fenBox(s,b,t);double w=1./stoi(s.substr(s.rfind(' ')+1));W+=w;V+=w*w;N++;
  for(int md=0;md<2;md++){{istringstream q(s);string z;for(int i=0;i<4;i++)q>>z;if(md&&z!="-")continue;}bool h=false;int lk=b.k[md?t:t^1];for(auto&y:I[(t*2+md)*64+lk]){bool ok=true;for(int q=0;q<64&&ok;q++)ok=b.m[q]&y.b.m[q];if(!ok)continue;if(md?concL(b,t,y.r):conc(b,t,y.w)){h=true;hit[y.id]+=w;break;}}if(h){H+=w;cerr<<s<<"\n";break;}}}
 double q=H/W;printf("rejected %d; boxes %d test %ld covered %.5f +- %.5f, about %.3g positions\n",bad/(IM*IM),n,N,q,1.96*sqrt(q*(1-q)*V)/W,q*4.82e44);
 ofstream o("used.txt");vector<int>ix(n);iota(ix.begin(),ix.end(),0);sort(ix.begin(),ix.end(),[&](int x,int y){return hit[x]>hit[y];});for(int i:ix)if(hit[i]>0)o<<hit[i]<<" "<<lines[i]<<"\n";}
