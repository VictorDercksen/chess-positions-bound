// Exact count for a given order when paths may depend on the state (which waiting men are gone).
// usage: exact config [N sq]... : extra men  col kind sq (new single chains, or same chain if kind equal to an existing single one)
#define main main_opt
#include "opt2.cpp"
#undef main
struct Ex{ // flags
  bool stay=true,cond=true; };
D exactc(const Cfg&c,Ex ex,bool box,bool verbose=false){auto S=srcs(c);int nc=c.okind.size()+2;vector<int>rad(nc),w(nc);rad[0]=rad[1]=6;for(int h=2;h<nc;h++)rad[h]=c.okind[h-2].size()+1;int Z=1;for(int h=0;h<nc;h++){w[h]=Z;Z*=rad[h];}
 U src=0;int at[64];memset(at,-1,sizeof at);for(size_t j=0;j<S.size();j++){src|=1ULL<<S[j].pos;at[S[j].pos]=j;}
 vector<int>first(nc);for(size_t j=0;j<S.size();j++)if(S[j].idx==0)first[S[j].chain]=j;
 vector<U> un(Z);vector<array<unsigned char,14>> dg(Z);for(int q=0;q<Z;q++){U u=0;for(int h=0;h<nc;h++){int d=q/w[h]%rad[h];dg[q][h]=d;for(int m=d;m+1<rad[h];m++)u|=1ULL<<S[first[h]+m].pos;}un[q]=u;}
 vector<D> V(Z,1.0),W(Z);U rem=0;
 for(int i=(int)c.order.size()-1;i>=0;i--){int t=c.order[i];U T=1ULL<<t;
  #pragma omp parallel for
  for(int q=0;q<Z;q++){auto&g=dg[q];
   if(un[q]&T){int j=at[t];D v=V[q];if(ex.stay&&g[S[j].chain]==S[j].idx)v=max(v,V[q+w[S[j].chain]]);W[q]=v;continue;}
   D v=V[q];U E0=ex.cond?(rem&~un[q])|T:(rem&~src)|T;U f[2][4]; for(int k=0;k<4;k++)f[0][k]=0;
   bool done[2][4]={{0}};
   D best[2][4]={{0}};
   for(int h=0;h<nc;h++){int m=g[h];if(m+1>=rad[h])continue;int j=first[h]+m;auto&s=S[j];if(!(rem>>s.pos&1))continue;D z=V[q+w[h]];if(z==0)continue;int a=s.col;U E=E0;
     auto fl=[&](int k){if(!done[a][k]){U bad=k==N?(a?NB:NW):0;f[a][k]=(bad&T)?0:flood(k,t,E&~bad);done[a][k]=true;}return f[a][k];};
     if(s.kind==P){int d=a?-8:8,x=s.pos;bool ok=true;while(true){x+=d;if(!(E>>x&1)){ok=false;break;}if(x/8==(a?0:7))break;}if(!ok)continue;
       for(int k=0;k<4;k++)if(z>best[a][k]&&(fl(k)>>x&1))best[a][k]=z;}
     else{int k=s.kind;if(z>best[a][k]){U bad=k==N?(a?NB:NW):0;if((att(k,s.pos,E&~bad)&fl(k)))best[a][k]=z;}}}
   for(int a=0;a<2;a++)for(int k=0;k<4;k++)v+=best[a][k];W[q]=v;}
  swap(V,W);rem|=T;}
 if(!box)return 8*V[0];
 // box codes: three squares per side filled by originals of the stock (bishops on their colour), g1 dark, h2 dark, g2 light
 vector<int> codes[2];for(int a=0;a<2;a++){for(int x=0;x<64;x++){int q=0;bool ok=true;int sq[3]={a?48:6,a?57:15,a?49:14};for(int i=0;i<3&&ok;i++){int k=x>>(2*i)&3;ok=false;for(int h=2;h<nc;h++){int j=first[h];if(S[j].col!=a)continue;int d=q/w[h]%rad[h];if(d+1>=rad[h]||S[j+d].kind!=k)continue;if(k==B&&((S[j+d].pos/8+S[j+d].pos)&1)!=((sq[i]/8+sq[i])&1))continue;q+=w[h];ok=true;break;}}if(ok)codes[a].push_back(q);}}
 if(verbose)printf("box codes %zu %zu\n",codes[0].size(),codes[1].size());
 D t=0,mx=0;for(int x:codes[0])for(int y:codes[1]){t+=V[x+y];mx=max(mx,V[x+y]);}if(verbose)printf("largest single %.3e\n",8*mx);return 8*t;}
Cfg readc(const char*fn){Cfg c;ifstream f(fn);string l,bl;D bb=0;while(getline(f,l)){D v=atof(l.c_str());if(v>bb){bb=v;bl=l;}}istringstream g(bl);string t;int n;g>>t>>t>>c.tw[0]>>c.tw[1]>>t>>c.tb[0]>>c.tb[1]>>t;for(int&x:c.wo)g>>x;g>>t;for(int&x:c.bo)g>>x;g>>t>>n;while(n--){int a,m;g>>a>>m;vector<int>u(m),v(m);for(int i=0;i<m;i++)g>>u[i]>>v[i];c.ocol.push_back(a);c.okind.push_back(u);c.opos.push_back(v);}g>>t>>n;c.order.resize(n);for(int&x:c.order)g>>x;return c;}
#ifndef NOMAIN
int main(int ac,char**av){for(int s=0;s<64;s++)for(int a=-2;a<=2;a++)for(int b=-2;b<=2;b++)if(abs(a*b)==2){int x=s%8+a,y=s/8+b;if(x>=0&&x<8&&y>=0&&y<8)knm[s]|=1ULL<<(8*y+x);}
 Cfg c=readc(av[1]);
 printf("static        %.4e\n",exactc(c,{false,false},false));printf("static+stay   %.4e\n",exactc(c,{true,false},false));printf("cond          %.4e\n",exactc(c,{false,true},false));printf("cond+stay     %.4e\n",exactc(c,{true,true},false));fflush(stdout);
 if(ac>2){ // extra men: per side N, dark B, light B on random free late squares
  rng.seed(atoi(av[2]));auto inuse=[&](int s){for(auto&x:srcs(c))if(x.pos==s)return true;return false;};
  for(int a=0;a<2;a++){for(size_t h=0;h<c.okind.size();h++)if(c.ocol[h]==a&&c.okind[h][0]==N){c.okind[h].push_back(N);c.opos[h].push_back(-1);}
   for(int z=0;z<2;z++){c.ocol.push_back(a);c.okind.push_back({B});c.opos.push_back({-1});}}
  for(size_t h=0;h<c.opos.size();h++)for(size_t m=0;m<c.opos[h].size();m++)if(c.opos[h][m]<0){int col=h>=6?(int)(h-6)%2:-1;int s;do{s=c.order[26+rnd(26)];}while(inuse(s)||(col>=0&&((s/8+s)&1)!=col)||((c.okind[h][0]==N)&&((c.ocol[h]?NB:NW)>>s&1)));c.opos[h][m]=s;}
  printf("full stock, one box code, static+stay %.4e\n",exactc(c,{true,false},false));
  printf("full stock, all box codes, static     %.4e\n",exactc(c,{true,false},true,true));fflush(stdout);
  printf("full stock, all box codes, cond+stay  %.4e\n",exactc(c,{true,true},true,true));}
}
#endif
