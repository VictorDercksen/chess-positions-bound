// Lean certificates. usage: export fen|box k max first < input
#include "box.hpp"
static const char*KN[7]={"","pawn","knight","bishop","rook","queen","king"};
static string pk(int p){return p?string("(some .")+KN[p]+")":"none";}
static string hx(const Bx&b){string r="0x";char t[8];for(int q=63;q>=0;q--){sprintf(t,"%04x",b.m[q]);r+=t;}return r;}
static ull nodesOut;
static string out(const Bx&b,int c,const T&t){nodesOut++;Mv w=t->w;Bx x=b;M mv=b.m[w.s];x.m[w.s]=E0;x.m[w.d]=w.p?bit(c,w.p):mv;if(w.s==b.k[c])x.k[c]=w.d;int l=c^1,kt=b.k[l];
 string sh;if(mv==bit(c,N))sh=".knight";else if(mv==bit(c,K))sh=".king";else if(mv==bit(c,P))sh=(w.s%8==w.d%8)?".push":".cap";else for(int d=0;d<8;d++)for(int*q=RY[w.s][d];*q>=0;q++)if(*q==w.d)sh="(.line "+to_string(array<int,8>{0,2,1,3,4,5,6,7}[d])+")";
 // order of directions here: E N W S ; NE SE NW SW   Lean: E W N S ; NE SE NW SW
 vector<Hit>h;defAtt(x,c,kt,&h);size_t bi=0;for(size_t i=1;i<h.size();i++)if(h[i].n<h[bi].n)bi=i;int a=h[bi].a;string hs;
 bool kn=false,pn=false;for(int i=0;i<8;i++)kn|=NT[kt][i]==a;for(int i=0;i<2;i++)pn|=pat(kt,c,i)==a&&x.m[a]==bit(c,P);
 if(kn)hs="(.knight "+to_string(a)+")";else if(pn)hs="(.pawn "+to_string(a)+")";else for(int d=0;d<8;d++)for(int*q=RY[kt][d];*q>=0;q++)if(*q==a)hs="(.line "+to_string(array<int,8>{0,2,1,3,4,5,6,7}[d])+")";
 string r="(.node "+to_string(w.s)+" "+to_string(w.d)+" "+pk(w.p)+" "+sh+" "+hs+" [";bool f=true;
 for(auto&z:t->r){r+=f?"":", ";f=false;Mv m=z.first;r+="("+to_string(m.s+64*m.d+4096*m.p)+", "+out(z.second->at,c,z.second)+")";}
 return r+"])";}
int main(int a,char**v){tab();string md=v[1];int k=atoi(v[2]),mx=atoi(v[3]),id=atoi(v[4]);string s;int n=0;ull tot=0;
 cout<<"import ChessSolve.BoxCheck\n\nnamespace Chess.Box\n\n";
 while(n<mx&&getline(cin,s)){Bx b;int t;bool st=md=="fen";int kw;
  if(st){fenBox(s,b,t);}else{istringstream i(s);int m;double p;if(v[5][0]=='u'){double z;i>>z;}i>>t>>m;if(m)continue;int x,y;i>>x>>y>>p>>hex;b.k[0]=x;b.k[1]=y;for(auto&q:b.m){unsigned u;i>>u;q=u;}}
  cnt=0;capn=200000;T w=win(b,t,k);if(!w)continue;n++;nodesOut=0;string tr=out(b,t,w);tot+=nodesOut;string c=t?".black":".white";
  if(st)cout<<"/-- `"<<s<<"` -/\ntheorem pos"<<id+n<<" : win true "<<c<<" "<<tr<<"\n  "<<hx(b)<<" "<<(int)b.k[t^1]<<" = true := by decide +kernel\n\n";
  else cout<<"theorem box"<<id+n<<" : win false "<<c<<" "<<tr<<"\n  "<<hx(b)<<" "<<(int)b.k[t^1]<<" = true := by decide +kernel\n\n";}
 cout<<"end Chess.Box\n";cerr<<"positions "<<n<<" nodes "<<tot<<"\n";}
