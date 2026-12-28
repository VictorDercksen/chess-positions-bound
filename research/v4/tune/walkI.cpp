// walks with knowledge between transitive nodes.  usage: walk9 k part parts : for every transitive node of the pawn set, from its canonical states by king steps (edge squares, and inner squares next to pawns on the a and h file) and pawn steps back to other transitive nodes
// needs all files nodesF/T<k>_*.txt; writes nodesF/W<k>_<i>.txt : "c a b a2 b2 w2 p2 use"
#define main main0
#include "transI.cpp"
#undef main
#include "pt17.hpp"
static map<Key,array<int,64>> TR;
// arrival at a transitive node: its own arrangement is made, the bookkeeping goes on
static bool arrive(St T,const array<int,64>&cl,Use&u){int cf[64];for(int i=0;i<64;i++)cf[i]=cl[i];QAs q1=qsave();Use u1=USE;for(int way=0;way<4;way++){qload(q1);USE=u1;St S=T;S.X=0;S.kp&=NB(S);if(canonN(S,way,cf)&&clean(S)){usefin();useout(S.bk);u=USE;return true;}}return false;}
static u64 okm(u64 pw){u64 e=0;for(int s=0;s<64;s++)if(edg(s))e|=bb(s);FOR(z,pw)if(z%8==0||z%8==7){int d=z%8==0?1:-1;for(int y=-1;y<2;y++){int r=z/8+y;if(r>0&&r<7)e|=bb(r*8+z%8+d);}}return e;}
// the best entries of a list are kept
static double scr(const Use&u){double s=0;for(int c=0;c<2;c++)s+=u.q[c][4]+.5*u.q[c][0]+.5*u.q[c][4+9+27]+2*u.n8[c]+u.n3[c];return s;}static void keepb(vector<Use>&L,const Use&u,size_t cap){for(auto&x:L)if(ule(x,u))return;for(size_t i=0;i<L.size();)if(ule(u,L[i]))L.erase(L.begin()+i);else i++;L.push_back(u);if(L.size()>cap){size_t b=0;for(size_t i=1;i<L.size();i++)if(scr(L[i])>scr(L[b]))b=i;L.erase(L.begin()+b);}}
int main(int ac,char**av){ini();HM=true;int k=atoi(av[1]),part=atoi(av[2]),parts=atoi(av[3]);int maxst=ac>4?atoi(av[4]):24,maxhit=ac>5?atoi(av[5]):5;
 vector<array<u64,2>> PS;for(int i=0;;i++){ifstream f("../cnt/nodesF/P"+to_string(k)+"_"+to_string(i)+".txt");if(!f.good())break;string t;u64 w,p;f>>t>>hex>>w>>p>>dec;PS.push_back({w,p});ifstream g("nodesI/T"+to_string(k)+"_"+to_string(i)+".txt");string l;while(getline(g,l))if(l[0]=='t'){int a,b,ns;istringstream is(l);char ch;is>>ch>>a>>b>>ns;array<int,64> cl;cl.fill(0);for(int q=0;q<ns;q++){int z,m;is>>z>>m;cl[z]=m;}for(int f2=0;f2<4;f2++){array<int,64> c2;c2.fill(0);for(int z=0;z<64;z++)if(cl[z]){int y=z;if(f2&1)y^=7;if(f2&2)y^=56;{int v=cl[z];if(f2&2){int m=v>>5;m=(m>>4|m<<4)&255;v=((v&31)^16)|m<<5;}c2[y]=v;}}TR[trk({w,p,a,b},f2)]=c2;}}}

 if(ac>1&&part<0){/* from the final positions of the schedules: kings a1, a8, own R a2, N b1, B or pawn b2; the same for Black; everything else unknown */
  FILE*o=fopen(("nodesI/H"+to_string(k)+".txt").c_str(),"w");int nh=0,no=0;set<pair<u64,u64>> hs;for(auto&q:PS){for(int f=0;f<4;f++){Key c=trk({q[0],q[1],0,56},f);if(homeP(c.w,c.p))hs.insert({c.w,c.p});}}
  for(auto&[w,p]:hs){nh++;T0=26-pc(w|p);St S;if(!closed(S,0,56,w,p)){printf("home %lx %lx not closed\n",w,p);continue;}
    auto fix=[&](int z,int id){if((w|p)>>z&1)return;S.id[z]=id;S.mb&=~bb(z);S.O|=bb(z);S.kp|=bb(z);};fix(sq("a2"),2);fix(sq("b1"),8);fix(sq("b2"),4);fix(sq("a7"),2<<4);fix(sq("b8"),8<<4);fix(sq("b7"),4<<4);if(!settle(S)){printf("home %lx %lx no region\n",w,p);continue;}bkstart(S);useclr();purge(S);usefin();useout(S.bk);const Use PU=USE;
    struct Nd{St S;Use u;};vector<Nd> N;map<Key,int> at;map<Key,vector<Use>> EE;N.push_back({S,PU});
    for(size_t q=0;q<N.size()&&(int)N.size()<maxst;q++){auto took=[&](const St&T){usefin();useout(T.bk);Use u=comb(N[q].u,USE);Key c{w,p,T.K[0],T.K[1]};auto it=TR.find(c);if(it!=TR.end()){Use u2;if(arrive(T,it->second,u2)){auto&L=EE[c];keepb(L,comb(N[q].u,u2),6);}usefin();}int&n=at[c];if(n>=3)return;n++;N.push_back({T,u});};
      St S1=N[q].S;u64 ok=okm(S1.pw());for(int c=0;c<2;c++)FOR(t,KA[S1.K[c]]&ok)if(dist(t,S1.K[1-c])>=2)for(int od=0;od<3;od++){ORDER=od;HM=od!=1;St T;useclr();if(!kingstep(S1,c,t,T,60,4000))continue;took(T);}ORDER=0;}
    if(EE.size())no++;printf("home %lx %lx states %zu transitive nodes %zu\n",w,p,N.size(),EE.size());for(auto&e:EE)for(auto&u:e.second){fprintf(o,"%lx %lx %d %d",w,p,e.first.a,e.first.b);uput(o,u);fprintf(o,"\n");}}
  fclose(o);printf("home sets %d, with a transitive node %d\n",nh,no);return 0;}
 if(getenv("GEN")){
 for(int i=part;i<(int)PS.size();i+=parts){string fn="nodesI/G"+to_string(k)+"_"+to_string(i)+".txt";if(ifstream(fn).good())continue;u64 w=PS[i][0],p=PS[i][1];FILE*o=fopen((fn+".tmp").c_str(),"w");auto t0=clock();long nt=0,ne=0,ns=0;
  for(int a=0;a<64;a++)for(int b=0;b<64;b++)if(edg(a)&&edg(b)&&dist(a,b)>=2&&1){St S0;T0=26-pc(w|p);if(!closed(S0,a,b,w,p))continue;NORMZ[0]=NORMZ[1]=0;bkstart(S0);useclr();const St S00=S0;purge(S0);usefin();useout(S0.bk);const Use PU=USE;bool two=PU.top()>0||PU.n8[0]+PU.n8[1]+PU.n3[0]+PU.n3[1]>0;nt++;struct Nd{St S;Use u;int d;};vector<Nd> N;map<Key,int> at;vector<Use> U;map<Key,vector<Use>> EE;
    if(two){Use z;z.clr();N.push_back({S00,z,0});}N.push_back({S0,PU,0});
    int hits=0;for(size_t q=0;q<N.size()&&(int)N.size()<maxst&&hits<maxhit;q++){auto took=[&](const St&T){usefin();useout(T.bk);Use u=comb(N[q].u,USE);Key c{T.P[0],T.P[1],T.K[0],T.K[1]};auto it=TR.find(c);if(it!=TR.end()){Use u2;if(!arrive(T,it->second,u2))goto keep;u=comb(N[q].u,u2);auto&L=EE[c];if(L.empty()&&(c.w!=w||c.p!=p||1))hits++;keepb(L,u,4);if(at[c]++==0&&(int)N.size()<maxst)N.push_back({T,comb(N[q].u,USE),N[q].d+1});return;}keep:int&n=at[c];if(n>=2)return;n++;N.push_back({T,u,N[q].d+1});};
      if(q==0){auto it=TR.find({w,p,a,b});if(it!=TR.end())for(auto&n0:N){Use u2;useclr();if(arrive(n0.S,it->second,u2))EE[{w,p,a,b}].push_back(comb(n0.u,u2));}}St S=N[q].S;u64 ok=okm(S.pw());for(int c=0;c<2;c++)FOR(t,KA[S.K[c]]&ok)if(dist(t,S.K[1-c])>=2)for(int od=0;od<2;od++){ORDER=od;HM=od!=1;St T;useclr();if(!kingstep(S,c,t,T,40,2500))continue;took(T);break;}
      ORDER=0;for(int h=0;h<2;h++)for(int c=0;c<2;c++)FOR(x,S.P[c]){int y=x+(c?8:-8);if(y<8||y>55)continue;St T;useclr();HM=h==0;if(pawnback(S,c,x,T,2500))took(T);}}
    ns+=N.size();for(auto&e:EE)for(auto&u:e.second){ne++;fprintf(o,"g %d %d %d %d %lx %lx",a,b,e.first.a,e.first.b,e.first.w,e.first.p);uput(o,u);fprintf(o,"\n");}}
  fclose(o);rename((fn+".tmp").c_str(),fn.c_str());printf("%d transitive %ld edges %ld states %ld  %.1f s\n",i,nt,ne,ns,(clock()-t0)/1e6);fflush(stdout);}return 0;}
 for(int i=part;i<(int)PS.size();i+=parts){string fn="nodesI/W"+to_string(k)+"_"+to_string(i)+".txt";if(ifstream(fn).good())continue;u64 w=PS[i][0],p=PS[i][1];FILE*o=fopen((fn+".tmp").c_str(),"w");auto t0=clock();long nt=0,ne=0,ns=0;
  for(int a=0;a<64;a++)for(int b=0;b<64;b++)if(edg(a)&&edg(b)&&dist(a,b)>=2&&TR.count({w,p,a,b})){St S0;T0=26-pc(w|p);if(!closed(S0,a,b,w,p))continue;NORMZ[0]=NORMZ[1]=0;bkstart(S0);useclr();purge(S0);usefin();useout(S0.bk);const Use PU=USE;nt++;struct Nd{St S;Use u;int d;};vector<Nd> N;map<Key,int> at;vector<Use> U;map<Key,vector<Use>> EE;
    {int cf[64];auto&cl=TR[{w,p,a,b}];for(int z=0;z<64;z++)cf[z]=cl[z];for(int way=0;way<8;way++){St Q=S0;useclr();if(!canonN(Q,way,cf)||!clean(Q))continue;Use u;u.clr();N.push_back({Q,u,0});break;}}
    int hits=0;for(size_t q=0;q<N.size()&&(int)N.size()<maxst&&hits<maxhit;q++){auto took=[&](const St&T){usefin();useout(T.bk);Use u=comb(N[q].u,USE);Key c{T.P[0],T.P[1],T.K[0],T.K[1]};if(c==Key{w,p,a,b})return;auto it=TR.find(c);if(it!=TR.end()){Use u2;if(!arrive(T,it->second,u2))goto keep;u=comb(N[q].u,u2);auto&L=EE[c];if(L.empty()&&(c.w!=w||c.p!=p||1))hits++;keepb(L,u,4);if(at[c]++==0&&(int)N.size()<maxst)N.push_back({T,comb(N[q].u,USE),N[q].d+1});return;}keep:int&n=at[c];if(n>=2)return;n++;N.push_back({T,u,N[q].d+1});};
      St S=N[q].S;u64 ok=okm(S.pw());for(int c=0;c<2;c++)FOR(t,KA[S.K[c]]&ok)if(dist(t,S.K[1-c])>=2)for(int od=0;od<2;od++){ORDER=od;HM=od!=1;St T;useclr();if(!kingstep(S,c,t,T,40,2500))continue;took(T);break;}
      ORDER=0;for(int h=0;h<2;h++)for(int c=0;c<2;c++)FOR(x,S.P[c]){int y=x+(c?8:-8);if(y<8||y>55)continue;St T;useclr();HM=h==0;if(pawnback(S,c,x,T,2500))took(T);}}
    ns+=N.size();for(auto&e:EE)for(auto&u:e.second){ne++;fprintf(o,"c %d %d %d %d %lx %lx",a,b,e.first.a,e.first.b,e.first.w,e.first.p);uput(o,u);fprintf(o,"\n");}}
  fclose(o);rename((fn+".tmp").c_str(),fn.c_str());printf("%d transitive %ld edges %ld states %ld  %.1f s\n",i,nt,ne,ns,(clock()-t0)/1e6);fflush(stdout);}}
