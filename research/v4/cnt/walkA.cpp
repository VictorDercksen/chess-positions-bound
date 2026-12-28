// walks with knowledge between transitive nodes.  usage: walk9 k part parts : for every transitive node of the pawn set, from its canonical states by king steps (edge squares, and inner squares next to pawns on the a and h file) and pawn steps back to other transitive nodes
// needs all files nodesA/T<k>_*.txt; writes nodesA/W<k>_<i>.txt : "c a b a2 b2 w2 p2 use"
#define main main0
#include "transA.cpp"
#undef main
#include "pt9.hpp"
static set<Key> TR;
static u64 okm(u64 pw){u64 e=0;for(int s=0;s<64;s++)if(edg(s))e|=bb(s);FOR(z,pw)if(z%8==0||z%8==7){int d=z%8==0?1:-1;for(int y=-1;y<2;y++){int r=z/8+y;if(r>0&&r<7)e|=bb(r*8+z%8+d);}}return e;}
int main(int ac,char**av){ini();int k=atoi(av[1]),part=atoi(av[2]),parts=atoi(av[3]);int maxst=ac>4?atoi(av[4]):24,maxhit=ac>5?atoi(av[5]):5;
 vector<array<u64,2>> PS;for(int i=0;;i++){ifstream f("nodesA/P"+to_string(k)+"_"+to_string(i)+".txt");if(!f.good())break;string t;u64 w,p;f>>t>>hex>>w>>p>>dec;PS.push_back({w,p});ifstream g("nodesA/T"+to_string(k)+"_"+to_string(i)+".txt");string l;while(getline(g,l))if(l[0]=='t'){int a,b;sscanf(l.c_str(),"t %d %d",&a,&b);for(int f2=0;f2<4;f2++)TR.insert(trk({w,p,a,b},f2));}}

 if(ac>1&&part<0){/* from the final positions of the schedules: kings a1, a8, own R a2, N b1, B or pawn b2; the same for Black; everything else unknown */
  FILE*o=fopen(("nodesA/H"+to_string(k)+".txt").c_str(),"w");int nh=0,no=0;set<pair<u64,u64>> hs;for(auto&q:PS){for(int f=0;f<4;f++){Key c=trk({q[0],q[1],0,56},f);if(homeP(c.w,c.p))hs.insert({c.w,c.p});}}
  for(auto&[w,p]:hs){nh++;T0=26-pc(w|p);St S;if(!closed(S,0,56,w,p)){printf("home %lx %lx not closed\n",w,p);continue;}
    auto fix=[&](int z,int id){if((w|p)>>z&1)return;S.id[z]=id;S.mb&=~bb(z);S.O|=bb(z);S.kp|=bb(z);};fix(sq("a2"),2);fix(sq("b1"),8);fix(sq("b2"),4);fix(sq("a7"),2<<4);fix(sq("b8"),8<<4);fix(sq("b7"),4<<4);if(!settle(S)){printf("home %lx %lx no region\n",w,p);continue;}bkstart(S);useclr();purge(S);
    struct Nd{St S;Use u;};vector<Nd> N;map<Key,int> at;map<Key,vector<Use>> EE;Use z0;z0.clr();N.push_back({S,z0});Key self{w,p,0,56};if(TR.count(self))EE[self].push_back(z0);
    for(size_t q=0;q<N.size()&&(int)N.size()<maxst;q++){auto took=[&](const St&T){usefin();Use u=USE;u.mx(N[q].u);Key c{w,p,T.K[0],T.K[1]};if(TR.count(c)){auto&L=EE[c];if(L.size()<4)L.push_back(u);}int&n=at[c];if(n>=3)return;n++;N.push_back({T,u});};
      St S1=N[q].S;u64 ok=okm(S1.pw());for(int c=0;c<2;c++)FOR(t,KA[S1.K[c]]&ok)if(dist(t,S1.K[1-c])>=2)for(int od=0;od<3;od++){ORDER=od;St T;useclr();if(!kingstep(S1,c,t,T,60,4000))continue;took(T);}ORDER=0;}
    if(EE.size())no++;printf("home %lx %lx states %zu transitive nodes %zu\n",w,p,N.size(),EE.size());for(auto&e:EE)for(auto&u:e.second){fprintf(o,"%lx %lx %d %d",w,p,e.first.a,e.first.b);for(int c=0;c<2;c++){for(int j=0;j<9;j++)fprintf(o," %d",u.q[c][j]);fprintf(o," %d %d",u.n8[c],u.n3[c]);}fprintf(o,"\n");}}
  fclose(o);printf("home sets %d, with a transitive node %d\n",nh,no);return 0;}
 for(int i=part;i<(int)PS.size();i+=parts){string fn="nodesA/W"+to_string(k)+"_"+to_string(i)+".txt";if(ifstream(fn).good())continue;u64 w=PS[i][0],p=PS[i][1];FILE*o=fopen((fn+".tmp").c_str(),"w");auto t0=clock();long nt=0,ne=0,ns=0;
  for(int a=0;a<64;a++)for(int b=0;b<64;b++)if(edg(a)&&edg(b)&&dist(a,b)>=2&&TR.count({w,p,a,b})){St S0;T0=26-pc(w|p);if(!closed(S0,a,b,w,p))continue;NORMZ[0]=NORMZ[1]=0;useclr();purge(S0);nt++;struct Nd{St S;Use u;int d;};vector<Nd> N;map<Key,int> at;vector<Use> U;map<Key,vector<Use>> EE;
    for(int way=0;way<8;way++){St Q=S0;bkstart(Q);useclr();if(!canonN(Q,way))continue;usefin();Use u=USE;bool dm=false;for(auto&x:U){bool l=true;for(int c=0;c<2;c++){for(int j=0;j<9;j++)l&=x.q[c][j]<=u.q[c][j];l&=x.n8[c]<=u.n8[c]&&x.n3[c]<=u.n3[c];}dm|=l;}if(dm)continue;if(parkall(Q)){N.push_back({Q,u,0});U.push_back(u);if(U.size()>=3)break;}}
    int hits=0;for(size_t q=0;q<N.size()&&(int)N.size()<maxst&&hits<maxhit;q++){auto took=[&](const St&T){usefin();Use u=USE;u.mx(N[q].u);Key c{T.P[0],T.P[1],T.K[0],T.K[1]};if(c==Key{w,p,a,b})return;if(TR.count(c)){auto&L=EE[c];if(L.empty()&&(c.w!=w||c.p!=p||1))hits++;if(L.size()<4)L.push_back(u);return;}int&n=at[c];if(n>=2)return;n++;N.push_back({T,u,N[q].d+1});};
      St S=N[q].S;u64 ok=okm(S.pw());for(int c=0;c<2;c++)FOR(t,KA[S.K[c]]&ok)if(dist(t,S.K[1-c])>=2)for(int od=0;od<2;od++){ORDER=od;St T;useclr();if(!kingstep(S,c,t,T,40,2500))continue;took(T);break;}
      ORDER=0;for(int c=0;c<2;c++)FOR(x,S.P[c]){int y=x+(c?8:-8);if(y<8||y>55)continue;St T;useclr();if(pawnback(S,c,x,T,2500))took(T);}}
    ns+=N.size();for(auto&e:EE)for(auto&u:e.second){ne++;fprintf(o,"c %d %d %d %d %lx %lx",a,b,e.first.a,e.first.b,e.first.w,e.first.p);for(int c=0;c<2;c++){for(int j=0;j<9;j++)fprintf(o," %d",u.q[c][j]);fprintf(o," %d %d",u.n8[c],u.n3[c]);}fprintf(o,"\n");}}
  fclose(o);rename((fn+".tmp").c_str(),fn.c_str());printf("%d transitive %ld edges %ld states %ld  %.1f s\n",i,nt,ne,ns,(clock()-t0)/1e6);fflush(stdout);}}
