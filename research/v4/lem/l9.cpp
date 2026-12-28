// finite checks for regions with masked cells.  Protected men: x (type tx) and u (type tu, a queen or rook): never parked and never counted as the spare man; they may be base men and may be dropped anywhere inside the rest of the region.
// flags: bit 0 x in the window, bit 1 u in the window.  Types up to reflection of the first window (t.P.f == 0): the set of types is closed under reflections (these exchange dark and light), so tx must be run for both square colours.
#include "base.hpp"
static int tx,tu;typedef vector<vector<char>> F4; // [node][4*content+flags]
static T8 star(int f){T8 s{};if(f&1)s[tx]++;if(f&2)s[tu]++;return s;}
static bool has(const T8&c,int f){return ge0(add(c,star(f),-1));}
static vector<array<char,4>> HC,HS;static vector<vector<char>> BD;/* bounds */
static bool okc(int i,int f){return isV[i]&&has(CL[i],f);}
static bool spare(int i,int f,int lam){T8 fr=add(CL[i],star(f),-1);for(int e=0;e<8;e++)if(fr[e]){int k=e&3;if(k==1+(1-lam))continue;T8 d=CL[i];d[e]--;if(valid(d))return true;}return false;}
struct Mv{int l,r,sl,f;};
// ways to leave l behind: which of the protected men stay in the window
static vector<int> KEEP[165];// not used
static void moves(Tab&tp,int cp,TI&a,int i,int f,vector<Mv>&o){o.clear();for(size_t j=0;j<SUB[i].size();j++){int l=SUB[i][j],r=RES[i][j];auto s=tp.get(a.c[i],cp,a.s[l]);if(!s)continue;for(int g=0;g<4;g++)if((g&~f)==0&&HC[r][g]&&HS[l][f&~g])o.push_back({l,r,s->t-s->b,g});}}
static bool okA(int i,int f,int A,int g){return !(f&g)&&HS[A][g]&&BD[i][A];}
static F4 clos(F4 F){vector<char> dirty(ND.size(),1);vector<Mv> mv;for(int it=0;it<200;it++){vector<char> nd(ND.size(),0);bool any=false;for(auto&t:Ts){if(it&&!dirty[t.q])continue;Tab&tp=tab(t.P.cw,t.P.cb),&tq=tab(t.Q.cw,t.Q.cb);TI&a=ti(t.P),&b=ti(t.Q);auto As=strips(t);auto&fp=F[t.p];auto&fq=F[t.q];for(size_t i=0;i<CL.size();i++)for(int f=0;f<4;f++)if(fp[4*i+f]){bool dead=!tp.ok[a.c[i]];if(!dead){moves(tp,t.cp,a,i,f,mv);for(int A:As){for(int g=0;g<4&&!dead;g++){if(!okA(i,f,A,g))continue;bool ok=false;for(auto&m:mv){int c2=AD0(m.r,A);if(c2<0||!fq[4*c2+(m.f|g)]||!tq.ok[b.c[c2]])continue;auto s=tq.get(b.c[c2],t.cq,b.s[A]);if(s&&s->a>m.sl){ok=true;break;}}if(!ok)dead=true;}if(dead)break;}}if(dead){fp[4*i+f]=0;nd[t.p]=1;any=true;}}}dirty=nd;if(!any)break;}return F;}
static void st4(const char*n,const F4&A,const F4&F){printf("  %-24s kept",n);for(int f=0;f<4;f++){long s[7]={0},l[7]={0};for(size_t k=0;k<F.size();k++)for(size_t i=0;i<CL.size();i++)if(A[k][4*i+f]){int z=sz(CL[i]);l[z]++;s[z]+=F[k][4*i+f];}printf(" |%s%s",f&1?"x":"",f&2?"u":"");for(int z=2;z<7;z++)if(l[z])printf(" %d:%.4f",z,(double)s[z]/l[z]);}puts("");fflush(stdout);}
int main(int ac,char**av){setup();tx=atoi(av[1]);tu=atoi(av[2]);int part=ac>3?atoi(av[3]):0,parts=ac>4?atoi(av[4]):1;printf("x = %s, u = %s\n",NM[tx],NM[tu]);
 fflush(stdout);HC.resize(CL.size());HS.resize(165);BD.assign(CL.size(),vector<char>(165));for(size_t i=0;i<CL.size();i++){for(int f=0;f<4;f++)HC[i][f]=has(CL[i],f);for(int l=0;l<165;l++)BD[i][l]=bounds(CL[i],SL[l]);}for(int l=0;l<165;l++)for(int f=0;f<4;f++)HS[l][f]=has(SL[l],f);
 F4 A(ND.size(),vector<char>(4*CL.size(),0));for(auto&g:A)for(size_t i=0;i<CL.size();i++)for(int f=0;f<4;f++)g[4*i+f]=okc(i,f);F4 F=clos(A);st4("F (travel)",A,F);
 F4 S[2];for(int lam=0;lam<2;lam++){F4 X=F;for(auto&g:X)for(size_t i=0;i<CL.size();i++)for(int f=0;f<4;f++)if(g[4*i+f]&&!spare(i,f,lam))g[4*i+f]=0;S[lam]=clos(X);st4(lam?"S light":"S dark",X,S[lam]);}
 long n4=0,f4=0,n5=0,f5=0,n6=0,f6=0,r6=0;map<string,long> E4,E5,E6;vector<Mv> mv;int nt=0;
 for(auto&t:Ts){if(t.P.f)continue;if(nt++%parts!=part)continue;Tab&tp=tab(t.P.cw,t.P.cb),&tq=tab(t.Q.cw,t.Q.cb);TI&a=ti(t.P),&b=ti(t.Q);auto As=strips(t);
  int cell[3],nc=0;for(int z=0;z<12;z++)if(z%4==(t.eq?3:0))cell[nc++]=z;int col[3],mw[3],mb[3];for(int z=0;z<3;z++){int q=t.Q.c[cell[z]];col[z]=(q%8+q/8)&1;mw[z]=t.Q.w>>cell[z]&1;mb[z]=t.Q.b>>cell[z]&1;}
  auto fits=[&](int e,int z)->bool{int k=e&3;if(k==1)return col[z]==0;if(k==2)return col[z]==1;if(k==3)return !(e<4?mw[z]:mb[z]);return true;};
  // PT[A][g] bit pt*4+nu: the men A (protected ones g among them) can stand on the strip with nu men on the unmasked cells of Tk and no protected man on Tk; PF: also a free unmasked cell of Tk of colour lam
  // XT[A][g]: bit pt*4+h: h (0..2) protected men on Tk possible (the largest h is asked), used for FETCH
  static unsigned PT[165][4],PF[165][4][2],XT[165][4];memset(PT,0,sizeof PT);memset(PF,0,sizeof PF);memset(XT,0,sizeof XT);
  for(int A:As)for(int g=0;g<4;g++)if(has(SL[A],g)){vector<int> L;vector<char> pr;T8 fr=add(SL[A],star(g),-1);for(int e=0;e<8;e++)for(int j=0;j<fr[e];j++)L.push_back(e),pr.push_back(0);if(g&1)L.push_back(tx),pr.push_back(1);if(g&2)L.push_back(tu),pr.push_back(1);int ps[3];function<void(size_t,int)> go=[&](size_t k,int used){if(k==L.size()){for(int pt=1;pt<8;pt++){int Tu=0,h=0;for(int z=0;z<3;z++)if((pt>>z&1)&&!mw[z]&&!mb[z])Tu|=1<<z;for(size_t j=0;j<L.size();j++)if(pr[j]&&(pt>>ps[j]&1))h++;XT[A][g]|=1u<<(pt*4+h);if(h||!Tu)continue;int nu=__builtin_popcount(used&Tu);PT[A][g]|=1u<<(pt*4+nu);for(int z=0;z<3;z++)if((Tu>>z&1)&&!(used>>z&1))PF[A][g][col[z]]|=1u<<(pt*4+nu);}return;}for(int z=0;z<3;z++)if(!(used>>z&1)&&fits(L[k],z)){ps[k]=z;go(k+1,used|1<<z);}};go(0,0);}
  struct En{int c2,f2,l,lg;};vector<En> en;
  for(size_t i=0;i<CL.size();i++)for(int f=0;f<4;f++)if(F[t.p][4*i+f]&&tp.ok[a.c[i]]){moves(tp,t.cp,a,i,f,mv);bool sp[2]={(bool)S[0][t.p][4*i+f],(bool)S[1][t.p][4*i+f]};
   for(int A:As)for(int g=0;g<4;g++){if(!okA(i,f,A,g))continue;en.clear();for(auto&m:mv){int c2=AD0(m.r,A);if(c2<0||!tq.ok[b.c[c2]])continue;auto s=tq.get(b.c[c2],t.cq,b.s[A]);if(s&&s->a>m.sl)en.push_back({c2,m.f|g,m.l,f&~m.f});}
    T8 fr=add(SL[A],star(g),-1);for(int lam=0;lam<2;lam++){bool fit=false;for(int e=0;e<8;e++)if(fr[e]&&(e&3)!=1+(1-lam))fit=true;if(!fit)continue;n4++;bool ok=false;for(auto&e:en)if(S[lam][t.q][4*e.c2+e.f2]){ok=true;break;}if(!ok){f4++;E4[nm(CL[i])+(f?(f&1?(f&2?"(xu)":"(x)"):"(u)"):"")+" | "+nm(SL[A])]++;}}
    unsigned need=0,got=0;for(int lam=0;lam<2;lam++)if(sp[lam])need|=PF[A][g][lam]<<1;unsigned nf=0,gf=0;/* FETCH: from h protected men on Tk to fewer */for(int pt=1;pt<8;pt++)for(int h=1;h<3;h++)if(XT[A][g]>>(pt*4+h)&1)nf|=1u<<(pt*4+h);
    if(!need&&!nf)continue;n5+=__builtin_popcount(need);n6+=__builtin_popcount(nf);
    auto back=[&](const En&e,auto&&f_)->void{for(size_t j=0;j<SUB[e.c2].size();j++){int l2=SUB[e.c2][j];if(!(PT[l2][0]&need&~got)&&!(PT[l2][1]&need&~got)&&!(PT[l2][2]&need&~got)&&!(PT[l2][3]&need&~got)&&!(nf&~gf))continue;int r2=RES[e.c2][j];auto s1=tq.get(b.c[e.c2],t.cq,b.s[l2]);if(!s1)continue;int c3=AD0(r2,e.l);if(c3<0||!tp.ok[a.c[c3]])continue;auto s2=tp.get(a.c[c3],t.cp,a.s[e.l]);if(!s2||s1->a<=s2->t-s2->a)continue;for(int g2=0;g2<4;g2++)if(!(g2&~e.f2)&&HS[l2][g2]&&HC[r2][e.f2&~g2]){int f3=(e.f2&~g2)|e.lg;if(!F[t.p][4*c3+f3])continue;f_(c3,f3,l2,g2);}}};
    auto upd=[&](int c3,int f3,int l2,int g2){got|=PT[l2][g2];for(int pt=1;pt<8;pt++)for(int h=0;h<2;h++)if(XT[l2][g2]>>(pt*4+h)&1)for(int h1=h+1;h1<3;h1++)gf|=1u<<(pt*4+h1);};
    for(int ps=0;ps<1;ps++)for(auto&e:en){back(e,upd);if(!(need&~got)&&!(nf&~gf))break;}
    if(need&~got){f5+=__builtin_popcount(need&~got);E5[nm(CL[i])+(f?(f&1?(f&2?"(xu)":"(x)"):"(u)"):"")+" | "+nm(SL[A])]++;}
    if(nf&~gf){f6+=__builtin_popcount(nf&~gf);E6[nm(CL[i])+" | "+nm(SL[A])]++;}}}}
 printf("  ENTER %ld cases, %ld failures; PARK %ld, %ld; FETCH %ld, %ld\n",n4,f4,n5,f5,n6,f6);for(auto*m:{&E4,&E5,&E6}){int q=0;for(auto&e:*m)if(q++<(m==&E6?400:15))printf("     %s : %ld\n",e.first.c_str(),e.second);puts("     --");}}
