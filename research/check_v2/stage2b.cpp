#include "st2.hpp"
int main(){init();ifstream f("../v2/pairs18.txt");int a,b,good=0,n=0;while(f>>a>>b){n++;S s0;encR(a,b,&s0);bool rm=room(s0,0);clearU(s0);bool sf=safeS(s0);
 auto unk=[&](const S&s,int c){u64 r=0;FOR(z,KG[s.K[c]]&s.F)if(s.m[z].k[1-c])r|=B1(z);return r;};
 map<pair<u64,u64>,int> id;vector<S> q;auto key=[&](const S&s){return make_pair(unk(s,0)|unk(s,1),s.U);};auto push=[&](const S&s){if(id.emplace(key(s),q.size()).second)q.push_back(s);};
 vector<int> z;FOR(x,s0.F)z.push_back(x);for(int x:z)s0.m[x].k[KG[a]>>x&1?0:1]=4;/* an own Q, R, N counts as own already */for(int m=0;m<1<<z.size();m++){S v=s0;for(size_t i=0;i<z.size();i++)if(m>>i&1)putMan(v,z[i],KG[a]>>z[i]&1?0:1,11);push(v);}
 int stuck=0,mfu=0,mu=0,mone=0,finbad=0,fin=0,onebad=0;for(size_t i=0;i<q.size();i++){S s=q[i];mu=max(mu,pop(s.U));mfu=max(mfu,pop(s.F|s.U));u64 un[2]={unk(s,0),unk(s,1)};
  for(int c=0;c<2;c++)if(un[c]){bool can=false;FOR(x,un[c])for(auto&r:exch(s,c,x,11,0)){can=true;push(r);break;}if(!can){S v=s;if(settle(v,c)){can=true;push(v);}}if(!can){stuck++;if(stuck==1)printf("stuck colour %d\n%s",c,pic(s).c_str());}
    if(!un[1-c]){int own=pop(KG[s.K[c]]&s.F)-pop(un[c]);int x=own+pop(s.U);if(x>5){S v=s;settle(v,1-c);x=own+pop(v.U);}mone=max(mone,x);if(x>5)onebad++;}}
  if(!un[0]&&!un[1]&&s.U){fin++;S v=s;settle(v,-1);if(v.U)finbad++;if(pop(s.U)>=2)for(int c=0;c<2;c++)if(pop(KG[s.K[c]]&s.F)==5){S w=s;bool g=settle(w,1-c);printf("   final with %d locked, colour %d has 5 neighbours: doors of the other colour alone free a man %d, all %d\n%s",pop(s.U),c,g,!w.U,pic(s).c_str());}}}
 bool ok=rm&&sf&&!stuck&&!finbad&&!onebad&&mfu<=12;good+=ok;printf("%s%s room %d safe %d states %zu stuck %d; locked max %d, frozen+locked max %d, own+locked (one colour left) max %d; final with locked men %d, not freed %d  %s\n",sq(a).c_str(),sq(b).c_str(),rm,sf,q.size(),stuck,mu,mfu,mone,fin,finbad,ok?"ok":"FAIL");fflush(stdout);}
 printf("ok %d of %d; targets inside R %d, refused for lack of room %d\n",good,n,inR,inRtight);}
