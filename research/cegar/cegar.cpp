// usage: cegar W H FEN promo dbl castle name  mask:depth ...   (max 7 hypotheses)
#include "core.hpp"
#include "alpha.hpp"
#include "static.hpp"
struct Hyp{int mask,depth;u64 acc=0,mixedErr=0,mixedCls=0,derErr=0,errMac=0,maxAnc=0,nC=0;};
int main(int argc,char**argv){
  W=atoi(argv[1]);H=atoi(argv[2]);string fs=argv[3];PROMO=argv[4];DBL=atoi(argv[5]);CAS=atoi(argv[6]);string name=argv[7];
  vector<Hyp> hy;int all=0;for(int i=8;i<argc;i++){Hyp h;sscanf(argv[i],"%d:%d",&h.mask,&h.depth);hy.push_back(h);all|=h.mask;}int nh=hy.size();
  Pos I;memset(&I,0,sizeof I);{int r=H-1,f=0;for(int s=0;s<W*H;s++)if((s%W+s/W)&1)LIGHT|=1u<<s;
    for(char ch:fs){if(ch=='/'){r--;f=0;continue;}int s=r*W+f;f++;if(ch=='.')continue;int c=islower(ch)?1:0;switch(toupper(ch)){case'P':I.p[c]|=1u<<s;break;case'K':I.k[c]|=1u<<s;if(CAS)KH[c]=s;break;case'N':I.q[c][N]|=1u<<s;break;case'B':I.q[c][LIGHT>>s&1?LB:DB]|=1u<<s;break;case'R':I.q[c][R]|=1u<<s;break;case'Q':I.q[c][Q]|=1u<<s;break;}}}
  int rights=0;if(CAS)for(int c=0;c<2;c++){each(I.q[c][R],[&](int s){if(s/W==KH[c]/W&&abs(s-KH[c])==3)RH[c]=s;});if(RH[c]>=0)rights|=1<<c;}
  init();initFS();
  if(!safe(I,1)){puts("start not valid");return 1;}
  START_=I;for(int c=0;c<2;c++)SP[c]=__builtin_popcount(I.p[c]);for(char ch:PROMO){if(ch=='N')PRT[N]=1;if(ch=='R')PRT[R]=1;if(ch=='Q')PRT[Q]=1;if(ch=='B')PRT[LB]=PRT[DB]=1;}
  Key k0;k0.wp=I.p[0];k0.bp=I.p[1];k0.mat=0;for(int c=0;c<2;c++)for(int i=0;i<5;i++)k0.mat|=(u64)__builtin_popcount(I.q[c][i])<<(4*(5*c+i));k0.st=rights;
  Macro*M0=getM(k0);M0->ent[2*M0->rank(I)]=255;
  if(getenv("SEEDALL")){ // control: every class allowed by pawn and material budgets, single promotion type, no rights, no ep
    int tp=PROMO[0]=='N'?N:PROMO[0]=='R'?R:PROMO[0]=='Q'?Q:LB;u32 mid=0;for(int s=W;s<S-W;s++)mid|=1u<<s;
    int n0[2][5];for(int c=0;c<2;c++)for(int t=0;t<5;t++)n0[c][t]=__builtin_popcount(I.q[c][t]);
    vector<u32> pw[2];for(int c=0;c<2;c++)for(u32 b=0;b<(1u<<S);b++)if(!(b&~mid)&&__builtin_popcount(b)<=SP[c])pw[c].push_back(b);
    for(u32 a:pw[0])for(u32 b:pw[1])if(!(a&b)){vector<u64> mt[2];for(int c=0;c<2;c++){int ex=SP[c]-__builtin_popcount(c?b:a);int q[5];
        function<void(int)> rec=[&](int t){if(t==5){int pr=0;u64 m=0;for(int i=0;i<5;i++){pr+=max(0,q[i]-n0[c][i]);m|=(u64)q[i]<<(4*(5*c+i));}if(pr<=ex)mt[c].push_back(m);return;}
          bool pt=t==tp||(tp==LB&&t==DB);for(q[t]=0;q[t]<=n0[c][t]+(pt?ex:0);q[t]++)rec(t+1);};rec(0);}
      for(u64 x:mt[0])for(u64 y:mt[1]){Macro z;Key k{a,b,x|y,0};z.key=k;z.build();if(z.size&&z.size<(1ull<<30))getM(k);}}}
  FILE*fe=fopen(("out/"+name+".err").c_str(),"w");
  double t0=clock();u64 stp=0,maxN=0,macros=0,rmac=0,nV_=0,nR_=0,maxCls=0,nExc=0;
  vector<u8> A,ind0,ind;vector<u32> cls,qu;
  while(!pend.empty()){Macro&M=*pend.begin()->second;pend.erase(pend.begin());u64 n=M.size*2;u8*e=M.ent;macros++;maxN=max(maxN,n);Pos P;u64 nR=0;
    if(getenv("DBG"))fprintf(stderr,"macro n %llu pend %zu pendB %llu\n",(unsigned long long)n,pend.size(),(unsigned long long)pendB);
    A.assign(n,0); // bit0 R, bit h+1 accepted
    if(M.ep>=0){for(u64 i=0;i<n;i++)if(e[i]){A[i]=e[i];nR+=e[i]&1;nV_++;for(int h=0;h<nh;h++)if(e[i]>>(h+1)&1){hy[h].acc++;if(!(e[i]&1))hy[h].derErr++;}}}
    else{
      Alpha al;ind0.assign(n,0);cls.assign(n,~0u);
      unordered_map<u64,array<u32,12>> dm;unordered_map<u64,u32> fid;vector<array<u64,5>> fh;auto T_=[&](u64 i){M.unrank(i>>1,P);return (int)(i&1);};
      vector<u8> val(n,0);
      for(u64 r=0;r<M.size;r++){M.unrank(r,P);u32 oc=P.occ(0)|P.occ(1);for(int t=0;t<2;t++)if(!attacked(P,t,__builtin_ctz(P.k[t^1]),oc)){u64 i=2*r+t;val[i]=1;nV_++;if(all&96){int sr=staticRules(P,M.rights);for(int h=0;h<nh;h++){int need=hy[h].mask>>5&3;if((sr&need)!=need){e[i]&=~(2<<h);val[i]|=2<<h;}}}
          array<u64,5> hh{};Tab*tb=0;al.comp(P,t,all,hh.data(),&tb);if(all&128){auto z=dm.emplace(hh[0],array<u32,12>());if(z.second)for(int a=0;a<12;a++)z.first->second[a]=tb->D[a/6][a%6];}u64 x=0;for(int b=0;b<5;b++)x=mix(x^hh[b]);auto it=fid.emplace(x,(u32)fh.size());if(it.second)fh.push_back(hh);cls[i]=it.first->second;
          genRev(M,P,t,[&](const Pos&X){ind0[2*M.rank(X)+(t^1)]++;});}}
      u32 nf=fh.size();maxCls=max(maxCls,(u64)nf);
      // truth
      qu.clear();for(u64 i=0;i<n;i++)if(e[i]&1){A[i]|=1;qu.push_back(i);}
      for(size_t h=0;h<qu.size();h++){int t=T_(qu[h]);genRev(M,P,t,[&](const Pos&X){u64 j=2*M.rank(X)+(t^1);if(!(A[j]&1)){A[j]|=1;qu.push_back(j);}});}nR=qu.size();
      // coarse ids
      vector<vector<u32>> cid(nh,vector<u32>(nf));vector<u32> nc(nh);
      for(int h=0;h<nh;h++){unordered_map<u64,u32> m;for(u32 c=0;c<nf;c++){u64 x=0;for(int b=0;b<5;b++)if(hy[h].mask>>b&1)x=mix(x^fh[c][b]);cid[h][c]=m.emplace(x,(u32)m.size()).first->second;}nc[h]=m.size();}
      // class edges at the finest level (from positions with a predecessor or entry)
      vector<pair<u32,u32>> ce;if(nf>1){unordered_set<u64> seen;u64 lastE=~0ull;for(u64 i=0;i<n;i++)if(val[i]&&(ind0[i]||e[i])){int t=T_(i);u32 c=cls[i];genRev(M,P,t,[&](const Pos&X){u32 d=cls[2*M.rank(X)+(t^1)];if(d!=c){u64 k=(u64)c<<32|d;if(k!=lastE){lastE=k;if(seen.insert(k).second)ce.push_back({c,d});}}});}}
      for(int h=0;h<nh;h++){u8 bit=2<<h;vector<char> C(nc[h],0);for(u64 i=0;i<n;i++)if(e[i]&bit)C[cid[h][cls[i]]]=1;if(hy[h].mask&256)fill(C.begin(),C.end(),1);
        {vector<vector<u32>> g(nc[h]);for(auto&x:ce){u32 a=cid[h][x.first],b=cid[h][x.second];if(a!=b)g[a].push_back(b);}vector<u32> st;for(u32 c=0;c<nc[h];c++)if(C[c])st.push_back(c);while(!st.empty()){u32 c=st.back();st.pop_back();for(u32 d:g[c])if(!C[d]){C[d]=1;st.push_back(d);}}
          if(hy[h].mask&128){ // cartesian product over cage slots: every slot value (this man frozen here or not) must occur in an accepted class
            vector<array<u32,12>> dc(nc[h]);for(u32 c=0;c<nf;c++)dc[cid[h][c]]=dm[fh[c][0]];
            bool chg=true;while(chg){chg=false;array<u32,12> on1,all1;on1.fill(0);all1.fill(~0u);for(u32 c=0;c<nc[h];c++)if(C[c])for(int a=0;a<12;a++){on1[a]|=dc[c][a];all1[a]&=dc[c][a];}
              vector<u32> st2;bool any=false;for(char x:C)any|=x;if(any)for(u32 c=0;c<nc[h];c++)if(!C[c]){bool k=true;for(int a=0;a<12;a++)if((dc[c][a]&~on1[a])||(all1[a]&~dc[c][a]))k=false;if(k){C[c]=1;st2.push_back(c);chg=true;}}
              while(!st2.empty()){u32 c=st2.back();st2.pop_back();for(u32 d:g[c])if(!C[d]){C[d]=1;st2.push_back(d);}}}}
          }
        int dep=hy[h].depth;for(char x:C)hy[h].nC+=x;
        for(u64 i=0;i<n;i++)if(val[i]&&!(val[i]&bit)&&C[cid[h][cls[i]]])if(dep==0||ind0[i]||(e[i]&bit))A[i]|=bit;
        if(dep>=2){ind=ind0;qu.clear();for(u64 i=0;i<n;i++)if(val[i]&&!(A[i]&bit))qu.push_back(i);
          for(size_t z=0;z<qu.size();z++){int t=T_(qu[z]);genRev(M,P,t,[&](const Pos&X){u64 j=2*M.rank(X)+(t^1);if(--ind[j]==0&&(A[j]&bit)&&!(e[j]&bit)){A[j]&=~bit;qu.push_back(j);}});}}
        if(dep==3){vector<u32> q2;vector<u8> G(n,0);for(u64 i=0;i<n;i++)if(A[i]&bit){bool r=e[i]&bit;if(!r){int t=T_(i);r=!attacked(P,t^1,__builtin_ctz(P.k[t]),P.occ(0)|P.occ(1));}if(r){G[i]=1;q2.push_back(i);}}
          for(size_t z=0;z<q2.size();z++){int t=T_(q2[z]);genRev(M,P,t,[&](const Pos&X){u64 j=2*M.rank(X)+(t^1);if((A[j]&bit)&&!G[j]){G[j]=1;q2.push_back(j);}});}
          for(u64 i=0;i<n;i++)if((A[i]&bit)&&!G[i])A[i]&=~bit;}
        if(dep>=10){ // finite backward tree: ancestor set with at most dep positions and no entry
          vector<u8> G(n,0);vector<u32> q2,anc;auto good=[&](u32 i){if(G[i])return;G[i]=1;q2.assign(1,i);while(!q2.empty()){u32 y=q2.back();q2.pop_back();int t=T_(y);genRev(M,P,t,[&](const Pos&X){u64 j=2*M.rank(X)+(t^1);if((A[j]&bit)&&!G[j]){G[j]=1;q2.push_back(j);}});}};
          for(u64 i=0;i<n;i++)if((A[i]&bit)&&(e[i]&bit))good(i);
          for(u64 i=0;i<n;i++)if((A[i]&bit)&&!G[i]){anc.assign(1,i);unordered_set<u32> in{(u32)i};bool g=false;
            for(size_t z=0;z<anc.size()&&!g;z++){int t=T_(anc[z]);genPred(M,P,t,[&](const Pos&X){if(g)return;u64 j=2*M.rank(X)+(t^1);if(!(A[j]&bit))return;if(G[j]){g=true;return;}if(in.insert(j).second){anc.push_back(j);if((int)anc.size()>dep)g=true;}});}
            if(g)good(i);else{hy[h].maxAnc=max(hy[h].maxAnc,(u64)anc.size());for(u32 j:anc)A[j]&=~bit;}}}
        // evaluation
        vector<u32> cr(nc[h],0),cw(nc[h],0);vector<u64> ex(nc[h],0);u64 err=0;
        for(u64 i=0;i<n;i++){if((A[i]&1)&&!(A[i]&bit)){M.unrank(i>>1,P);printf("UNSOUND h%d %s\n",h,fen(P,i&1,M).c_str());return 1;}
          if(A[i]&bit){hy[h].acc++;u32 c=cid[h][cls[i]];if(A[i]&1)cr[c]++;else{if(!cw[c])ex[c]=i;cw[c]++;err++;}}}
        if(err)hy[h].errMac++;
        for(u32 c=0;c<nc[h];c++)if(cw[c]){if(cr[c]){hy[h].mixedErr+=cw[c];hy[h].mixedCls++;if(h==nh-1&&nExc<20000){nExc++;int t=T_(ex[c]);fprintf(fe,"MIX err %u of %u  %s\n",cw[c],cw[c]+cr[c],fen(P,t,M).c_str());}}else hy[h].derErr+=cw[c];}
      }
    }
    if(nR)rmac++;nR_+=nR;
    for(u64 r=0;r<M.size;r++){if(!(A[2*r]|A[2*r+1]))continue;M.unrank(r,P);for(int t=0;t<2;t++){u8 b=A[2*r+t];if(b)genIrr(M,P,t,[&](const Pos&X,const Key&k){Macro*D=getM(k);if(!D->ent){puts("ORDER");exit(1);}D->ent[2*D->rank(X)+(t^1)]|=b;});}}
    pendB-=n;free(M.ent);M.ent=0;M.g.clear();M.g.shrink_to_fit();
    if((++stp%1000)==0||n>20000000)fprintf(stderr,"%s step %llu pend %zu reach %llu t %.0f\n",name.c_str(),(unsigned long long)stp,pend.size(),(unsigned long long)nR_,(clock()-t0)/CLOCKS_PER_SEC);
  }
  printf("%s macros %llu/%llu valid %llu reach %llu maxcls %llu largestM %llu time %.0f\n",name.c_str(),(unsigned long long)rmac,(unsigned long long)macros,(unsigned long long)nV_,(unsigned long long)nR_,(unsigned long long)maxCls,(unsigned long long)maxN,(clock()-t0)/CLOCKS_PER_SEC);
  for(Hyp&h:hy)printf("  %s H %2d:%d err %llu mixed %llu (%llu classes) derived %llu macros %llu maxTree %llu classes %llu\n",name.c_str(),h.mask,h.depth,(unsigned long long)(h.acc-nR_),(unsigned long long)h.mixedErr,(unsigned long long)h.mixedCls,(unsigned long long)h.derErr,(unsigned long long)h.errMac,(unsigned long long)h.maxAnc,(unsigned long long)h.nC);
}
