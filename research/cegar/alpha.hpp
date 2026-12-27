// abstraction alpha(position): frozen men D, k-men games on the mobile men, parity
#pragma once
inline u64 mix(u64 x){x+=0x9E3779B97F4A7C15ull;x=(x^x>>30)*0xBF58476D1CE4E5B9ull;x=(x^x>>27)*0x94D049BB133111EBull;return x^x>>31;}
u32 FS[6][32]; // first step squares by type
void initFS(){for(int s=0;s<S;s++){u32 o=0,d=0;for(int i=0;i<8;i++)if(!rays[s][i].empty())(i<4?o:d)|=1u<<rays[s][i][0];
  FS[N][s]=Natt[s];FS[LB][s]=FS[DB][s]=d;FS[R][s]=o;FS[Q][s]=FS[5][s]=o|d;}}
struct Tab{ u32 D[2][6],pw[2],docc; int kd[2]; // frozen men
  int mob[2]; // number of mobile men per colour
  bool bipDone=false; signed char col[12][32]; // -1 non bipartite
  unordered_map<u32,vector<u32>> games; // key kinds -> scc id per state
};
inline u32 kindBB(const Pos&P,int c,int t){return t==5?P.k[c]:P.q[c][t];}
// frozen set: greatest set, every non pawn man of it has all first step squares occupied by the set (king: or surely attacked)
void frozen(const Pos&P,u32 D[2][6],u32&docc){
  for(int c=0;c<2;c++)for(int t=0;t<6;t++)D[c][t]=kindBB(P,c,t);
  docc=P.occ(0)|P.occ(1);bool ch=true;
  while(ch){ch=false;
    for(int c=0;c<2;c++){for(int t=0;t<5;t++){u32 b=D[c][t];while(b){int s=__builtin_ctz(b);b&=b-1;if(FS[t][s]&~docc){D[c][t]&=~(1u<<s);docc&=~(1u<<s);ch=true;}}}
      if(D[c][5]){int s=__builtin_ctz(D[c][5]);u32 fr=FS[5][s]&~docc;if(fr){int o=c^1;u32 at=0;each(P.p[o],[&](int x){at|=Patt[o][x];});for(int t=0;t<6;t++)each(D[o][t],[&](int x){at|=FS[t][x];});
        if(fr&~at){D[c][5]=0;docc&=~(1u<<s);ch=true;}}}}
  }}
inline u32 slide(int t,int s,u32 occ){switch(t){case N:return Natt[s];case LB:case DB:return batt(s,occ);case R:return ratt(s,occ);case Q:return ratt(s,occ)|batt(s,occ);default:return Katt[s];}}
struct Game{ // men kinds kk[0..k-1] sorted ; kind=c*6+t
  int k;int kk[4];const Tab&T;u32 n;int others[2],oth;
  Game(const Tab&T_,int k_,const int*q):T(T_){k=k_;for(int i=0;i<k;i++)kk[i]=q[i];n=2;for(int i=0;i<k;i++)n*=S;
    others[0]=T.mob[0];others[1]=T.mob[1];for(int i=0;i<k;i++)others[kk[i]/6]--;oth=others[0]+others[1];}
  u32 idx(const int*s,int t)const{int a[4];for(int i=0;i<k;i++)a[i]=s[i];for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)if(kk[i]==kk[j]&&a[i]>a[j])swap(a[i],a[j]);u32 r=0;for(int i=k-1;i>=0;i--)r=r*S+a[i];return 2*r+t;}
  bool sure(const int*s,int c,u32 occ)const{ // king of c surely attacked
    int ks=-1;for(int i=0;i<k;i++)if(kk[i]==c*6+5)ks=s[i];if(ks<0){if(T.D[c][5])ks=__builtin_ctz(T.D[c][5]);else return false;}
    int o=c^1;if(Patt[c][ks]&T.pw[o])return true;
    auto at=[&](int t,int x){if(FS[t][x]>>ks&1)return true;if(oth||t==N||t==5)return false;return (slide(t,x,occ)>>ks&1)!=0;};
    for(int t=0;t<6;t++){u32 b=T.D[o][t];while(b){int x=__builtin_ctz(b);b&=b-1;if(at(t,x))return true;}}
    for(int i=0;i<k;i++)if(kk[i]/6==o&&at(kk[i]%6,s[i]))return true;return false;}
  bool place(const int*s,u32&occ)const{occ=T.docc;for(int i=0;i<k;i++){if(occ>>s[i]&1)return false;int t=kk[i]%6;if((t==LB&&!(LIGHT>>s[i]&1))||(t==DB&&(LIGHT>>s[i]&1)))return false;occ|=1u<<s[i];}return true;}
  bool ok(const int*s,int t)const{u32 o;return place(s,o)&&!sure(s,t^1,o);}
  void dec(u32 v,int*s,int&t)const{t=v&1;v>>=1;for(int i=0;i<k;i++){s[i]=v%S;v/=S;}}
  template<class F>void succ(u32 v,F f)const{int s[4],t;dec(v,s,t);u32 occ;if(!place(s,occ))return;
    for(int i=0;i<k;i++)if(kk[i]/6==t){int s0=s[i];u32 b=slide(kk[i]%6,s0,occ)&~occ;while(b){int d=__builtin_ctz(b);b&=b-1;s[i]=d;u32 o2=occ^(1u<<s0)^(1u<<d);if(!sure(s,t,o2))f(idx(s,t^1));}s[i]=s0;}
    if(others[t]>0&&!sure(s,t,occ))f(idx(s,t^1));}
  vector<u32> scc()const{vector<u32> id(n,0),num(n,0),low(n,0);vector<u32> stk;vector<char> on(n,0);vector<vector<u32>> adj;vector<pair<u32,u32>> call;u32 cn=0,nid=0;
    for(u32 v0=0;v0<n;v0++){if(num[v0])continue;int s[4],t;dec(v0,s,t);if(!ok(s,t)||idx(s,t)!=v0)continue;
      auto push=[&](u32 v){num[v]=low[v]=++cn;stk.push_back(v);on[v]=1;adj.emplace_back();vector<u32>&A=adj.back();succ(v,[&](u32 w){A.push_back(w);});call.push_back({v,0});};
      push(v0);
      while(!call.empty()){u32 v=call.back().first;u32 i=call.back().second;if(i<adj.back().size()){call.back().second++;u32 w=adj.back()[i];if(!num[w])push(w);else if(on[w])low[v]=min(low[v],num[w]);}
        else{call.pop_back();adj.pop_back();if(!call.empty())low[call.back().first]=min(low[call.back().first],low[v]);
          if(low[v]==num[v]){nid++;u32 y;do{y=stk.back();stk.pop_back();on[y]=0;id[y]=nid;}while(y!=v);}}}}
    return id;}
};
void bip(Tab&T){T.bipDone=true;for(int kd=0;kd<12;kd++){int t=kd%6;signed char*c=T.col[kd];memset(c,-2,32);
  for(int s0=0;s0<S;s0++){if(c[s0]!=-2||(T.docc>>s0&1))continue;vector<int> q{s0};c[s0]=0;bool bad=false;for(size_t h=0;h<q.size();h++){int s=q[h];u32 b=slide(t,s,T.docc)&~T.docc;while(b){int d=__builtin_ctz(b);b&=b-1;if(c[d]==-2){c[d]=c[s]^1;q.push_back(d);}else if(c[d]==c[s])bad=true;}}
    if(bad)for(int x:q)c[x]=-1;}}}
struct Alpha{unordered_map<u64,Tab*> tabs;u64 lastk=0;Tab*last=0;
  ~Alpha(){for(auto&x:tabs)delete x.second;}
  void comp(const Pos&P,int turn,int mask,u64 h[5],Tab**out=0){ // h: D,k1,parity,k2,k3
    u32 D[2][6],docc;frozen(P,D,docc);u64 kd=0;for(int c=0;c<2;c++)for(int t=0;t<6;t++)kd=mix(kd^D[c][t]);h[0]=kd;
    if(!last||lastk!=kd){auto it=tabs.find(kd);if(it==tabs.end()){Tab*T=new Tab;memcpy(T->D,D,sizeof D);T->pw[0]=P.p[0];T->pw[1]=P.p[1];T->docc=docc;
        for(int c=0;c<2;c++){T->mob[c]=0;for(int t=0;t<6;t++)T->mob[c]+=__builtin_popcount(kindBB(P,c,t)&~D[c][t]);}tabs[kd]=T;last=T;}else last=it->second;lastk=kd;}
    Tab&T=*last;if(out)*out=last;
    int mk[32],ms[32],m=0;for(int c=0;c<2;c++)for(int t=0;t<6;t++)each(kindBB(P,c,t)&~D[c][t],[&](int s){mk[m]=c*6+t;ms[m++]=s;});
    if(mask&4){if(!T.bipDone)bip(T);int p=turn;for(int i=0;i<m&&p>=0;i++){int c=T.col[mk[i]][ms[i]];p=c<0?-1:p^c;}h[2]=p+1;}
    int kq[4],sq[4];
    auto look=[&](int k){u32 key=0;for(int i=k-1;i>=0;i--)key=key*13+kq[i]+1;auto it=T.games.find(key);if(it==T.games.end()){Game g(T,k,kq);it=T.games.emplace(key,g.scc()).first;}
      u32 r=0;int a[4];for(int i=0;i<k;i++)a[i]=sq[i];for(int i=k-1;i>=0;i--)r=r*S+a[i];u32 id=it->second[2*r+turn];return mix(((u64)key<<32)|id);};
    if(mask&2){u64 x=0;for(int i=0;i<m;i++){kq[0]=mk[i];sq[0]=ms[i];x+=look(1);}h[1]=x;}
    if(mask&8){u64 x=0;for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){kq[0]=mk[i];sq[0]=ms[i];kq[1]=mk[j];sq[1]=ms[j];x+=look(2);}h[3]=x;}
    if(mask&16){u64 x=0;for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int l=j+1;l<m;l++){kq[0]=mk[i];sq[0]=ms[i];kq[1]=mk[j];sq[1]=ms[j];kq[2]=mk[l];sq[2]=ms[l];x+=look(3);}h[4]=x;}
  }};
