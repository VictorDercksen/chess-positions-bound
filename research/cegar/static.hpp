// order-free rules on the position alone. Bit 1: rule P (permanent regions), bit 2: rule O (last closing move of a cage)
#pragma once
Pos START_;int SP[2]; // start position, number of start pawns
bool PRT[5];
int staticRules(const Pos&P,int rights){
  static u64 lk=~0ull;static u32 LW;static signed char comp[12][32];static u8 can[12][32];static int ncmp[12];static int stc[12][32];
  u32 w0=P.p[0]&START_.p[0],w1=P.p[1]&START_.p[1];u32 Wl=w0|w1;for(int c=0;c<2;c++)if(rights>>c&1)Wl|=1u<<KH[c]|1u<<RH[c];
  bool ch=true;while(ch){ch=false;for(int c=0;c<2;c++)for(int t=0;t<5;t++)each(P.q[c][t]&START_.q[c][t]&~Wl,[&](int s){if(!(FS[t][s]&~Wl)){Wl|=1u<<s;ch=true;}});}
  u64 key=((u64)Wl<<34)^((u64)w0<<2)^rights^((u64)w1<<20);
  if(key!=lk){lk=key;LW=Wl;for(int c=0;c<2;c++){u32 pa=0;each(c?w0:w1,[&](int s){pa|=Patt[c^1][s];});int last=c?0:H-1,sev=c?1:H-2;u32 pr=0;for(int f=0;f<W;f++)for(int d=-1;d<=1;d++)if(f+d>=0&&f+d<W&&!(Wl>>(sev*W+f+d)&1))pr|=1u<<(last*W+f);
      for(int t=0;t<6;t++){int k=c*6+t;u32 bad=Wl;if(t==LB)bad|=DARK;if(t==DB)bad|=LIGHT;if(t==5){bad|=pa;}
        memset(comp[k],-1,32);ncmp[k]=0;memset(can[k],0,32);memset(stc[k],0,sizeof stc[k]);
        u32 sb=kindBB(START_,c,t);if(t==5)bad&=~(sb&~Wl);
        for(int s0=0;s0<S;s0++){if((bad>>s0&1)||comp[k][s0]>=0)continue;int id=ncmp[k]++;vector<int>q{s0};comp[k][s0]=id;for(size_t h=0;h<q.size();h++){int s=q[h];u32 fs=FS[t][s];
            if(CAS&&KH[c]>=0&&RH[c]>=0){int st=RH[c]>KH[c]?1:-1;if(t==5){if(s==KH[c])fs|=1u<<(s+2*st);if(s==KH[c]+2*st)fs|=1u<<KH[c];}if(t==R){if(s==RH[c])fs|=1u<<(KH[c]+st);if(s==KH[c]+st)fs|=1u<<RH[c];}}
            each(fs&~bad,[&](int d){if(comp[k][d]<0){comp[k][d]=id;q.push_back(d);}});}
          for(int s:q){if(t<5&&PRT[t]&&(pr>>s&1))can[k][id]=1;if(sb>>s&1)stc[k][id]++;}}}}}
  int res=3;
  for(int c=0;c<2&&(res&1);c++){int prom=0;for(int t=0;t<6&&(res&1);t++){int k=c*6+t;int cnt[32]={0};each(kindBB(P,c,t)&~Wl,[&](int s){if(comp[k][s]<0)res&=~1;else cnt[comp[k][s]]++;});
      for(int i=0;i<ncmp[k];i++)if(cnt[i]>stc[k][i]){if(!can[k][i])res&=~1;prom+=cnt[i]-stc[k][i];}}
    if(prom+__builtin_popcount(P.p[c])>SP[c])res&=~1;}
  // rule O
  u32 occ=P.occ(0)|P.occ(1);int men[2]={__builtin_popcount(P.occ(0)),__builtin_popcount(P.occ(1))},sm[2]={__builtin_popcount(START_.occ(0)),__builtin_popcount(START_.occ(1))};
  for(int c=0;c<2;c++)for(int t=0;t<5;t++)each(P.q[c][t],[&](int s0){if(!(res&2))return;u32 D=1u<<s0,todo=D;bool open=false;
      while(todo&&!open){int s=__builtin_ctz(todo);todo&=todo-1;if((P.p[0]|P.p[1])>>s&1)continue;if((P.k[0]|P.k[1])>>s&1){open=true;break;}int ty=0;for(int a=0;a<2;a++)for(int b=0;b<5;b++)if(P.q[a][b]>>s&1)ty=b;
        u32 fs=FS[ty][s];if(fs&~occ){open=true;break;}todo|=fs&~D;D|=fs;}
      if(open)return;bool st=true,ev=false;for(int a=0;a<2;a++){for(int b=0;b<5;b++)if((P.q[a][b]&D)&~START_.q[a][b])st=false;if((P.p[a]&D)&~START_.p[a])st=false;
        int fw=a?-W:W;bool cp=men[a^1]<sm[a^1];
        auto from=[&](int s){if(!(D>>(s-fw)&1))ev=true;if(cp)each(Patt[a^1][s]&~D,[&](int){ev=true;});};
        each(P.p[a]&D&~START_.p[a],from);u32 lastr=a?((1u<<W)-1):(((1u<<W)-1)<<(W*(H-1)));for(int b=0;b<5;b++)if(PRT[b])each(P.q[a][b]&D&lastr,from);}
      if(!st&&!ev)res&=~2;});
  return res;}
