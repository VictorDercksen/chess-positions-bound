s=open('safe6.cpp').read()
# search that treats table wins/draws, a bare enemy king and members of the current set as goals for S
eng='''
struct Hook{vector<TTE> tt;U mask,nodes=0;Hook(int lg):tt(1ull<<lg),mask((1ull<<lg)-1){}
 // static view for S: material, then few enemy men, then few men
 static int ev(const Pos&x){int e=Eng::ev(x);if(x.t!=S)e=-e;int o=__builtin_popcount(x.o[S^1]),m=__builtin_popcount(x.o[S]);e+=-25*o-10*m;return x.t==S?e:-e;}
 int known(const Pos&x,int ply){B32 op=x.o[S^1];int g=0;if(!(op&(op-1)))g=1;else if(TB::men(x)<=5){int v=tv(x);g=(x.t==S?v!=1:v!=3)?1:-1;}else if(x.t==S){int f=find(canon(x));if(f>=0)g=N_[f].st==2?-1:1;}if(!g)return 0;int s=g>0?25000-ply:-25000+ply;return x.t==S?s:-s;}
 int qs(const Pos&x,int a,int b,int ply){nodes++;int e=ev(x);if(e>=b)return e;if(e>a)a=e;Mv l[200];int n=gen(x,l),sc[200],m=0;for(int i=0;i<n;i++)if(Eng::cap(x,l[i])||l[i].pr==Q){sc[m]=Eng::ord(x,l[i]);l[m++]=l[i];}
  for(int i=0;i<m;i++){int j=i;for(int k=i+1;k<m;k++)if(sc[k]>sc[j])j=k;swap(l[i],l[j]);swap(sc[i],sc[j]);Pos y=mk(x,l[i]);if(chk(y,x.t))continue;int s=-qs(y,-b,-a,ply+1);if(s>e){e=s;if(s>a){a=s;if(s>=b)return s;}}}return e;}
 int go(const Pos&x,int d,int a,int b,int ply){if(ply){int k=known(x,ply);if(k)return k;}if(d<=0)return qs(x,a,b,ply);nodes++;bool ic=chk(x,x.t);U h=hsh(x);TTE&t=tt[h&mask];Mv hm{-1,0,0,0};if(t.k==h){hm=t.m;if(t.d>=d&&ply&&abs(t.s)<20000){int s=t.s;if(t.f==0||(t.f==1&&s>=b)||(t.f==2&&s<=a))return s;}}
  Mv l[200];int n=gen(x,l),sc[200],best=-32000,a0=a,lg=0;Mv bm=hm;for(int i=0;i<n;i++)sc[i]=(l[i].s==hm.s&&l[i].d==hm.d&&l[i].pr==hm.pr)?1<<20:Eng::ord(x,l[i]);
  for(int i=0;i<n;i++){int j=i;for(int k=i+1;k<n;k++)if(sc[k]>sc[j])j=k;swap(l[i],l[j]);swap(sc[i],sc[j]);Pos y=mk(x,l[i]);if(chk(y,x.t))continue;lg++;int s;if(lg==1)s=-go(y,d-1,-b,-a,ply+1);else{s=-go(y,d-1,-a-1,-a,ply+1);if(s>a&&s<b)s=-go(y,d-1,-b,-a,ply+1);}
   if(s>best){best=s;bm=l[i];if(s>a){a=s;if(s>=b)break;}}}
  if(!lg){if(!ic)return x.t==S?25000-ply:-25000+ply;return -30000+ply;}tt[h&mask]={h,(int16_t)best,(int8_t)d,(int8_t)(best>=b?1:best<=a0?2:0),bm};return best;}
};
static Hook*HK;static U hooked=0;
'''
i=s.index('static vector<int> rq;'); s=s[:i]+eng+s[i:]
a=s.index(' if(b<0){int bs=-32000,al;'); b=s.index(' N_[i].m=l[b];N_[i].st=1;')
s=s[:a]+''' if(b<0){int bs=0;for(int d=2;d<=DEP;d++){N_[i].st=2;bs=HK->go(x,d,-32000,32000,0);N_[i].st=0;if(bs>20000||bs<-20000)break;}
  if(bs>20000)hooked++;if(bs<-TH){soft++;refute(i);return;}
  Mv q=HK->tt[hsh(x)&HK->mask].m;for(int j=0;j<n;j++)if(l[j].s==q.s&&l[j].d==q.d&&l[j].pr==q.pr)b=j;
  if(b<0||!ok[b]){soft++;refute(i);return;}}
'''+s[b:]
s=s.replace('E=new Eng(21);','E=new Eng(4);HK=new Hook(21);').replace('rechoose %llu done %.5f\\n"','rechoose %llu hooked %llu done %.5f big %zu\\n"').replace('(long long)rech,done);}','(long long)rech,(long long)hooked,done,(size_t)count_if(N_.begin(),N_.end(),[](const Node&n){return TB::men(n.x)>=8;}));}')
open('safe7.cpp','w').write(s)
