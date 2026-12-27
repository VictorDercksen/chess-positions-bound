// multi step version of (A) on two linked windows: state = (window at w: content c, strip code t on S') or (window at w': c', s on S).
// x white of type tau; goal: x in the content of w'. fixpoint of "can win". arg: mode as in chkA, maxmen
#include "win.hpp"
vector<Con> L;map<Con,int> id;vector<unsigned> S;struct Code{int code;Con c;int men;};vector<Code> K;
Con add(Con a,const Con&b){for(int i=0;i<8;i++)a[i]+=b[i];return a;}
bool inC(const Con&c,int w,int b){int kw=w&3,kb=b&3;if(kw==kb&&(kw==1||kw==2))return false;Con o=c;if(!o[w])return false;o[w]--;if(!o[b])return false;o[b]--;if(tot(o)>4||o[1]+o[5]>2||o[2]+o[6]>2)return false;if(kw==3&&kb==3&&tot(o)==o[3]+o[7])return false;return true;}
bool inU(const Con&c){for(int w=0;w<4;w++)for(int b=4;b<8;b++)if(inC(c,w,b))return true;return false;}
bool inUt(const Con&c,int x){for(int z=4;z<8;z++)if(inC(c,x,z))return true;return false;}
int main(int ac,char**av){int mode=atoi(av[1]);L=allCon();vector<int> U;for(size_t i=0;i<L.size();i++){id[L[i]]=i;}S.resize(L.size()*1458);FILE*h=fopen("share0.bin","rb");if(fread(&S[0],4,S.size(),h)!=S.size())return 1;
 vector<char> iu(L.size());for(size_t i=0;i<L.size();i++)iu[i]=inU(L[i]);
 for(int a=0;a<9;a++)for(int b=0;b<9;b++)for(int c=0;c<9;c++){int v[3]={a,b,c};bool ok=true;Code k;k.c=Con{};k.men=0;for(int i=0;i<3;i++)if(v[i]){k.men++;if(!fits(v[i]-1,i))ok=false;k.c[v[i]-1]++;}k.code=a*81+b*9+c;if(ok)K.push_back(k);}
 int nk=K.size();auto okT=[&](const Con&c){if(c[1]+c[5]>4||c[2]+c[6]>4)return false;if(mode)for(int i:{1,2,5,6})if(c[i]>3)return false;return true;};
 for(int x=0;x<4;x++){ // state (i,t): window holds content i, other strip code t; x marked: inside window (I) or on the strip (O; x on strip cell of code -> some cell of type x)
  // symmetric in w and w'. target for start (window w, x inside): state (window w', x inside). Track position p in {w,w'} and xin.
  // states: p*2+xin ; win1 = {p=1,xin=1}. moves from (p,xin,i,t): choose drop code k (without x or with x) -> (1-p, .., c-k+t, k)
  size_t NS=L.size()*nk;vector<char> win[4];for(auto&w:win)w.assign(NS,0);
  vector<pair<int,int>> st;for(size_t i=0;i<L.size();i++)if(iu[i])for(int t=0;t<nk;t++)if(okT(add(L[i],K[t].c)))st.push_back({(int)i,t});
  for(auto&s:st)if(inUt(L[s.first],x))win[3][(size_t)s.first*nk+s.second]=1;
  int it=0;for(bool ch=true;ch;it++){ch=false;for(int ps=0;ps<4;ps++){int p=ps>>1,xin=ps&1; // ps index p*2+xin ; 3 is goal
     for(auto&s:st){size_t me=(size_t)s.first*nk+s.second;if(win[ps][me])continue;const Con&c=L[s.first];const Code&t=K[s.second];if(xin?!c[x]:!t.c[x])continue;unsigned*sa=&S[(size_t)s.first*1458];
      bool ok=false;for(int k=0;k<nk&&!ok;k++){Con r=c;bool su=true;for(int q=0;q<8;q++){if(r[q]<K[k].c[q]){su=false;break;}r[q]-=K[k].c[q];}if(!su)continue;Con c2=add(r,t.c);if(tot(c2)>6)continue;auto f=id.find(c2);if(f==id.end()||!iu[f->second])continue;
        bool pin=false,pout=false;if(xin){if(r[x])pin=win[(1-p)*2+1][(size_t)f->second*nk+k];if(K[k].c[x])pout=win[(1-p)*2][(size_t)f->second*nk+k];}else pin=win[(1-p)*2+1][(size_t)f->second*nk+k];
        if(!pin&&!pout)continue;unsigned*sb=&S[(size_t)f->second*1458];if(!sa[2*K[k].code]||!sb[2*t.code])continue;if((double)sa[2*K[k].code+1]/sa[2*K[k].code]+(double)sb[2*t.code+1]/sb[2*t.code]>1+1e-9)ok=true;}
      if(ok){win[ps][me]=1;ch=true;}}}}
  long n=0,f=0;map<int,long> by,byall;map<string,int> ex;for(auto&s:st){const Con&c=L[s.first];if(!c[x])continue;{Con a=add(c,K[s.second].c);bool v=false;for(int z=4;z<8;z++)if(a[z]&&!((z&3)==x&&(x==1||x==2)))v=true;if(!v)continue;}n++;int m=tot(c)+K[s.second].men;byall[m]++;if(!win[1][(size_t)s.first*nk+s.second]){f++;by[m]++;string e;for(int q:c)e+=char('0'+q);e+=" t";for(int q:K[s.second].c)e+=char('0'+q);ex[to_string(m)+": "+e]++;}}
  printf("tau %d mode %d rounds %d starts %ld fails %ld |",x,mode,it,n,f);for(auto&b:by)printf(" men %d: %ld",b.first,b.second);puts("");int q=0;for(auto&e:ex)if(q++<10)printf("   %s\n",e.first.c_str());fflush(stdout);}
}
