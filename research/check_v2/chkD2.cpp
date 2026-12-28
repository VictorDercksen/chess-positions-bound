// (D), last part: White has the outside tempo. States (content of the current window, strip code of the other), moves W1 in the tempo game (share1).
// test 1: carry a black man y of type tau from w to w' (contents in U' = union of C'(y)). test 2: y in w, t or c holds a white man that is a valid partner:
// reach a window content in U (alternating game, good there) at w'. multi step fixpoints. arg mode 0/1
#include "win.hpp"
vector<Con> L;map<Con,int> id;vector<unsigned> S0,S1;struct Code{int code;Con c;int men;};vector<Code> K;
Con add(Con a,const Con&b){for(int i=0;i<8;i++)a[i]+=b[i];return a;}
bool inC(const Con&c,int w,int b){int kw=w&3,kb=b&3;if(kw==kb&&(kw==1||kw==2))return false;Con o=c;if(!o[w])return false;o[w]--;if(!o[b])return false;o[b]--;if(tot(o)>4||o[1]+o[5]>2||o[2]+o[6]>2)return false;if(kw==3&&kb==3&&tot(o)==o[3]+o[7])return false;return true;}
bool inU(const Con&c){for(int w=0;w<4;w++)for(int b=4;b<8;b++)if(inC(c,w,b))return true;return false;}
bool inT(const Con&c,int y){Con o=c;if(!o[y])return false;o[y]--;return tot(o)<=5&&o[1]+o[5]<=2&&o[2]+o[6]<=2;}
bool inUT(const Con&c){for(int y=4;y<8;y++)if(inT(c,y))return true;return false;}
int main(int ac,char**av){int mode=atoi(av[1]);L=allCon();for(size_t i=0;i<L.size();i++)id[L[i]]=i;auto ld=[&](const char*n,vector<unsigned>&S){S.resize(L.size()*1458);FILE*h=fopen(n,"rb");if(fread(&S[0],4,S.size(),h)!=S.size())exit(1);fclose(h);};ld("share0.bin",S0);ld("share1.bin",S1);
 vector<char> iu(L.size()),it(L.size());for(size_t i=0;i<L.size();i++){iu[i]=inU(L[i]);it[i]=inUT(L[i]);}
 for(int a=0;a<9;a++)for(int b=0;b<9;b++)for(int c=0;c<9;c++){int v[3]={a,b,c};bool ok=true;Code k;k.c=Con{};k.men=0;for(int i=0;i<3;i++)if(v[i]){k.men++;if(!fits(v[i]-1,i))ok=false;k.c[v[i]-1]++;}k.code=a*81+b*9+c;if(ok)K.push_back(k);}
 int nk=K.size();auto okT=[&](const Con&c){if(c[1]+c[5]>4||c[2]+c[6]>4)return false;if(mode)for(int i:{1,2,5,6})if(c[i]>3)return false;return true;};
 vector<pair<int,int>> st;for(size_t i=0;i<L.size();i++)if(it[i])for(int t=0;t<nk;t++)if(okT(add(L[i],K[t].c)))st.push_back({(int)i,t});
 vector<char> any2(L.size()*nk,0);for(int test=2;test>=1;test--)for(int x=4;x<8;x++){size_t NS=L.size()*nk;vector<char> win[4];for(auto&w:win)w.assign(NS,0);
  // test 1 goal: p=1 (at w'), x in content. test 2 goal: final step lands in U with good0
  if(test==1)for(auto&s:st)if(L[s.first][x])win[3][(size_t)s.first*nk+s.second]=1;
  for(bool ch=true;ch;){ch=false;for(int ps=0;ps<4;ps++){int p=ps>>1,xin=ps&1;for(auto&s:st){size_t me=(size_t)s.first*nk+s.second;if(win[ps][me])continue;const Con&c=L[s.first];const Code&t=K[s.second];if(xin?!c[x]:!t.c[x])continue;unsigned*sa=&S1[(size_t)s.first*1458];bool ok=false;
     for(int k=0;k<nk&&!ok;k++){Con r=c;bool su=true;for(int q=0;q<8;q++){if(r[q]<K[k].c[q]){su=false;break;}r[q]-=K[k].c[q];}if(!su)continue;Con c2=add(r,t.c);if(tot(c2)>6)continue;auto f=id.find(c2);if(f==id.end())continue;int j=f->second;if(!sa[2*K[k].code])continue;double v=(double)sa[2*K[k].code+1]/sa[2*K[k].code];
       if(test==2&&iu[j]){unsigned*sb=&S0[(size_t)j*1458];if(sb[2*t.code]&&v+(double)sb[2*t.code+1]/sb[2*t.code]>1+1e-9){ok=true;break;}}
       if(!it[j])continue;bool w=false;if(xin){if(r[x])w=win[(1-p)*2+1][(size_t)j*nk+k];if(K[k].c[x])w=w||win[(1-p)*2][(size_t)j*nk+k];}else w=win[(1-p)*2+1][(size_t)j*nk+k];
       if(!w)continue;unsigned*sb=&S1[(size_t)j*1458];if(sb[2*t.code]&&v+(double)sb[2*t.code+1]/sb[2*t.code]>1+1e-9)ok=true;}
     if(ok){win[ps][me]=1;ch=true;}}}}
  if(test==2)for(auto&s:st)if(L[s.first][x]&&win[1][(size_t)s.first*nk+s.second])any2[(size_t)s.first*nk+s.second]=1;
  long n=0,f=0,f2=0;map<string,int> ex;for(auto&s:st){const Con&c=L[s.first];if(!c[x])continue;if(test==2){Con a=add(c,K[s.second].c);bool v=false;for(int w=0;w<4;w++)if(a[w]&&!((w==(x&3))&&(w==1||w==2))){if(w==3&&x==7){if(tot(a)>a[3]+a[7])v=true;}else v=true;}if(!v)continue;}
    n++;if(!win[1][(size_t)s.first*nk+s.second]){f++;if(!any2[(size_t)s.first*nk+s.second])f2++;string e;for(int q:c)e+=char('0'+q);e+=" t";for(int q:K[s.second].c)e+=char('0'+q);ex[e]++;}}
  printf("test %d y %d mode %d starts %ld fails %ld, of these without a base pair in reach %ld\n",test,x,mode,n,f,f2);int q=0;for(auto&e:ex)if(q++<8)printf("   %s\n",e.first.c_str());fflush(stdout);}
}
