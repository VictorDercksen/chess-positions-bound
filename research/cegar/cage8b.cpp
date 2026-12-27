// 8x8 filter. argv[1]: bitmask 1 = permanent regions (rule P), 2 = last closing move of a cage (rule O). Contains Inv.
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u64;
char B[64];
inline bool on(int x,int y){return x>=0&&x<8&&y>=0&&y<8;}
const int DX[8]={1,-1,0,0,1,1,-1,-1},DY[8]={0,0,1,-1,1,-1,1,-1},NX[8]={1,2,-1,-2,1,2,-1,-2},NY[8]={2,1,2,1,-2,-1,-2,-1};
const char*START="RNBQKBNRPPPPPPPP................................pppppppprnbqkbnr";
bool attackedBy(int k,bool byW){int kx=k&7,ky=k>>3;auto P=[&](char c){return byW?(char)toupper(c):c;};
  for(int i=0;i<8;i++)if(on(kx+NX[i],ky+NY[i])&&B[(ky+NY[i])*8+kx+NX[i]]==P('n'))return true;
  for(int i=0;i<8;i++){int x=kx+DX[i],y=ky+DY[i],d=1;while(on(x,y)){char c=B[y*8+x];if(c!='.'){if(c==P('q')||c==P(i<4?'r':'b'))return true;if(d==1&&c==P('k'))return true;if(d==1&&i>=4&&c==P('p')&&DY[i]==(byW?-1:1))return true;break;}x+=DX[i];y+=DY[i];d++;}}
  return false;}
u64 firstSteps(char k,int s){u64 r=0;int x=s&7,y=s>>3;if(k=='n'){for(int i=0;i<8;i++)if(on(x+NX[i],y+NY[i]))r|=1ull<<((y+NY[i])*8+x+NX[i]);return r;}
  for(int i=0;i<8;i++){if(k=='r'&&i>=4)continue;if(k=='b'&&i<4)continue;if(on(x+DX[i],y+DY[i]))r|=1ull<<((y+DY[i])*8+x+DX[i]);}return r;}
int main(int argc,char**argv){int mode=argc>1?atoi(argv[1]):3;string line;
 while(getline(cin,line)){stringstream ss(line);string b,t,c,e;ss>>b>>t>>c>>e;memset(B,'.',64);int y=7,x=0;for(char ch:b){if(ch=='/'){y--;x=0;}else if(isdigit(ch))x+=ch-'0';else B[y*8+x++]=ch;}
  int men=0,wm=0,bm=0,k=-1;for(int s=0;s<64;s++)if(B[s]!='.'){men++;(isupper(B[s])?wm:bm)++;if(B[s]==(t=="w"?'k':'K'))k=s;}
  bool ok=!attackedBy(k,t=="w");
  // permanent walls
  u64 W_=0;{u64&W=W_;if(mode&1){for(int f=0;f<8;f++){if(B[8+f]=='P')W|=1ull<<(8+f);if(B[48+f]=='p')W|=1ull<<(48+f);}
    for(char q:c){if(q=='K')W|=1ull<<4|1ull<<7;if(q=='Q')W|=1ull<<4|1ull;if(q=='k')W|=1ull<<60|1ull<<63;if(q=='q')W|=1ull<<60|1ull<<56;}
    bool ch=true;while(ch){ch=false;for(int s=0;s<64;s++)if(!(W>>s&1)&&(s<8||s>=56)&&B[s]==START[s]&&tolower(B[s])!='k'&&!(firstSteps(tolower(B[s]),s)&~W)){W|=1ull<<s;ch=true;}}}}
  int prom[2]={0,0};
  for(int col=0;col<2&&ok;col++)for(char kd:{(char)98,(char)110,(char)114,(char)113,(char)107}){char m=col?kd:toupper(kd);u64 W=((mode&4)&&kd!='b')?0:W_;
    u64 bad=W; if(kd=='k'){for(int s=8;s<56;s++)if(W>>s&1){if(B[s]==(col?'P':'p')){int yy=(s>>3)+(col?1:-1);for(int d=-1;d<=1;d+=2)if(on((s&7)+d,yy))bad|=1ull<<(yy*8+(s&7)+d);}}
         bad&=~(1ull<<(col?60:4)); bad&=~W|bad; }
    int comp[64];memset(comp,-1,sizeof comp);int nc=0;
    auto isWallHome=[&](int s){return (W>>s&1)&&B[s]==m;};
    for(int s0=0;s0<64;s0++){if(comp[s0]>=0||(bad>>s0&1))continue;vector<int>q{s0};comp[s0]=nc;for(size_t h=0;h<q.size();h++){int s=q[h];u64 fs=firstSteps(kd,s);
        if(kd=='k'){if(s==4)fs|=1ull<<6|1ull<<2;if(s==60)fs|=1ull<<62|1ull<<58;if(s==6||s==2)fs|=1ull<<4;if(s==62||s==58)fs|=1ull<<60;}
        if(kd=='r'){auto pr=[&](int a,int b){if(s==a)fs|=1ull<<b;if(s==b)fs|=1ull<<a;};pr(7,5);pr(0,3);pr(63,61);pr(56,59);}
        for(int d=0;d<64;d++)if((fs>>d&1)&&!(bad>>d&1)&&comp[d]<0){comp[d]=nc;q.push_back(d);}}nc++;}
    vector<int> cnt(nc,0),st(nc,0),pr(nc,0);
    for(int s=0;s<64;s++){if(B[s]==m&&!isWallHome(s)){if(comp[s]<0){ok=false;break;}cnt[comp[s]]++;}if(START[s]==m&&!isWallHome(s)&&comp[s]>=0)st[comp[s]]++;}
    if(!ok)break;
    int last=col?0:7,sev=col?1:6;for(int f=0;f<8;f++){int s=last*8+f;if(kd=='k'||comp[s]<0)continue;bool can=false;for(int d=-1;d<=1;d++)if(on(f+d,sev)&&!(W>>(sev*8+f+d)&1))can=true;if(can)pr[comp[s]]=1;}
    for(int i=0;i<nc;i++)if(cnt[i]>st[i]){if(!pr[i]){ok=false;break;}prom[col]+=cnt[i]-st[i];}
    // bishops: excess is per colour of square; regions of one square colour are separate components, so nothing else to do
  }
  if(ok){int pw=0,pb=0,fc=0;for(int f=0;f<8;f++){int w=0;for(int r=0;r<8;r++){char q=B[r*8+f];if(q=='P')w++,pw++;else if(q=='p'){pb++;if(w){w--;fc++;}}}}
    int a=pw+prom[0],q=pb+prom[1];ok=a<=8&&q<=8&&men+a+q<=40+fc;}
  if(ok&&(mode&2)){ // rule O
    for(int s0=0;s0<64&&ok;s0++){char q=B[s0];if(q=='.'||tolower(q)=='p'||tolower(q)=='k')continue;
      u64 D=1ull<<s0;vector<int>st{s0};bool open=false;while(!st.empty()&&!open){int s=st.back();st.pop_back();char m=tolower(B[s]);if(m=='p')continue;if(m=='k'){open=true;break;} // a king in the cage: treat as open (weaker)
        u64 fs=firstSteps(m,s);while(fs){int d=__builtin_ctzll(fs);fs&=fs-1;if(B[d]=='.'){open=true;break;}if(!(D>>d&1)){D|=1ull<<d;st.push_back(d);}}}
      if(open)continue;
      bool start=true,ev=false;for(int s=0;s<64;s++)if(D>>s&1){if(B[s]!=START[s])start=false;bool w=isupper(B[s]);int f=s&7,r=s>>3;int bk=w?-1:1;bool capt=w?bm<=15:wm<=15;auto fr=[&](int a,int b){return on(a,b)&&!(D>>(b*8+a)&1);};
          if(tolower(B[s])=='p'){int home=w?1:6;if(r!=home){if(fr(f,r+bk))ev=true;if(capt&&(fr(f-1,r+bk)||fr(f+1,r+bk)))ev=true;}}
          else if(r==(w?7:0)){if(fr(f,r+bk))ev=true;if(capt&&(fr(f-1,r+bk)||fr(f+1,r+bk)))ev=true;}}
      if(!start&&!ev)ok=false;}
  }
  puts(ok?"1":"0");}
}
