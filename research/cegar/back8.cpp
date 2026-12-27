// 8x8 filter: finite backward tree. argv[1]=B (max tree size). accept if a predecessor by an irreversible move satisfies Inv, or tree exceeds B.
#include <bits/stdc++.h>
using namespace std; struct P{array<char,64> b;int t;bool operator<(const P&o)const{return tie(t,b)<tie(o.t,o.b);}}; // t: side to move 0 white
inline bool on(int x,int y){return x>=0&&x<8&&y>=0&&y<8;}
const int DX[8]={1,-1,0,0,1,1,-1,-1},DY[8]={0,0,1,-1,1,-1,1,-1},NX[8]={1,2,-1,-2,1,2,-1,-2},NY[8]={2,1,2,1,-2,-1,-2,-1};
bool att(const array<char,64>&B,int k,int by){int kx=k&7,ky=k>>3;auto C=[&](char c){return by==0?(char)toupper(c):c;};
  for(int i=0;i<8;i++)if(on(kx+NX[i],ky+NY[i])&&B[(ky+NY[i])*8+kx+NX[i]]==C('n'))return true;
  for(int i=0;i<8;i++){int x=kx+DX[i],y=ky+DY[i],d=1;while(on(x,y)){char c=B[y*8+x];if(c!='.'){if(c==C('q')||c==C(i<4?'r':'b'))return true;if(d==1&&c==C('k'))return true;if(d==1&&i>=4&&c==C('p')&&DY[i]==(by==0?-1:1))return true;break;}x+=DX[i];y+=DY[i];d++;}}return false;}
int king(const array<char,64>&B,int c){char k=c?'k':'K';for(int s=0;s<64;s++)if(B[s]==k)return s;return -1;}
bool inv(const array<char,64>&B){int n[128]={0},d[128]={0},men=0;for(int s=0;s<64;s++)if(B[s]!='.'){men++;n[(int)B[s]]++;if(((s&7)+(s>>3))%2==0)d[(int)B[s]]++;}
  auto u=[&](bool w){auto C=[&](char ch){return (int)(w?(char)toupper(ch):ch);};auto m=[](int a,int b){return max(a-b,0);};int D=d[C('b')],L=n[C('b')]-D;return n[C('p')]+m(n[C('q')],1)+m(n[C('r')],2)+m(n[C('n')],2)+m(D,1)+m(L,1);};
  int f=0;for(int x=0;x<8;x++){int w=0;for(int y=0;y<8;y++){if(B[y*8+x]=='P')w++;else if(B[y*8+x]=='p'&&w){w--;f++;}}}
  int a=u(1),q=u(0);int wm=0,bm=0;for(char c:B)if(c!='.')(isupper(c)?wm:bm)++;return a<=8&&q<=8&&men+a+q<=40+f&&wm<=16&&bm<=16;}
struct S{int fixedMask;set<int> fix;};
int main(int argc,char**argv){int LIM=argc>1?atoi(argv[1]):1;string line;const string ST="RNBQKBNRPPPPPPPP................................pppppppprnbqkbnr";
 while(getline(cin,line)){stringstream ss(line);string b,t,c,e;ss>>b>>t>>c>>e;P q;q.b.fill('.');int y=7,x=0;for(char ch:b){if(ch=='/'){y--;x=0;}else if(isdigit(ch))x+=ch-'0';else q.b[y*8+x++]=ch;}q.t=t=="b";
  set<int> fix;for(char r:c){if(r=='K'){fix.insert(4);fix.insert(7);}if(r=='Q'){fix.insert(4);fix.insert(0);}if(r=='k'){fix.insert(60);fix.insert(63);}if(r=='q'){fix.insert(60);fix.insert(56);}}
  bool ok=inv(q.b)&&!att(q.b,king(q.b,q.t^1),q.t);
  if(ok&&e!="-"){int s=(e[1]-'1')*8+e[0]-'a';int m=q.t^1,fw=m?-8:8;P p=q;p.t=m;ok=q.b[s]=='.'&&q.b[s-fw]=='.'&&q.b[s+fw]==(m?'p':'P');if(ok){p.b[s+fw]='.';p.b[s-fw]=m?'p':'P';ok=!att(p.b,king(p.b,q.t),m);}
    puts(ok?"1":"0");continue;}
  if(ok){vector<P> v{q};set<P> seen{q};bool g=false;
    for(size_t h=0;h<v.size()&&!g;h++){P Q=v[h];int m=Q.t^1,fw=m?-8:8;auto me=[&](char k){return m?k:(char)toupper(k);};auto op=[&](char k){return m?(char)toupper(k):k;};
      if(string(Q.b.begin(),Q.b.end())==ST){g=true;break;}
      int tm=0;for(char ch:Q.b)if(ch!='.'&&(m?isupper(ch):islower(ch)))tm++;bool cap=tm<16;int ok_=king(Q.b,Q.t);
      auto irr=[&](P&p){if(g)return;p.t=m;int k=king(p.b,Q.t);if(!att(p.b,k,m)&&inv(p.b))g=true;};
      auto caps=[&](P p,int d){if(!cap)return;for(char z:{'q','r','b','n','p'}){if(z=='p'&&(d<8||d>=56))continue;p.b[d]=op(z);irr(p);}};
      for(int d=0;d<64&&!g;d++){char ch=Q.b[d];if(ch=='.'||(m?isupper(ch):islower(ch))||fix.count(d))continue;char k=tolower(ch);int f=d&7,r=d>>3;
        if(k=='p'){int hr=m?6:1;if(r==hr)continue;P p=Q;p.b[d]='.';if(Q.b[d-fw]=='.'&&r!=(m?7:0)){p.b[d-fw]=ch;irr(p);p.b[d-fw]='.';if(r==(m?4:3)&&Q.b[d-2*fw]=='.'){p.b[d-2*fw]=ch;irr(p);p.b[d-2*fw]='.';}}
          for(int a=-1;a<=1;a+=2)if(on(f+a,r)&&Q.b[d-fw+a]=='.'){P z=p;z.b[d-fw+a]=ch;caps(z,d);
            if(r==(m?2:5)&&Q.b[d-fw]=='.'&&Q.b[d+fw]=='.'&&cap){z.b[d]='.';z.b[d-fw]=op('p');irr(z);}}continue;}
        auto un=[&](int s){P p=Q;p.b[d]='.';p.b[s]=ch;p.t=m;caps(p,d);if(!g&&!att(p.b,ok_,m)&&seen.insert(p).second)v.push_back(p);};
        if(k=='n'){for(int i=0;i<8;i++)if(on(f+NX[i],r+NY[i])){int s=(r+NY[i])*8+f+NX[i];if(Q.b[s]=='.')un(s);}}
        else for(int i=0;i<8;i++){if(k=='r'&&i>=4)continue;if(k=='b'&&i<4)continue;int a=f+DX[i],z=r+DY[i];while(on(a,z)&&Q.b[z*8+a]=='.'){un(z*8+a);if(k=='k')break;a+=DX[i];z+=DY[i];}}
        if(k!='k'&&r==(m?0:7)){P p=Q;p.b[d]='.';if(Q.b[d-fw]=='.'){p.b[d-fw]=me('p');irr(p);p.b[d-fw]='.';}for(int a=-1;a<=1;a+=2)if(on(f+a,r)&&Q.b[d-fw+a]=='.'){P z=p;z.b[d-fw+a]=me('p');caps(z,d);}}
        if(k=='k'){int e1=m?60:4;for(int sd:{1,-1})if(d==e1+2*sd){int co=sd>0?e1+3:e1-4;if(Q.b[e1+sd]==me('r')&&Q.b[e1]=='.'&&Q.b[co]=='.'&&(sd>0||Q.b[e1-3]=='.')){P p=Q;p.b[d]='.';p.b[e1+sd]='.';p.b[e1]=me('k');p.b[co]=me('r');if(!att(p.b,e1,Q.t)&&!att(p.b,e1+sd,Q.t))irr(p);}}}
      }
      if((int)v.size()>LIM)g=true;}
    ok=g;}
  puts(ok?"1":"0");}
}
