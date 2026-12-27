// stage B2 for all patterns: fill all neighbour squares of both kings.  mode bit0: need rook AND knight (else either)
#define main main_
#include "b1.cpp"
#undef main
struct Ry{int k,s,o;bool orth;};
int main(int c,char**v){ini();int md=atoi(v[1]);bool both=atoi(v[2]);int show=atoi(v[3]);bool useN=c>4;double M0=0,M1=0;auto in=[&](int s){return s%8>0&&s%8<7&&s/8>0&&s/8<7;};map<int,array<double,4>> Q;
 for(int a=0;a<64;a++)for(int b=0;b<64;b++){int x=a%8,y=a/8;if(x>3||y>x)continue;int ds=max(abs(a%8-b%8),abs(a/8-b/8));if(ds<md)continue;if(in(a)&&!in(b))continue;if(in(b)&&!useN)continue;
   vector<Ry> r;int Kq[2]={a,b};for(int k=0;k<2;k++){int z=Kq[k];for(int d=0;d<8;d++){int X=z%8+dx8[d],Y=z/8+dy8[d];if(X<0||Y<0||X>7||Y>7)continue;int s=Y*8+X;X+=dx8[d];Y+=dy8[d];int o=(X<0||Y<0||X>7||Y>7)?-1:Y*8+X;r.push_back({k,s,o,d<4});}}
   int n=r.size();u64 K=1ull<<a|1ull<<b,NS=KNA[a]|KNA[b];double tot=0,ok=0,rg=0;mt19937 g(a*64+b);string ex;int cnt=min(1<<n,2048);
   for(int it=0;it<cnt;it++){int pt=(1<<n)<=2048?it:g()&((1<<n)-1);u64 C=0,op=0;vector<char> st(n);/*0 closed at s,1 guard at o, 2 empty*/double w=1;for(int i=0;i<n;i++){if(pt>>i&1)st[i]=0,C|=1ull<<r[i].s,w*=.44;else if(r[i].o>=0)st[i]=1,C|=1ull<<r[i].o,op|=1ull<<r[i].s,w*=.56;else st[i]=2,op|=1ull<<r[i].s,w*=.56;}if((1<<n)>2048)w=1;
     op&=~C;tot+=w;u64 un=~(K|C|op);// unknown squares
     u64 E=0;bool fail=false;int filled=0;auto R0=comps(~(K|C|op|NS));u64 B=0;for(u64 q:R0)if(pc(q)>pc(B))B=q;if(pc(B)<12){fail=true;}else rg+=w;
     while(!fail){ // region
       auto Rs=comps(~(K|C|op|NS));u64 B2=0;for(u64 q:Rs)if(q&B&&pc(q&B)>=12&&(q&B)==B)B2=q;if(!B2){fail=true;break;}B=B2;un&=~B;E|=B;
       u64 oo=0,od=0;for(int k=0;k<2;k++)for(u64 q=op&KA[Kq[k]];q;q&=q-1){int s=__builtin_ctzll(q);if(s%8==Kq[k]%8||s/8==Kq[k]/8)oo|=1ull<<s;else od|=1ull<<s;}
       bool ch=true,prog=false;while(ch){ch=false;for(u64 m=un;m;m&=m-1){int z=__builtin_ctzll(m);bool g2=true;for(int k=0;k<4&&g2;k++){u64 stop=k==3?(E|op)&~NS:(E|op)&~(k<2?oo:0)&~(k==0||k==2?od:0);g2=flood(k,1ull<<z,E|op,stop)&B;}if(g2){E|=1ull<<z;un&=~(1ull<<z);ch=prog=true;}}}
       bool any=false;for(int i=0;i<n;i++)if(st[i]&&!((0x8100000000000081ull>>r[i].s&1)&&st[i]==2)){int k=r[i].k;u64 s=1ull<<r[i].s;if(C&s){st[i]=0;continue;}any=true;u64 oa=op&KA[Kq[k]],ob=op&KA[Kq[1-k]];(void)ob;bool gg[4];for(int t:{0,3}){u64 fb=t==3?KNA[Kq[1-k]]:0;if(t==0)fb|=op&KA[Kq[1-k]];if(0)for(u64 q=op&KA[Kq[1-k]];q;q&=q-1){int z=__builtin_ctzll(q);if(z%8==Kq[1-k]%8||z/8==Kq[1-k]/8)fb|=1ull<<z;}
            gg[t]=flood(t,B,E|op,(E|oa)&~fb)&s;}
          bool f=both?gg[0]&&gg[3]:gg[0]||gg[3];if(f){C|=s;op&=~s;if(st[i]==1){u64 o=1ull<<r[i].o;bool used=false;for(int j=0;j<n;j++)if(j!=i&&st[j]==1&&r[j].o==r[i].o)used=true;for(int j=0;j<n;j++)if(r[j].s==r[i].o&&1)used|=st[j]==0;if(!used){C&=~o;un|=o;}}st[i]=0;prog=true;filled++;break;}}
       if(!any)break;if(!prog){fail=true;}}
     if(!fail)ok+=w;else if(ex.size()<200){ex+=" ";for(int i=0;i<n;i++)ex+=char('0'+st[i]);}}
   int t=in(a)+in(b);auto&q=Q[t*10+ds];q[0]+=1;q[1]+=rg/tot;q[2]+=ok/tot;if(show)printf("%s%s region %.3f filled %.3f %s\n",nm(a).c_str(),nm(b).c_str(),rg/tot,ok/tot,show>1?ex.c_str():"");}
 for(auto&q:Q)printf("interior %d dist %d: pairs %.0f region %.3f filled %.3f\n",q.first/10,q.first%10,q.second[0],q.second[1]/q.second[0],q.second[2]/q.second[0]);}
