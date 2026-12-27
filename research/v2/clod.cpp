// closure of the window families: greatest set C of contents (8 types, at most 6 men) with table property H such that the sparse window can
// move on in every direction, whatever stands on the new strip, taking any chosen man with it.
#include <bits/stdc++.h>
using namespace std;typedef array<int,8> T8;static map<T8,int> ix;static vector<T8> Cn;static vector<char> in;static int sz(const T8&t){int s=0;for(int x:t)s+=x;return s;}
static bool fits(const T8&t,int d,int l){int a=t[1]+t[5],b=t[2]+t[6];return a<=d&&b<=l&&sz(t)<=d+l;}
int main(int c,char**v){int capA=atoi(v[1]);// bishops per colour
 for(const char*f:{"wl5.txt","wl6.txt"}){ifstream i(f);string l;while(getline(i,l)){istringstream s(l);string k,h,a;long t,g;s>>k>>t>>g>>h>>a;T8 n;for(int j=0;j<8;j++)n[j]=k[j]-'0';if(h!="H1")continue;for(int s2=0;s2<4;s2++){T8 b=n;if(s2&1)for(int q=0;q<4;q++)swap(b[q],b[q+4]);if(s2&2){swap(b[1],b[2]);swap(b[5],b[6]);}if(b[1]+b[5]>capA||b[2]+b[6]>capA)continue;if(!ix.count(b)){ix[b]=Cn.size();Cn.push_back(b);}}}}
 int n=Cn.size();in.assign(n,1);printf("start with %d contents\n",n);
 vector<T8> sub[7];function<void(T8&,int,int)> g=[&](T8&t,int k,int left){if(k==8){sub[sz(t)].push_back(t);return;}for(int e=0;e<=left;e++){t[k]=e;g(t,k+1,left-e);}t[k]=0;};T8 z{};g(z,0,4);
 struct Arc{int d,l,D,L;};vector<Arc> arcs={{2,1,2,1},{1,2,1,2}};if(c>2)arcs.push_back({2,2,2,2});
 bool ch=true;int round=0;while(ch){ch=false;round++;int rem=0;for(int i=0;i<n;i++)if(in[i]){const T8&C=Cn[i];bool ok=true;for(auto&a:arcs){// possible leaving sets
     vector<T8> Ls;for(int k=0;k<=a.d+a.l;k++)for(auto&L:sub[k]){bool s=fits(L,a.d,a.l);for(int j=0;j<8;j++)s=s&&L[j]<=C[j];if(s)Ls.push_back(L);}
     for(int k=0;k<=a.D+a.L&&ok;k++)for(auto&A:sub[k]){if(!fits(A,a.D,a.L)||C[1]+C[5]+A[1]+A[5]>capA||C[2]+C[6]+A[2]+A[6]>capA)continue;int need=0,have=0;for(int j=0;j<8;j++)if(C[j])need|=1<<j;
        for(auto&L:Ls){T8 N;int s=0;for(int j=0;j<8;j++){N[j]=C[j]-L[j]+A[j];s+=N[j];}if(s>6)continue;auto it=ix.find(N);if(it==ix.end()||!in[it->second])continue;for(int j=0;j<8;j++)if(C[j]>L[j])have|=1<<j;if((have&need)==need)break;}
        if((have&need)!=need){ok=false;if(round==1&&C[0]&&C[4]&&sz(C)<=6){static map<string,int> R;string q;for(int x:A)q+=char('0'+x);if(rem<2000){for(int x:C)fprintf(stderr,"%d",x);fprintf(stderr," arc %d%d adv %s need %d have %d\n",a.d,a.l,q.c_str(),need,have);}}break;}}
     if(!ok)break;}
   if(!ok){in[i]=0;rem++;ch=true;}}printf("round %d removed %d\n",round,rem);fflush(stdout);}
 int k=0;map<int,array<int,2>> H;map<int,int> all;for(int i=0;i<n;i++){H[sz(Cn[i])][in[i]]++;k+=in[i];}printf("left %d\n",k);for(auto&h:H)printf("size %d: out %d in %d\n",h.first,h.second[0],h.second[1]);ofstream o("fam.txt");for(int i=0;i<n;i++)if(in[i]){for(int x:Cn[i])o<<x;o<<"\n";}
 int q=0;for(int i=0;i<n&&q<40;i++)if(!in[i]&&sz(Cn[i])>=4){q++;for(int x:Cn[i])printf("%d",x);printf(" ");}puts("");}
