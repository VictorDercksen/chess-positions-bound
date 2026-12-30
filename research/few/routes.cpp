// Search only for short openings to the sparse targets supplied by proof.py.
// This code is untrusted. The generated moves are replayed with Low.play_next.
#include <array>
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;

struct Node {
    int a,b,p,n,t;
    int code() const {return (((a*64+b)*64+p)*64+n)*2+t;}
    explicit Node(int id):a(id>>19),b((id>>13)&63),p((id>>7)&63),n((id>>1)&63),t(id&1){}
    Node(int a,int b,int p,int n,int t):a(a),b(b),p(p),n(n),t(t){}
};
struct Prev {int parent=-1,move;};
vector<Prev> pred(1<<25);
vector<int> work;
bool want[6][64][64][64];
int moves(int x,int y,int pr=0){return pr*4096+64*x+y;}
int taxi(int i,int j){return abs(i/8-j/8)+abs(i%8-j%8);}
bool king(int i,int j){return max(abs(i/8-j/8),abs(i%8-j%8))==1;}
bool knight(int i,int j){return taxi(i,j)==3 && i/8!=j/8 && i%8!=j%8;}
bool pawn(int i,int j){return j/8==i/8+1 && abs(i%8-j%8)==1;}
vector<int> adj[64],jump[64];
using Ray=vector<int>;
vector<Ray> rays[4][64];
bool hits(int k,int p,int b,int a,int n){
    if(k==0)return pawn(p,b);
    for(auto& line:rays[k][p])for(int q:line){
        if(q==a || q==n)break;
        if(q==b)return true;
    }
    return false;
}
void add(Node u,int from,int mv,int k){
    if(u.a==u.b || king(u.a,u.b) || u.a==u.p || u.a==u.n ||
       u.b==u.p || u.b==u.n || u.p==u.n)return;
    int v=u.code();
    if(pred[v].parent!=-1)return;
    if(k==5){
        if(!u.t && (hits(3,u.p,u.b,u.a,u.n)||knight(u.n,u.b)))return;
    }else if(u.t?knight(u.n,u.a):hits(k,u.p,u.b,u.a,u.n))return;
    pred[v]={from,mv};
    work.push_back(v);
}
void clearSearch(){
    for(auto v:work)pred[v].parent=-1;
    work.clear();
}
void emit(int k,int p,int a,int b,int v,int mv){
    if(!want[k][p][a][b])return;
    want[k][p][a][b]=false;
    vector<int> path{mv};
    while(pred[v].parent>=0){
        path.push_back(pred[v].move);
        v=pred[v].parent;
    }
    cout<<k<<" "<<p<<" "<<a<<" "<<b<<" "<<(-pred[v].parent-2);
    for(auto it=path.rbegin();it!=path.rend();++it)cout<<" "<<*it;
    cout<<"\n";
}
struct Start {int a,b,p,n,t;};
int main(){
    for(int i=0;i<64;++i){
        for(int j=0;j<64;++j){
            if(king(i,j))adj[i].push_back(j);
            if(knight(i,j))jump[i].push_back(j);
        }
        for(int q:adj[i]){
            Ray line;
            int d=q-i;
            for(int j=q;j>=0 && j<64 && king(j-d,j);j+=d)line.push_back(j);
            rays[taxi(i,q)==1?3:2][i].push_back(line);
        }
    }
    for(int c=0;c<2;c++){
        int targets;
        cin>>targets;
        for(int i=0;i<targets;i++){
            int k,p,a,b;cin>>k>>p>>a>>b;
            want[k][p][a][b]=true;
        }
        Start starts[10];
        for(auto& s:starts)cin>>s.a>>s.b>>s.p>>s.n>>s.t;
        for(int k:{5,0,2,3}){
            clearSearch();
            for(int i=0;i<10;i++){
                if((k==5)!=(i>=8))continue;
                auto [a,b,p,n,t]=starts[i];
                add({a,b,p,n,t},-2-i-10*c,0,k==5?5:0);
            }
            // A pawn and a promoted officer with the same four squares
            // need separate visited sets. Copy paths through promotion.
            vector<pair<int,int>> promos;
            for(int phase=0;phase<=(k==2||k==3);phase++){
                int role=k==5?5:phase?k:0;
                if(phase){
                    // Drop the pawn visited flags, retaining its forest in saved.
                    // Re-index the pawn vertices after the ordinary index range.
                    pred.resize(2<<25);
                    for(int v:work){
                        auto rec=pred[v];
                        if(rec.parent>=0)rec.parent+=1<<25;
                        pred[v+(1<<25)]=rec;
                    }
                    clearSearch();
                    for(auto [v,m]:promos){
                        Node u(v);u.p+=8;u.t=1;
                        add(u,v+(1<<25),m,k);
                    }
                }
                for(size_t i=0;i<work.size();i++){
                    int v=work[i];
                    auto [a,b,p,n,t]=Node(v);
                    if(t){
                        for(int q:adj[b]){
                            if(role==5 && q==n && !king(a,q) && !hits(3,p,q,a,-1))
                                emit(5,p,a,q,v,moves(b,q));
                            else add({a,q,p,n,0},v,moves(b,q),role);
                        }
                        if(role!=5)for(int q:jump[n])add({a,b,p,q,0},v,moves(n,q),role);
                    }else if(role==5){
                        for(int q:jump[n])add({a,b,p,q,1},v,moves(n,q),5);
                    }else{
                        for(int q:adj[a]){
                            if(q==n) emit(role,p,q,b,v,moves(a,q));
                            else add({q,b,p,n,1},v,moves(a,q),role);
                        }
                        if(!role){
                            if(pawn(p,n)){
                                if(n<56)emit(0,n,a,b,v,moves(p,n));
                                else for(int z=1;z<5;++z)emit(z,n,a,b,v,moves(p,n,z));
                            }
                            if(p<48)add({a,b,p+8,n,1},v,moves(p,p+8),0);
                            else if(k!=0 && n!=p+8 && a!=p+8 && b!=p+8)
                                promos.emplace_back(v,moves(p,p+8,k));
                        }else for(auto& line:rays[role][p])for(int q:line){
                            if(q==a || q==b)break;
                            if(q==n){emit(role,n,a,b,v,moves(p,n));break;}
                            add({a,b,q,n,1},v,moves(p,q),role);
                        }
                    }
                }
            }
        }
    }
}
