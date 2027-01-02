s=open('solve17.cpp').read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:60]); s=s.replace(a,b)
r('static unordered_set<int> nohint;','static unordered_set<int> nohint;static unordered_map<int,int> wd;static U widened=0;')
r('bool uh=false;if(it!=hint.end()','int wl=0;{auto z=wd.find(i);if(z!=wd.end())wl=z->second;}bool uh=false;if(!wl&&it!=hint.end()')
r('if(t.empty()&&(mn>=OM||(FOC&&AD.count(hx.k())))){work++;const Advice&A=ask(x,hx.k());int nq=FOC?(N_[i].fb>=FOC?2:1):A.n;','if(t.empty()&&(mn>=OM||(FOC&&AD.count(hx.k())))&&(!wl||ask(x,hx.k()).n>wl)){work++;const Advice&A=ask(x,hx.k());int nq=FOC?1+wl:A.n;')
RT='wd[i]=wl+1;widened++;N_[i].st=0;long L=left();depth--;path.pop_back();bool q=settle(i,L);depth++;path.push_back(i);if(!q&&N_[i].st==0)N_[i].fb=max<long>(N_[i].fb,B);return q;'
r('if(t.empty()&&bs<-TH-off)return fail();','int th=TH+150*wl;if(t.empty()&&bs<-th-off){if(wl<4){'+RT+'}return fail();}')
r('int K=(mn>=14?3:2)+KX,mg=(mn>=14?70:80)+MG;','int K=(mn>=14?3:2)+KX+2*wl,mg=(mn>=14?70:80)+MG+100*wl;')
r('int al=max(-TH-off,bs>1000?bs-400:bs-mg);','int al=max(-th-off,bs>1000?bs-400-200*wl:bs-mg);')
r(' if(t.empty())return fail();\n int k=t.size();',' if(t.empty()){if(wl<4){'+RT+'}return fail();}\n int k=t.size();')
r('N_[i].fb=max<long>(N_[i].fb,B);return q;}\n return fail();}','N_[i].fb=max<long>(N_[i].fb,B);return q;}\n // out of moves but not out of work: allow more moves and worse evaluations\n if(left()>B/4&&wl<4){'+RT+'}\n return fail();}')
r('saved, work %llu nodes %zu\\n",(long long)work,N_.size()','saved, work %llu nodes %zu widened %llu lost %llu\\n",(long long)work,N_.size(),(long long)widened,(long long)lost')
open('solve18.cpp','w').write(s)
