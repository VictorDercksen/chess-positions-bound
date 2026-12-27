import chess,chess.engine,sys,collections
e=chess.engine.SimpleEngine.popen_uci(sys.argv[3]); e.configure({'Hash':64,'Threads':1})
c=collections.Counter(); L=[]
for l in open(sys.argv[1]):
    f=l.split(); b=chess.Board(' '.join(f[:4])+' 0 1')
    if not any(b.legal_moves): c['end']+=1; continue
    i=e.analyse(b,chess.engine.Limit(nodes=int(sys.argv[2]))); s=i['score'].relative
    if s.is_mate(): c['mate']+=1; L.append(abs(s.mate()))
    else:
        v=abs(s.score()); c['>=5' if v>=500 else '2-5' if v>=200 else '<2']+=1
print(c); L.sort(); print('mate len quantiles',[L[int(len(L)*q)] for q in (.25,.5,.75,.9,.95,.99)]); e.quit()
