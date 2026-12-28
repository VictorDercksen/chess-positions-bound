w=[list(map(float,l.split())) for l in open('w2.txt')]; TO=[2,3,3,4,4,4];TG=[1,2,2,4,4,4];TH=[2,3,4,4,6,8]
s='# S1, at kd, by type: line weight, knight weight, limits for orthogonal, diagonal, knight flags\n'
for d in range(6): s+='S1 kd %d %g %g %d %d %d\n'%(d,w[d][0],w[d][1],TO[d],TG[d],TH[d])
s+='S1 km all 0.75 0.875\nS2 kd all 0.765625 0.875\nS2 km all 0.75 0.875\n# castling table: kd 0.875 0.9375, km 0.75 0.875, adjacent squares only\n# en passant: weights of S1 of the OLD table (r6final/weights.txt)\n'
open('/home/claude/r3/r6final2/weights.txt','w').write(s)
