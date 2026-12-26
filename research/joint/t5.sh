python3 fit.py 1 5 - 2 1 .5352,.5254,.7542 .5026,.5022,.7634 .4402,.4596,.7907 L_11 L_21 | tail -1
python3 fitm.py 1 5 0 2 1 .5352,.5254,.7542 .5026,.5022,.7634 .4402,.4596,.7907 L_11 L_21
# speed of the merged runs with larger DK, king 27
for k in 2 3 7; do MERGE=1 ./jmainB plain $k 0 5 .5352 .5254 .7542 .5026 .5022 .7634 ZZ 27 28; rm -f out/ZZ.*; done
./jmainB plain 7 2 4 .5352 .5254 .7542 .5026 .5022 .7634 ZZ 27 28; rm -f out/ZZ.*
