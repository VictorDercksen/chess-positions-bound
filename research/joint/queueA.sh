# all restartable: finished units are skipped
D1=".5352 .5254 .7542"; D2=".4132 .4421 .7399"; M1=".5026 .5022 .7634"; M2=".4402 .4596 .7907"
./jmain plain 1 0 5 $D1 $M1 L_11
./jmain plain 1 0 5 $D2 $M1 L_12
./jmain plain 1 0 5 $D1 $M2 L_21
./jmain plain 1 0 5 $D2 $M2 L_22

O=".5333 .5269 .7657 .5419 .5301 .7615"
./jmain castle 1 0 0 $O Z0cas      # control with K off: known values of the lastmove report
./jmain castleep 1 0 0 $O Z0ce
./jmain ep 1 0 0 $O Z0ep
./jmain castle 1 0 5 $O K1cas
./jmain castleep 1 0 5 $O K1ce
./jmain ep 1 0 4 $O K1ep
