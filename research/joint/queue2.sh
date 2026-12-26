D1=".5138 .5111 .7525"; M1=".5026 .5022 .7634"
O=".5333 .5269 .7657 .5419 .5301 .7615"
# control with K off: must give the numbers of the lastmove report
./jmain castle 1 0 0 $O Z0cas
./jmain castleep 1 0 0 $O Z0ce
./jmain ep 1 0 0 $O Z0ep
# K on
./jmain castle 1 0 5 $D1 $M1 K1cas
./jmain castleep 1 0 5 $D1 $M1 K1ce
./jmain ep 1 0 4 $D1 $M1 K1ep
