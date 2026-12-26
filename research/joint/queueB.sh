D1=".5352 .5254 .7542"; D2=".4132 .4421 .7399"; M1=".5026 .5022 .7634"; M2=".4402 .4596 .7907"
./jmain plain 2 0 5 $D1 $M1 C2_11
./jmain plain 2 0 5 $D2 $M1 C2_12
./jmain plain 2 0 5 $D1 $M2 C2_21
./jmain plain 2 0 5 $D2 $M2 C2_22
O=".5333 .5269 .7657 .5419 .5301 .7615"
./jmain plain 2 2 4 $O C2_dbl      # double checks only, weaker K (cap 4)
