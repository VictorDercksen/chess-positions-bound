D1=".5352 .5254 .7542"; D2=".4132 .4421 .7399"; M1=".5026 .5022 .7634"; M2=".4402 .4596 .7907"
export LUMP=.0005
./jmainB plain 1 0 5 $D1 $M1 T_11       # loss of the lumps against L_11
O=".5333 .5269 .7657 .5419 .5301 .7615"
./jmainB ep 1 0 5 $O K1ep
export MERGE=2
./jmainB plain 7 0 5 $D1 $M1 C7_11
./jmainB plain 7 0 5 $D1 $M2 C7_21
for p in 281474976710597 281474976710591 281474976710567 281474976710563 281474976710509; do PRIME=$p ./jmainmod plain 1 0 5 .53125 .53125 .75 .53125 .53125 .75 X_$p; done
./jmainB plain 7 0 5 $D2 $M1 C7_12
./jmainB plain 7 0 5 $D2 $M2 C7_22
