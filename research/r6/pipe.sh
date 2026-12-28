#!/bin/bash
# pipe.sh kx.txt sb sa Mb tag : integer machine, certificate, evaluation of a few squares
python3 gen.py $1 m1$5.txt $2 $3 $4 | tail -2 && python3 u8.py m1$5.txt && nice -n 10 ./cert6 m1$5.txt m2$5.txt && python3 fin.py m2$5.txt mach$5.txt && ./ev6 mach$5.txt 33 00 67 | awk '{print $1,$NF}'
