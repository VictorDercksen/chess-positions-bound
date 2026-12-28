#!/bin/bash
# pipeg.sh kxfile table.g8 tag : integer machine and certificate; output mach_TAG.txt, u8_TAG.txt
mkdir -p t_$3; cd t_$3
python3 ../gen.py ../$1 m1.txt ${4:-20} ${5:-20} ${6:-40} && python3 ../u8g.py m1.txt $2 && nice -n 10 ../cert6 m1.txt m2.txt && python3 ../fin.py m2.txt ../mach_$3.txt && cp u8.txt ../u8_$3.txt
