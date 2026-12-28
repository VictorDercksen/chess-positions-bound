#!/bin/bash
# all long jobs one after the other, restartable (finished parts are skipped); stop: touch ../cnt/stopcount and kill this script
cd /home/claude/r3/tracks/v4/frozen_def
./runcnt.sh 1 1 100
[ -e ../cnt/sched.done ] || { (cd ../sched && nice -n 15 python3 run3.py 5400 >> run3.log 2>&1 && nice -n 15 python3 check5.py sched3.pkl 0 1 >> check5.txt 2>&1); python3 cover14.py >> ../cnt/cover14.log && mv ../cnt/cover8.tmp ../cnt/cover8.txt && cp ../cnt/cover8.txt . && touch ../cnt/sched.done; }
[ -e ../cnt/N2.done ] || ./runN.sh 2
./runcnt.sh 2 1 40
[ -e ../games/g1.done ] || { (cd ../games; nice -n 15 python3 games3.py t1.txt 1 0 800 g1.txt 10 > g1.log 2>&1; touch g1.done); }
./runcnt.sh 1 101 470
./runcnt.sh 2 41 300
