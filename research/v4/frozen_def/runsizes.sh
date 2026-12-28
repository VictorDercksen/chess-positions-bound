#!/bin/bash
cd /home/claude/r3/tracks/v4/frozen_def; [ -e ../cnt/N0.done ] || ./runN.sh 0; [ -e ../cnt/N2.done ] || ./runN.sh 2
