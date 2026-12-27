#!/bin/bash
# run a short test while my own background run is stopped, so that only one of my processes works at a time
P=$(pgrep -f "^\./(enumX|v2countX) |^\./v2countX|^\./enumX"); [ -n "$P" ] && kill -STOP $P; "$@"; [ -n "$P" ] && kill -CONT $P
