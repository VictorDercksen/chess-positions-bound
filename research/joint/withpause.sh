#!/bin/bash
# run a short command while my own long job is stopped, so that only one process computes; always continue it
P=$(pgrep -x jmain; pgrep -x jmainmod; pgrep -x jmainB); [ -n "$P" ] && kill -STOP $P; trap '[ -n "$P" ] && kill -CONT $P' EXIT; "$@"
