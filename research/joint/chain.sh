# waits for queue1, then runs queue2 (one process at a time)
while pgrep -f "queue1.sh" >/dev/null; do sleep 2; done
bash queue2.sh
