set pagination off
set $a=(char*)*(void**)&N_
set $b=(char*)*((void**)&N_+1)
print $b-$a
dump binary memory /tmp/nodes_w.bin $a $b
detach
