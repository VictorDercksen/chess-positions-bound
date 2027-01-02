set confirm off
thread 2
set $b = (char*)((void*(*)(unsigned long))malloc)(256)
set {char[16]}($b+64) = "/tmp/live_w.bin"
set {unsigned long}($b) = (unsigned long)($b+64)
set {unsigned long}($b+8) = 15
set {unsigned long}($b+16) = 15
call ((void(*)(void*))&_ZL4saveRKNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEEE)((void*)$b)
