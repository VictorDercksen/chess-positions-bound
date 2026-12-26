# Programs for the R5Table modules

None of these is trusted, the kernel checks everything.

- `dmp.cpp` (with side.hpp and tabx.hpp of `research/table`): bounds for the letters of one side, data of `R5TableData`.
- `gen_chk.py`: writes `R5TablePD*.lean` and `R5TableC*.lean`. `run_chk.sh`: compiles them one after the other.
- `badv3.py`, `gen_bad.py`: values for the bad shapes, writes `R5TableBadK.lean`.
- `stat.py`: sizes and number of products.
