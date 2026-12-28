import ChessSolve.BoxLost

set_option maxRecDepth 100000

namespace Chess.Box

def lib17 : List Entry := [
  .lost .black (.line 1) []
    0x1f391f3d1f391f151f3d1f3d1f3d1f3d1f970c001f971fbb1fbf1fbf1fbf1fbf00400c001f8f1f8f1f8f1f8f1f8f1f8f1f950c010c010c001fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d 47,
  .win .white (.node 16 9 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0eff057e03ff00200fff0fff00300031003100310f8103ff0f7d0f7d0f7d0f7d0e7d057d1000057d 1,
  .win .black (.node 23 5 none (.line 7) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0a001fbf1fbf1f971fbf1fbf08001fbb1fbf1fbb1f971fbf1fbf1fbf1fbb000100401f971fbb1fbf1fbf1fbf1f0d1f0d003d0c010c001f3d1f3d1f3d 13,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0031003100200fff0fff0fff0eff057f100000290eff0fff03ff03ff03ff03ff002003fe0fff0fff0f7d0f7d0e7d057d037d057d0e7d0f7d 19,
  .win .black (.node 2 9 none (.line 6) (.line 3) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f97003a1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f9700400c011fbf1fbf1fbf1fbf1f8e1f8f003f0c001f3d1f3d1f3d1f3d1f3908001f0d1f15 17,
  .win .white (.node 8 10 none (.line 0) (.line 6) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff00200eff03ff0eff05ff0fff0fff0fff0031002903ff057f0eff03ff03ff03ff003103ff0f81000100200f7d0f7d0f7d0e7d1000037d057d0e7d 3,
  .win .white (.node 13 31 none (.line 4) (.line 0) [])
    0x037d0f7d0f7d0f7d057d0f7d0f7d0f7d03ff0fff0fff05ff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff057f0eff0fff0fff0fff0fff0fff0f8110000fff00280fff0fff0fff0fff03ff00010eff0fff0fff0fff0fff0fff03ff0eff00200fff0fff0fff0fff0fff037d0f7d0f7d00280f7d0f7d0f7d0f7d 30,
  .win .white (.node 26 8 none (.line 7) (.line 3) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff00280fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff0eff000110000fff0fff0fff0fff0fff003000310f810f7d0f7d0f7d0f7d0f7d0e7d057d037d 16,
  .lost .white (.line 2) [(259, (.node 21 3 none (.line 7) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff00200eff0fff0eff00040fff0fff0fff0eff00010030057f0eff0fff0f7d0f7d0f7d0f7d1000037d037d037d 3,
  .win .black (.node 14 13 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb0c001fbb1f971fbf1fbf1fbf1fbb1f970c011f971fbb1fbf1fbf1fbf1f8f0800003f00401fbf0a001fbf1fbf1f391f151f0d1f151f391f3d1f3d1f3d 12,
  .win .white (.node 14 15 none (.line 0) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff003000280fff0fff0fff0fff0fff0f8100300fff0fff0fff0fff0fff0fff100000280f7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 5 2 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a001fbb1f8f1fbb1f971fbf1fbf1fbf1fbb0a011f8f1f97003a1f0d1f0d080000010001003d00401f3d 1,
  .lost .white (.line 5) []
    0x0f7d0f7d0f7d0f7d0e7d057d002810000fff0fff0fff0fff0fff0020002803ff0fff0fff0fff0fff0eff05fe03ff05ff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .lost .white (.line 6) [(967, (.node 21 14 none (.line 5) (.line 1) [])), (391, (.node 21 14 none (.line 5) (.line 2) [])), (918, (.node 21 14 none (.line 5) (.line 6) []))]
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0eff017e02ff00280eff0fff0fff0fff017f03ff002002ff03ff03ff03ff03ff02ff000103ff01ff02ff03ff03ff03ff1000027d017d0e7d057d0f7d0f7d0f7d 7,
  .win .black (.node 51 49 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d00400c000c010c010c0108000001003f1f8f1fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8e1fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .black (.node 61 47 none (.line 5) (.line 0) [])
    0x1f3d1f3908001f3d1f3d1f3d1f3d1f3d0c0000011fbb1fbf1fbf1fbf1fbf1fbf003f00401fbf1fbf1fbf1fbf1fbf1fbf1f8f1f95003a1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f961fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 46,
  .win .black (.node 7 6 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1fbf1f931f8a1f8b1f931f961fbf1fbf1fbf1f931f871f870c010c010c001fbf1fbf0c00003d0c0100401f3d1f3d1f3d1f3d 4,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f391f1500401f151fbf1fbf1fbf1fbf1f8e1f8f0c001f8f1fbf1fbf1fbf1fbf1fbb1f9501000a001fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .win .black (.node 57 59 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d0040003d00010c001f0d1fbf1fbf1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f970a011f8f01001f971fbf1fbf1f971fbf1fbf0a001fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .lost .black (.line 0) [(3699, (.node 49 48 none (.line 1) (.line 3) [])), (3688, (.node 49 48 none (.line 1) (.line 3) [])), (3706, (.node 49 48 none (.line 1) (.line 3) [])), (3706, (.node 49 48 none (.line 1) (.line 3) [])), (3707, (.node 49 48 none (.line 1) (.line 3) [])), (3707, (.node 49 48 none (.line 1) (.line 3) [])), (3708, (.node 49 48 none (.line 1) (.line 3) [])), (3708, (.node 49 48 none (.line 1) (.line 3) [])), (3709, (.node 49 48 none (.line 1) (.line 3) [])), (3709, (.node 49 48 none (.line 1) (.line 3) [])), (3710, (.node 49 48 none (.line 1) (.line 3) [])), (3710, (.node 49 48 none (.line 1) (.line 3) [])), (3711, (.node 49 48 none (.line 1) (.line 3) [])), (3711, (.node 49 48 none (.line 1) (.line 3) [])), (3698, (.node 49 48 none (.line 1) (.line 3) [])), (3698, (.node 49 48 none (.line 1) (.line 3) [])), (3691, (.node 49 48 none (.line 1) (.line 3) [])), (3691, (.node 49 48 none (.line 1) (.line 3) [])), (3684, (.node 49 48 none (.line 1) (.line 3) [])), (3684, (.node 49 48 none (.line 1) (.line 3) [])), (3677, (.node 49 48 none (.line 1) (.line 3) [])), (3677, (.node 49 48 none (.line 1) (.line 3) [])), (3670, (.node 49 48 none (.line 1) (.line 3) [])), (3670, (.node 49 48 none (.line 1) (.line 3) [])), (3663, (.node 49 48 none (.line 1) (.line 3) [])), (3663, (.node 49 48 none (.line 1) (.line 3) [])), (3696, (.node 49 48 none (.line 1) (.line 3) [])), (3696, (.node 49 48 none (.line 1) (.line 3) [])), (24176, (.node 49 48 none (.line 1) (.line 3) [])), (20080, (.node 49 48 none (.line 1) (.line 3) [])), (15984, (.node 49 48 none (.line 1) (.line 3) [])), (11888, (.node 49 48 none (.line 1) (.line 3) [])), (24178, (.node 49 48 none (.line 1) (.line 3) [])), (20082, (.node 49 48 none (.line 1) (.line 3) [])), (15986, (.node 49 48 none (.line 1) (.line 3) [])), (11890, (.node 49 48 none (.line 1) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d0c0000401fbf1fbf1fbf1fbf1fbf1fbf0c00003f1fbf1fbf1fbf1fbf1fbf0a000a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .black (.node 15 12 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1f8e01001f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1fbf080000010001003f1f8f1f8f1f8f1f8f1f3d1f391f1500401f151f391f3d1f3d 4,
  .win .black (.node 20 11 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb08001f8f0a001fbb1fbf1f8f1f8f1f8f1f8f003f00401fbf0a001f3d1f3d1f391f151f0d1f151f391f3d 10,
  .win .white (.node 8 48 none (.line 2) (.line 7) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d1000037d0fff0fff0fff0fff0fff003000310f810fff0fff0fff0fff0fff0eff05ff00010fff0fff0fff0fff0fff05fe0eff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00200f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 57,
  .win .black (.node 36 39 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d1fbf003a1f971fbf1fbf1fbf1fbf1fbf00401f971fbb1fbf1fbf1fbf1fbf1fbf003f0001000108001f8f1f8f1f8f1f8f0c001f951fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 47,
  .win .black (.node 6 30 none (.line 2) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1f961fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f08001fbf1fbf1fbf1fbf1fbf004000011f951fbb1fbf1fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbf1f3d08001f3d1f3d1f151f3d1f3d1f3d 23,
  .lost .black (.line 5) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f0a011fbf1fbf1fbf1fbf1fbf0a001f8f00401fbb1fbf1fbf1fbf1fbf1f8f08000c011f8f1f8f1f8f1f8f1f8f1f151f0d1f151f391f3d1f3d1f3d1f3d 21,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbb0a011fbf1fbf1fbf1fbf1fbf00400a010a001fbf1fbf1fbf1fbf1fbf0c001f0d1f0d1f0d1f0d1f0d1f0d1f0d 15,
  .win .white (.node 21 22 none (.line 0) (.line 7) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0e8003ff0eff00280fff0fff0fff0fff1000003100290eff0fff0fff0fff0fff03ff0f81002003ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 31,
  .win .black (.node 61 52 none (.line 7) (.line 2) [])
    0x1f3d1f3908001f0d1f151f391f3d1f3d1f8f1f8f1f8f003f0c001fbf1fbf1fbf1fbf1fbb1f9500400c011fbb1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1f971fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 44,
  .lost .black (.line 6) []
    0x1f3d1f151f3d1f3d1f3d1f0d1f0d1f3d1f971fbf1f971fbf1fbf1f8f1f8f1fbf1fbf1f971fbf1f971fbf1f8f1f8f1fbf1fbf1fbf1f971fbf1f971f8b1f8f1fbb1fbf1fbf1fbf1f971fbb1f871f8b1f971fbf1fbf1fbf08001f871f8f0a001f8b1f8f1f8f1f8f0c010a010a011f8f1f851f3d1f3d1f3d1f3900401f091f051f39 3,
  .win .white (.node 54 51 none (.line 1) (.line 3) [])
    0x0f7d0f7d0e7d057d1000057d0e7d0f7d03ff0020000100010f8103ff03ff03ff0fff0fff0eff05ff03ff05ff00040fff0fff0fff05ff0eff03fe0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .lost .white (.line 3) [(3019, (.node 39 47 none (.line 2) (.line 3) [])), (3019, (.node 39 47 none (.line 2) (.line 3) []))]
    0x1000047d047d0f7d0f7d0f7d0f7d0f7d0031007f00200fff0fff0fff0fff0fff0031017f02ff03ff03ff03ff03ff03ff003000ff00ff03ff03ff03ff03ff03ff03ff04ff04ff05ff0fff0fff0fff0fff03ff0eff05ff05ff05ff0fff0fff0fff03ff0fff0fff05ff0fff05ff0fff0fff037d0f7d0f7d0f7d057d057d057d0f7d 63,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00280fff0fff05ff0fff0fff05ff00040fff0eff05ff0fff0fff0fff0eff057f1000057f0eff0fff0fff0fff037d037d0020037d037d037d037d037d 13,
  .win .black (.node 22 6 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf1f971fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf001600011f971fbb1fbf1fbf1fbf1fbf0040003d1f0d1f0d1f0c1f3d1f3d1f3d 7,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f151f391f0d1fbf1fbf1fbf1fbf1fbf01001f971f8f1fbf1fbf1fbf1fbf1fbf1f8e1f8f0c001fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f97003a1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 32,
  .win .white (.node 49 48 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d047d047d037d0fff0fff0fff0fff03fe02ff00200f8103ff03ff03ff03ff03ff02ff01ff00310fff0fff0fff0fff0fff04ff04ff10000fff0fff0fff0fff05ff00200eff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 32,
  .win .black (.node 20 41 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f151f391f0d1f391fbf1fbf1fbf1fbf01001f971f8f1f971fbf1fbf1fbf1fbf1fbf1f8e003f00401fbf1fbf1fbf1fbf1fbb00011f8f1f951fbf1fbf1fbf1fbf00011fbb1f8f1fbb1fbf1fbf1fbf08001fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 40,
  .lost .black (.line 1) [(967, (.node 5 6 none (.line 0) (.line 7) [])), (399, (.node 5 6 none (.line 0) (.line 1) [])), (399, (.node 5 6 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0a001fbf1fbf1fbf1f971fbf1fbf1f931f8b1fbb1fbb1f971fbf1fbf1fbf1fbb1f870a001f931fbb1fbf1fbf1fbf0040000108001f0d1f0d1f0d1f0d1f0d 7,
  .lost .white (.line 0) []
    0x037d0030003110000f7d0f7d0f7d0f7d04ff01ff01ff04ff0eff0fff0fff0fff04ff02ff02ff002805ff0fff0fff0fff0fff03ff00040fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .black (.node 61 60 none (.line 1) (.line 0) [])
    0x1f0d1f0d0c00003d0c0100401f3d1f3d1fbf1fbb1f911f851f851f911fbb1fbf1fbf1f971f931f8b1f8b10001f971fbf1f971f971fbf1f8f1f8f1fbf1fbf1f971f971fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f0d1f3d1f3d1f3d 58,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0030003110000f7d0f7d0fff0fff0fff0fff00290f800fff00300fff0fff0fff00290fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .lost .white (.line 1) []
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff00280fff0fff0fff0eff03ff0eff00290fff0fff0fff0fff050003ff00290eff0fff0fff0fff0fff10000030037d037c0f7d0f7d0f7d0f7d 7,
  .win .black (.node 8 1 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbb1f8e1fbb1fbf1fbf1fbf1fbf1fbb0a011f8f08001f3d1f3d1f3d0a001f3d0040003d1f0d 2,
  .win .white (.node 57 56 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d003000300f010fff0fff0fff0fff0fff0eff058010000fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .win .white (.node 55 54 none (.line 1) (.line 0) [])
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d00200f8110000fff0fff00040fff0fff05ff003005ff0eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 53,
  .lost .white (.knight 53) []
    0x10000f7d0020057d0e7d0f7d0f7d0f7d038003ff000403ff03ff03ff03ff03ff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .black (.line 1) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf0c001f8f1fbb1f971fbf1fbf1fbf1fbf00801f8f1f971fbb1fbf1fbf1fbf1fbf00400c001f0d1f0d1f0d1f0d1f0d1f0d 7,
  .win .black (.node 24 0 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf080000011fbf1fbf1fbf1fbf1fbf1fbb1fbf00011f3d1f3d1f3d1f3d1f3d1f3d0040003d 1,
  .win .black (.node 54 47 none (.line 5) (.line 2) [])
    0x1f0d1f390a001f3d1f3d1f3d1f3d1f3d1f8f08001fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f00401f951fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c010c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 39,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f391f1500401f151f8f1f8f1f8f1f8f1f8f1f8f0c001f8f1fbf1fbf1fbf1fbf1fbb1f9501001f951fbf1fbf1fbf1fbf1f971fbb1fbf01001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .win .white (.node 39 63 none (.line 2) (.line 0) [])
    0x0f0110000f7d0f7d00040f7d0f7d0f7d000100290eff0fff0fff0fff0fff0fff00010eff00280fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .white (.node 49 9 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff05fe0fff0fff00010fff0fff0fff0fff0fff05ff0eff00010eff0fff0fff0fff0fff0eff057f0001057f0fff0fff0fff0fff0fff00300f8110000f7d0f7d0f7d0f7d0e7d057d037d057d 8,
  .win .white (.node 37 5 none (.line 3) (.line 1) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff00300fff0fff0fff05ff0fff0fff0fff00010fff0fff05ff0fff0fff00200eff00010eff05ff0fff0fff0fff0eff00290001057f0eff0fff0fff0fff0f7d10000f01037c0f7d0f7d0f7d0f7d 6,
  .lost .white (.line 0) [(3684, (.node 59 57 none (.line 1) (.line 0) [])), (3684, (.node 59 57 none (.line 1) (.line 0) []))]
    0x037d037d037d037d00300001003110000fff0fff0eff04ff00ff01ff003104ff0fff0fff05ff04ff00ff02ff002004ff0fff05ff05ff0fff03ff03ff0fff0fff05ff05ff05ff0fff03ff03ff0fff0fff05ff05ff0fff0fff03ff03ff0fff0fff05ff0fff0fff0fff03ff03ff0fff0fff0f7d0f7d0f7d0f7d037d037d0f7d0f7d 56,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d10000fff0fff0fff0fff00300021003100300fff0fff0fff0fff00280eff05ff03fe0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 20 2 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1fbf1fbf08001fbb0c011fbb1f971fbf1fbf1fbf1fbb00010c011f97003a1f0d1f0d1f0d1f0d1f0d003d00401f3d 1,
  .win .black (.node 29 30 none (.line 0) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f08000c010c001fbf1fbf1fbf00400c011f951fbb1fbf1fbf1fbf1fbf003a1f8f1fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 23,
  .lost .black (.line 0) [(512, (.node 1 0 none (.line 1) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf0c001fbf1fbf1fbf1fbf1fbf0a011fbf0c011fbf1fbf1fbf1fbf1fbf1fbf0a010c011fbf1fbf1fbf1fbf1fbf1fbf1fbb08011fbf1f0d1f0d1f0d1f0d1f0d1f0d0c000040 0,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f151f391f0d1fbf1fbf1fbf1fbf1fbf01001f971f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8e0c001fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f97003a1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 32,
  .win .white (.node 20 6 none (.line 5) (.line 7) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff00280fff0fff0fff0eff03ff0eff00200fff0fff0fff0fff1000002100010eff0fff0fff0fff0fff037d0f0100280f7d0f7d0f7d0f7d0f7d 15,
  .win .white (.node 28 55 none (.line 4) (.line 2) [])
    0x037d047d0e7d0f7d0f7d0f7d0f7d0f7d0f8100300eff0fff0fff0fff0fff0fff0031000102ff03fe0fff0fff0fff0fff1000003100010fff0fff0fff0fff0fff0fff0eff05ff00200fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d057d057d0f7d 39,
  .win .black (.node 33 9 none (.line 3) (.line 2) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf08001fbf1fbf1fbf1fbf1fbf1f971fbb000101001fbf1fbf1fbf1fbf1fbb1f9700011f971fbf1fbf1fbf1f8e1f8f1f8f003f1f8f1f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .win .black (.node 20 41 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f151f391f0d1f391fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf1fbf1fbf1f8e003f00401fbf1fbf1fbf1fbf1fbb00011f8f1f951fbf1fbf1fbf1fbf00011fbb1f8f01001fbf1fbf1fbf08001fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 40,
  .win .white (.node 58 41 none .knight (.knight 41) [])
    0x0f7d00300031003100310004003110000fff0fff0fff0fff0fff0fff0f800f800fff0fff0fff0fff0fff0fff0f810fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 0) [(4071, (.node 15 63 none (.line 2) (.line 0) [])), (4071, (.node 15 63 none (.line 2) (.line 0) []))]
    0x003010000f7d0f7d0f7d0f7d0f7d0f7d03ff00290eff0fff0fff0fff0fff0fff03ff0eff00200fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .white (.node 27 48 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d10000fff0fff0fff0fff0fff03fe03ff0f810fff0fff0fff0fff0fff0eff000100400fff0fff0fff0fff0fff00010eff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .white (.node 54 55 none (.line 0) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f81003000020fff0fff0fff0fff0fff03ff00280eff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d037d0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0eff057f03ff03ff03ff03ff03ff03ff03ff03ff00200fff0fff0fff0fff0fff0eff002810000fff0fff0fff0fff003000310eff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 16,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf0a001fbf1fbf0a011fbf1fbf1fbf1fbf1fbf0a010a01003e1fbf1fbf1fbf1f3d1f3d0c0000401f3d1f3d1f3d1f3d 4,
  .win .black (.node 3 10 none (.line 6) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbb1f971fbf1fbf1fbf1fbb1f970c011f971fbb1f8f1f8f1f8f1f8f1f8f003f0c011f8f1f3d1f3d1f3d1f3908001f0d00400038 1,
  .win .black (.node 45 63 none (.line 4) (.line 2) [])
    0x003d1f0d1f0d1f0d1f0d1f0d1f0d1f0d004000011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbf1fbf1fbf1fbf1fbf1fbf0c011fbf0a001fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .black (.node 23 15 none (.line 3) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf0c001fbb1f971fbf1fbf1fbf1fbf1fbf08001f971fbb1fbf1fbf1fbf1fbf1fbf003f0c011f8e1fbf1fbf1fbf1fbf1fbf1f0d004000381f3d1f3d1f3d1f3d1f3d 6,
  .lost .black (.line 5) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf10001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f00401fbb1fbf1fbf1fbf1fbf1fbf08000c010c001f3d1f3d1f3d1f3d1f3d 14,
  .win .white (.node 63 59 none (.line 1) (.line 0) [])
    0x00300001000100010f010031003110000fff0fff0eff04ff00ff0030003104ff0fff0fff05ff04ff02ff0eff02ff04ff0fff05ff05ff0fff03ff0fff03ff0fff05ff05ff0fff0fff03ff0fff03ff0fff05ff0fff0fff0fff03ff0fff03ff0fff0fff0fff0fff0fff03ff0fff03ff0fff0f7d0f7d0f7d0f7d037d0f7d037d0f7d 56,
  .win .white (.node 18 2 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff03fe0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff0030000405ff0fff0fff0fff0e80057f0001057f0eff0f7d0f7d0f7d0f7d10000f01037d037d 3,
  .lost .white (.line 6) []
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d03ff002000300fff0fff0fff0fff0fff1000003105ff0eff0fff0fff0fff0fff0e8003ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05fe0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .win .black (.node 46 55 none (.line 4) (.line 3) [])
    0x00401f3d0c001f3d1f3d1f3d1f3d1f3d003f0c001fbf1fbf1fbf1fbf1fbf1fbf1f8f08001fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 63,
  .win .white (.node 2 3 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff00200eff03ff0eff0fff0fff0fff0fff0eff057f03ff00280eff0fff0f7d0f7d0f7d10000f010030037d037d 4,
  .lost .white (.line 4) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff0fff0fff05ff0eff00300eff05ff0fff0fff0fff0eff057f0031057f0eff0fff0fff03ff03ff03ff0020003103ff03ff03ff0f7d0e7d057d037d10000e000f7d0f7d 3,
  .win .black (.node 18 10 none (.line 3) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f9708001f971fbb1f8f1f8f1f8f1f8f1f8f003f0c011f8f1f3d1f3d1f3d1f390a001f0d00400038 1,
  .win .white (.node 51 59 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d10000f01037d037d037d0fff0fff0eff0028003005ff0eff0fff0fff0fff0fff002003fe0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .white (.node 31 45 none (.line 6) (.line 0) [])
    0x057d0e7d037d0e7d057d0f7d0f7d0f7d0eff057f03ff057f0e800fff0fff0fff03ff03ff0f8110000fff0fff0fff0fff0eff0001003000310eff0fff0fff0fff00200eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 44,
  .win .black (.node 54 47 none (.line 5) (.line 2) [])
    0x1f0d1f391f151f3d1f3d1f3d1f3d1f3d1f8f08001fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f00401f9501001fbf1fbf1fbf1fbf1fbf1fbf1fbb0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 39,
  .lost .black (.knight 10) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb1f970a001f971fbb1fbf1fbf1fbf1fbf1f8e01000c001fbf1f3d1f3d1f3d1f391f151f0d1f150040 0,
  .lost .black (.line 0) [(512, (.node 1 0 none (.line 1) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf0a001fbf0c011fbf1fbf1fbf1fbf1fbf1fbf0a010c011fbf1fbf1fbf1fbf1fbf1fbf1fbb08011fbf1f0d1f0d1f0d1f0d1f0d1f0d0c000040 0,
  .win .white (.node 41 1 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff05fe0eff00010eff0fff0fff0fff0fff0eff057f00010028037d037d037d037d037d037d0f011000 0,
  .win .white (.node 10 3 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff00300eff03ff0eff05ff0fff0fff0fff0eff057f03ff00200eff0fff0f7d0f7d0f7d10000f0100300f7d0f7d 4,
  .lost .white (.line 0) [(267, (.node 5 4 none (.line 1) (.line 0) [])), (267, (.node 5 4 none (.line 1) (.line 0) [])), (20747, (.node 5 4 none (.line 1) (.line 0) [])), (16651, (.node 5 4 none (.line 1) (.line 0) [])), (12555, (.node 5 4 none (.line 1) (.line 0) [])), (8459, (.node 5 4 none (.line 1) (.line 0) []))]
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff03fe03ff0fff0fff05ff0fff05ff0fff03ff03ff0fff05ff0fff0fff05ff04ff02ff02ff04ff00200fff0fff0eff047f017f017f0eff0eff0fff0fff037d037d0020003110000f7d0f7d0f7d 3,
  .win .black (.node 46 53 none (.line 6) (.line 0) [])
    0x1f391f151f0d1f151f391f3d1f3d1f3d1f8f1f8f003f00401fbf0a001fbf1fbf1fbb08001f8f1f951fbb1fbf1fbf1fbf0a001fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 52,
  .win .black (.node 2 3 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1f971fbf1fbf0a011fbb1f8f1fbb1f971fbf1fbf1fbf1fbb0a011f8f1f971fbb1fbf01001f3d1f3d0040003d0c001f0d1f0d 4,
  .lost .black (.line 1) [(4027, (.node 53 62 none (.line 4) (.line 1) [])), (4027, (.node 53 62 none (.line 4) (.line 1) []))]
    0x00400c001f0d1f0d1f3d1f0d1f0d1f0d1f950c0108001fbb1fbf1fbf1fbf1fbf1fbb0c011fbb1f971fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff100000310fff00300fff0fff0fff0fff0030003103ff03ff03ff03ff03ff03ff037d00200e7d0f7d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 43 57 none (.line 6) (.line 0) [])
    0x1f0d1f0d1f0d1f0d1f0d1f0d003d00401fbf1fbf1fbf1fbf1fbb00011fbf1f951fbf1fbf1fbf1fbf08000a011fbf1fbb1fbf1fbf1fbf0a000a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .black (.node 24 0 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a000c001fbf0c001fbf1fbf1fbf1fbf1fbf08011fbb00011fbf1fbf1fbf1fbf1fbf1fbb0a0100011f3d1f3d1f3d1f3d1f3d1f3d0040003d 1,
  .win .black (.node 50 43 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f151f391f0d1f391f151f3d1fbf1fbf1fbb1f971f8f08001fbb1fbf1f8f1f8f1f8f1f8f003f1f8f1f8f1f8f1fbf1fbf1fbb0a0000401f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 35,
  .win .black (.node 38 39 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf003a1fbf1fbf1fbf1fbf1fbf1fbf004000161fbb1fbf1fbf1fbf1fbf1fbf003f0c001f8f1f8f1f8f1f8f1f8f1f8f0c001f951fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 47,
  .lost .white (.line 2) [(64, (.node 16 0 none (.line 3) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff00280fff0fff0fff0fff0fff0029002900300fff0fff0fff0fff0fff0eff002900010f7d0f7d0f7d0f7d0f7d0f7d0f7d1000 0,
  .lost .white (.line 4) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff002800310fff0fff0fff0fff0fff00400fff10000f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 8,
  .win .black (.node 38 39 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d0a001f3d1f3d1f3d1f3d1fbf1fbb0a011fbf1fbf1fbf1fbf1fbf004008011fbb1fbf1fbf1fbf1fbf1fbf003f0c001f8f1f8f1f8f1f8f1f8f1f8f1f8f0c011fbb1fbf1fbf1fbf1fbf1fbf1f8f0c001f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f151f3d1f3d1f3d 47,
  .lost .black (.line 4) [(8, (.node 17 16 none (.line 1) (.line 2) []))]
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbb1f8a1fbf1fbf1fbf1fbf1fbb1f930c001f871f8f1f8f1f8f1f8f1f8f1f8b0800000f1f8f1f8f1f8f1f8f1f8b1f810c0100401f3d1f3d1f3d1f3d1f151f111f011f39 8,
  .lost .black (.line 5) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbb1fbf1fbf1fbf1fbf1fbb1f970c0100401fbb1fbf1fbf1fbf1f0d1f0d08000c011f0d1f0d01001f3d 12,
  .win .white (.node 42 49 none (.line 6) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0e7d0040037d057d03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff002003ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03fe0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .win .white (.node 57 41 none (.line 3) (.line 6) [])
    0x0f7d0f7d0f7d0f7d057d0e7d00200e7d0fff0fff0fff0fff0eff057f0001057f03ff03ff03ff03ff03ff00310f8103ff0fff0fff0fff0fff0eff1000003105ff0fff0fff0fff0fff0fff002900310eff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 34,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff03fe057f0eff0fff0fff0fff0fff0fff003003ff03ff03ff03fe0fff0fff0fff100000290eff0fff0fff0fff0fff0fff0f7d0e0000280f7d0f7d0f7d0f7d0f7d 15,
  .lost .white (.line 0) []
    0x037d037d003010000f7d0f7d0f7d0f7d0eff002803ff05ff0031003100300fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03fe0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .white (.line 1) []
    0x0f7d00300f7d0f7d0f7d0f7d0f7d0f7d0fff00310fff0fff0fff0fff0fff05ff0fff00310fff0fff0fff0fff05ff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00310fff0fff05ff0fff0fff0fff0eff00310eff05ff0fff0fff0fff0fff057f0031057f0eff0fff0fff0fff0fff10000020037c0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 41 57 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d0040003d1f0d1fbf1fbf1fbf1fbf003a1f9500010a001fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1f961fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 58,
  .win .black (.node 10 11 none (.line 0) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1f8f1f8f1f8f0c01003f08000c001fbf1f3d1f3d003800401f0d1f151f391f3d 4,
  .win .white (.node 30 31 none (.line 0) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d057d057d0f7d03ff0fff0fff0fff05ff05ff0fff0fff03ff0eff0fff05ff05ff0fff0fff0fff03ff003004ff05ff0fff0fff0fff0fff0f81003000ff03ff03ff03ff03ff03ff0031003102ff03ff03ff03ff03ff03ff0031003100ff03ff03ff03ff03ff03ff1000047d047d057d0f7d0f7d0f7d0f7d 7,
  .lost .white (.line 3) [(4031, (.node 55 63 none (.line 2) (.line 0) []))]
    0x10000f7d0f7d0f7d0f7d0f7d0f7d0f7d003000290eff0fff0fff0fff0fff0fff03ff000200290fff0fff0fff0fff0fff03ff0fff0fff00290fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 25 16 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a011fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a011fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb08001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb1f9500401f3d1f3d1f3d1f3d1f3d1f1500381f3d 8,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0a001fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f9700401f971fbb1fbf1fbf1fbf1fbf0c0008001f0d1f0d1f0c1f3d1f3d1f3d 14,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf0c001fbf1fbf1f971fbf1fbf1f8f1fbf0c010a001fbf1fbf1f971fbb1f8f1fbb08011fbf1fbf1fbf1fbb1f971f8f0a011fbb1fbf1f0d1f0d1f0d1f0d0c0000401f3d1f3d 2,
  .win .white (.node 17 1 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff00280fff03ff0fff0fff0fff0fff05ff0fff002903ff0fff0fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff0fff0eff057f0001057f0f7d0f7d0f7d0f7d003000310f011000 0,
  .win .white (.node 53 60 none (.line 6) (.line 0) [])
    0x037d037d037d0f0110000f7d0f7d0f7d0fff0eff002003fe00290e800fff0fff0fff05ff0eff0fff0eff00290fff0fff05ff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .win .black (.node 54 62 none (.line 2) (.line 0) [])
    0x1f0d003d0c0100401f3d1f3d1f3d1f3d1f910c001f851f910c001fbf1fbf1fbf1f931f8b1f8b0a001f971fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1f971fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1f971fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f0d1f3d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 24 16 none (.line 3) (.line 2) [])
    0x1f3d1f151f151f3d1f3d1f3d1f3d1f0d1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f970c001f8f1fbf1fbf1fbf1fbf1fbf1f930c010c001f8f1f8f1f8f1f8f1f8f1f8b0c01003f1fbf1fbf1fbf1f8e1f8f1f8b0c010c011f3d1f3d1f3d1f3d1f3d1f111f110040 0,
  .win .white (.node 42 49 none (.line 6) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d057d03ff03ff03ff03ff03ff03ff0f8103800fff0fff0fff0fff0eff0028003110000fff0fff0fff0fff05ff0eff00310eff0fff0fff0fff05ff0fff0fff00200fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .black (.node 22 23 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d0a001f3d1f3d1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf003a0a011fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf003f0c001f8e1fbf1fbf1fbf1fbf1fbf1f8f1f951fbb1fbf1fbf1fbf1fbf1fbf1f0d1f391f151f3d1f3d1f3d1f3d1f3d 31,
  .win .white (.node 60 45 none .knight (.knight 45) [])
    0x0f7d10000031000400300f7d0f7d0f7d0fff0fff003100310031003100300fff0fff0fff0f810fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff002803ff0fff0fff0fff0fff05ff0fff0fff00290fff0fff0fff0fff0fff05ff0eff03ff00290fff0fff0fff0fff0eff057f03ff00280eff0fff0fff037d037d037d002010000f7d0f7d0f7d 3,
  .win .black (.node 47 53 none .knight (.knight 53) [])
    0x00401f3d10001f3d1f3d1f3d1f3d1f3d0c011fbf003f1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 14 6 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff003000280fff05ff0fff0fff0fff0eff00210eff05ff0fff0fff0fff0fff057f0030057f0eff0fff0fff0fff0fff10000f01037d037c0f7d0f7d0f7d0f7d 7,
  .win .black (.node 49 57 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d0040003d1f0d1fbf1fbf1fbf1fbf1fbb0a010c001f951fbf1fbf1fbf1fbf0a001fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf01001f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .win .black (.node 63 62 none (.line 1) (.line 0) [])
    0x0800003d00401f3d1f3d1f3d1f3d1f3d1f951f8f1f94003a1fbf1fbf1fbf1fbf1fbb1f8f01001fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 6 54 none (.line 2) (.line 1) [])
    0x1f150c001f151f391f3d1f3d1f3d1f3d0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbf1fbf00011fbf1fbf1f971fbf1fbf1fbf1fbf00011fbf1fbf1fbf1f971fbf1fbf1fbf00011fbf1fbf1fbf1fbf1f971fbf1f3d08001f3d1f3d1f3d1f3d1f3d1f15 55,
  .lost .black (.line 0) []
    0x1f0d1f3d1f3d1f3d1f3d1f151f3d1f3d1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f01001f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf080000401fbf0a001fbf1fbf1fbf1fbf1f8f1f951fbb1fbf1fbf1fbf1fbf1fbf1f0d1f391f151f3d1f3d1f3d1f3d1f3d 22,
  .win .white (.node 16 9 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0eff057e03ff00200fff0fff00300031003100310f8103ff0f7d0f7d0f7d0f7d0e7d057d1000057d 1,
  .win .black (.node 43 52 none (.line 4) (.line 3) [])
    0x1f3d1f391f1500401f151f391f3d1f3d1f8f1f8f1f8f003f1f8f1f8f1f8f1f8f1fbf1fbb1f950c0108001fbb1fbf1fbf1fbf1f971fbb0c011fbb1f971fbf1fbf1f971fbf1fbf0c011fbf1fbf1f961fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .white (.node 30 46 none (.line 2) (.line 1) [])
    0x0e7d037d0e7d057d0f7d0f7d0f7d0f7d057f03ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff000100400eff0fff0fff0fff0fff0eff00200eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .win .black (.node 8 26 none (.line 4) (.line 3) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f97003f003a1fbf1fbf1fbf1fbf1fbf1fbf1f93000100401f8f1f8f1f8f1f8f1f8f1f8b1f870a001f0d1f0d1f0d1f0d1f0d1f091f050800 16,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff00280eff03ff0eff0fff0fff0fff0fff0eff002903ff057f03ff03ff03ff03ff03ff03ff002010000fff0fff0fff0fff0eff05ff0fff05ff0fff0fff0fff0fff05ff00280fff0eff0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d 24,
  .lost .white (.line 3) []
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff00300fff0fff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff0fff0eff057f1000003103ff03ff03ff03ff03ff03ff002000300f7d0f7d0f7d0f7d0e7d057d037d057d 17,
  .win .black (.node 10 1 none (.line 7) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb08000a0000401f3d1f3d1f3d1f3d08000c01003d1f0d 8,
  .win .black (.node 6 13 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb1f970c000c011fbb1fbf1fbf1fbf1f8f1f8f003f00401fbf1fbf1fbf1fbf1f3908001f0d1f1500381f3d1f3d1f3d 12,
  .win .black (.node 12 4 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1f8e1f8f1fbf1fbf1f971fbf1fbf08001f8b1f8b1f921f971fbf1fbf1fbb1fbf1f870c001f931fbb1fbf1fbf1f3d00400c01003d1f0d1f0d1f0d1f0d 6,
  .lost .black (.line 3) [(1085, (.node 8 16 none (.line 2) (.line 3) [])), (1085, (.node 8 16 none (.line 2) (.line 3) []))]
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f97003a1fbf1fbf1fbf1fbf1fbf1fbf1f931f9300401f8f1f8f1f8f1f8f1f8f1f8b0c010c011fbf1fbf1fbf1fbf1fbf1fbb08000c001f3d1f3d1f3d1f3d1f3d1f391f111f0d 24,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf0a000a011fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf00400c010c010c001f3d1f3d1f3d1f3d 7,
  .win .white (.node 36 53 none .knight (.knight 53) [])
    0x10000f000f7d0f7d0f7d0f7d0f7d0f7d0f8000290f810fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 5 12 none (.line 6) (.line 0) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff00300fff0fff0fff0eff057f03ff057f0eff0fff0fff03ff03ff03ff0f8110000fff0fff0fff0f7d0e7d0020003000310e7d0f7d0f7d 11,
  .win .black (.node 35 56 none (.line 6) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d0040003d1fbf1fbf1fbf1fbf1fbf1fbb00011f8f1fbf1fbf1fbf1fbf1fbf00010a001f8f1fbf1fbf1fbf1fbf08001fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 57,
  .win .black (.node 52 43 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f151f391f3d1f391f151f3d1fbf1fbf1fbb08000c000c011fbb1fbf1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f95003a1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 42,
  .win .black (.node 33 32 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf01001f971f8f1f8f1f8f1f8f1f8f1f8f1f8f0c00003f1fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf0c011fbf1f3d1f3d1f3d1f151f3d1f3d0c001f3d 24,
  .win .black (.node 27 26 none (.line 1) (.line 0) [])
    0x1f3d1f151f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1f8f1f8f1f8f1f8f0800003f00400c011fbf1fbf1fbf1fbb1f951f8f0a010c011fbf1fbf1fbf1f971fbb1f8f1fbb08001f3d1f3d1f151f3d1f3d1f0d1f3d1f3d 25,
  .lost .black (.line 4) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a00003e1fbf1f3d1f3d1f3d0c000c010c0100401f3d 1,
  .lost .black (.line 4) []
    0x1f3d1f3d1f3d1f3d1f3d1f0c08001f0d1fbf1fbf1fbf1fbf1fbb0a011f8e00401fbf1fbf1fbf1fbf08000c010c011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .lost .black (.line 2) [(3121, (.node 56 48 none (.line 3) (.line 2) []))]
    0x1f0d1f0d1f0d1f0d1f0d1f011f010c001f8f1f8f1f8f1f8f1f8f1f8b1f950c011f8f1f8f1f8f1f8f1f8f1f831f810c011fbf1fbf1fbf1fbf1f971f930c0100401fbf1fbf1fbf1f971f971f970c011fbf1fbf1fbf1f971f971f971fbf0c001fbf1fbf1f971f971f971fbf1fbf1fbf1fbf1f151f151f151f3d1f3d1f3d1f3d1f3d 32,
  .win .white (.node 52 46 none .knight (.knight 46) [])
    0x10000f7d0028057d0f7d0f7d0f7d0f7d057f0030057f00040fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0f7d037d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .black (.node 7 6 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f971f961fbf1fbf1f931f8a1f8b1f931f971fbf1fbf1fbf1f931f871f870c010c010c001fbf1fbf0c00003d0c0100401f3d1f3d1f3d1f3d 4,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d00280e7d0f7d0fff0fff0fff0fff0fff0028002910000fff03fe03ff03ff03ff03ff03ff00300fff0fff0fff0fff0fff0eff05ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0f7d0f7d057d0f7d0f7d0f7d0f7d037d 48,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d027c017d003003ff03ff03ff03ff03ff02ff01ff00310fff0fff0fff0fff0fff04ff003110000fff0fff0fff0fff05ff05ff00310fff0fff0fff0fff05ff05ff0fff00310fff0fff0fff05ff05ff0fff0fff00310fff0fff05ff05ff0fff0fff0fff00300fff057d057d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff00280eff05ff0fff0fff0fff0fff0fff1000047f00280fff0fff0fff0fff0fff0031017f02ff03ff03ff03ff03ff03ff003001ff02ff03ff03ff03ff03ff03ff037d047d047d0f7d0f7d0f7d0f7d0f7d 31,
  .win .black (.node 45 47 none (.line 0) (.line 3) [])
    0x1f3d00381f151f3d1f3d1f3d1f3d1f3d00401f971fbb1fbf1fbf1fbf1fbf1fbf003f000108001f8f1f8f1f8f1f8f1f8f0c011f951fbb1fbf1fbf1fbf1fbf1fbf0c001fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 55,
  .win .black (.node 44 37 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f0d1f3d1f3d1f151f3d1f3d08001fbb1f8f1fbb1f971fbf1fbf1fbf0c010a011f8f08001fbb1fbf1fbf1fbf0c010040003f1f8f1f8f1f8f1f8f1f8f1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f151f3d 38,
  .win .black (.node 1 10 none (.line 4) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f970a001f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f3d1f3d1f3d1f390c010c0008001f39 11,
  .win .white (.node 44 60 none (.line 2) (.line 1) [])
    0x0f7d0f7d10000f01037d037d037d037d0030003105ff000105ff0eff0fff0fff0fff05ff0eff00300eff05ff0fff0fff05ff0fff0fff00310fff0fff05ff0fff0fff0fff0fff00300fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .white (.knight 10) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff003000310fff0fff0fff0fff0fff0fff003100310fff0fff0fff0fff0fff0004003100310f7d0f7d0f7d0f7d0f7d0f7d0f7d1000 0,
  .lost .white (.line 1) []
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d1000003000040fff0fff0fff0fff0fff05ff03ff00290eff0fff0fff0fff0fff0eff03ff0eff00280fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .lost .white (.line 6) [(967, (.node 21 14 none (.line 5) (.line 1) [])), (391, (.node 21 14 none (.line 5) (.line 2) [])), (918, (.node 21 14 none (.line 5) (.line 6) []))]
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05ff02fe03ff0eff0fff0fff0fff0fff0eff017f02ff00280eff0fff0fff0fff017f03ff002002ff03ff03ff03ff03ff02ff000103ff01ff02ff03ff03ff03ff1000027d017d0e7d057d0f7d0f7d0f7d 7,
  .win .black (.node 25 49 none (.line 2) (.line 5) [])
    0x1f3d1f3d1f3d1f3d01001f151f0d00401f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb1f9500011f951fbf1fbf1fbf1fbf1f971fbb00011fbb1fbf1fbf1fbf1f971fbf1fbf08001fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff1000002800020fff0fff0fff0fff0fff002003ff03fe0fff0fff0fff0fff0fff037d057d0e7d0f7d0f7d0f7d0f7d0f7d 23,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f97003a1fbf1f3d1f3d1f3d1000080000401f3d1f3d 2,
  .lost .white (.line 3) []
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff00040fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff057f100003ff03ff03ff03ff03ff03ff03ff00200fff0fff0fff0fff0fff0eff002803ff0f7d0f7d0f7d0f7d0f7d0f7d0e7d037d 24,
  .win .white (.node 52 59 none (.line 6) (.line 0) [])
    0x037d037d037d037d0f0110000f7d0f7d0fff0fff0eff002003ff00290eff0fff0fff0fff05ff0eff03ff002800280fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 58,
  .win .white (.node 40 33 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d057d0f7d0f7d037d0f7d0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff00200fff0fff0fff0fff0fff00300f8103ff0fff0fff0fff0fff0eff0031100005ff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff05ff0fff0fff0fff00300f7d0f7d057d0f7d0f7d0f7d0f7d0f7d 25,
  .win .black (.node 42 14 none (.line 5) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf003a1fbf1fbb00011fbf1fbf1fbf1fbf1f97004000011fbb1fbf1fbf1fbf1fbf1f8f003f0c001fbf1fbf1fbf1fbf1fbf1f151f0d1f151f391f3d1f3d1f3d1f3d 22,
  .lost .black (.line 0) [(1048, (.node 25 24 none (.line 1) (.line 2) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf003e1fbf1fbf1fbf1fbf1fbf1fbf0c0000401fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 24,
  .win .white (.node 28 7 none (.line 5) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00300fff0fff00200fff0fff0fff0fff00310eff00010fff0fff0fff0fff0fff003100010e800fff0fff0fff0fff0fff0f0110000f7d0f7d0f7d0f7d0f7d0f7d 6,
  .win .black (.node 50 58 none (.line 2) (.line 1) [])
    0x1f3d01001f3d1f3d0040003d1f0d1f0d1fbf1fbf1fbf1fbb1f950c001f951fbb1fbf1fbf1fbf1f971fbb1f8f01001f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 59,
  .lost .black (.line 2) [(3038, (.node 55 47 none (.line 3) (.line 2) []))]
    0x1f0d1f111f111f3d1f3d1f3d1f3d1f3d0c001f871f8b1f8f1f8f1f8f1f8f1f8f0c010c000c010c001fbf1fbf1fbf1fbf00400c011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 39,
  .win .white (.node 45 53 none (.line 2) (.line 0) [])
    0x0e7d057d003000310e7d0f7d0f7d0f7d03ff03ff0f8110000fff0fff0fff0fff00300031003000310eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 52,
  .win .white (.node 37 23 none (.line 5) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff002000300fff0fff0fff0fff100000010eff0fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03ff03ff03ff03ff00280eff0fff0fff0fff0fff0fff037d0e7d0f7d0f7d0f7d0f7d0f7d0f7d 31,
  .lost .black (.line 2) []
    0x1f0d1f3d1f3d1f3d1f151f3d1f3d1f3d1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf0c001f8f1f8f1f8f1f8f1f8f1f8f1f8f00400a011fbb01001fbf1fbf1fbf1fbf1fbf1fbb0a011fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d0a001f3d1f3d1f3d1f3d 23,
  .win .white (.node 42 40 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0e7d037d0fff0fff0fff0fff0fff0eff002803ff03ff03ff03ff03ff03ff002000010f810fff0fff0fff0fff0fff002805ff10000fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d 32,
  .win .black (.node 41 59 none (.line 4) (.line 0) [])
    0x1f0d1f0d1f0d1f0d003d00401f3d1f3d1fbf1fbf1fbb0a001f8f00011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f1fbf0c001f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 58,
  .lost .white (.line 2) []
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d03ff00200031003100300fff0fff0fff05ff100005ff0eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff00280fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 46,
  .win .black (.node 18 0 none (.line 7) (.line 1) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f0d1fbf1f971fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1f971fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1f971fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf08001f8b1f8b1fbf1fbf1fbf1fbf003a001200011f871f3d1f3d1f3d1f3d1f3d00400c01003d 2,
  .win .white (.node 19 3 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff05ff0fff0fff0fff0eff0030002905ff0fff0fff0fff0eff00200001057f0eff0fff037d037d037d037d0f0110000f7d0f7d 2,
  .win .white (.node 47 31 none (.line 3) (.line 2) [])
    0x037d0f7d0f7d0f7d057d0f7d057d0f7d03ff0fff0fff05ff0fff05ff0fff0fff00300eff05ff0fff05ff0fff0fff0fff0001047f0eff05ff0fff0fff0fff0fff0f81003004ff0fff0fff0fff0fff0fff0031003102ff03ff03ff03ff03ff03ff0031003100ff03ff03ff03ff03ff03ff1000047d047d057d0f7d0f7d0f7d0f7d 7,
  .lost .white (.knight 53) []
    0x1000057d037d057d0e7d0f7d0f7d0f7d03800031000403ff03ff03ff03ff03ff0eff003103ff05ff0eff0fff0fff0fff05ff003003ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 6 7 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf1f971fbf1fbf1fbf1fbf0c011fbf1f971fbf1fbf1fbf1fbf1fbf0c011f971fbf1fbf1fbf1fbf1fbf00401f971fbb1fbf1fbf1fbf1fbf1fbf003d0c000c010c010c001f3d1f3d1f3d 15,
  .win .black (.node 50 49 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f390a0000401f151f8f1f8f1f8f1f8f1f8f0c00003f1f8f1fbf1fbf1fbf1fbf1fbb1f9501001f951fbf1fbf1fbf1fbf1f961fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .win .black (.node 25 52 none (.line 4) (.line 3) [])
    0x1f3d1f391f1500401f151f391f3d1f3d1f8f1f8f1f8f003f1f8f1f8f1f8f1f8f1fbf1fbb1f951f8f000101001fbf1fbf1fbf1f971fbb1f8e1fbb00011fbf1fbf1f971fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .lost .black (.knight 22) [(1447, (.node 13 6 none (.line 5) (.line 1) [])), (1445, (.node 13 6 none (.line 5) (.line 1) [])), (1436, (.node 13 6 none (.line 5) (.line 1) [])), (1413, (.node 13 6 none (.line 5) (.line 1) [])), (1431, (.node 13 6 none (.line 5) (.line 1) [])), (1431, (.node 13 6 none (.line 5) (.line 1) [])), (1438, (.node 13 6 none (.line 5) (.line 1) [])), (1438, (.node 13 6 none (.line 5) (.line 1) [])), (1446, (.node 13 6 none (.line 5) (.line 1) [])), (1446, (.node 13 6 none (.line 5) (.line 1) [])), (1454, (.node 13 6 none (.line 5) (.line 1) [])), (1454, (.node 13 6 none (.line 5) (.line 1) [])), (1462, (.node 13 6 none (.line 5) (.line 1) [])), (1462, (.node 13 6 none (.line 5) (.line 1) [])), (1470, (.node 13 6 none (.line 5) (.line 1) [])), (1470, (.node 13 6 none (.line 5) (.line 1) [])), (1429, (.node 13 6 none (.line 5) (.line 1) [])), (1429, (.node 13 6 none (.line 5) (.line 1) [])), (1428, (.node 13 6 none (.line 5) (.line 1) [])), (1427, (.node 13 6 none (.line 5) (.line 1) [])), (1427, (.node 13 6 none (.line 5) (.line 1) [])), (1426, (.node 13 6 none (.line 5) (.line 1) [])), (1426, (.node 13 6 none (.line 5) (.line 1) [])), (1425, (.node 13 6 none (.line 5) (.line 1) [])), (1425, (.node 13 6 none (.line 5) (.line 1) [])), (1424, (.node 13 6 none (.line 5) (.line 1) [])), (1424, (.node 13 6 none (.line 5) (.line 1) [])), (1439, (.node 13 6 none (.line 5) (.line 1) [])), (1439, (.node 13 6 none (.line 5) (.line 1) [])), (1437, (.node 13 6 none (.line 5) (.line 1) [])), (1437, (.node 13 6 none (.line 5) (.line 1) [])), (1444, (.node 13 6 none (.line 5) (.line 1) [])), (1444, (.node 13 6 none (.line 5) (.line 1) [])), (1451, (.node 13 6 none (.line 5) (.line 1) [])), (1451, (.node 13 6 none (.line 5) (.line 1) [])), (1458, (.node 13 6 none (.line 5) (.line 1) [])), (1458, (.node 13 6 none (.line 5) (.line 1) [])), (1465, (.node 13 6 none (.line 5) (.line 1) [])), (1465, (.node 13 6 none (.line 5) (.line 1) [])), (1423, (.node 13 6 none (.line 5) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb01001fbb1f971fbf1fbf1fbf1fbf1f970c0008001fbb1fbf1fbf1fbf1fbf0040003d1f0d1f0d1f0d1f0d1f0d1f0d 7,
  .win .white (.node 40 33 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff0fff0eff0031003000200fff0fff0fff0fff0fff10000f8103ff0fff0fff0fff00300eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 34,
  .win .black (.node 18 16 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f97003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f9700401fbf1fbf1fbf1fbf0c0008000001003f1fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1f3d1f3d1f3d1f3d1f3d1f151f391f0d 24,
  .win .black (.node 14 15 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf004000801fbb1fbf1fbf1fbf1fbf1fbf003f0c001f8f1f8f1f8f1f8f1f8f1f8f1f0d1f151f391f3d1f3d1f3d1f3d1f3d 23,
  .lost .black (.line 0) [(332, (.node 6 5 none (.line 1) (.line 0) [])), (332, (.node 6 5 none (.line 1) (.line 0) []))]
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8e1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1f931f8b1f8b0a000a001fbf1fbf1fbf1f931f871f871fbb1fbb1fbf1fbf1fbf1f0d0c000c0100401f3d1f3d1f3d1f3d 4,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d057d0e000f7d0fff0fff0fff0fff0fff0eff057f10000fff0fff0fff003000310031003100200fff0fff0fff0fff0fff0eff05ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0f7d0f7d057d0f7d0f7d0f7d0f7d037d 48,
  .win .black (.node 47 38 none (.line 7) (.line 2) [])
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf08001f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f0a0000401f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 30,
  .win .white (.node 62 53 none (.line 7) (.line 0) [])
    0x0e7d0020037d057d0e7d0f7d0f7d0f7d03ff03ff0f8110000fff0fff00040fff0eff05ff03ff00280eff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 52,
  .win .black (.node 0 9 none (.line 4) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00801fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0a001f8f00401f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d0800 16,
  .win .black (.node 14 15 none (.line 0) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f8e1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf003f0c001f8f1f8f1f8f1f8f1f8f1f8f0040001401001f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 24 16 none (.line 3) (.line 2) [])
    0x0f7d057d057d0f7d0f7d0f7d0f7d037d0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff0fff0fff05ff05ff0eff03ff0fff0fff0fff0fff0fff04ff047f002003ff03ff03ff03ff03ff02ff017f0f8103ff03ff03ff03ff03ff02ff01ff00310f7d0f7d00300031003100310f7d1000 0,
  .win .white (.node 54 55 none (.line 0) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f81003000020fff0fff0fff0fff0fff03ff00280eff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 28 55 none (.line 4) (.line 2) [])
    0x037d047d0e7d0f7d0f7d0f7d0f7d0f7d0f8100300eff0fff0fff0fff0fff0fff0031000102ff03ff03fe0fff0fff0fff1000003100010fff0fff0fff0fff0fff0fff0eff05ff00200fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d057d057d0f7d 39,
  .win .white (.node 33 12 none (.line 5) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff00200fff0fff05ff0eff0fff0eff00010fff0fff0fff0eff057f003000010eff0fff0fff03ff03ff03ff0f8110000fff0fff0fff0f7d0e7d057d037d057d0e000f7d0f7d 11,
  .win .black (.node 4 6 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c010c0108001fbf1fbf1fbf1fbf001600400a011fbb1fbf1fbf1fbf1fbf1f0d003d00010c001f0d1f0d1f0d1f0d 14,
  .win .black (.node 4 0 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a000a001fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a0100401f0d1f0d1f0d0c00000100010001003d 8,
  .win .white (.node 58 60 none (.line 0) (.line 1) [])
    0x0f7d0f7d10000f0100010020037d037d0fff0e8005ff03ff05ff00040fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 61,
  .win .white (.node 54 47 none (.line 5) (.line 2) [])
    0x037d0e7d057d0f7d0f7d0f7d0f7d0f7d03ff00200eff0fff0fff0fff0fff0fff0f81003100300fff0fff0fff0fff0fff100005ff0eff0fff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff0fff00310fff05ff0fff0fff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d 39,
  .win .white (.node 40 49 none (.line 4) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f0010000fff0fff0fff0fff0fff0fff0f8100310fff0fff0fff0fff0fff0fff003000280fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .white (.node 59 50 none (.line 7) (.line 5) [])
    0x0f7d0f7d0f7d00300028003110000f7d0fff0fff0fff0fff0fff0f810fff0f800fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .lost .white (.line 4) [(512, (.node 18 9 none (.line 7) (.line 0) [])), (584, (.node 18 9 none (.line 7) (.line 4) [])), (584, (.node 18 9 none (.line 7) (.line 4) []))]
    0x057d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f02ff057e0eff03ff03ff03ff03ff02ff00200030057f03ff03ff03ff02ff01ff03ff00010eff0f7d0f7d0f7d057d0e7d017d027d1000 0,
  .lost .white (.line 0) [(3755, (.node 59 58 none (.line 1) (.line 0) []))]
    0x037d037d037d037d00300031003110000fff0fff0eff04ff00ff01fe00ff0fff0fff0fff05ff04ff03ff0eff02ff00200fff05ff05ff0fff03ff0fff03ff0fff05ff05ff0fff0fff03ff0fff03ff0fff05ff0fff0fff0fff03ff0fff03ff0fff0fff0fff0fff0fff03ff0fff03ff0fff0f7d0f7d0f7d0f7d037d0f7d037d0f7d 56,
  .win .black (.node 9 8 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a001f8f1f8f1f8f1f8f1f8f1f8f1f8f0c00003f1f3d1f3d1f3d1f3d1f3d10001f150040 0,
  .win .black (.node 49 41 none (.line 3) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f151f391f0d1f391fbf1fbf1fbf1fbf1fbb1f9708001f971fbf1fbf1fbf0a001f8f0c01003f1f8f1fbf1fbf1fbf1fbf1fbb00400c011f951fbf1fbf1fbf1fbf1fbf1fbb0c001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 34,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1f971fbf1fbf1fbf1fbb0c011fbb1f971fbf1fbf1fbf1fbb0c000c010c011fbb1fbf1f0d1f0d1f0d1f0d0c0000401f3d1f3d 2,
  .lost .white (.line 0) []
    0x037d037d003010000f7d0f7d0f7d0f7d000405ff03ff05800e800fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .white (.line 2) [(3521, (.node 63 55 none (.line 3) (.line 2) [])), (3521, (.node 63 55 none (.line 3) (.line 2) []))]
    0x0020017d00040f7d0f7d0f7d0f7d0f7d003101ff02ff03ff03ff03ff03ff03ff100004ff04ff0fff0fff0fff0fff0fff0fff0e8005ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 47,
  .win .black (.node 34 2 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1f971fbf1fbf00011fbf1fbf1fbf1fbf1fbf1f971fbb00011fbb0a001fbf1fbf1fbf1fbb1f9700010a01003a1f0d1f0d1f0d1f0d1f0d003d00401f3d 1,
  .win .black (.node 54 62 none (.line 2) (.line 0) [])
    0x1f0d003d00401f3d1f3d1f3d1f3d1f3d1f950c001f950c010c001fbf1fbf1fbf1fbb0c011fbb1f971fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .lost .black (.line 2) []
    0x0c000c010c010c010c001f3d1f3d1f3d00401fbf0c001fbf1fbf1fbf1fbf1fbf1fbf003a1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .white (.node 44 23 none (.line 5) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d057d057d0f7d03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff002005ff0fff0fff0fff03ff0eff000105ff0fff0fff0fff0fff03ff000104ff0fff0fff0fff0fff0fff0f81017f02ff00280fff0fff0fff0fff003101ff002903ff03ff03ff03ff03ff1000047d047d0f7d0f7d0f7d0f7d0f7d 7,
  .lost .white (.line 2) [(3566, (.node 63 55 none (.line 3) (.line 2) [])), (3566, (.node 63 55 none (.line 3) (.line 2) []))]
    0x0020017d00040f7d0f7d0f7d0f7d0f7d003101ff02ff03ff03ff03ff03ff03ff10000eff04ff0fff0fff0fff0fff0fff0fff0e8005ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d057d 47,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f97003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f9700401fbf1fbf1fbf1fbf1fbf1fbf1f8e08001fbf1fbf1fbf1fbf1fbf1fbb1f950c011fbf1fbf1fbf1fbf1fbf1f971fbb0c011f3d1f3d1f3d1f3d1f151f3d1f3d0c00 32,
  .win .white (.node 5 2 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d037d037d0f7d05ff0fff0fff0fff0fff03ff03ff0fff05ff05ff0fff0fff0fff03ff03ff0fff0fff05ff05ff0fff0fff03ff03ff0fff0fff0fff05ff05ff0fff03ff03ff0fff0fff0fff0fff05ff04ff02ff02ff04ff0fff0fff0fff0eff047f01ff017f0480037d037d0020000100010f0100011000 0,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1f971fbb0c010c001fbf1fbf1fbf1fbf1fbb1f970c011fbf1f0d1f0d1f0d1f0d1f0d1f0d0c000040 0,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d0c001f3d1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbb0a0000401fbf1fbf1fbf1fbf1fbf1fbf1f8e0c001fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1f3d1f3d1f3d1f3d1f3d1f151f391f0d 24,
  .lost .white (.line 2) [(3530, (.node 63 55 none (.line 3) (.line 2) [])), (3530, (.node 63 55 none (.line 3) (.line 2) []))]
    0x0020017d00040f7d0f7d0f7d0f7d0f7d003101ff02ff03ff03ff03ff03ff03ff100004ff04ff0fff0fff0fff0fff0fff0fff0e8005ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d057d 47,
  .lost .white (.line 2) [(3539, (.node 63 55 none (.line 3) (.line 2) [])), (3539, (.node 63 55 none (.line 3) (.line 2) []))]
    0x0020017d00040f7d0f7d0f7d0f7d0f7d003101ff02ff03ff03ff03ff03ff03ff100004ff04ff0fff0fff0fff0fff0fff0fff0e8005ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d057d 47,
  .win .black (.node 59 53 none .knight (.knight 53) [])
    0x00400c010c010c0101000c010c001f3d003e003e003f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 8 1 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f9701001f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f08001f3d1f3d1f3d0a001f3d0040003d1f0d 2,
  .win .black (.node 10 11 none (.line 0) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb0c001fbb1f971fbf1fbf1fbf1fbb1f970c011f971fbb1fbf1f8f1f8f1f8f0c01003f08001f8f1f8f1f3d1f3d003800401f0d1f151f391f3d 4,
  .lost .black (.knight 6) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0c0108001fbf1f971fbf1fbf1fbf00400a011fbb1f971fbf1fbf1fbf1fbf1f971fbf1f971fbb1fbf1fbf1fbf1fbf1f0d01000a001f3d1f3d1f3d1f3d1f3d 23,
  .win .white (.node 27 13 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff05ff0eff03fe0eff00200fff0fff0fff0eff057f03ff00010eff0fff0fff0fff03ff03ff0f8103fe0fff0fff0fff0fff0e7d057d1000057d00040f7d0f7d0f7d 5,
  .lost .white (.line 2) [(3572, (.node 63 55 none (.line 3) (.line 2) [])), (3572, (.node 63 55 none (.line 3) (.line 2) []))]
    0x0020017d00040f7d0f7d0f7d0f7d0f7d003101ff02ff0fff03ff03ff03ff03ff100004ff04ff0fff0fff0fff0fff0fff0fff0e8005ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d057d 47,
  .lost .white (.line 2) [(3571, (.node 63 55 none (.line 3) (.line 2) [])), (3571, (.node 63 55 none (.line 3) (.line 2) []))]
    0x0020017d00040f7d0f7d0f7d0f7d0f7d003101ff02ff03ff0fff03ff03ff03ff100004ff04ff0fff0fff0fff0fff0fff0fff0e8005ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d057d 47,
  .lost .white (.line 2) [(3569, (.node 63 55 none (.line 3) (.line 2) [])), (3569, (.node 63 55 none (.line 3) (.line 2) []))]
    0x0020017d00040f7d0f7d0f7d0f7d0f7d003101ff02ff03ff03ff03ff0fff03ff100004ff04ff0fff0fff0fff0fff0fff0fff0e8005ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d057d 47,
  .win .black (.node 47 55 none (.line 2) (.line 5) [])
    0x1f0d00401f391f3d1f3d1f3d1f3d1f3d003f0c011f8f0a001fbf1fbf1fbf1fbf08001f951fbb1fbf1fbf1fbf1fbf1fbf0c011fbb1f971fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 62,
  .win .black (.node 5 14 none (.line 4) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00801fbf1fbf1fbf1fbf1fbf003e003f1fbf1fbf1fbf1fbf1fbf1fbf00400c010a000c001f3d1f3d1f3d1f3d 7,
  .lost .black (.line 0) [(3891, (.node 61 60 none (.line 1) (.line 0) [])), (3891, (.node 61 60 none (.line 1) (.line 0) [])), (24371, (.node 61 60 none (.line 1) (.line 0) [])), (20275, (.node 61 60 none (.line 1) (.line 0) [])), (16179, (.node 61 60 none (.line 1) (.line 0) [])), (12083, (.node 61 60 none (.line 1) (.line 0) []))]
    0x1f0d1f0d0c000c0100401f3d1f3d1f3d1fbb1f911f851f851fbb1fbb1fbf1fbf1f971f9301001f8b0a001f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 59,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf00801fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f9700401f8f1f8f1f8f1f8f1f8f1f8f1f8f08001fbf1fbf1fbf1fbf1fbf1fbb1f950c001fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 32,
  .lost .black (.line 3) [(1085, (.node 8 16 none (.line 2) (.line 3) [])), (1085, (.node 8 16 none (.line 2) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f970a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f9300401fbf1fbf1fbf1fbf1fbf1fbb0c000c011f8f1f8f1f8f1f8f1f8f1f8b1f8508001f3d1f3d1f3d1f3d1f3d1f111f111f0d 24,
  .win .white (.node 2 11 none (.line 4) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00200eff0fff0e8005ff0fff0fff0fff0eff00291000057f0eff0fff03ff03ff03ff03ff0f8103ff03ff03ff0f7d0f7d0e7d057d037d00200e7d0f7d 19,
  .lost .white (.line 6) []
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff057f002803ff03ff03ff03ff03ff03ff002100200fff0fff0fff0fff0fff0eff100000310f7d0f7d0f7d0f7d0f7d0f7d0e7d0030 9,
  .win .black (.node 45 46 none (.line 0) (.line 1) [])
    0x1f391f0d1f391f151f3d1f3d1f3d1f3d1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f08001f8f1f8f1f8f1f8f1f8f1f951f8e10001fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .lost .black (.line 6) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f08000c010c010c010c010c010c0000401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .win .white (.node 28 14 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0eff0fff000400200fff0fff0fff0fff057f03fe00010eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff057d037d057d0e7d0f7d0f7d0f7d0f7d 15,
  .win .black (.node 53 60 none (.line 6) (.line 0) [])
    0x1f0d1f0d1f0d003d0c0100401f3d1f3d1fbf1fbb08001f851f841f911fbb1fbf1fbf1f971f931f8b1fbb1fbb08001fbf1f971f971fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 58,
  .win .black (.node 46 62 none (.line 2) (.line 0) [])
    0x1f0d003d00401f3d1f3d1f3d1f3d1f3d1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb08001fbb0c011fbf1fbf1fbf1fbf1fbf0c001fbf0c001f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 8 24 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f971fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f9700401f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb0a0000011fbf1fbf1fbf1fbf1fbf1fbf1fbb08001f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 32,
  .win .white (.node 10 3 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff00300eff03ff0eff05ff0fff0fff0fff0eff057f03ff00200eff0fff0f7d0f7d0f7d10000f0100300f7d0f7d 4,
  .win .black (.node 9 14 none (.line 0) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1f971f8f1f961fbb1fbf1fbf1fbf1fbf0040003f000100010001000108001f8f1f150c001f151f391f3d1f3d1f3d1f3d 15,
  .win .black (.node 5 14 none (.line 4) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf003e003f1fbf1fbf1fbf1fbf1fbf1fbf00400c010a000c001f3d1f3d1f3d1f3d 7,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf0c000c010c010c0100801f8f1f3d1f3d1f3d1f3d1f3d1f3d00400c00 1,
  .win .white (.node 2 58 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0f7d10000f01037d037d0fff0fff0fff0eff0029000105ff0eff0fff0fff0fff00200eff00010eff05ff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0f7d0f7d0f7d0f7d0f7d00300f7d0f7d 59,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff03fe057f0eff0fff0fff0fff0fff0fff003003ff03ff03ff03ff03fe0fff0fff100000290eff0fff0fff0fff0fff0fff0f7d0e0000280f7d0f7d0f7d0f7d0f7d 15,
  .lost .white (.knight 46) []
    0x0e7d03001000057d0f7d0f7d0f7d0f7d057f03ff003100300fff0fff0fff0fff03ff000403ff03ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0f7d037d0f7d0f7d0f7d0f7d057d0f7d 61,
  .win .black (.node 18 2 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c000a001fbf1fbf1fbf1fbf1fbf1fbf00010a011fbf1f3d1f3d1f3d1f3d1f3d003d0c010040 0,
  .lost .white (.line 2) []
    0x0f7d057d0f7d0f7d0f7d037d0f7d0f7d0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff00280eff03ff03ff03ff03ff03ff002003ff03ff0fff0fff0fff0eff05ff100005ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0f7d0f7d057d0f7d0f7d00280f7d0f7d 18,
  .win .black (.node 26 40 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d0a0000381f3d1fbf1fbf1fbf1fbf1fbf1fbb0a0100401f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb00011f8f1fbf1fbf1fbf1fbf1fbf08001fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1f3d1f3d1f151f3d1f3d1f3d1f3d1f0d 48,
  .win .black (.node 57 33 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f151f3d1f3d08001f3d1fbf1fbf1fbf1fbf1f971fbb00011fbb1fbf1fbf1fbf1fbf1fbb1f9700011f971fbf1fbf1fbf1f8e1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f01001fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d 32,
  .win .black (.node 22 16 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1f8f0c0000010001000100010001003f1fbf1fbf1fbf1fbf1fbf1fbb0a0100401f3d1f3d1f3d1f3d1f3d08001f391f3d 8,
  .win .white (.node 61 58 none (.line 1) (.line 0) [])
    0x003000310020000100010f0110000f7d0fff0fff0fff0eff05ff03ff05ff0e800fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 57,
  .win .white (.node 17 9 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff00280fff0eff03ff0eff0fff0fff0fff0fff0fff00280020057f03ff03ff03ff03ff03ff00290f8103ff0f7d0f7d0f7d0f7d0e7d057d1000057d 1,
  .win .white (.node 54 62 none (.line 2) (.line 0) [])
    0x037d0f01003110000f7d0f7d0f7d0f7d04ff0030018004ff0031003100300fff04ff02ff0eff0eff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .white (.line 0) []
    0x037d037d003010000f7d0f7d0f7d0f7d0eff05ff03ff05ff0031003100300fff05ff0eff03ff000405ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .white (.line 3) [(526, (.node 0 8 none (.line 2) (.line 3) [])), (526, (.node 0 8 none (.line 2) (.line 3) []))]
    0x057d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff00300fff0fff0fff0fff0fff05ff05ff00310fff0fff0fff0fff0fff0fff04ff0031100003ff0fff03ff03ff03ff02ff017f00310f7d0f7d0f7d0f7d0f7d0e7d00280030 16,
  .win .black (.node 2 5 none (.line 0) (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf003a00400c011f971fbb1fbf1fbf1fbf1f0d0c01003d0001000108001f0d1f0d 14,
  .win .white (.node 43 40 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d057d0e000f7d0fff0fff0fff0fff0fff0eff057f100003ff03ff03ff03ff0020000100010f810fff0fff0fff0fff0fff0eff05ff00300fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d 48,
  .win .white (.node 44 41 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d057d0e7d037d0e7d0fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff0020000100010f8110000fff0fff0fff0fff0eff05fe03ff05ff0fff0fff0fff0fff0fff0eff03ff00040fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 40,
  .lost .white (.line 0) []
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff0fff0eff057f0031057f03ff03ff03ff03ff03ff03ff002010000fff0fff0fff0fff0eff05ff0fff05ff0fff0fff0fff0fff05ff00280fff0eff0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d 24,
  .lost .white (.line 2) [(72, (.node 16 9 none (.line 5) (.line 2) []))]
    0x0f7d0f7d057d0f7d0f7d0f7d037d037d0fff0fff0fff05ff0fff0fff03ff03ff0fff0fff0fff0fff05ff0fff03ff03ff0fff0fff0fff0fff0fff05ff02ff03ff0fff0fff0fff0fff0fff0eff017f02ff0fff0fff0fff0fff0eff0020003100200fff0fff0fff0fff0fff02fe058110000f7d0f7d0f7d0f7d0e7d057d0e7d057d 8,
  .win .white (.node 33 57 none (.line 2) (.line 0) [])
    0x037d037d037d037d037d037d0f0110000fff0fff0fff0fff0eff0029000105ff0fff0fff0fff0fff00280eff00010eff0fff0fff0fff0fff0fff002800300fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .lost .black (.line 7) []
    0x1f3d1f3d1f3d1f3d1f3d003800401f0d1f8f1f8f1f8f1f8f1f8f1f8f0c0108001fbf1fbf1fbf1fbf1fbf1fbb1f950c011fbf1fbf1fbf1fbf1fbf1f971fbb0c011fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 57,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1f971fbf1fbf1f971fbb0c011fbb1f971fbf1fbf1fbf1fbb1f970c011f97003a1fbf1f0d1f0d1f0d1f0d080000401f3d1f3d 2,
  .win .black (.node 63 9 none (.line 7) (.line 0) [])
    0x08001f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb00010c001f971fbf1fbf1fbf1fbf1fbf1f8e003f00401f3d1f3d1f3d1f3d1f391f151f0d1f15 8,
  .lost .black (.line 6) []
    0x1f0d0a001f0d1f0c1f3d1f3d1f3d1f3d00400c0101001fbb1fbf1fbf1fbf1fbf1fbb0c011fbb1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .lost .black (.line 2) []
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f151fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1fbf1fbf1fbf0c0008001f8f1f8f1f8f1f8f1f8f1fbb0c0100401f951fbb1fbf1fbf1fbf1f151f391f3d00381f151f3d1f3d1f3d 13,
  .win .white (.node 60 56 none (.line 1) (.line 2) [])
    0x0f7d0f7d003000200001000100010f010fff0fff0fff0fff0fff0eff05ff10000fff0fff0fff0fff0fff05fe0e800fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .lost .white (.line 2) []
    0x057d037d057d00040f7d0f7d0f7d0f7d03ff002003ff03ff03ff03ff03ff03ff05ff100005ff0eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff00280fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 46,
  .win .black (.node 35 56 none (.line 6) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d0040003d1fbf1fbf1fbf1fbf0c001fbb00011f8f1fbf1fbf1fbf1fbf1fbf00011fbb1f8f1fbf1fbf1fbf1fbf08001fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 57,
  .win .black (.node 26 33 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f151f3d1f3d0a001f3d1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f9700401f971fbf1fbf1fbf1fbf0c000c01003f1f8f1fbf1fbf1fbf1fbf1fbb08001f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d 41,
  .win .black (.node 2 3 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1f971fbf1fbf1f971fbb0c011fbb1f971fbf1fbf1fbf003a1f970c011f971fbb1fbf1f3d1f3d1f3d0040003d08001f0d1f0d 4,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d0a001f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf0a010c001f8f1fbf1fbf1fbf1fbf1fbf1fbb08011f8f1f8f1f8f1f8f1f8f1f8f1f8f0c010c001fbf1fbf1fbf1fbf1fbf1fbb0c0100401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 24,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f9300801fbb1fbb1fbf1fbf1fbf1fbf1f931f871f861f921fbb1fbf1fbf1fbf00400c0108001f0d1f0d1f0d1f0d1f0d 7,
  .lost .white (.line 2) []
    0x037d0f7d0f7d0f7d0f7d0f7d057d0f7d03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff05fe05ff0fff0fff0fff03ff0eff05ff05ff0fff0fff0fff0fff03ff047f04ff0fff0fff0fff0fff0fff0020017f02ff03ff03ff03ff03ff03ff003101ff02ff00040fff0fff0fff0fff1000047d047d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 61 63 none (.line 0) (.line 2) [])
    0x003d000108000c010c001f3d1f3d1f3d00401f951fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c010c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 55,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff0fff0eff057f0030057f03ff03ff03ff03ff03ff03ff003010000fff0fff0fff0fff0eff0030003105ff0f7d0f7d0f7d0f7d0f7d0e7d037d0e7d 16,
  .win .black (.node 31 39 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf003a1fbf1fbf1fbf1fbf1fbf1fbf004000161fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f0c001f951fbb1fbf1fbf1fbf1fbf1fbf0c001fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 47,
  .lost .black (.line 6) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a001fbb1f8f1fbf1fbf1fbf1fbf1fbf0c000a011f8f1f8f1f8f1f8f1f8f1f8f0c011f8f08001f3d1f3d1f3d1f3d1f3d1f3900401f0d 1,
  .win .white (.node 15 9 none (.line 1) (.line 4) [])
    0x057d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff00280020000100010001000100010f8103ff0f7d0f7d0f7d0f7d0e7d057d037d1000 0,
  .win .white (.node 17 16 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0e800fff0fff0fff0fff0fff0fff0eff057e10000fff0fff0fff0fff03fe03ff00300f810fff0fff0fff0fff0fff000405ff03ff0f7d0f7d0f7d0f7d0f7d057d0e7d037d 24,
  .win .white (.node 13 14 none (.line 0) (.line 7) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff00280fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff100003ff00280eff0fff0fff0fff0fff03ff0f81002003ff03ff03ff03ff03ff057d037d057d0e7d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 10 11 none (.line 0) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb1f970a001f971fbb1fbf1f8f1f8f1f8f0801003f08000c001fbf1f3d1f3d1f3900401f0d1f151f391f3d 4,
  .win .black (.node 0 1 none (.line 0) (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0c000c011fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb00400c011f971f3d1f3d1f3d1f3d0c000c01003d0800 10,
  .win .white (.node 58 56 none (.line 1) (.line 2) [])
    0x037d037d037d037d037d003000010f010fff0fff0fff0fff0fff0eff002910000fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff002900290fff0fff0fff0fff0fff002800280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .win .white (.node 53 54 none (.line 0) (.line 2) [])
    0x0f7d0f7d002000280f7d0f7d0f7d0f7d0fff0f8100300fff0fff0fff0fff0fff0f80100000310fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 46,
  .win .white (.node 14 38 none (.line 2) (.line 1) [])
    0x0f7d037d0f7d0f7d057d0f7d0f7d0f7d0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff000105fe00040fff0fff0fff0fff0eff00010eff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .lost .white (.line 0) []
    0x037d037d003010000f7d0f7d0f7d0f7d000405ff03ff05ff0031003100300fff05ff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .black (.line 0) [(3844, (.node 61 60 none (.line 1) (.line 0) [])), (3844, (.node 61 60 none (.line 1) (.line 0) []))]
    0x1f0d1f0d0c000c0100401f3d1f3d1f3d1fbb1f911f851f851f911fbb1fbf1fbf1f971f9301001f8b0a001f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .win .white (.node 53 54 none (.line 0) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f81002003ff03ff03ff03ff03ff05ff03ff00290eff0fff0fff0fff0fff0eff03ff0eff00290fff0fff0fff0fff0fff03ff0fff0fff00290fff0fff0fff0fff03fe0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00290fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0028 63,
  .lost .white (.line 1) [(3063, (.node 62 63 none (.line 0) (.line 2) []))]
    0x05010030007d027d037d037d037d037d1000003002ff03ff03ff03ff03ff03ff05ff00ff00280eff0fff0fff0fff0fff0eff02ff04ff0fff0fff0fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0f7d037d0f7d0f7d0f7d0f7d057d0f7d 55,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff05ff0fff0fff05ff002803ff0eff05ff0fff0fff0fff0eff057f03ff057f00040fff0f7d0f7d0f7d10000020037d037d037d 4,
  .win .black (.node 7 6 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971f961fbf1fbf1fbf1f8f1fbf1f971f971fbf1fbf1f931f8a1f8b1f931f971fbf1fbf1fbf1f931f871f870c010c010c001fbf1fbf0c00003d0c0100401f3d1f3d1f3d1f3d 4,
  .win .white (.node 54 55 none (.line 0) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f810030002903fe0fff0fff0fff0fff03ff00280eff00290fff0fff0fff0fff03ff0eff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.knight 21) []
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d057d0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff057f0eff0fff0fff0fff038003ff000403ff03ff03ff03ff03ff1000003103ff05ff0eff0fff0fff0fff057d0030037d0e7d057d0f7d0f7d0f7d 15,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0030003110000fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff002900290fff0fff0fff0fff0fff002800290fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 56 57 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d0040003d08001fbf1fbf1fbf0c0001001f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 58,
  .win .white (.node 63 54 none (.line 7) (.line 6) [])
    0x0020037d057d0e7d0f7d0f7d0f7d0f7d03ff0f8100300fff0fff0fff0fff0fff1000003100040eff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .win .white (.node 49 48 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d047d047d037d0fff0fff03fe03ff03ff02ff00200f8103ff03ff03ff03ff03ff02ff01ff00310fff0fff0fff0fff0fff04ff04ff10000fff0fff0fff0fff05ff00200eff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 32,
  .win .white (.node 17 16 none (.line 1) (.line 3) [])
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0028057f10000fff0fff0fff0fff03fe03ff00300f810fff0fff0fff0fff0fff000405ff03ff0f7d0f7d0f7d0f7d0f7d057d0e7d037d 24,
  .win .white (.node 32 24 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d037d0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0004057f003003ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff05ff10000fff0fff0fff0fff003000310eff0fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 16,
  .lost .white (.line 1) []
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d1000003000040fff0fff0fff0fff0fff05ff03ff00290eff0fff0fff0fff0fff0eff03ff0eff00280fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff1000002800020fff0fff0fff0fff0fff002003ff03ff03fe0fff0fff0fff0fff037d057d0e7d0f7d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 28 49 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f391f1500401f151f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb000110001f951fbf1fbf1fbf1fbf00011fbb1fbf1fbb1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbb0a001f8f1f971fbb1fbf1fbf1f8f1f8f1f8f08001f8f1f8f1f8f1f8f0c000c011f3d00401f151f391f3d1f3d 4,
  .lost .white (.line 1) [(3948, (.node 60 61 none (.line 0) (.line 1) []))]
    0x0f7d100000310030003100300f7d0f7d0eff00310031003004ff0eff0fff0fff05ff04ff02ff0fff0eff05ff0fff0fff05ff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 62,
  .lost .white (.line 4) [(3697, (.node 51 49 none (.line 1) (.line 3) [])), (3633, (.node 51 49 none (.line 1) (.line 5) []))]
    0x0f7d0f7d0f7d0f7d0e7d0028037d057d0fff0fff0fff03fe00200001100003ff0fff0fff0fff0fff0eff05ff038005ff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 49,
  .win .black (.node 48 57 none (.line 4) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d0040003d1f0d1fbf1fbf1fbf1fbf1fbb1f950c0108001fbf1fbf1fbf1fbf1f971fbb0c011fbb1fbf1fbf1fbf01001fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .win .black (.node 24 40 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d08001f391f3d1fbf1fbf1fbf1fbf1fbf1fbb0a0100401fbf1fbf1fbf1fbf1fbf1fbf1fbf003f1fbf1fbf1fbf1fbf1fbf0a001f9500011fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1f3d1f3d1f151f3d1f3d1f3d1f3d1f0d 48,
  .win .black (.node 48 40 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f391f0d1fbf1fbf1fbf1fbf1fbf1fbb1f970c001f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb0a0100401fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a000a011fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1f3d1f3d1f3d0a001f3d1f3d1f3d1f3d 32,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d00400c001fbf1fbf1fbf1fbf1fbf1fbb1f940c011fbf1fbf1fbf1fbf1fbf0c011fbb08001fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d00400c001fbf1fbf1fbf1fbf1fbf1fbb1f950c011fbf1fbf1fbf1fbf1fbf0c011fbb08001fbf1fbf1fbf1fbf1f960c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .win .white (.node 27 59 none (.line 2) (.line 0) [])
    0x037d037d037d037d0f010031003110000fff0fff0eff04ff00010030003104ff0fff0fff05ff04ff00010eff02ff04ff0fff05ff05ff0fff00010fff03ff0fff05ff05ff0fff0fff00300fff03ff0fff05ff0fff0fff0fff03ff0fff03ff0fff0fff0fff0fff0fff03ff0fff03ff0fff0f7d0f7d0f7d0f7d037d0f7d037d0f7d 56,
  .win .white (.node 57 60 none (.line 0) (.line 1) [])
    0x0f7d0f7d10000f01000100010030037d0030003105ff003105ff0eff0fff0fff0fff05ff0eff00300eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .white (.line 0) [(3129, (.node 58 56 none (.line 1) (.line 2) []))]
    0x037d037d037d037d037d002010000f010fff0fff0fff0eff05ff02ff00020eff0fff0fff0fff05ff0eff03ff0e800fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 57,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d0c001f391f3d1fbf1fbf1fbf1fbf1fbf1fbb1f9700401f8f1f8f1f8f1f8f1f8f1f8f1f8f08001fbf1fbf1fbf1fbf1fbf1fbb0a011f8f1fbf1fbf1fbf1fbf1fbf0a011fbb1f8f1fbf1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 48,
  .lost .white (.line 0) []
    0x037d003010000f7d0f7d0f7d0f7d0f7d05ff003105ff003100300fff0fff0fff0eff00310eff05ff0fff0fff0fff0fff0fff00310fff0fff05ff0fff0fff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00300fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .white (.node 60 50 none .knight (.knight 50) [])
    0x0f7d0f7d0f7d0004057d037d057d100003ff03ff03ff03ff03ff0f81003103800fff0fff0fff0eff05ff03ff00310eff0fff0fff0fff05ff0eff03ff003005ff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 56,
  .win .white (.node 0 2 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0fff05ff0eff0eff02fe04ff05ff0fff003000310031017e017f047f0eff0f7d0f7d0f7d100000310f0100010030 4,
  .lost .white (.line 6) []
    0x037d0020003100200f7d0f7d0f7d0f7d1000002800290eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .black (.node 38 54 none (.line 2) (.line 1) [])
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d0040003f1f8e1fbf1fbf1fbf1fbf1fbf1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb080001001f971fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 55,
  .lost .black (.line 0) [(3699, (.node 58 57 none (.line 1) (.line 0) []))]
    0x1f0d1f0d1f0d1f0d1f0d0c000c0100401fbf1fbf1fbf1fbb1f941f850c011f911fbf1fbf1fbf1fbf1f921f8b08001f931fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 56,
  .win .white (.node 33 49 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0e7d057d1000057d03ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff05fe000100400fff0fff0fff0fff0fff0eff00200eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 57,
  .lost .white (.line 0) [(512, (.node 18 0 none (.line 7) (.line 3) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff002800200eff0fff0fff0fff0fff0fff0fff002900010fff0f7d0f7d0f7d0f7d0f7d0f7d00301000 0,
  .win .black (.node 42 58 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d0040003d1f0d1f0d1fbf1fbf1fbf003a1f9500011f951fbb1fbf1fbf1fbf1f97010008001fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 59,
  .win .black (.node 47 54 none (.line 6) (.line 0) [])
    0x1f151f0d0a001f391f3d1f3d1f3d1f3d1f8f003f00400c011fbf1fbf1fbf1fbf08001f8f1f950c011fbf1fbf1fbf1fbf1fbb1f8f1fbb0c001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 53,
  .win .black (.node 12 14 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0a001fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f9700401f971fbb1fbf1fbf1fbf1fbf1f8f003f000108001f8f1f8f1f8f1f8f0a001f0d1f151f391f3d1f3d1f3d1f3d 22,
  .win .white (.node 28 13 none .knight (.knight 13) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0f8000290f810fff0fff0fff0fff0fff10000f000f7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 16 17 none (.line 0) (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c001fbb1fbf1fbf1fbf1fbf1fbb00400c011f971fbf1fbf1fbf0a001f8f0c01003f08001fbf1fbf1fbf1fbf1fbb1f951f8f1f951f3d1f3d1f3d1f3d1f151f391f0d1f39 26,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d004008000c001f3d1f3d1fbf1fbf1fbb1f951f8f1f951fbb1fbf1fbf1fbf0c011fbb1f8f1fbb1f971fbf1fbf1f970c011fbf1f8f1fbf1fbf1f971f971fbf0c001fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 60,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf0c001fbb00161f8f0a001fbb1f3d1f3d1f3d1f3d00400c001f0d1f0d 3,
  .lost .white (.line 4) [(584, (.node 17 9 none (.line 3) (.line 4) [])), (584, (.node 17 9 none (.line 3) (.line 4) []))]
    0x057d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f02ff017e0eff03ff03ff03ff03ff02ff00280020057f03ff03ff03ff02ff01ff03ff00210eff0f7d0f7d0f7d057d0e7d017d027d1000 0,
  .win .black (.node 2 0 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf0a001fbf1fbf1fbf1fbf1fbf0a011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a0100401f0d1f0d1f0d1f0d1f0d0c000001003d 8,
  .win .white (.node 37 38 none (.line 0) (.line 7) [])
    0x0f7d037d0f7d0f7d057d0f7d0f7d0f7d0e8003ff0eff05ff0fff0fff0fff0fff100003ff057f00040fff0fff0fff0fff03ff0f81002003ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0f7d037d0f7d0f7d0f7d057d0f7d0f7d 47,
  .win .white (.node 11 3 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff002805ff0eff03fe000405ff0fff0fff0fff0fff057f0030057f0eff0fff0f7d0f7d0f7d10000f01037d037d037d 4,
  .win .white (.node 45 31 none (.line 5) (.line 2) [])
    0x037d0f7d0f7d0f7d057d0f7d0f7d0f7d03ff0fff0fff05ff0fff0fff0fff0fff03ff0eff00200fff0fff0fff0fff0fff03ff00010eff0fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03ff03ff03ff100000280eff0fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff0f7d00300f7d0f7d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 47 38 none (.line 7) (.line 2) [])
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf08001f8f1f971fbb1fbf1fbf1fbf1fbf0c00003f1f8f1f8f1f8f1f8f1f8f1f8f1f9500401f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 30,
  .lost .black (.knight 50) []
    0x1f3d1f3d1f3d00401f151f0d1f151f391fbf1fbf0c000c010c0001001f8f1f8f1fbf1fbf1fbf1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 60,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbb1f961fbf1fbf1fbf1fbf1f9700400c011fbb1fbf1fbf1fbf1fbf1f8f0c000c001fbf1fbf1fbf1fbf1fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf1f391f0d1f391f151f3d1f3d1f3d1f3d 30,
  .win .black (.node 52 49 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d00401f8f1f8f1f8f080000010001003f1f8f1fbf1fbf1fbf1fbf1fbb1f9510001f951fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .black (.node 47 61 none (.line 6) (.line 0) [])
    0x1f3d1f0c003d0c0100401f3d1f3d1f3d1fbb00010c000c010c011fbb1fbf1fbf08001fbb1fbb1f8b1f931f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1f971f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 59,
  .win .black (.node 6 7 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbb10001f971fbf1fbf1fbf1fbf00401f931f931fbf1fbf1fbf1fbf1fbf0c011f871f8b1f8f1f8f1f8f1f8f1f8f003d08001f091f0d1f0d1f0d1f0d1f0d 23,
  .lost .black (.knight 17) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf0c000c010c010c011fbf1f3d1f3d1f3d0c000c010c010c010040 0,
  .win .white (.node 54 55 none (.line 0) (.line 2) [])
    0x037d057d0e7d0f7d0f7d0f7d0f7d0f7d0f81003003ff03ff03ff03ff03ff03ff1000058000040fff0fff0fff0fff0fff0fff0e800fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .lost .white (.line 4) []
    0x037d037d00200031003100300f7d0f7d0eff05ff003110000eff0fff0fff0fff05ff0eff03ff0eff00300fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 52,
  .lost .black (.line 1) []
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb0c010c001f971fbb1fbf1fbf1fbf1fbf00400c001f8f1f8f1f8f1fbf1fbf1fbb1fbf1f8f1f951fbb1fbf1fbf1fbf1fbf08001f8f1fbb1f971fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f15 28,
  .lost .white (.line 6) [(391, (.node 47 7 none (.line 3) (.line 0) []))]
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010eff002800280fff0fff0fff0fff000100290fff0fff0fff0fff0fff0fff10000f7d0f7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 42 43 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f151f391f0d1f391f151f3d1fbf1fbf1fbb1f971f8f1f971fbb1fbf1fbf0a001fbf0040003f08001f8f1f8f1fbf1fbf1fbb1f951f8f0a001fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 44,
  .win .white (.node 26 8 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff00200eff03fe0fff0fff0fff0fff0fff0eff000103ff0fff0fff0fff00300031003100310f810f7d0f7d0f7d0f7d0f7d0e7d057d1000 0,
  .win .white (.node 59 60 none (.line 0) (.line 2) [])
    0x037d037d037d0f010030037d037d037d0fff0eff002910000fff00200fff0fff0fff00200eff0fff0eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 52,
  .win .white (.node 13 15 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff002805ff0fff0fff0fff0fff0fff002905ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff1000057f0eff0fff0fff0fff0fff0fff0f810001002000300fff0fff0fff0fff037d057d0e7d0f7d0f7d0f7d0f7d0f7d 23,
  .lost .black (.line 0) [(3699, (.node 58 57 none (.line 1) (.line 0) []))]
    0x1f0d1f0d1f0d1f0d1f0d0c000c0100401fbf1fbf1fbf1fbb1f951f850c011f911fbf1fbf1fbf1f961f921f8b08001f931fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 56,
  .lost .black (.line 6) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf01001fbb0a001f8f1f971f8f1f8f1f8f1f8f1f8f1f8f08001f8f1f3d1f3d1f3d1f3d1f3900401f0d1f15 2,
  .lost .white (.line 0) []
    0x003010000f7d0f7d0f7d0f7d0f7d0f7d003000310eff0fff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 62,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f970c001f971fbb1fbf1fbf1fbf1fbf00400c001f0d1f0d1f0d1f0d1f0d1f0d 7,
  .win .white (.node 0 8 none (.line 2) (.line 3) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff003110000fff0fff0fff0fff0fff0fff00300f810f7d0f7d0f7d0f7d0f7d0e7d057d0030 16,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb1f970c000c011fbb1fbf1fbf1f0d1f0d1f0d0c0000401f3d1f3d1f3d 3,
  .lost .black (.line 2) []
    0x1f0d1f391f151f3d1f3d1f3d1f3d1f3d1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf0c000c001fbf1fbf1fbf1fbf1fbf1fbf00400c011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 39,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d00400c001f0d1f0d1f0d1fbf1fbf1fbb0c010c001f951fbb1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .white (.node 40 48 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d10000fff0fff0fff0fff0fff0fff00300f810fff0fff0fff0fff0fff0eff05ff00300fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0f7d057d0f7d0f7d0f7d0f7d0f7d037d 56,
  .win .white (.node 58 59 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d10000f010030037d037d0fff0fff0eff0031003005ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff003110000fff0fff0fff0fff0fff0fff003000300fff0fff0fff0fff0fff0eff05ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0f7d0f7d0f7d057d0f7d0f7d0f7d037d 40,
  .win .white (.node 16 24 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff003110000fff0fff0fff0fff0fff0fff00300f810fff0fff0fff0fff0fff0eff05ff00300fff0fff0fff0fff0fff05ff0eff03ff0f7d0f7d0f7d0f7d057d0f7d0f7d037d 32,
  .win .black (.node 24 32 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c0100401fbf1fbf1fbf1fbf1fbf1fbf0c00003f1fbf1fbf1fbf1fbf1fbf1fbb1f950c001fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1f3d1f3d1f3d1f151f3d1f3d1f3d1f0d 40,
  .win .white (.node 0 2 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff0fff0eff00310030057f0eff0f7d0f7d0f7d0f7d10000f0100010030 3,
  .lost .black (.line 2) []
    0x1f0d1f0d1f0d1f0d1f0d1f0d1f0d0c001fbf1fbf1fbf1fbf1fbf1fbb0a0100401fbf1fbf1fbf1fbf1fbf08001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .white (.node 62 60 none (.line 1) (.line 0) [])
    0x037d003000010f0110000f7d0f7d0f7d0fff0eff05ff003000310eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d100000300fff0fff0fff0fff0fff0eff002903ff0fff0fff0fff0fff0fff00200eff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 57,
  .lost .black (.line 2) []
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f961fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf0c000c001fbf1fbf1fbf1fbf1fbf1fbf00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .lost .white (.line 2) []
    0x037d037d037d037d037d037d037d00300fff0fff0fff0fff0fff0eff002910000fff0fff0fff0fff0fff00200eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .win .white (.node 0 16 none (.line 2) (.line 3) [])
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff003110000fff0fff0fff0fff0fff0fff00300f810fff0fff0fff0fff0fff0eff05ff00010f7d0f7d0f7d0f7d0f7d057d0e7d0030 24,
  .win .white (.node 63 47 none (.line 3) (.line 2) [])
    0x00300e7d057d0f7d0f7d0f7d0f7d0f7d0001057f0eff0fff0fff0fff0fff0fff0f8100300fff0fff0fff0fff0fff0fff100000310eff0fff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d 39,
  .win .black (.node 58 60 none (.line 0) (.line 1) [])
    0x1f3d1f3d0040003d00010c001f0d1f0d1fbf1fbb0c010c001f951fbb1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .white (.node 59 61 none (.line 0) (.line 1) [])
    0x0f7d10000f0100010030037d037d037d0eff0031003005ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff100000310eff0fff0fff0fff0fff0fff003000300fff0fff0fff0fff0fff0fff037d057d0e7d0f7d0f7d0f7d0f7d0f7d 23,
  .win .white (.node 15 7 none (.line 3) (.line 0) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0eff00200fff0fff0fff0fff0fff003000290eff0fff0fff0fff0fff0fff0f0110000f7d0f7d0f7d0f7d0f7d0f7d 6,
  .lost .black (.line 0) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb08001fbf1fbf1fbf1fbf1f971f8f0a011fbb1fbf1fbf1fbf1fbf1f0d0c0000401f3d1f3d1f3d1f3d1f3d 5,
  .lost .black (.line 0) []
    0x1f0d0c0000401f3d1f3d1f3d1f3d1f3d1f951f8f0a011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .white (.node 48 56 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d10000f010fff0fff0fff0fff0fff0eff002900300fff0fff0fff0fff0fff00200eff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 57,
  .win .white (.node 40 48 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d10000fff0fff0fff0fff0fff0fff00300f810fff0fff0fff0fff0fff0eff05ff00300fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 15 6 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf08000c000c011fbb1fbf1fbf1fbf1fbf1f0d003d00401f3d1f3d1f3d1f3d1f3d 5,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d100003ff03ff03ff03ff03ff03ff03ff00200fff0fff0fff0fff0fff0eff05ff00300fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff100000310eff0fff0fff0fff0fff0fff003000300fff0fff0fff0fff0fff0fff03ff05fe0eff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .win .white (.node 61 62 none (.line 0) (.line 1) [])
    0x10000f010020037d037d037d037d037d05ff03ff00280eff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1f961fbf1fbf1fbf1fbb0c010c001f971fbb1fbf1fbf1fbf1f3d00400c001f0d1f0d1f0d1f0d1f0d 6,
  .win .white (.node 46 55 none (.line 4) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f8100300fff0fff0fff0fff0fff0fff03ff00200eff0fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff037d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .white (.node 56 48 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d003003ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff002910000fff0fff0fff0fff0fff00200eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .black (.node 56 57 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d0040003d0c001fbf1fbf1fbf1fbf1fbb0a011f8f1f951fbf1fbf1fbf1fbf08001fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 58,
  .win .black (.node 41 48 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401fbf1fbf1fbf1fbf1fbf1fbf0c00003f1fbf1fbf1fbf1fbf1fbf1fbb08001f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1f3d1f151f3d1f3d1f3d1f3d1f3d1f0d 56,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d037d0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0eff057f03ff0fff0fff0fff0fff0fff0fff003000300fff0fff0fff0fff0fff0eff003110000fff0fff0fff0fff0fff05fe0eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 24,
  .win .black (.node 50 57 none (.line 6) (.line 0) [])
    0x1f0d1f0d1f0d1f0d1f0d1f0d003d00401fbf1fbf1fbf1fbf1fbb08000c001f951fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 10 1 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff002003ff057f0f7d0f7d0f7d0f7d0f7d00300f011000 0,
  .win .white (.node 47 55 none (.line 2) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f8103ff03ff03ff03ff03ff03ff03ff002000280eff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1f3d00400c010c010c010c001f3d1f3d 6,
  .win .white (.node 40 48 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d10000fff0fff0fff0fff0fff0fff00300f810fff0fff0fff0fff0fff0eff05ff00300fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03fe0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 49 48 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401f8f1f8f1f8f1f8f1f8f1f8f0c00003f1fbf1fbf1fbf1fbf1fbf1fbb08001f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .black (.node 9 1 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf08001fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0a010c001f971f3d1f3d1f3d1f3d1f3d0040003d1f0d 2,
  .win .black (.node 49 57 none (.line 2) (.line 0) [])
    0x1f0d1f0d1f0d1f0d1f0d1f0d003d00401fbf1fbf1fbf1fbf1fbb08000c001f951fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .lost .white (.line 0) []
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff00200fff0fff0fff0eff057f03ff00290eff0fff0fff0fff037d037d003010000f7d0f7d0f7d0f7d 4,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d037d0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0eff057f03ff0fff0fff0fff0fff0fff0fff003000300fff0fff0fff0fff0fff0eff003110000fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff05fe0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 24,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0a001f8f1f971f8f1f8f1f8f1f8f1f8f1f8f080000401f3d1f3d1f3d1f3d1f391f151f0d1f15 8,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f391f1500401f151f8f1f8f1f8f1f8f1f8f1f8f08001f8f1fbf1fbf1fbf1fbf1fbb0a001f8f1f951fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 57,
  .lost .black (.line 0) []
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f970c001f971f8f1f8f1f8f1f8f1f8f1f8f080000401f3d1f3d1f3d1f3d1f391f151f0d1f15 8,
  .win .white (.node 13 4 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff0fff0fff05ff0eff0fff0eff05ff0fff0fff0fff0eff0020003000310eff0fff0fff037d037d037d0f0110000f7d0f7d0f7d 3,
  .win .black (.node 49 48 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401fbf1fbf1fbf1fbf1fbf08000c00003f1fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1f3d1f151f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .white (.node 14 6 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0eff00200eff05ff0fff0fff0fff0fff057f0030057f0eff0fff0fff0fff0fff10000f01037d037d037d037d037d037d 7,
  .win .white (.node 53 62 none (.line 4) (.line 1) [])
    0x10000f01037d037d037d037d037d037d05ff03ff00200eff0fff0fff0fff0fff0eff03ff0eff00280fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .black (.line 2) []
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf1fbf1fbf0c0008001f8f1f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb0c010c001f971fbb1fbf1fbf1fbf1f3d00400c001f0d1f0d1f0d1f0d1f0d 6,
  .win .white (.node 10 1 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff00280eff03ff0eff0fff0fff0fff0fff0eff002003ff057f037d037d037d037d037d037d0f011000 0,
  .win .black (.node 16 8 none (.line 3) (.line 2) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbf1fbf1fbf1fbf1fbf1fbb1f9708001f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .lost .white (.line 4) []
    0x037d037d037d037d037d037d0020037d0fff0fff0fff0fff0eff05ff003110000fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .win .white (.node 20 2 none (.line 7) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff00200eff0fff0eff05ff0fff0fff0fff0eff00010030057f0eff0f7d0f7d0f7d0f7d10000f01037d037d 3,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf0c001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f1f951fbb1fbf1fbf1fbf1fbf1fbf1f0d1f391f151f3d1f3d1f3d1f3d1f3d 31,
  .lost .white (.line 3) []
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d003000300fff0fff0fff0fff0fff0fff03fe05ff0eff0fff0fff0fff0fff0fff0fff0eff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .black (.line 7) []
    0x00401f0d1f151f391f3d1f3d1f3d1f3d1f8f08000c001fbf1fbf1fbf1fbf1fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 63,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f391f1500401f151fbf1fbf1fbf1fbf1fbf0c0008001f8f1fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 57,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f391f151f0d1f151f8f1f8f1f8f1f8f1f8f1f8f080000401fbf1fbf1fbf1fbf1fbb1f950c001f951fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .black (.node 52 59 none (.line 6) (.line 0) [])
    0x1f0d1f0d1f0d1f0d003d00401f3d1f3d1fbf1fbf1fbb08000c000c011fbb1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .win .black (.node 2 5 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb0c010c001f971fbb1fbf1fbf1fbf1f3d0040003d000100010c001f0d1f0d 6,
  .win .white (.node 58 56 none (.line 1) (.line 2) [])
    0x037d037d037d037d037d003000010f010fff0fff0fff0fff0fff0eff002910000fff0fff0fff0fff0fff00200eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .win .white (.node 16 8 none (.line 3) (.line 2) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff00300fff0fff0fff0fff0fff0eff057f002003ff03ff03ff03ff03ff03ff03ff0f810f7d0f7d0f7d0f7d0f7d0e7d057d1000 0,
  .lost .white (.line 3) []
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0030003103ff03ff03ff03ff03ff03ff03ff00200eff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 61 62 none (.line 0) (.line 1) [])
    0x10000f010030037d037d037d037d037d05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff000405ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 40 49 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f391f1500401f151f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb0a001f8f08001fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 57,
  .lost .black (.line 7) []
    0x1f3d1f3d1f3d1f3d1f3d1f3900401f0d1fbf1fbf1fbf1fbf1fbf0c000c0108001fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1f3d1f151f3d1f3d1f3d1f3d1f3d1f0d 57,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff00200fff0fff0fff0eff057f03ff00290eff0fff0fff037d037d037d003010000f7d0f7d0f7d 3,
  .win .black (.node 12 5 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb0c010c0008001fbb1fbf1fbf1fbf1f3d0040003d1f0d1f0d1f0d1f0d1f0d 6,
  .lost .black (.line 0) []
    0x1f0d1f0d1f0d1f0d1f0d1f0d0c0000401fbf1fbf1fbf1fbf1fbb1f950c011f951fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .black (.node 23 14 none (.line 7) (.line 2) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf08001f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f0c001fbf1fbf1fbf1fbf1fbf1f1500401f151f391f3d1f3d1f3d1f3d 6,
  .win .white (.node 45 31 none (.line 5) (.line 3) [])
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff00200fff0fff0fff0fff0fff100000010eff0fff0fff0fff0fff0fff0f8100300fff0fff0fff0fff0fff0fff03ff05ff0eff0fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff037d0f7d0f7d057d0f7d0f7d0f7d0f7d 39,
  .lost .white (.line 3) []
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d002003ff03ff03ff03ff03ff03ff03ff03ff00290eff0fff0fff0fff0fff0fff03ff0eff00280fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 54 55 none (.line 0) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f81003003ff03ff03ff03ff03ff03ff03ff05ff00040fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff037d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .lost .white (.line 1) []
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff057f03ff00280eff0fff0fff0fff0fff1000002003ff03ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 61 54 none (.line 5) (.line 1) [])
    0x1f151f0d08001f391f3d1f3d1f3d1f3d0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f950c001f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 55,
  .win .black (.node 21 14 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f970c0008001fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f1500401f151f391f3d1f3d1f3d1f3d 6,
  .win .black (.node 38 47 none (.line 4) (.line 3) [])
    0x1f3d1f391f151f3d1f3d1f3d1f3d1f3d00400c011fbb1fbf1fbf1fbf1fbf1fbf003f0c001fbf1fbf1fbf1fbf1fbf1fbf1f8f08001fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f151f3d1f3d 55,
  .win .white (.node 28 7 none (.line 5) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0eff00010fff0fff0fff0fff0fff100000010eff0fff0fff0fff0fff0fff0f0100300f7d0f7d0f7d0f7d0f7d0f7d 15,
  .win .black (.node 9 1 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f9701001f8f1fbb1fbf1fbf1fbf1fbf1fbb1f970c001f971f0d1f0d1f0d1f0d1f0d1f0d003d0040 0,
  .win .white (.node 46 60 none (.line 6) (.line 1) [])
    0x0f7d0f7d10000f01037d037d037d037d0fff0eff0001003005ff0eff0fff0fff0fff00200eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .white (.node 18 9 none (.line 7) (.line 0) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff0fff0eff00200030057f03ff03ff03ff03ff03ff03ff0f8110000f7d0f7d0f7d0f7d0e7d057d037d057d 8,
  .win .black (.node 10 24 none (.line 6) (.line 2) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1fbf1fbf1fbf1fbf1fbf1fbf0c00003f1fbf1fbf1fbf1fbf1fbf1fbb000100401fbf1fbf1fbf1fbf1fbf08001fbb1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 16,
  .win .white (.node 40 56 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d10000f010fff0fff0fff0fff0fff0eff002900010fff0fff0fff0fff0fff00200eff00300fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 57,
  .win .white (.node 2 1 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0eff00200031057f037d037d037d037d037d00300f011000 0,
  .win .black (.node 21 14 none (.line 5) (.line 2) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a001fbf1fbf1fbf1fbf1f971f8f08001fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f1500401f151f391f3d1f3d1f3d1f3d 6,
  .win .black (.node 42 49 none (.line 6) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d00401f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb08001f8f1f951fbf1fbf1fbf1fbf0a001fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .lost .black (.line 1) []
    0x1f391f0d1f391f151f3d1f3d1f3d1f3d1f971f8f1f971fbb1fbf1fbf1fbf1fbf004008001f8f1f8f1f8f1f8f1f8f1f8f1f950c001f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 47,
  .win .white (.node 13 6 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff05ff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff00200eff0fff0fff0fff0fff10000f01003100300f7d0f7d0f7d0f7d 7,
  .win .white (.node 23 15 none (.line 3) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d057d0f7d03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff0030057f00040fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03ff03ff03ff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 46 54 none (.line 2) (.line 7) [])
    0x00401f0d1f151f391f3d1f3d1f3d1f3d1f8f003f0c001fbf1fbf1fbf1fbf1fbf1f9508001f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 63,
  .win .black (.node 45 54 none (.line 4) (.line 3) [])
    0x1f1500401f151f391f3d1f3d1f3d1f3d1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .lost .black (.line 1) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1f971f8f0a001fbb1fbf1fbf1fbf1fbf004008001f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1f391f0d1f391f151f3d1f3d1f3d1f3d 23,
  .win .white (.node 58 57 none (.line 1) (.line 0) [])
    0x037d037d037d037d037d00200f0110000fff0fff0fff0fff0eff002903ff05ff0fff0fff0fff0fff00280eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .lost .white (.line 3) []
    0x0f7d0e7d057d1000057d0e7d0f7d0f7d03ff03ff03ff002000300fff0fff0fff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 60,
  .win .black (.node 16 8 none (.line 3) (.line 6) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f9708001fbf1fbf1fbf1fbf1fbf0c000c01003f1f3d1f3d1f3d1f3d1f3d1f3900401f0d 1,
  .win .white (.node 47 55 none (.line 2) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f81003100300fff0fff0fff0fff0fff002005ff0eff0fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff037d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .white (.node 50 57 none (.line 6) (.line 0) [])
    0x037d037d037d037d037d037d0f0110000fff0fff0fff0fff0eff0020003105ff0fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 61 47 none (.line 5) (.line 3) [])
    0x1f3d1f3908001f3d1f3d1f3d1f3d1f3d004000011fbb1fbf1fbf1fbf1fbf1fbf003f0c001fbf1fbf1fbf1fbf1fbf1fbf1f8f1f951fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f151f3d1f3d 55,
  .win .white (.node 2 1 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff00200eff0fff0fff0fff0fff0eff057f0031057f037d037d037d037d037d00300f011000 0,
  .win .white (.node 55 63 none (.line 2) (.line 0) [])
    0x0f0110000f7d0f7d0f7d0f7d0f7d0f7d003000290eff0fff0fff0fff0fff0fff03fe0eff00200fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .lost .white (.line 1) []
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff057f03ff00280eff0fff0fff0fff0fff1000002003ff03ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0f7d037d0f7d0f7d057d0f7d0f7d0f7d 31,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d057d0e7d037d0e7d0fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff03ff03ff03ff002010000fff0fff0fff0fff0eff05ff003005ff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .lost .black (.line 2) []
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f08001f8f1f3d1f3d1f3d1f3d1f391f1500400a00 1,
  .win .white (.node 57 48 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d0020037d0fff0fff0fff0fff0fff0fff00300f810fff0fff0fff0fff0fff0eff003110000fff0fff0fff0fff0fff05fe0eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .white (.node 58 40 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d00200e7d037d0fff0fff0fff0fff0fff0eff000103ff0fff0fff0fff0fff0fff0fff00300f810fff0fff0fff0fff0fff0eff003110000fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d 32,
  .win .black (.node 50 57 none (.line 6) (.line 0) [])
    0x1f0d1f0d1f0d1f0d1f0d1f0d003d00401fbf1fbf1fbf1fbf1fbb08000c011f951fbf1fbf1fbf1fbf1f971fbb0c001fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .black (.node 46 54 none (.line 2) (.line 7) [])
    0x00401f0d1f151f391f3d1f3d1f3d1f3d1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f9508001f951fbb1fbf1fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 63,
  .lost .black (.line 1) [(3691, (.node 56 57 none (.line 0) (.line 1) [])), (3691, (.node 56 57 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d00400c0108001fbf1fbf1fbf1fbf1fbb0c010c001f851fbf1fbf1fbf1fbf1fbf1fbb1fbb1f8b1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 58,
  .lost .black (.line 1) [(3677, (.node 56 57 none (.line 0) (.line 1) [])), (3677, (.node 56 57 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d00400c0108001fbf1fbf1fbf1fbf1fbb0c010c001f851fbf1fbf1fbf1fbf1f971fbb1fbb1f8b1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 58,
  .lost .black (.line 1) [(3670, (.node 56 57 none (.line 0) (.line 1) [])), (3670, (.node 56 57 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d00400c0108001fbf1fbf1fbf1fbf1fbb0c010c001f851fbf1fbf1fbf1fbf1f971fbb1fbb1f8b1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f971fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 58,
  .lost .black (.line 1) [(3696, (.node 56 57 none (.line 0) (.line 1) [])), (24176, (.node 56 57 none (.line 0) (.line 1) [])), (20080, (.node 56 57 none (.line 0) (.line 1) [])), (15984, (.node 56 57 none (.line 0) (.line 1) [])), (11888, (.node 56 57 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d00400c0108001fbf1fbf1fbf1fbf1fbb0c010c001f8f1fbf1fbf1fbf1fbf1f971fbb1fbb1f8b1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 58,
  .lost .black (.line 1) [(3684, (.node 56 57 none (.line 0) (.line 1) [])), (3684, (.node 56 57 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d00400c0108001fbf1fbf1fbf1fbf1fbb0c010c001f851fbf1fbf1fbf1fbf1f971fbb1fbb1f8b1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 58,
  .win .black (.node 18 25 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf1fbf1fbf0c00003f00401fbf1fbf1fbf1fbf1fbb08001f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d 24,
  .lost .white (.line 3) []
    0x0f7d0e7d057d1000057d0e7d0f7d0f7d03ff03ff03ff002003ff03ff03ff03ff0fff0eff002803ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 60,
  .win .black (.node 25 24 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c0100401f8f1f8f1f8f1f8f1f8f1f8f0c00003f1fbf1fbf1fbf1fbf1fbf1fbb08001f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 32,
  .win .black (.node 51 59 none (.line 2) (.line 0) [])
    0x1f0d1f0d1f0d1f0d003d00401f3d1f3d1fbf1fbf1fbb08000c000c011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 58,
  .win .black (.node 22 23 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf00400c011fbb1fbf1fbf1fbf1fbf1fbf003f0c001f8f1f8f1f8f1f8f1f8f1f8f1f8f08001fbb1fbf1fbf1fbf1fbf1fbf1f0d1f391f3d1f3d1f3d1f3d1f3d1f3d 31,
  .win .black (.node 33 32 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c0100401f8f1f8f1f8f1f8f1f8f1f8f0c00003f1fbf1fbf1fbf1fbf1fbf1fbb08001f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 40,
  .win .white (.node 46 53 none (.line 6) (.line 3) [])
    0x0e7d057d1000057d0e7d0f7d0f7d0f7d03ff03ff0f8100300fff0fff0fff0fff0eff002003ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 61,
  .win .white (.node 19 1 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff00200eff0fff0eff0fff0fff0fff0fff0eff00010030057f037d037d037d037d037d037d0f011000 0,
  .win .white (.node 29 15 none (.line 5) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d057d0f7d03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0eff00200fff0fff0fff0fff0fff03ff00010eff0fff0fff0fff0fff0fff0f8100300fff0fff0fff0fff0fff0fff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 23 15 none (.line 3) (.line 4) [])
    0x037d0f7d0f7d0f7d0f7d0f7d057d0f7d03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff0020057f0eff0fff0fff0fff0fff0fff0f81003100300fff0fff0fff0fff0fff037d10000e7d0f7d0f7d0f7d0f7d0f7d 6,
  .win .white (.node 5 6 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0eff0fff0fff0fff0fff0fff057f03fe00280eff0fff0fff0fff0fff10000f010020037d037d037d037d037d 7,
  .win .black (.node 20 6 none (.line 5) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb08001fbf1fbf1fbf1fbf1f971f8f00011fbb1fbf1fbf1fbf1fbf0040003d0c001f3d1f3d1f3d1f3d1f3d 7,
  .lost .black (.line 2) []
    0x1f0d1f3d1f3d1f3d1f151f3d1f3d1f3d1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf0c001f8f1f8f1f8f1f8f1f8f1f8f1f8f00400a011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 23,
  .win .white (.node 20 6 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff05ff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff00200fff0fff0fff0fff057f03ff00010eff0fff0fff0fff0fff10000f0100300f7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 44 53 none (.line 4) (.line 3) [])
    0x0e7d057d1000057d0e7d0f7d0f7d0f7d03ff03ff0f8100300fff0fff0fff0fff0eff05ff03ff00200eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 40 48 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb0a0108001fbf1fbf1fbf1fbf1fbf0a001fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .black (.node 14 6 (some .queen) .push (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf004000801f971fbb1fbf1fbf1fbf1fbf1f0d00011f0d1f0d1f0d1f0d1f0d1f0d 15,
  .lost .black (.line 1) [(3688, (.node 56 57 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d00400c0108001fbf1fbf1fbf1fbf1fbb0c010c001f851fbf1fbf1fbf1fbf1f971fbb1fbb1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 58,
  .win .white (.node 30 31 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff00200fff0fff0fff0fff0fff100000290eff0fff0fff0fff0fff0fff0f81003003ff03ff03ff03ff03ff03ff03ff05ff0eff0fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff037d0f7d0f7d057d0f7d0f7d0f7d0f7d 39,
  .lost .black (.line 1) [(3690, (.node 56 57 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d00400c0108001fbf1fbf1fbf1fbf1fbb0c010c001f851fbf1fbf1fbf1fbf1f971fbf1fbb1f8b1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 58,
  .win .white (.node 53 55 none (.line 0) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f810001002003ff03ff03ff03ff03ff03ff00280eff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 18 10 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f9708001f971fbb1fbf1fbf1fbf1fbf0c00003f1f8f1f8f1f3d1f3d1f3d1f391f1500401f151f39 2,
  .win .white (.node 46 62 none (.line 2) (.line 1) [])
    0x10000f01037d037d037d037d037d037d05ff000100280eff0fff0fff0fff0fff0eff00200eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 10 17 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0a001f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb08001f8f1f951f3d1f3d1f3d1f3d1f151f391f0d1f39 16,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf08001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a0100401f8f1f8f1f8f1f8f1f8f1f8f1f8f0c001fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1f3d1f3d1f3d1f151f3d1f3d1f3d1f0d 40]

theorem lib17_ok : lib17.all Entry.ok = true := by decide +kernel

end Chess.Box
