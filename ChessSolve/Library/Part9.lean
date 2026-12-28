import ChessSolve.BoxLost

set_option maxRecDepth 100000

namespace Chess.Box

def lib9 : List Entry := [
  .win .black (.node 51 33 none (.line 7) (.line 5) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf08001fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0001080100401fbf1fbf1fbf1fbf1fbf0800003f1f8f1fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d 40,
  .win .white (.node 22 6 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0eff00300eff05ff0fff0fff0fff0fff05000001057f0eff0fff0fff0fff0fff10000f01037d037d037d037d037d037d 7,
  .win .white (.node 42 14 none (.line 5) (.line 2) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d057d0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff00200fff0fff0fff03ff0fff0fff00010fff0fff0fff0eff03ff0eff00010fff0fff0fff0fff002803ff00010eff0fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .win .black (.node 50 54 none (.line 0) (.line 3) [])
    0x1f1500401f151f391f3d1f3d1f3d1f3d1f8f003f00010001000108001f8f1f8f0a001f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .win .white (.node 39 55 none (.line 2) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f8103ff03fe0fff0fff0fff0fff0fff000105ff0eff0fff0fff0fff0fff0fff00200eff05ff0fff0fff0fff0fff0fff00310fff0fff05ff0fff0fff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00300fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .white (.node 5 4 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f0031100000290fff0fff037d037d00200f010031003100200f7d 11,
  .win .black (.node 9 8 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a0108001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c00003f1f3d1f3d1f3d1f3d1f3d1f3d1f3d0040 0,
  .win .white (.node 6 38 none (.line 2) (.line 1) [])
    0x0f7d037d0f7d0f7d057d0f7d0f7d0f7d0eff03ff0eff05ff0fff0fff0fff0fff002803ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff000105ff0eff0fff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff0fff00010fff0fff05ff0fff0fff0fff0f7d00200f7d0f7d0f7d057d0f7d0f7d 39,
  .win .black (.node 39 7 none (.line 3) (.line 0) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbb0a001fbf1fbf1fbf1fbf1fbf00010a01003a1fbf1fbf1fbf1fbf1fbf003d00401f3d1f3d1f3d1f3d1f3d1f3d 6,
  .win .black (.node 62 46 none (.line 3) (.line 1) [])
    0x1f3908001f391f151f3d1f3d1f3d1f3d1f9700011f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f0a011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .lost .black (.line 3) [(4031, (.node 55 63 none (.line 2) (.line 0) []))]
    0x00401f3d1f3d1f3d1f3d1f3d1f3d1f3d0c0008010c010c010c001fbf1fbf1fbf1f8f1fbb0a001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003a1fbf1fbf1fbf1fbf1fbf1fbf00400a001fbb1fbf1fbf1fbf1fbf1fbf08001f8f1f8f1f8f1f8e1fbf1fbf1fbf1f8f1f951fbb1fbf1fbf1fbf1fbf1fbf1f0d1f391f151f3d1f3d1f3d1f3d1f3d 31,
  .win .white (.node 22 13 none (.line 7) (.line 2) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05ff000403ff0eff05fe0fff0fff0fff0eff002003ff057f0eff0fff0fff0fff03ff03ff0f8103ff03ff03ff03ff03ff0e7d057d1000057d0e7d0f7d0f7d0f7d 5,
  .win .white (.node 23 29 none .knight (.knight 29) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff10000f800fff0fff0fff0fff0fff0fff00310f800f810fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d037d0fff0fff0fff0fff00200031003100300fff0fff0fff0fff0fff0029058010000fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d10000fff0fff0fff0fff000403ff03ff00300fff0fff0fff0fff0fff0eff002903ff0fff0fff0fff0fff0fff00280eff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 56,
  .win .black (.node 45 40 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f391f0d1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1f8f1f8f0c000001000100010001003f1fbf1fbf1fbf1fbf1fbf1fbb0a0100401fbf1fbf1fbf1fbf1fbf08001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 32,
  .lost .black (.line 0) []
    0x1f0d1f3d1f3d1f3d1f151f3d1f3d1f3d1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf080000401fbf0a001fbf1fbf1fbf1fbf1f8f0a001fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 30,
  .lost .white (.line 0) []
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05ff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff04ff02ff0eff0eff05ff0fff0fff0fff047f017f017e00310031003100300fff037d0030003110000f7d0f7d0f7d0f7d 4,
  .lost .white (.line 1) []
    0x0f7d057d0f7d0f7d0f7d0f7d037d0f7d0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f0fff0fff0fff0fff00311000002003ff0fff0fff0fff0fff0031002903ff05ff0f7d0f7d0f7d0f7d00200e7d037d0e7d 18,
  .win .black (.node 2 17 none .knight (.knight 17) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003f1fbf1fbf1fbf1fbf1fbf0c000c010c011fbf1f3d1f3d1f3d1f3d0c0001000c010040 0,
  .win .black (.node 30 31 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f151f151f3d1f3d1f3d1fbf1fbb1f971f971fbf1fbf1fbf1fbf00400c011f931fbf1fbf1fbf1fbf1fbf0c010c011f8b1f8f1f8f1f8f1f8f1f8f003f0c001f8a1fbf1fbf1fbf1fbf1fbf1f8f0c001f931fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1f971fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f151f3d1f3d1f3d 47,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d100000310030037d0fff0fff0fff0eff00310031003100300fff0fff0fff05ff04ff02ff02ff04ff0fff0fff05ff05ff0fff03ff03fe0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 59,
  .lost .white (.line 3) [(3704, (.node 48 56 none (.line 2) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d10000fff0fff0fff0fff0fff0eff002900300fff0fff0fff0fff0fff0029002803fe0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 30 31 none (.line 0) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f151f3d1f3d1f3d1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf003f0c001f8f1f8f1f8f1f8f1f8f1f8f00400a011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a001fbf1fbf1fbf1fbf1fbf0a001f3d1f3d1f3d1f3d1f3d1f3d1f3d 23,
  .win .black (.node 46 39 none (.line 5) (.line 2) [])
    0x1f0d1f3d1f3d1f151f3d1f3d1f3d1f3d1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f08001fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f00400a011fbb1fbf1fbf1fbf1fbf1fbf1fbf003a0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 31,
  .lost .black (.line 3) []
    0x1f3d00381f151f3d1f3d1f3d1f3d1f3d00401f971fbb1fbf1fbf1fbf1fbf1fbf0c000c0108001fbf1fbf1fbf1fbf1fbf1f8f1f951fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f151f3d1f3d 55,
  .win .white (.node 17 10 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0eff0fff0eff05ff0fff0fff0fff0eff057f03fe00200eff0fff0fff0fff003000310f8103ff03ff0f7d0f7d0f7d0e7d057d1000057d0e7d 2,
  .win .white (.node 5 1 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0eff00300eff0fff0fff0fff0fff0eff057f00311000037d037d00200001000100010f01037d 8,
  .win .black (.node 12 9 none (.line 1) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c001fbb1fbf1fbf1fbf1fbf1fbb1f960c011f971f8f1f8f1f8f080000010001003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d0040 0,
  .win .black (.node 33 1 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbb00011fbb1fbf1fbf1fbf1fbf1fbb0a0000011f971f3d1f3d1f3d1f3d1f0c1f0d003d0040 0,
  .win .black (.node 17 10 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f08001fbb0c000c010c010c010c01003f1f8f1f8f1f3d1f3d1f3d1f391f1500401f151f39 2,
  .lost .black (.line 0) []
    0x1f0d1f0d0c0000401f3d1f3d1f3d1f3d1fbb1f951f8f0a011fbb0c001fbf1fbf1f971fbb1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 60,
  .win .white (.node 37 38 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0eff0fff0eff05ff0fff0fff0fff0fff057f03fe057f0eff0fff0fff0fff0fff10000f81002003ff03ff03ff03ff03ff05ff003005ff0eff0fff0fff0fff0fff0eff0fff0eff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .win .black (.node 32 56 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d0040003d1fbf1fbf1fbf1fbf1fbf003a0a0100011fbf1fbf1fbf1fbf1fbf0a011fbb00011fbf1fbf1fbf1fbf0a001fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 57,
  .lost .black (.line 1) [(148, (.node 1 2 none (.line 0) (.line 1) [])), (148, (.node 1 2 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1f971f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971f971fbf1f8e1fbf1f8f1fbf1fbf1fbf1f971fbb1f8b1fbb1f8b1f931fbf1fbf1fbb0c010c010c001f831f931f3d1f3d1f3d00400c010c010c001f0d 4,
  .win .white (.node 19 1 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff0fff0fff00200eff03ff0eff0fff0fff0fff0fff0004000103ff057f037d037d037d037d037d037d0f011000 0,
  .lost .white (.knight 18) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0f800f800fff0f7d0f7d0f7d00300031003110000f7d 1,
  .win .black (.node 54 55 none (.line 0) (.line 2) [])
    0x1f0d1f1501001f3d1f3d1f3d1f3d1f3d003f0c001f8f1f8f1f8f1f8f1f8f1f8f00401f941fbb1fbf1fbf1fbf1fbf1fbf1fbf003a1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .win .black (.node 49 57 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d0100003d00401fbf1fbf1fbf1fbf1fbb1f950c001f951fbf1fbf1fbf1fbf1f971fbb0c011fbb1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .lost .black (.line 2) []
    0x0c001f051f091f0d1f0d1f0d1f0d1f0d0c011f851f8b1f8f1f8f1f8f1f8f1f8f00401f9110001fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 47,
  .win .white (.node 5 7 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff1000002800200fff0fff0fff0fff0fff0f0100010030037d037d037d037d037d 15,
  .win .black (.node 20 6 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1f971fbf1fbf1fbf1fbb0c011fbb08001fbf1fbf1fbf1fbf1f970c0100011fbb1fbf1fbf1fbf1fbf0040003d1f0d1f0d1f0d1f0d1f0d1f0d 7,
  .win .black (.node 13 15 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a001fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf003f00010c001f8f1f8f1f8f1f8f1f8f1f0d1f151f391f3d1f3d1f3d1f3d1f3d 23,
  .win .black (.node 50 49 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d003c00401f3d1fbf1fbf1fbf1fbf1fbf0c00003f0c001fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .lost .black (.knight 44) []
    0x1f3d1f3d00400c010c010c001f3d1f3d1fbf1fbf003e003e1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .white (.node 12 9 none (.line 1) (.line 2) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff03fe0eff0fff0fff0fff0fff0eff057f03ff057f0fff0fff00300020000100010f8103ff0f7d0f7d0f7d0f7d0e7d057d1000057d 1,
  .win .white (.node 5 14 none (.line 4) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff05fe0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f8100310031003100300fff0fff057d037d00200e7d0f7d0f7d0f7d0f7d 15,
  .win .white (.node 43 61 none (.line 4) (.line 0) [])
    0x037d037d0f0110000f7d0f7d0f7d0f7d0eff05ff003100010eff0fff0fff0fff05ff0eff0031002900200fff0fff0fff0fff0fff00200fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .black (.node 10 15 none (.line 0) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f151f3d1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f9701001fbf1fbf1fbf1fbf1fbf003f00010001000100010c001f8f1f8f00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .win .black (.node 19 16 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a00003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a0100401f8f1f8f1f8f1f8f0c0000010001003f1fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1f3d1f3d1f3d1f3d1f3d1f151f391f0d 24,
  .lost .black (.line 2) []
    0x1f0d1f0d1f0d1f0d1f0d08001f0d1f0d1fbf1fbf1fbf1fbb1f9500400a001fbb1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1f971fbf1fbf0a001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 50,
  .win .black (.node 44 23 none (.line 5) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbb00011fbf1fbf1fbf1fbf1fbf004000011fbb1fbf1fbf1fbf1fbf1fbf003f0c011f8f1f8f1f8f1f8f1f8f1f8f1f8f08001fbb1fbf1fbf1fbf1fbf1fbf1f0d1f391f3d1f3d1f3d1f3d1f3d1f3d 31,
  .win .black (.node 54 55 none (.line 0) (.line 2) [])
    0x1f0d1f1501001f3d1f3d1f3d1f3d1f3d003f0c001f8f1f8f1f8f1f8f1f8f1f8f00401f951fbb1fbf1fbf1fbf1fbf1fbf1fbf003a1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .win .white (.node 52 55 none (.line 0) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f81000100010020003100300fff0fff03ff05ff0eff0fff0fff0fff0fff0fff03fe0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .white (.node 3 10 none (.line 6) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff0fff0eff057f0020057f0eff0fff0fff0fff0fff03fe0f81002103ff0f7d0f7d0f7d0e7d0020037d10000e7d 1,
  .win .white (.node 51 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d10000fff0fff003000310020000100010f810fff0fff0fff0fff0fff0eff05ff03ff0fff0fff0fff0fff0fff05fe0eff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 56,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d100000200fff0fff0fff0fff0fff0e8005ff00310fff0fff0fff0fff0fff05ff0eff00310fff0fff0fff0fff05ff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .win .white (.node 63 55 none (.line 3) (.line 2) [])
    0x0030057d00040f7d0f7d0f7d0f7d0f7d0f8103ff03ff03ff03ff03ff03ff03ff100005ff0eff0fff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff00280fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 47,
  .lost .white (.line 0) []
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff003000290fff0fff0fff0fff03ff0eff00210fff0fff0fff0fff0fff03ff00290eff0fff0fff0fff0fff0fff003010000f7d0f7d0f7d0f7d0f7d0f7d 6,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff100000300fff0fff0fff0fff0fff0fff0f8000290fff0fff0fff0fff0fff0fff0f7d0f7d00280f7d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 20 11 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb08001f8f1f971fbb1fbf1fbf1f8e1f8f1f8f003f1f8f1f8f1f8f1f3d1f3d1f391f1500401f1501001f3d 3,
  .win .black (.node 43 61 none (.line 4) (.line 0) [])
    0x1f0d1f0d003d00401f3d1f3d1f3d1f3d1fbb1f950c0100011fbb1fbf1fbf1fbf1f971fbb0c010a0108001fbf1fbf1fbf1fbf1fbf08001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .white (.node 13 5 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff05ff0eff03fe0eff00290fff0fff0fff0eff057f003000290e800fff0fff0fff037d037d0f0110000f7d0f7d0f7d0f7d 4,
  .win .black (.node 12 9 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f961f8f1f971f8f1f8f1f8f080000010001003f0c001f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .win .black (.node 44 53 none (.line 4) (.line 3) [])
    0x1f391f1500401f151f391f3d1f3d1f3d1f8f1f8f003f1f8f1f8f1f8f1f8f1f8f1fbb1f951f8f08001fbb1fbf1fbf1fbf1f971fbb1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 54 50 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f391f1500401f151f391f8f0800000100010001003f0c001fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 58,
  .win .white (.node 10 17 none (.line 6) (.line 0) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff002003ff05ff0f7d0f7d0f7d0f7d057d0e7d037d0004 16,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff00040eff00281000037d037d037d037d037d037d037d0020 8,
  .lost .black (.line 7) []
    0x1f3d1f3d1f3d00400c010c010c001f3d0c000c010c010c010a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 29 53 none (.line 2) (.line 3) [])
    0x1f391f1500401f151f391f3d1f3d1f3d1f8f1f8f003f1f8f1f8f1f8f1f8f1f8f1fbb1f9500010a001fbb1fbf1fbf1fbf1f971fbb00011fbb1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .white (.node 35 49 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0004057d1000057d03ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff000103fe05ff0fff0fff0fff0fff00200eff0fff0eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .win .white (.node 5 7 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff100000280eff0fff0fff0fff0fff0fff0f0100010020037d037d037d037d037d 15,
  .lost .white (.line 2) []
    0x037d037d037d037d037d037d0020037d0fff0fff0fff0fff0eff05ff100000280fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff05ff0fff0fff00280fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 49,
  .win .black (.node 22 4 none (.line 7) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0800003a1fbf1fbb1f971fbf1fbf1fbf1fbb000100400c011fbb1fbf1fbf1f0d1f0d1f0d003d0c001f3d1f3d1f3d 12,
  .win .black (.node 8 16 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c010c001fbf1fbf1fbf1fbf1fbf1fbf0040003f1fbf1fbf1fbf1fbf0c000c011f950c001f3d1f3d1f3d1f3d1f3d1f151f391f0d 17,
  .win .black (.node 5 1 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbb1fbf1fbf1fbf1fbf1fbb1f970c0100401f0d1f0d0800000100010001003d1f0d 8,
  .win .black (.node 36 50 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f391f1500401f151f391fbf1fbf1fbf0c000c01003f1f8f1f8f1fbf1fbf1fbf1fbb00011f8f1f951fbb1fbf1fbf1fbf08001fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .win .black (.node 25 49 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f391f1500401f151fbf1fbf1fbf1fbf1fbf1f8e003f1f8f1fbf1fbf1fbf1fbf1fbb0a0100011f951fbf1fbf1fbf1fbf0a001fbb00011fbb1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 57,
  .win .white (.node 56 49 none (.line 5) (.line 6) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d002003ff03ff03ff03ff03ff00310f8103ff0fff0fff0fff0fff0e801000003105ff0fff0fff0fff0fff0fff0eff00300eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 42,
  .win .black (.node 2 9 none (.line 6) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c00003f003e1f3d1f3d1f3d1f3d0c000a000c010040 0,
  .win .white (.node 17 16 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff0eff003003fe0fff0fff0fff0fff0fff003000300f810fff0fff0fff0fff0fff0eff003110000f7d0f7d0f7d0f7d0f7d057d0e7d0f7d 8,
  .win .black (.node 58 56 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d08000c000001003d1fbf1fbf1fbf1fbf1fbf0a011f9500401fbf1fbf1fbf1fbf1fbf0a001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .black (.node 49 48 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f111f111f0d1fbf1fbf1fbf1fbf1fbf0a000c00003f1fbf1fbf1fbf1fbf1fbf1fbb1fbf0c011fbf1fbf1fbf1fbf1fbf08001fbf00401fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 32,
  .win .white (.node 43 22 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff00200fff0fff0fff0eff03ff0eff00010fff0fff0fff0fff057f03ff00010eff0fff0fff0fff0fff10000f8103fe0fff0fff0fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 23,
  .win .white (.node 39 60 none (.line 6) (.line 0) [])
    0x037d037d037d0f0110000f7d0f7d0f7d0fff0eff000103ff00290eff0fff0fff0fff00010eff03ff0eff00200fff0fff00200fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 59,
  .win .white (.node 34 33 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d057d0f7d0f7d00200f7d0fff0fff0fff0fff05ff0eff00310eff0fff0fff0fff0fff0eff057f0031100003ff03ff03ff03ff03ff00200f8103ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 40,
  .win .white (.node 63 62 none (.line 1) (.line 4) [])
    0x00200f01003100300f7d0f7d0f7d0f7d05ff003110000eff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 53,
  .lost .white (.line 5) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff00300eff0fff0fff0fff0fff0eff057e003110000fff0fff0fff0fff03fe03ff002003ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 32,
  .win .black (.node 33 32 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d0c001f3d1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbb0a0000401f8f1f8f1f8f1f8f1f8f1f8f0c00003f1fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1f3d1f3d1f3d1f151f3d1f3d1f3d1f0d 40,
  .win .black (.node 62 63 none (.line 0) (.line 2) [])
    0x003d0c001f0d1f0d1f0c1f3d1f3d1f3d00400a010a001fbf1fbf1fbf1fbf1fbf1fbf1fbb0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .white (.node 23 31 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0eff0fff0fff0fff0fff0fff0fff10000fff00200fff0fff0fff0fff0fff0031017f02ff03fe0fff0fff0fff0fff0f8101ff02ff03ff03ff03ff03ff03ff003004ff04ff0fff0fff0fff0fff0fff03ff0eff05ff05ff0fff0fff0fff0fff037d0f7d0f7d057d057d0f7d0f7d0f7d 47,
  .lost .white (.line 0) [(3128, (.node 58 49 none (.line 7) (.line 0) [])), (3690, (.node 58 49 none (.line 7) (.line 5) [])), (3699, (.node 58 49 none (.line 7) (.line 5) [])), (3688, (.node 58 49 none (.line 7) (.line 5) [])), (3698, (.node 58 49 none (.line 7) (.line 5) [])), (3691, (.node 58 49 none (.line 7) (.line 5) [])), (3684, (.node 58 49 none (.line 7) (.line 5) [])), (3677, (.node 58 49 none (.line 7) (.line 5) [])), (3670, (.node 58 49 none (.line 7) (.line 5) [])), (3663, (.node 58 49 none (.line 7) (.line 5) [])), (3696, (.node 58 49 none (.line 7) (.line 5) []))]
    0x037d037d037d037d027d00200031100003ff03ff03ff02ff01ff03ff018102ff0fff0fff0fff05ff06ff01ff003005ff0fff0fff05ff07ff05ff02ff0fff0eff0fff05ff07ff05ff0fff03ff0fff0fff05ff07ff05ff0fff0fff03ff0fff0fff07ff05ff0fff0fff0fff03ff0fff0fff057d0f7d0f7d0f7d0f7d037d0f7d0f7d 56,
  .win .black (.node 49 17 none (.line 3) (.line 0) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1f971fbf1fbf1fbf08001fbf1fbf1fbf1fbf1f971fbf1fbf00011fbf1fbf1fbf1fbf1fbf1f971fbb00011fbb1fbf1fbf1fbf1fbf1fbb1f9700011f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f950c001f951f3d1f3d1f3d1f3d1f151f391f3d1f39 16,
  .lost .black (.line 1) []
    0x1f391f0d1f391f3d1f3d1f3d1f3d1f3d1f970c010c001fbb1fbf1fbf1fbf1fbf00400c001f8f1f8f1f8f1f8f1f8f1f8f1f950c001f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 47,
  .win .white (.node 2 0 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300eff0fff0fff0fff0fff0fff0fff0eff057f10000f7d0f7d0f7d00300031002000010f01 8,
  .win .black (.node 10 17 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1f961fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f0a001fbf1fbf1fbf1fbf1fbf1f8e003f00401fbf1fbf1fbf1fbf1fbb08001f8f1f951f3d1f3d1f3d1f3d1f151f391f0d1f39 16,
  .win .white (.node 7 5 none (.line 1) (.line 0) [])
    0x0f7d0f7d037d037d0f7d0f7d0f7d0f7d0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff05ff0fff0fff03ff03ff0fff0fff05ff05ff05ff0fff03ff03ff0fff05ff05ff0fff05ff04ff02ff02ff04ff05ff0fff0fff0eff047f017f017f0031003100300fff003000010f01003110000f7d0f7d0f7d 3,
  .win .white (.node 51 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d100003ff03ff03ff03ff0020000100010f810fff0fff0fff0fff0fff0eff002903ff0fff0fff0fff0fff0fff00290eff03ff0fff0fff0fff0fff00290fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 56,
  .win .black (.node 56 57 none (.line 0) (.line 6) [])
    0x1f3d1f3d1f3d1f3d0c000c01003d08001fbf1fbf1fbf1fbf1fbb00400c011f951fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 50,
  .win .white (.node 51 54 none (.line 0) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f8100010001002003ff03ff03ff05ff03ff05ff00040fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 63,
  .win .white (.node 19 10 none (.line 7) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff0fff0eff00200020057f0eff0fff0fff0fff0fff03fe0f81002103ff0f7d0f7d0f7d0e7d057d037d10000e7d 1,
  .win .white (.node 43 22 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff00200fff0fff0fff0eff03ff0eff00010fff0fff0fff0fff057f03ff00010eff0fff0fff0fff0fff10000f8103fe0fff0fff0fff0fff0fff05ff03ff00280eff0fff0fff0fff0fff0e7d037d0e7d0f7d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 54 38 none (.line 3) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbb08001fbb1fbf1fbf1fbf1fbf1fbf1f9700011f961fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f00400c011f951fbb1fbf1fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 31,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff00290eff0fff0fff0fff0fff0fff0fff000200291000037d037d037d037d037d037d037d0030 8,
  .win .black (.node 15 14 none (.line 1) (.line 4) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb08001fbf1fbf1fbf1fbf1f971f8f0a010c011fbf1fbf1fbf1fbf0800003f1f8f0c011f8f1f8f1f8f1f8f1f151f0d00401f391f3d1f3d1f3d1f3d 5,
  .win .black (.node 53 39 none (.line 5) (.line 2) [])
    0x1f0d1f3d1f3d1f151f3d1f3d1f3d1f3d1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f00011fbb1fbf1fbf1fbf1fbf1fbf003f0c001fbb1fbf1fbf1fbf1fbf1fbf0c010c011f8b1f8f1f8f1f8f1f8f1f8f00400c011f931fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971f971fbf1fbf1fbf1fbf1f3d1f3d1f3d1f151f151f3d1f3d1f3d 23,
  .win .black (.node 13 31 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003a1fbf1fbf1fbf1fbf1fbf1fbf00400a001fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f00011fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f151f3d1f3d1f3d1f3d 39,
  .win .black (.node 17 10 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f080001001f8f1f8f1f8f1f8f1f8f003f1f8f1f8f1f3d1f3d1f3d1f391f1500401f151f39 2,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d0c000c0100401fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a010a001fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .lost .white (.line 2) []
    0x037d037d037d037d037d037d037d00300fff0fff0fff0fff0fff0eff002910000fff0fff0fff0fff0fff00290e800fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d100000200fff0fff0fff0fff0fff0eff05ff00310fff0fff0fff0fff0fff05ff0eff00300fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .win .black (.node 44 62 none (.line 4) (.line 1) [])
    0x0040003d1f0c1f3d1f3d1f3d1f3d1f3d1f951f8f00011fbb1fbf1fbf1fbf1fbf01001f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .black (.line 2) [(1477, (.node 31 23 none (.line 3) (.line 2) [])), (1477, (.node 31 23 none (.line 3) (.line 2) []))]
    0x1f0d1f3d1f3d1f3d1f151f3d1f151f3d1f8f1fbf1fbf1f971fbf1f971fbf1fbf1f8f1fbb1f971fbf1f971fbf1fbf1fbf1f8f1f931fbb1f971fbf1fbf1fbf1fbf0c000c001f931fbf1fbf1fbf1fbf1fbf0c010c011f8b1f8f1f8f1f8f1f8f1f8f0c010c011f831f8f1f8f1f8f1f8f1f8f00401f111f391f151f3d1f3d1f3d1f3d 7,
  .win .white (.node 45 54 none (.line 4) (.line 3) [])
    0x057d1000057d0e7d0f7d0f7d0f7d0f7d03ff0f8103ff03ff03ff03ff03ff03ff05ff03ff00200eff0fff0fff0fff0fff0eff03fe0eff00290fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00280fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .white (.node 13 8 none (.line 1) (.line 2) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d037d0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0004057f03ff03ff03ff003000010001000100010f810f7d0f7d0f7d0f7d0f7d0e7d057d1000 0,
  .win .black (.node 41 59 none (.line 4) (.line 0) [])
    0x1f0d1f0d1f0d1f0d003d00401f3d1f3d1fbf1fbf1fbb08000c0100011fbb1fbf1fbf1fbf1fbf1fbb1f8e1fbb08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .lost .white (.line 6) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0eff057e0020057f0eff0fff03ff03ff03ff0021002003ff03ff03ff0f7d0f7d0e7d1000037d057d0e7d0f7d 4,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1f971fbb0c011fbb1fbf1fbf1fbf0c000c011f970c011f971f3d1f3d1f3d1f3d1f3d00400c001f0d 2,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d100000300fff0fff0fff0fff0fff0eff05ff00310fff0fff0fff0fff0fff05ff0eff00200fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .lost .white (.line 3) [(3704, (.node 48 56 none (.line 2) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d10000fff0fff0fff0fff0fff0eff002900300fff0fff0fff0fff0fff0029002803ff0fff0fff0fff0fff00280fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 19 5 none (.line 5) (.line 0) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb08001fbf1fbf1fbf1fbb0a001f8f0001003a1fbf1fbf1fbf1f0d1f0d003d00401f3d1f3d1f3d1f3d 4,
  .win .black (.node 16 8 none (.line 3) (.line 2) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f9701001f8f1fbf1fbf1fbf1fbf1fbf1fbb1f970c001fbf1fbf1fbf1fbf1fbf0a001f8f003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .white (.node 36 46 none .knight (.knight 46) [])
    0x1000037d0e7d0f7d0f7d0f7d0f7d0f7d057f003100200eff0fff0fff0fff0fff03ff0f8103fe0fff0fff0fff0fff0fff05ff03ff05ff00040fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0f7d037d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .white (.node 5 1 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff0fff0eff057f00311000037d037d00200001000100010f01037d 8,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f9701001f8f1fbb1f971fbf1fbf1fbf003a1f971f8f1f971fbb1f3d1f3d1f3d1f3d004008001f0d1f0d 3,
  .lost .black (.line 5) []
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f0c001fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c0100401fbb1fbf1fbf1fbf1fbf1fbf08000c010c001f3d1f3d1f3d1f3d1f3d 14,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f961fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf1fbf1fbf1f8e080000401f3d1f3d1f3d1f3d01001f151f0d1f15 8,
  .win .white (.node 6 15 none (.line 4) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff1000057f0eff0fff0fff0fff0fff0fff0f8100300fff0fff0fff0fff0fff0fff037d00200e7d0f7d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 35 14 none (.line 5) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf08001fbf1fbf1fbf01001f8f1fbb00011fbf1fbf1fbf1fbf1f971f8f00011fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f00401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .win .black (.node 24 51 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f391f1500401f151f391f3d1f8f1f8f1f8f1f8f003f0c001fbf1fbf1fbf1fbf1fbb1f951f8f00011fbb1fbf1fbf1fbf1f971fbb1f8e1fbb00011fbf1fbf1f971fbf1fbf1fbf1fbf1fbf08001f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .win .black (.node 49 48 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f151f0d1f8f1f8f1f8f1f8f1f8f1f8f0c00003f1fbf1fbf1fbf1fbf1fbf1fbb0a0100401fbf1fbf1fbf1fbf0c0008011fbb1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 40,
  .lost .black (.line 0) [(1032, (.node 9 8 none (.line 1) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb08011fbf1f8f1f8f1f8f1f8f1f8f1f8f0c0000401f3d1f3d1f3d1f3d1f3d1f390c001f0d 8,
  .win .white (.node 10 14 none (.line 0) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0eff0fff0fff0fff0fff0fff057f03fe00280eff0fff0fff0fff0fff03ff0f81000100010001002003ff03ff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .win .white (.node 8 1 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff0fff0eff057f003000200f7d0f7d0f7d0f7d0f7d10000f01037d 2,
  .win .black (.node 14 54 none (.line 2) (.line 7) [])
    0x00401f0d1f151f391f3d1f3d1f3d1f3d1f8f003f0c001fbf1fbf1fbf1fbf1fbf1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbf1fbf00011fbf1fbf1f971fbf1fbf1fbf1fbf00011fbf1fbf1fbf1f971fbf1fbf1fbf08001fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 63,
  .win .white (.node 60 62 none (.line 0) (.line 1) [])
    0x10000f0100010030037d037d037d037d0580003105ff0eff0fff0fff0fff0fff0eff00310eff05ff0fff0fff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 29 47 none (.line 4) (.line 2) [])
    0x037d0e7d057d0f7d0f7d0f7d0f7d0f7d03ff057f0eff0fff0fff0fff0fff0fff0f810031003100200fff0fff0fff0fff1000000100290fff0fff0fff0fff0fff0fff0eff00200fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d 39,
  .win .white (.node 41 57 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d00300f0110000fff0fff0fff0fff0eff05ff000105ff0fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff05ff0fff0fff00040fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf003a1f971fbf1fbf1fbf1fbf1fbf00401f9701001fbf1fbf1fbf1fbf1fbf08001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f0d1f151f391f3d1f3d1f3d1f3d1f3d 23,
  .win .white (.node 3 0 none (.line 1) (.line 3) [])
    0x057d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff00300fff0fff0fff0fff0fff05ff05ff00310fff0fff0fff0fff0fff0fff04ff0031100003ff03ff03ff03ff03ff02ff017f0031037d037d037d037d0030000100010f01 16,
  .win .white (.node 18 25 none (.line 6) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05fe0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff002003ff05ff0fff0fff0fff0fff05ff000403ff0eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 24,
  .lost .black (.knight 13) []
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f961fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbb08001f8f1f971fbb1fbf1fbf1fbf1f8f0c0101001f8f1f8f1f8f1f8f1f8f00401f151f0d1f151f391f3d1f3d1f3d 7,
  .win .black (.node 12 14 none (.line 0) (.line 2) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f961fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f000108001f8f1f8f1f8f1f8f1f1500401f1501001f3d1f3d1f3d1f3d 6,
  .win .black (.node 10 2 (some .queen) .push (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf003a1f8f1fbb1f971fbf1fbf1fbf1fbb004000801f971fbb1f3d1f3d1f3d0c000c0100011f0d1f0d 11,
  .win .white (.node 29 15 none (.line 5) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05fe0fff0fff0fff0fff03ff0eff00200fff0fff0fff0fff0fff03ff000100040fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03ff03ff03ff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 56 49 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d002003ff03ff03ff03ff03ff03ff0f8100300fff0fff0fff0fff0eff05ff100000310fff0fff0fff0fff05ff0e800fff0eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 41,
  .win .black (.node 23 13 none .knight (.knight 13) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c01003e003f1fbf1fbf1fbf1fbf1fbf0040003c1f3d1f3d1f3d1f3d1f3d1f3d 7,
  .win .black (.node 44 53 none (.line 4) (.line 3) [])
    0x1f391f1500401f151f391f3d1f3d1f3d1f8f1f8f003f1f8f1f8f1f8f1f8f1f8f1fbb1f951f8f08001fbb1fbf1fbf1fbf1f971fbb1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 45 61 none (.line 2) (.line 0) [])
    0x1f0d1f0d003d00401f3d1f3d1f3d1f3d1fbb1f9500011f95003a1fbf1fbf1fbf1f9701000c001fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 42 58 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d0040003d1f0d1f0d1fbf1fbf1fbf003a1f9500011f951fbb1fbf1fbf1fbf1f971fbb0c0001001f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 59,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f0c001fbf1fbf1fbf1fbf0a001fbb1f8f0c011fbf1fbf1fbf1fbf1fbb0a011f8f1fbf1f0d1f0d1f0d1f0d1f0d1f0d0c000040 0,
  .win .white (.node 31 46 none .knight (.knight 46) [])
    0x1000037d0e7d0f7d0f7d0f7d0f7d0f7d057f003100200eff0fff0fff0fff0fff03ff0f8103fe0fff0fff0fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff000403ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0f7d037d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .black (.node 34 10 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf08001fbf1fbf1fbf1fbf1fbf1f971fbb00011fbb1f971fbf1fbf1fbf1fbb1f9700011f971fbb1f8f1f8f1f8f1f8f1f8f003f1f8f1f8f1f3d1f3d1f3d1f391f1500401f150100 2,
  .win .black (.node 10 9 none (.line 1) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f961fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f00801f8f1f8f1f8f1f8f1f8f0800003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d0040 0,
  .win .black (.node 16 25 none (.line 4) (.line 1) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf003a1f971f8f1f971fbf1fbf1fbf1fbf1fbf0040003f1f8f1fbf1fbf1fbf1fbf1fbb0c010c0008001fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 26,
  .win .white (.node 24 17 none (.line 5) (.line 1) [])
    0x0f7d057d0f7d0f7d0f7d0f7d037d0f7d0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff00200fff0fff0fff0fff003110000f8103ff0fff0fff0fff0fff0031002903ff05ff0f7d0f7d0f7d0f7d00200e7d037d0e7d 18,
  .win .white (.node 44 50 none .knight (.knight 50) [])
    0x0f7d0f7d0f7d0e7d057d037d057d100003ff03ff03ff03ff03ff0f81003103ff0fff0fff0fff000405fe03ff00200eff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 56,
  .lost .white (.line 2) []
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff03ff002000300fff0fff0fff0fff0fff05ff100000310eff0fff0fff0fff0fff0e800fff0eff05ff0fff0fff0fff0fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 22,
  .win .black (.node 12 9 none (.line 1) (.line 4) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f080000010001003f1f8f1f3d1f3d1f3d1f3d1f3908001f3d0040 0,
  .win .white (.node 13 5 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff00280fff0fff05ff0eff03ff0eff00290fff0fff0fff0eff057f003000290e800fff0fff0fff037d037d0f0110000f7d0f7d0f7d0f7d 4,
  .win .black (.node 57 56 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d0c000c010c00003d1fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f970c011fbf1fbf1fbf1fbf1fbf1f971fbf0c011fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .black (.node 8 9 none (.line 0) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf1fbf0c000c01003f08001f3d1f3d1f3d1f3d1f3900401f0d1f15 2,
  .win .white (.node 6 15 none (.line 4) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d057d057d0f7d0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0eff05ff05ff0fff0fff0fff0fff1000003104ff0fff0fff0fff0fff0fff0031003102fe0fff0fff0fff0fff0fff0f8100300eff0fff0fff0fff0fff0fff037d00200e7d0f7d0f7d0f7d0f7d0f7d 31,
  .lost .black (.line 7) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a001fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb00400c011f3d1f3d1f3d1f3d1f3d0c000c010800 9,
  .lost .white (.line 3) []
    0x0f7d00300f7d0f7d0f7d0f7d0f7d0f7d0fff00310fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff100000280eff0fff0fff0fff0fff0fff003003ff03ff03ff03ff03ff03ff03ff03ff05ff0eff0fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff037d0f7d0f7d057d0f7d0f7d0f7d0f7d 39,
  .lost .black (.line 0) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1fbf1fbb1f8f1fbb0a010a001fbf1fbf1fbf1f971f8f0a011fbf1fbf1fbf1fbf1fbf1f0d0c0000401f3d1f3d1f3d1f3d1f3d 5,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f391f151f0d1fbf1fbf1fbf1fbf1fbf1fbf0c000c001fbf1fbf1fbf1fbf1fbf00801f9500401fbf1fbf1fbf1fbf1fbf1f961fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 40,
  .win .white (.node 32 40 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0e000f7d0fff0fff0fff0fff0fff0eff0028100003ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff05ff00200fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0f7d0f7d057d0f7d0f7d0f7d0f7d037d 48,
  .win .black (.node 33 50 none .knight (.knight 50) [])
    0x1f3d1f3d1f3d1f391f151f0d1f1500401f8f1f8f1f8f1f8f1f8f003f0c011f8f1fbf1fbf1fbf1fbb1f951f8e08001fbb1fbf1fbf1fbf1f971fbb1fbf01001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 61 54 none (.line 5) (.line 2) [])
    0x057d037d00200e7d0f7d0f7d0f7d0f7d00300f8103ff03ff03ff03ff03ff03ff0031100005ff0eff0fff0fff0fff0fff0eff0fff0e8005ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 46,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff1000002800200fff0fff0fff0fff0fff003003ff03ff03ff03ff03ff03ff03ff03ff05ff0eff0fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff037d0f7d0f7d057d0f7d0f7d0f7d0f7d 39,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d10000020037d037d0fff0fff0fff0e80000203ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 59,
  .win .black (.node 55 7 none (.line 3) (.line 0) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbb08001fbf1fbf1fbf1fbf1fbf00010a011fbb1fbf1fbf1fbf1fbf1fbf003d00401f3d1f3d1f3d1f3d1f3d1f3d 6,
  .win .black (.node 9 1 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a001fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0a010c0000161f3d1f3d1f3d1f3d1f0c1f0d003d0040 0,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf003a0a011fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf0c001f8f1f8f1f8e1fbf1fbf1fbf1fbf1f0d1f151f391f3d1f3d1f3d1f3d1f3d 23,
  .win .white (.node 53 60 none (.line 6) (.line 0) [])
    0x037d037d037d0f0110000f7d0f7d0f7d0fff0eff002003fe05ff0e800fff0fff0fff00280eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .win .black (.node 25 49 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f391f1500401f151fbf1fbf1fbf1fbf1fbf1f8e003f0c001fbf1fbf1fbf1fbf1fbb1f9500011f951fbf1fbf1fbf1fbf1f971fbb00011fbb1fbf1fbf1fbf1f971fbf1fbf08001fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 57,
  .lost .black (.knight 46) []
    0x00400c010c010c001f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf080001001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 57 49 none (.line 3) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0e7d057d0020057d03ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff002803ff10000fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .white (.node 16 48 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d100003ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff000405fe00010fff0fff0fff0fff0fff0fff0eff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 56,
  .win .black (.node 3 0 none (.line 1) (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c001fbf1fbf1fbf1fbf1fbf003a00400c011f0d1f0d1f0d1f0d080000010001003d 9,
  .win .white (.node 18 16 none (.line 1) (.line 2) [])
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d037d0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0eff057f03ff03ff03ff03ff03ff03ff003000010f810fff0fff0fff0fff0fff0eff002910000f7d0f7d0f7d0f7d0f7d00280e000f7d 8,
  .win .white (.node 62 57 none (.line 1) (.line 0) [])
    0x037d003000010001000100010f0110000fff0fff0fff0fff0eff05ff03fe05ff0fff0fff0fff0fff05ff00040fff0eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff00280004057f0eff0fff0fff0fff0fff03ff003003ff03ff03ff03ff03ff03ff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .win .black (.node 5 1 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbb1fbf1fbf1fbf1fbf1fbb1f970c0100401f0d1f0d0800000100010001003d1f0d 8,
  .win .black (.node 63 60 none (.line 1) (.line 0) [])
    0x0c0000010001003d00401f3d1f3d1f3d1fbf1fbb1f950c001f94003a1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .win .black (.node 45 47 none (.line 0) (.line 3) [])
    0x00401f3d1f3d1f3d1f3d1f3d1f3d1f3d0c010a010a011fbf1fbf1fbf1fbf1fbf003f00010c000a001fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 42 33 none (.line 7) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf08000c010c011fbb1fbf1fbf1fbf1fbf1fbb08001f8f00401f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d 40,
  .win .white (.node 52 54 none (.line 0) (.line 3) [])
    0x057d1000057d0e7d0f7d0f7d0f7d0f7d03ff0f810001002003ff03ff03ff03ff05ff03ff05fe0eff0fff0fff0fff0fff0eff03ff00040fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .black (.node 51 49 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d01001f151f0d1f151f8f1f8f1f8f1f8f08000001003f00401fbf1fbf1fbf1fbf1fbb1f951f8e1f951fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .black (.node 54 62 none (.line 2) (.line 1) [])
    0x0040003d1f0d1f0d1f0d1f0d1f0d1f0d1f950c000c001fbb1fbf1fbf1fbf1fbf01001f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 28 1 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff03fe0fff0fff0fff0fff0fff00010eff03ff0eff0fff0fff0fff0fff0eff000103ff057f037d037d037d037d037d037d0f011000 0,
  .win .white (.node 52 54 none (.line 0) (.line 3) [])
    0x057d1000057d0e7d0f7d0f7d0f7d0f7d03ff0f810001002003ff03ff03ff03ff05ff03ff05fe0eff0fff0fff0fff0fff000403ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .white (.node 60 52 none (.line 3) (.line 1) [])
    0x0f7d0e7d0031003000300e7d0f7d0f7d0fff0fff10000f8103ff03ff03ff03ff0fff0eff0031003005ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 53,
  .lost .white (.line 1) [(3583, (.node 61 54 none (.line 5) (.line 1) []))]
    0x1000003100200e7d0f7d0f7d0f7d0f7d0fff000103ff03ff03ff03ff03ff03ff05ff03ff00290eff0fff0fff0fff0fff0eff03ff0eff00290fff0fff0fff0fff0fff03ff0fff0fff00280fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 59 42 none .knight (.knight 42) [])
    0x1f3d1f3d0c000c0101000c0100401f3d1fbf1fbf1fbf1fbf1fbf003e003e1fbf1fbf1fbf1fbf1fbf1fbf003f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .win .white (.node 36 9 none (.line 7) (.line 4) [])
    0x057d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff00200fff0fff03ff0fff0fff0fff0fff0fff0001000403ff0eff0fff0fff0fff0fff0eff000103ff057f03ff03ff03ff03ff03ff03ff0f8103ff0f7d0f7d0f7d0f7d0e7d057d037d1000 0,
  .win .white (.node 8 16 none (.line 2) (.line 1) [])
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff003100300fff0fff0fff0fff0fff0fff10000f810fff0fff0fff0fff0fff0eff0fff00300f7d0f7d0f7d0f7d0f7d0f7d0020037d 17,
  .win .black (.node 15 23 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf003a0a011fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8e1fbf1fbf1fbf1fbf0c001f951fbb1fbf1fbf1fbf1fbf1fbf1f0d1f391f151f3d1f3d1f3d1f3d1f3d 31,
  .win .white (.node 17 1 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00300fff0fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff00300031057f0001057f0f7d0f7d0f7d0f7d0f7d10000f01037d 2,
  .lost .white (.line 2) [(965, (.node 14 15 none (.line 0) (.line 2) []))]
    0x037d0f7d0f7d0f7d0f7d0f7d057d0f7d03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff057f0eff0fff0fff0fff0fff0fff0030003000200fff0fff0fff0fff0fff1000057d0f7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 49 52 none (.line 0) (.line 3) [])
    0x0f7d0e7d057d1000057d0e7d0f7d0f7d03ff03ff03ff0f8100010001002003ff0fff0eff05ff03ff00020eff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 60,
  .lost .white (.line 0) [(406, (.node 7 6 none (.line 1) (.line 0) [])), (406, (.node 7 6 none (.line 1) (.line 0) []))]
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff00300fff0fff0fff0fff0fff0fff02ff0eff00200fff0fff0fff0fff0fff017f017f0fff0eff0fff0fff0fff0fff0030003110000f7d0f7d0f7d0f7d0f7d 5,
  .win .black (.node 30 51 none (.line 6) (.line 3) [])
    0x1f3d1f3d01001f1500401f151f391f3d1f8f1f8f1f8f1f8f003f1f8f1f8f1f8f1fbf1fbf1fbb00011f8f1f951fbb1fbf1fbf1fbf00011fbb1f8f1fbb1f971fbf1fbf08001fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 59,
  .win .black (.node 35 33 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f00161f8f1f8f1f8f1f8f0c000001003f00401fbf1fbf1fbf1fbf1fbb1f950c001f951fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d 32,
  .win .white (.node 59 57 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0030003000010f0110000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff00040fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .white (.node 51 49 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d10000fff003000310031002000010f8103ff0fff0fff0fff0fff0eff05ff03fe05ff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.knight 42) []
    0x0f7d0f7d003000310031003110000f7d0fff0fff0fff0fff0fff0fff003100300fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .win .black (.node 49 48 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f39001400401f8f1f8f1f8f1f8f1f8f1f8f0c00003f1fbf1fbf1fbf1fbf1fbf1fbb0a011f8f1fbf1fbf1fbf1fbf1fbf0a011fbb1f8f1fbf1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .white (.node 50 41 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d057d0e7d037d0e7d0fff0fff0fff0fff0eff002003ff057f0fff0fff0fff0fff0fff03fe0f8110000fff0fff0fff0fff0eff05ff003105ff0fff0fff0fff0fff05ff0eff00310eff0fff0fff0fff05ff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00300fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .black (.node 51 55 none (.line 0) (.line 3) [])
    0x00401f151f391f3d1f3d1f3d1f3d1f3d003f00010001000108001f8f1f8f1f8f1f8f0a011fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .black (.line 5) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbb1f8f003a1fbf1fbf1fbf1fbf1fbb0a001f8f00401f8f1f8f1f8f1f8f1f8f1f8f08001f8f1fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d 40,
  .win .black (.node 6 7 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf00401f961fbb1fbf1fbf1fbf1fbf1fbf003d0c000c001f3d1f3d1f3d1f3d1f3d 15,
  .lost .white (.line 0) []
    0x037d037d003010000f7d0f7d0f7d0f7d0eff002803ff05800e800fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 60,
  .win .black (.node 54 38 none (.line 3) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbb08001fbb1f961fbf1fbf1fbf1fbf1f9700011f971fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f00400c011f951fbb1fbf1fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 31,
  .win .white (.node 5 14 none (.line 4) (.line 6) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0f800f810fff0fff0fff0fff0fff0fff10000031002800300f7d0f7d0f7d0f7d 7,
  .win .white (.node 20 13 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00300fff0fff0fff05ff0fff0fff0fff00310fff0fff05ff0fff0fff05ff0eff00310eff05ff0fff0fff0fff0eff057f003100200eff0fff0fff0fff03ff03ff0f8103fe0fff0fff0fff0fff0e7d057d1000057d0e7d0f7d0f7d0f7d 5,
  .win .black (.node 18 2 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf0c000c01000108011fbf1f3d1f3d1f3d1f3d1f3d003d0c010040 0,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f01001f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1fbf0a001f3d00400c001f0d1f0d1f0d1f0d 5,
  .win .white (.node 36 46 none .knight (.knight 46) [])
    0x1000037d0e7d0f7d0f7d0f7d0f7d0f7d057f003100200eff0fff0fff0fff0fff03ff0f8103ff03fe0fff0fff0fff0fff05ff03ff05ff00040fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0f7d037d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .white (.node 51 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d100003ff03ff03ff03ff0020000100010f810fff0fff0fff0fff0fff0eff05ff00310fff0fff0fff0fff0fff05ff0eff00310fff0fff0fff0fff05ff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d037d037d0f7d0f7d0f7d0fff0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff05ff0fff0fff03ff03ff0fff0fff05ff05ff05ff0fff03ff03ff0fff05ff05ff0fff05ff04ff02ff02ff04ff05ff0fff0fff0eff047f017f017f047f00310030037d037d037d0020003110000f7d0f7d 2,
  .win .white (.node 10 13 none (.line 0) (.line 2) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff057f0eff0fff0fff0fff03ff03ff0f8100010001002003ff03ff0e7d057d1000057d00040f7d0f7d0f7d 5,
  .win .white (.node 15 12 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff057f0eff0fff0fff0020000100010f8103ff03ff03ff03ff0f7d0e7d057d1000057d00040f7d0f7d 4,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d1000003100300f7d0fff0fff0fff0fff00310021003100300fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .lost .white (.line 5) []
    0x0f7d0f7d0f7d0f7d0e7d057d037d10000fff0fff03fe03ff03ff03ff002003ff0fff0fff0fff0fff0eff05ff003105ff0fff0fff0fff0fff05fe0eff00310eff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 28 49 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d1f151f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf010000011f8f1f951fbf1fbf1fbf1fbf00011fbb1f8f1fbb1fbf1fbf1fbf08001fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 48,
  .win .black (.node 50 48 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f151f0d1fbf1fbf1fbf1fbf0c0008000001003f1fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf0c001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 40,
  .lost .black (.line 0) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf01001fbf1fbf1fbf01001f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f0d0c0000401f3d1f3d1f3d1f3d1f3d 5,
  .win .white (.node 11 14 none (.line 0) (.line 6) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d057d0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff000405ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff03ff0f8100010001002003ff03ff03ff1000037d057d0e7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 42 14 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff00010fff0fff0fff0eff0fff0eff00010fff0fff0fff0fff057f03fe00010eff0fff0fff0fff0fff03ff0f8100300fff0fff0fff0fff0fff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .win .white (.node 59 63 none (.line 0) (.line 2) [])
    0x0f010001000100010030037d037d037d100000290eff0fff0fff0fff0fff0fff0fff0e8000290fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .white (.node 50 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d0500100003ff03ff03ff03ff03ff003000010f810fff0fff0fff0fff0fff0eff002903ff0fff0fff0fff0fff0fff00280eff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 56,
  .lost .white (.line 7) []
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0eff03ff0eff0fff0fff0fff0fff0fff10000021057e0eff0fff0fff0fff0fff03ff002000200fff0fff0fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0f7d037d0f7d0f7d0f7d057d0f7d0f7d 47,
  .win .black (.node 17 3 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf08001fbb1f8f1fbb08001fbf1fbf1fbf1fbb0a011f8f00011fbb1fbf1f3d1f3d1f3d0040003d1f0d1f0d1f0d 4,
  .win .black (.node 51 55 none (.line 0) (.line 5) [])
    0x1f0d00401f391f3d1f3d1f3d1f3d1f3d003f00010001000108001f8f1f8f1f8f08001f951fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 62,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a0108001fbf1fbf1fbf1fbf1fbf1fbf1fbf08011fbf1f3d1f3d1f3d1f3d1f3d1f3d0c000040 0,
  .win .white (.node 33 9 none (.line 3) (.line 0) [])
    0x057d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff00200fff0fff0fff0fff0fff05ff0eff000100040fff0fff0fff0fff0eff057f0001057f03ff03ff03ff03ff03ff03ff0f8110000f7d0f7d0f7d0f7d0e7d057d037d057d 8,
  .win .black (.node 57 56 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f0c1f0d0c00003d1fbf1fbf1fbf1fbf1fbf1fbb0a0100401fbf1fbf1fbf1fbf1fbf0a01003a1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .black (.node 26 31 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf00400c011fbb1fbf1fbf1fbf1fbf1fbf003f00010001000100010c001f8f1f8f1f8f08001fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 39,
  .lost .black (.line 5) []
    0x1f0d00401f391f3d1f3d1f3d1f3d1f3d08001f8f0c011f8f1f8f1f8f1f8f1f8f1f8e0a010c011fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d0c0000401f3d1fbf1fbf1fbf1fbf080008010c011fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .lost .white (.line 6) []
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff03ff002003ff03ff03ff03ff03ff03ff100003ff00290eff0fff0fff0fff0fff0e7d0031003100200f7d0f7d0f7d0f7d 15,
  .win .black (.node 18 2 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf08000c001fbb1f971fbf1fbf1fbf1fbb1fbf00011f971fbb1f3d1f3d1f3d1f3d0040003d1f0d1f0d 3,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff00280fff0fff0fff0fff0fff05ff0fff0fff00290eff03fe0eff05ff0fff0fff0fff0e80002903ff057f0eff0fff0fff0f7d0f7d10000030037d037d037d037d 5,
  .lost .white (.knight 17) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0030003100310fff0f7d0f7d0f7d0f7d0030003100311000 0,
  .win .black (.node 29 47 none (.line 4) (.line 3) [])
    0x00401f3d0c001f3d1f3d1f3d1f3d1f3d0c011f871f8b1f8f1f8f1f8f1f8f1f8f003f1f851f8b1f8f1f8f1f8f1f8f1f8f1f8f00011f931fbf1fbf1fbf1fbf1fbf1f8f1fbb08001f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f0d1f3d1f3d1f3d1f3d1f151f151f3d 63,
  .win .white (.node 13 4 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff0fff0eff00200030057e0e800fff0fff037d037d037d0f0110000f7d0f7d0f7d 3,
  .win .white (.node 55 39 none (.line 3) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d00200eff0fff0fff0fff0fff0fff0fff000100280eff0fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03ff03ff03ff100005ff0eff0fff0fff0fff0fff0fff0fff0e8005ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 31,
  .win .white (.node 40 56 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d100000310f010fff0fff003000310031003101fe00010fff0fff0fff0fff05ff0eff0eff00300fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff05ff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 58,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d10000030037d037d0fff0fff0fff0eff0fff003105ff0eff0fff0fff0fff0fff002000310eff05ff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .win .black (.node 8 9 none (.line 0) (.line 2) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f9701001f971f8f1f8f1f8f1f8f1f8f1f8f003f0c001f3d1f3d1f3d1f3d1f390a0000401f15 1,
  .win .black (.node 51 49 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f391f1500401f151fbf1fbf1fbf1f8e08000001003f1f8f1fbf1fbf1fbf1fbf1fbb0a011f8f1f951fbf1fbf1fbf1fbf0a011fbb1f8f1fbb1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 57,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf0a001f9700401f8f1f8f1f8f1f8f1f8f1f8f1f8f08001fbf1fbf1fbf1fbf1fbf1fbb0a001f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 32,
  .win .white (.node 2 11 none (.line 4) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0fff05ff0eff0fff0eff05ff0fff0fff0fff0eff00310030057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff0f7d0f7d0e00057d037d00200e7d0f7d 12,
  .win .white (.node 1 25 none (.line 2) (.line 0) [])
    0x0f7d0f7d057d0f7d0f7d0f7d037d0f7d0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0004057f03ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff000105ff0fff0fff0fff0fff05ff0eff00010eff0f7d0f7d0f7d057d0f7d0f7d00200f7d 24,
  .lost .white (.line 0) []
    0x037d037d037d037d003010000f7d0f7d0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff000403ff0eff05ff00280fff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 58,
  .win .black (.node 7 6 none (.line 1) (.line 0) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbb1f8f1fbb1fbf0a011fbf1fbf1fbf1f971f8f0a001fbf1fbf1fbf1fbf1fbf0800003d00401f3d1f3d1f3d1f3d1f3d 5,
  .win .white (.node 25 9 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05fe0eff00200eff0fff0fff0fff0fff0eff057f000100280fff0fff0fff0fff0fff03fe0f8110000f7d0f7d0f7d0f7d0e7d057d037d057d 8,
  .win .white (.node 44 50 none .knight (.knight 50) [])
    0x0f7d0f7d0f7d0e7d057d037d057d100003ff03ff03ff03ff03ff0f81003103ff0fff0fff0fff000405ff03ff00200eff0fff0fff0fff05fe0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 56,
  .lost .white (.line 1) [(213, (.node 2 3 none (.line 0) (.line 1) [])), (213, (.node 2 3 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff05ff05ff0fff03ff0fff0fff0fff0fff0fff05ff0eff02ff0eff0eff0eff05ff0fff0eff003100310030007e047f0eff0f7d0f7d1000003100310030037d037d 5,
  .lost .white (.line 7) []
    0x0f7d00300f7d0f7d0f7d0f7d0f7d0f7d0fff00310fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff100000310fff0fff0fff0fff0fff0fff003100280fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .win .white (.node 31 46 none .knight (.knight 46) [])
    0x1000037d0e7d0f7d0f7d0f7d0f7d0f7d057f003100200eff0fff0fff0fff0fff03ff0f8103ff03fe0fff0fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff000403ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0f7d037d0f7d0f7d0f7d0f7d057d0f7d 63,
  .lost .white (.line 0) [(3709, (.node 62 57 none (.line 1) (.line 0) [])), (3709, (.node 62 57 none (.line 1) (.line 0) []))]
    0x037d00300f7d037d037d037d003010000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff000403ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .black (.node 39 53 none (.line 6) (.line 3) [])
    0x1f391f1500401f151f391f3d1f3d1f3d0c000c01003f1f8f1f8f1f8f1f8f1f8f1fbb00011f8f1f951fbb1fbf1fbf1fbf08001fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 21 16 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c0100401f8f1f8f0c000001000100010001003f1fbf1fbf1fbf1fbf1fbf1fbb08001f8f1f3d1f3d1f3d1f3d1f3d1f3d1f391f0d 24,
  .lost .black (.line 7) []
    0x1f3d1f3d1f3900401f0d1f151f391f3d1f8f1f8f0c011f8f08001f8f1f8f1f8f1fbf1fbf0c010a011f8f1f951fbb1fbf1fbf1fbf08001fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 60,
  .win .white (.node 21 23 none (.line 0) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0f81000100300fff0fff0fff0fff0fff003100290fff0fff0fff0fff0fff0fff10000f000f7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 23 29 none .knight (.knight 29) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff10000fff00200fff0fff0fff0fff0fff00310fff0f810fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .win .white (.node 60 63 none (.line 0) (.line 2) [])
    0x0f01000100010030037d037d037d037d100000290eff0fff0fff0fff0fff0fff0fff0e8000290fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .black (.node 32 42 none .knight (.knight 42) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf08001fbf00401fbf1fbf1fbf1fbf1fbf003f1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .white (.node 5 14 none (.line 4) (.line 6) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff03ff0f8100310031003100300fff0fff1000037d00200e7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 13 5 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff00280fff0fff05ff0eff03ff0eff00290fff0fff0fff0eff057f003000290e800fff0fff0fff037d037d0f0110000f7d0f7d0f7d0f7d 4,
  .win .white (.node 15 12 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff05fe0fff0fff0fff0eff002803ff057f0eff0fff0fff0020000100010f8103ff03ff03ff03ff0f7d0e7d057d1000057d0e7d0f7d0f7d 4,
  .win .white (.node 6 15 none (.line 4) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d057d057d0f7d0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0eff05ff05ff0fff0fff0fff0fff1000003104ff0fff0fff0fff0fff0fff0031003102ff03ff03fe0fff0fff0fff0f8100300eff0fff0fff0fff0fff0fff037d00200e7d0f7d0f7d0f7d0f7d0f7d 31,
  .win .white (.node 29 15 none (.line 5) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05fe0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0eff00200fff0fff0fff0fff0fff03ff000100040fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03ff03ff03ff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 38 14 none (.line 3) (.line 6) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d057d0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff00200fff0fff05ff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff10000f7d00200e7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 22 6 none (.line 3) (.line 0) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff00290fff0fff0fff0eff00300eff00290fff0fff0fff0fff057f000100290e800fff0fff0fff0fff037d0f0110000f7d0f7d0f7d0f7d0f7d 5,
  .win .white (.node 9 8 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0eff003003ff0fff0fff03fe03ff03ff03ff00300f810f7d0f7d0f7d0f7d0f7d0e7d00281000 0,
  .win .white (.node 23 31 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0fff00300fff05ff0fff0fff0fff0fff0fff003105ff0fff0fff0fff0fff0fff1000057f0eff0fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03ff03ff03ff003005ff0eff0fff0fff0fff0fff0fff00300eff05ff0fff0fff0fff0fff0fff0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d 39,
  .win .white (.node 36 57 none (.line 6) (.line 0) [])
    0x0f7d003000310031003100310f0110000fff0fff0fff0fff0eff000103ff05ff0fff0fff0fff0fff00010eff03ff0eff0fff0fff0fff00200fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d10000030037d037d037d0fff00300eff002903fe05ff0eff0fff0fff0fff00280eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .black (.node 54 55 none (.line 0) (.line 2) [])
    0x1f0d1f1501001f3d1f3d1f3d1f3d1f3d003f0c001f8f1f8f1f8f1f8f1f8f1f8f00401f951fbb1fbf1fbf1fbf1fbf1fbf1fbf003a1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .win .white (.node 44 4 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff05ff0fff0fff00010fff0fff0fff0fff0fff05ff0eff00010eff00200fff0fff0fff0eff057f000100290eff0fff0fff037d037d037d0f0110000f7d0f7d0f7d 3,
  .win .white (.node 9 1 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0eff0028003005000f7d0f7d0f7d037c037d037d0f011000 0,
  .win .white (.node 22 57 none (.line 6) (.line 0) [])
    0x037d037d037d037d037d037d0f0110000fff0fff0fff0fff0eff000103ff00280fff0fff0fff0fff00010eff03ff0eff0fff0fff0fff00010fff0fff03ff0fff0fff0fff00010fff0fff0fff03ff0fff0fff00200fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .black (.node 28 55 none (.line 4) (.line 3) [])
    0x00401f151f391f3d1f3d1f3d1f3d1f3d003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f0c0100011fbb1fbf1fbf1fbf1fbf1fbf0c011fbb00011fbf1fbf1fbf1fbf1fbf0c011fbf1fbf08001fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 63,
  .lost .black (.line 7) [(1487, (.node 13 22 none (.line 4) (.line 1) []))]
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1f971f8f1f961fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f00400c0108001fbb1fbf1fbf1fbf1fbf1f3908001f391f151f3d1f3d1f3d1f3d 15,
  .lost .black (.line 5) []
    0x1f3d1f3d1f3d1f3d1f3d0c001f3d00401fbf1fbf1fbf1fbf1fbf1fbf0a010c011fbf1fbf1fbf1fbf1fbf0a001fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .black (.node 28 52 none (.line 2) (.line 3) [])
    0x1f3d01001f1500401f151f391f3d1f3d1f8f1f8f1f8f003f1f8f1f8f1f8f1f8f1fbf1fbb1f9500011f951fbb1fbf1fbf1fbf1f971fbb00011fbb1f971fbf1fbf1f971fbf1fbf08001fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 60,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf0c000c010c011f971f8f0a001fbb1f3d1f3d1f3d1f3d00400c001f0d1f0d 3,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbb0a001f8f1f97003a1f3d1f3d1f3d1f0c1f0d080000401f3d 1,
  .lost .black (.line 0) []
    0x1f0d1f0d1f0d0c0000401f3d1f3d1f3d1fbf1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f9701001f8f0a001f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 59,
  .win .white (.node 38 62 none (.line 2) (.line 1) [])
    0x10000f01003100300f7d0f7d0f7d0f7d0580000105ff0eff0fff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 5 0 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00200eff0fff0fff0fff0fff0fff0fff0eff002910000f7d037c003000010001000100010f01 8,
  .lost .black (.knight 18) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf0c000c010c011fbf1fbf1f3d1f3d1f3d0c000c010c0100401f3d 1,
  .win .white (.node 27 54 none (.line 4) (.line 1) [])
    0x057d0030057d0e7d0f7d0f7d0f7d0f7d10000f8103ff03ff03ff03ff03ff03ff05ff03ff00010eff0fff0fff0fff0fff0eff03ff0eff00010fff0fff0fff0fff0fff03ff0fff0fff00200fff0fff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 55,
  .win .white (.node 28 55 none (.line 4) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f810031003100300fff0fff0fff0fff03ff00010eff0fff0fff0fff0fff0fff03fe0eff00010fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .lost .black (.knight 45) []
    0x0c000c010c0100401f3d1f3d1f3d1f3d0c000c010c011fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 37 30 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f971f8e08001fbb1fbf1fbf1fbf1fbf0040003f1f8e1fbf1fbf1fbf1fbf1fbf1f950c011f951fbb1fbf1fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 31,
  .win .white (.node 11 15 none (.line 0) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0eff05fe0fff0fff0fff0fff0fff03ff057f00040fff0fff0fff0fff0fff0f81000100010001003003ff03ff03ff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 12 9 none (.line 1) (.line 0) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff0020000100010f8110000f7d0f7d0f7d0f7d0e7d057d0030057d 8,
  .win .white (.node 14 38 none (.line 2) (.line 1) [])
    0x0f7d037d0f7d0f7d057d0f7d0f7d0f7d0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff000100290eff0fff0fff0fff0fff0eff00010eff00290fff0fff0fff0fff0fff00200fff0fff00280fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .win .white (.node 52 50 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0e7d057d1000057d0e7d03ff03ff03ff002000010f8103ff03ff0fff0fff0fff0eff05ff03fe05ff0eff0fff0fff0fff05ff0eff0fff000405ff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .win .black (.node 26 17 none (.line 7) (.line 0) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f9701001f8f1fbb1fbf1fbf1fbf1fbf1fbb08001f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951f3d1f3d1f3d1f3d1f151f391f0d1f39 16,
  .win .black (.node 33 24 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a011fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb08001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f97003a1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 16,
  .win .black (.node 52 48 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401fbf1fbf0c000800000100010001003f1fbf1fbf1fbf1fbf1fbf1fbb1f941f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .white (.node 12 9 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff00280eff03ff0eff0fff0fff0fff0fff0eff002903ff057f03ff03ff03ff0020000100010f8110000f7d0f7d0f7d0f7d0e7d057d037d057d 8,
  .win .white (.node 33 24 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff00290eff03ff0fff0fff0fff0fff0fff0eff002003ff03ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff05ff10000fff0fff0fff0fff0fff05ff0e800fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 16,
  .win .black (.node 18 2 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf01001fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf00010a011fbf1f3d1f3d1f3d1f3d1f3d003d0c010040 0,
  .win .black (.node 28 30 none (.line 0) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a001fbf1fbf1fbf1fbf1f971f8f0a011fbb1fbf1fbf1fbf1fbf0040003f000108001f8f1f8f1f8e1fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 31,
  .lost .white (.line 0) []
    0x037d037d002010000f7d0f7d0f7d0f7d0eff05ff003105ff0eff00300fff0fff05ff0eff00300eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .white (.line 2) [(3010, (.node 55 47 none (.line 3) (.line 2) [])), (3010, (.node 55 47 none (.line 3) (.line 2) []))]
    0x037d047d047d0f7d0f7d0f7d0f7d0f7d0020017f02ff03ff03ff03ff03ff03ff003100300eff0fff0fff0fff0fff0fff100004ff0eff0fff0fff0fff0fff0fff0fff0e8005ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .win .black (.node 47 11 none (.line 7) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf08001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf00011fbf1fbf1f8f1fbf1fbf1f971fbf1fbf00011fbb1f8f1fbb1f971fbf1fbf1fbf1fbb00011f8f1f971fbb1fbf1fbf1fbf0c000c01003f1f8f1f8f1f8f1f3d1f3d1f3900401f0d1f151f391f3d 4,
  .win .black (.node 28 30 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a001fbf1fbf1fbf1fbf1f971f8f0a011fbb1fbf1fbf1fbf1fbf0040003f000108001f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 31,
  .win .white (.node 20 10 none .knight (.knight 10) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0004057f03ff00200eff0fff0fff0fff0fff03fe0f81003103ff0f7d0f7d0f7d0e7d057d037d057d1000 0,
  .win .black (.node 12 8 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a011f8e1f8f1f8f1f8f0800000100010001003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .black (.node 13 14 none (.line 0) (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf00401f8f0a001fbb1fbf1fbf1fbf1fbf1f8f003f08001f8f1f8f1f8f1f8f1f8f1f151f0d1f151f391f3d1f3d1f3d1f3d 23,
  .win .black (.node 43 59 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d0040003d1f0d1f0d1f0d1fbf1fbf003a1f9500011f951fbb1fbf1fbf1fbf1f971fbb0c0001001f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 60,
  .win .white (.node 27 0 none (.line 7) (.line 1) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff00200fff0fff0fff0fff0fff0001002900310fff0fff0fff0fff0fff0eff000100310f7d0f7d0f7d0f7d0f7d0f7d10000f01 1,
  .win .white (.node 18 32 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0fff0fff0fff0fff0fff05ff0e800fff0fff0fff0fff0fff0fff0eff057f100003ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff000100300fff0fff0fff0fff0fff00200eff0fff0fff0fff0fff0fff05ff0fff0fff0fff0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d 40,
  .win .white (.node 52 50 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0e7d057d1000057d0e7d03ff03ff03ff002000010f8103ff03ff0fff0fff0fff0eff05ff03fe05ff00040fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .lost .white (.line 6) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0eff002803ff0fff0fff0fff0fff03fe03ff03ff00200f7d0f7d0f7d0f7d0f7d0e001000037d 1,
  .win .white (.node 23 31 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0eff0fff0fff0fff0fff0fff0fff10000fff00200fff0fff0fff0fff0fff0031017f02ff03ff03ff03fe0fff0fff0f8101ff02ff03ff03ff03ff03ff03ff003004ff04ff0fff0fff0fff0fff0fff03ff0eff05ff05ff0fff0fff0fff0fff037d0f7d0f7d057d057d0f7d0f7d0f7d 47,
  .win .black (.node 27 17 none .knight (.knight 17) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f961fbb1f8f1fbb1fbf1fbf1fbf1fbf01001f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb08000c011f951f3d1f3d1f3d1f3d1f3d1f391f0d0040 0,
  .win .black (.node 15 23 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf003a0a011fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8e1fbf1fbf1fbf0c001f951fbb1fbf1fbf1fbf1fbf1fbf1f0d1f391f151f3d1f3d1f3d1f3d1f3d 31,
  .lost .black (.line 0) []
    0x1f0d1f0d1f0d0c0000401f3d1f3d1f3d1fbf1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f9701001f8f0a011f971fbf1fbf1f971fbf1fbf0a001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .lost .white (.line 1) [(967, (.node 5 6 none (.line 0) (.line 7) [])), (399, (.node 5 6 none (.line 0) (.line 1) [])), (399, (.node 5 6 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff03fe0fff05ff05ff0fff0fff04ff003002ff04ff05ff0fff0fff0fff0eff0031017f047f0eff0fff0fff0fff100000010020037d037d037d037d037d 7,
  .win .black (.node 14 12 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f971f8e0a001fbb1fbf1fbf1f8f08000001003f1f8f1f8f1f8e1fbf1f3d1f391f1500401f151f391f3d1f3d 4,
  .lost .black (.line 7) [(3697, (.node 40 56 none (.line 2) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f39000d1fbf1fbf1fbf1fbf1fbf1fbb004000011f8f1f8f1f8f1f8f1f8f1f87080108001fbf1fbf1fbf1fbf1f971fbb1f9508001fbf1fbf1fbf1f971fbf1f971fbb1fbf1fbf1fbf1f971fbf1f971fbf1fbf1fbf1fbf1f971fbf1f971fbf1fbf1fbf1fbf1f151f3d1f151f3d1f3d1f3d1f3d1f3d 49,
  .win .white (.node 31 37 none .knight (.knight 37) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff10000fff0fff0fff0fff0fff0fff0fff003100310f810fff0fff0fff0fff0fff000400300fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .win .white (.node 57 56 none (.line 1) (.line 2) [])
    0x037d037d037d037d037d027d00200f0103ff03ff03ff03ff03ff02ff01ff00310fff0fff0fff0fff0fff04ff04ff10000fff0fff0fff0fff05ff05ff00310fff0fff0fff0fff05ff05ff0fff00310fff0fff0fff05ff05ff0fff0fff00300fff0fff05ff05ff0fff0fff0fff0fff0fff057d057d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .white (.node 51 49 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d10000fff003000310031002000010f8103ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03fe0eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .white (.node 25 9 none (.line 3) (.line 0) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff0fff0fff05ff0eff00200eff0fff0fff0fff0fff0eff057f0001057f0fff0fff0fff0fff0fff03fe0f8110000f7d0f7d0f7d0f7d0e7d0028037d057d 8,
  .lost .white (.line 3) []
    0x0f7d00300f7d0f7d057d0f7d0f7d0f7d0fff00310fff05ff0fff0fff0fff0fff0fff003105ff0fff0fff0fff0fff0fff1000057f0eff0fff0fff0fff0fff0fff003003ff03ff03ff03ff03ff03ff03ff03ff00280eff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .lost .white (.line 5) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0eff00300eff0fff0fff0fff0fff0eff057f003110000fff0fff03fe03ff03ff03ff002003ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 32,
  .win .black (.node 47 37 none .knight (.knight 37) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d0c000c001fbf1fbf1fbf1fbf1fbf1fbf01000c011fbf1fbf1fbf1fbf1fbf1fbf0c010c01003f1fbf1fbf1fbf1fbf1fbf00401fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 31,
  .win .black (.node 49 25 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1f971fbf1fbf08001fbf1fbf1fbf1fbf1fbf1f971fbb00011fbb1fbf1fbf1fbf1fbf01001f9700011f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d 24,
  .win .black (.node 51 48 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f151f0d1f8f1f8f1f8f1f8f0c0000010001003f1fbf1fbf1fbf1fbf1fbf1fbb0a0100401fbf1fbf1fbf1fbf1fbf0a01003a1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 40,
  .lost .black (.line 7) [(1487, (.node 6 22 none (.line 2) (.line 1) []))]
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1f971f8f1f961fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f0040000108001fbb1fbf1fbf1fbf1fbf1f3908001f391f3d1f3d1f3d1f3d1f3d 15,
  .win .white (.node 11 9 none (.line 1) (.line 2) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff00040fff0eff0fff0fff0fff0fff0eff057f03fe057f03ff03ff03ff03ff002000010f8103ff0f7d0f7d0f7d0f7d0e7d057d1000057d 1,
  .win .white (.node 50 41 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d057d0e7d037d0e7d0fff0fff0fff0fff0eff002003ff057f0fff0fff03fe03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff003105ff0fff0fff0fff0fff05fe0eff00300eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .lost .white (.line 1) []
    0x0f7d0f7d10000030037d037d037d037d0fff0eff05ff003105ff0eff0fff0fff0fff00300eff00200eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 45 47 none (.line 0) (.line 3) [])
    0x00401f3d1f3d1f3d1f3d1f3d1f3d1f3d0c0108011fbf1fbf1fbf1fbf1fbf1fbf003f00010c001fbf1fbf1fbf1fbf1fbf1fbf0c001fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 42 41 none (.line 1) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f151f391f0d1f391fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f0800003f1f8f1fbf1fbf1fbf1fbf1fbb0a011f8f00401fbf1fbf1fbf1fbf08000c010c011fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 32,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a001fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a011f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f0c001fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f970c011fbf1f3d1f3d1f3d1f3d1f151f3d0c001f3d 16,
  .win .white (.node 55 62 none (.line 6) (.line 0) [])
    0x037d0f0110000f7d00280f7d0f7d0f7d002003ff00290eff0fff0fff0fff0fff0eff03ff0eff00280fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d00280f7d00300f7d0fff0fff0fff0fff0fff00290eff0fff0fff0fff0fff0fff0fff0eff0029100003ff03ff03ff03ff03ff03ff03ff00300fff0fff0fff0fff0fff0eff05ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0f7d0f7d0f7d057d0f7d0f7d0f7d037d 40,
  .win .black (.node 46 47 none (.line 0) (.line 2) [])
    0x1f0d1f391f151f3d1f3d1f3d1f3d1f3d1f8f1f9701001fbf1fbf1fbf1fbf1fbf003f0c001f8f1f8e1fbf1fbf1fbf1fbf00401f951fbb1fbf1fbf1fbf1fbf1fbf1fbf003a1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 39,
  .win .black (.node 28 55 none (.line 4) (.line 3) [])
    0x00401f151f391f3d1f3d1f3d1f3d1f3d003f0c010c010c001fbf1fbf1fbf1fbf1f8f00011fbb1fbf1fbf1fbf1fbf1fbf1f8e1fbb00011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 63,
  .win .black (.node 56 48 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f150c001fbf1fbf1fbf1fbf1fbf08000c01003f1fbf1fbf1fbf1fbf1fbf0a001f9500401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 40,
  .lost .black (.knight 22) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf003e003e1fbf1fbf1fbf1fbf1fbf1fbf00400c010c010c010c001f3d1f3d1f3d 7,
  .win .white (.node 41 49 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0e7d00310030057d0fff0fff0fff0fff0fff10000f8103ff0fff0fff0fff0fff0eff0fff003005ff0fff0fff0fff0fff0fff002003ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 50,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff00280fff0fff0fff0eff057f03ff00290e800f7d0f7d0f7d037c037d003010000f7d 1,
  .win .black (.node 26 5 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbb1fbb1fbb1fbb00011fbf1fbf1fbf1f930c001f8600011fbb1fbf1fbf1fbf00400c01003d1f0d1f0d1f0d1f0d1f0d 7,
  .win .black (.node 60 46 none (.line 5) (.line 1) [])
    0x1f391f0d1f3908001f3d1f3d1f3d1f3d1f971f8f00011fbb1fbf1fbf1fbf1fbf0040003f1f8e1fbf1fbf1fbf1fbf1fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf01001f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d 47,
  .lost .black (.line 5) []
    0x1f0d00401f391f3d1f3d1f3d1f3d1f3d08001f8f0c011f8f1f8f1f8f1f8f1f8f1f8f0a010c011fbf1fbf1fbf1fbf1fbf1f8e1fbb08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f9601001f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f97003a1f0d1f0d1f0d1f0d1f0d0c0000401f3d 1,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff002000290fff0fff0fff0fff0fff003000210fff0fff0fff0fff0fff0fff100000310fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 23,
  .lost .white (.line 5) []
    0x0f7d0f7d0f7d0f7d0e7d057d037d10000fff0fff03fe03ff03ff03ff002003ff0fff0fff0fff0fff0eff05ff003105ff0fff0fff0fff0fff05ff0eff00310eff0fff0fff0fff05fe0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 44 53 none (.line 4) (.line 3) [])
    0x1f391f1500401f151f391f3d1f3d1f3d1f8f1f8f003f1f8e1fbf1fbf1fbf1fbf1fbb0a011f8f08001fbb1fbf1fbf1fbf0a001fbb1f8f1fbb1f961fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 61,
  .lost .white (.line 0) []
    0x037d037d003010000f7d0f7d0f7d0f7d0eff05ff003105ff0eff00300fff0fff05ff0eff00200eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .black (.node 11 15 none (.line 0) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f151f3d1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf003f00010001000108001f8f1f8f1f8f00401f1501001f3d1f3d1f3d1f3d1f3d 7,
  .win .black (.node 14 62 none (.line 2) (.line 0) [])
    0x1f0d003d00401f3d1f3d1f3d1f3d1f3d1f9500010a011fbb1fbf1fbf1fbf1fbf1fbb00011fbb08001fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .white (.node 28 55 none (.line 4) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f8103ff03ff03ff03ff03ff03ff03ff004000010eff0fff0fff0fff0fff0fff0fff0eff00010fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .white (.node 3 1 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00040fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f0f7d0f7d0f7d0030003000010f011000 0,
  .lost .white (.line 3) [(4031, (.node 55 63 none (.line 2) (.line 0) []))]
    0x10000f7d0f7d0f7d0f7d0f7d0f7d0f7d00300021003100300fff0fff0fff0fff03ff0eff00280fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 44 30 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff00200fff0fff0fff0fff057f03ff00010eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff03ff00290eff0fff0fff0fff0fff0eff03fe0eff00280fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 31,
  .win .white (.node 55 37 none (.line 7) (.line 2) [])
    0x0030017d027d037d037d037d037d037d002801ff02ff03ff03ff03ff03ff03ff1000000100280fff0fff0fff0fff0fff0fff0eff0f810fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .win .white (.node 21 5 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff05ff0eff00200eff05ff0fff0fff0fff0e80057f0001057f0eff0fff0fff0fff0f7d10000f01037d037d037d037d037d 6,
  .win .white (.node 18 2 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00300fff0fff0fff0fff0fff05ff0eff00200eff05ff0fff0fff0fff0eff057f0001057f0e80037d037d037d037d037d0f0110000f7d 1,
  .win .black (.node 7 6 none (.line 1) (.line 0) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1fbf1fbb1f8f1fbb0a010a001fbf1fbf1fbf1f971f8f0a011fbf1fbf1fbf1fbf1fbf0c00003d00401f3d1f3d1f3d1f3d1f3d 5,
  .win .black (.node 22 30 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f970c000c011fbb1fbf1fbf1fbf1fbf1f8f003f00401fbf1fbf1fbf1fbf1fbf0c000c000c011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 29,
  .win .black (.node 34 48 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401fbf1fbf1fbf1fbf1fbf1fbf1f8e003f1fbf1fbf1fbf1fbf1fbf1fbb000110001fbf1fbf1fbf1fbf1fbf08001fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 43 61 none (.line 4) (.line 1) [])
    0x100000310f01037d037d037d037d037d04ff01ff01ff00010eff0fff0fff0fff04ff002902ff04ff00200fff0fff0fff0fff03ff00280fff05ff05ff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff0fff0fff05ff05ff0fff03ff0fff0fff0fff0fff0fff05ff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 12 33 none (.line 6) (.line 0) [])
    0x0f7d0f7d0f7d057d0f7d0f7d037d0f7d0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0004000103ff05ff0fff0fff0fff0fff00010eff03ff0eff0fff0fff0fff00200fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 32,
  .lost .white (.line 1) [(175, (.node 1 2 none (.line 0) (.line 1) [])), (175, (.node 1 2 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0eff0eff02ff04ff0fff0fff0fff0e8004ff0030017f047f0f7d0f7d0f7d0f7d100000010020037d 3,
  .win .black (.node 38 52 none (.line 6) (.line 3) [])
    0x1f3d1f391f1500400a001f391f3d1f3d1f8f1f8f1f8f003f1f8e1fbf1fbf1fbf1fbf1fbb00011f8e1f951fbb1fbf1fbf1fbf08001fbb1fbf1fbb1f971fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 30 31 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf004000160a011fbf1fbf1fbf1fbf1fbf003f0c000c0108001fbf1fbf1fbf1fbf1f8f1f951fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f151f3d1f3d1f3d1f3d 39,
  .win .black (.node 9 33 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f971fbb1f8f01001fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f9500011f951fbf1fbf1fbf1fbf1f971fbb00011fbb1fbf1fbf1fbf1f971fbf1fbf08001fbf1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d 32,
  .lost .black (.line 1) []
    0x1f3d00400c001f0d1f0d1f0d1f0d1f0d1fbb0a011fbf1f951fbb1fbf1fbf1fbf08001fbb1fbf0a001f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .white (.node 5 14 none (.line 4) (.line 6) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff057f03ff00040eff0fff0fff0fff0fff03ff0f81003100300fff0fff0fff0fff1000037d00280e7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 27 54 none (.line 4) (.line 5) [])
    0x057d037d10000e7d0f7d0f7d0f7d0f7d03ff0f81003100300fff0fff0fff0fff05ff03ff00010eff0fff0fff0fff0fff0eff03ff0eff00010fff0fff0fff0fff0fff03ff0fff0fff00200fff0fff0fff0fff03ff0fff0fff0fff05fe0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 47 61 none (.line 6) (.line 0) [])
    0x1f0d1f0d003d0c0100401f3d1f3d1f3d1fbb00011f851f851fbf1fbb1fbf1fbf08001f931f8b1f8b08001fbf1fbf1fbf1f971fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f0d1f3d1f3d1f3d1f3d 59,
  .win .black (.node 41 48 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401fbf1fbf1f8e1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb08001f8e1fbf1fbf1fbf1fbf1fbf1f9701001fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 29 15 none (.line 5) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05fe0fff0fff0fff0fff03ff0eff00200fff0fff0fff0fff0fff03ff00010eff0fff0fff0fff0fff0fff0f8100310031003100300fff0fff0fff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 33 1 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbb00011fbb1fbf1fbf1fbf1fbf1fbb0a0000011f971f3d1f0c1f0d1f0d1f0d1f0d003d0040 0,
  .win .black (.node 9 8 none (.line 1) (.line 2) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1f8f1f8f1f8f1f8f1f8f1f8f0c00003f1f3d1f3d1f3d1f3d1f3d010000140040 0,
  .win .black (.node 3 30 none (.line 4) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f08001fbf1fbf1fbf1fbf1fbf0040080100011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb00011fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d08001f3d1f3d1f3d 23,
  .win .white (.node 22 6 none (.line 3) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff00300eff00280fff0fff0fff0fff0500000100290eff0fff0fff0fff0fff10000f01037d037d037d037d037d037d 7,
  .win .white (.node 44 50 none .knight (.knight 50) [])
    0x0f7d0f7d0f7d0e7d057d037d057d100003ff03ff03ff03ff03ff0f81003103ff0fff0fff0fff000405ff03ff00200eff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05fe0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 56,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d057d0e7d037d00040fff0fff0fff0fff0eff057f03ff057f0fff0fff0fff0fff0fff03fe002010000fff0fff0fff0fff0eff05ff03fe05ff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .black (.node 4 3 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1f9701001f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f97003a1fbf1f0d1f0d1f0d0c00003d00401f3d1f3d 2,
  .win .black (.node 3 1 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a011fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a011fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0a011f8f1f971f3d1f3d1f3d1f0c08000001003d0040 0,
  .win .white (.node 25 10 none .knight (.knight 10) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff00040fff0fff0fff0fff0eff057e03ff00200eff03ff03ff03ff03ff03ff0f81003103ff0f7d0f7d0f7d0e7d057d037d057d1000 0,
  .win .white (.node 45 41 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d057d0e7d037d0e7d0fff0fff0fff0fff0eff057f03ff057f03ff03ff00200001000100010f8110000fff0fff0fff0fff0eff05ff003105ff0fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff00280fff0fff03ff0fff0fff05ff0fff0fff00290eff03ff0eff05ff0fff0fff0fff0eff002903ff057f0eff0fff0fff00280f7d10000030037d037d037d037d 5,
  .win .white (.node 20 4 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff00200eff05ff0fff0fff0fff0e8000280001057f0eff0fff0fff0f7d0f7d10000f01037d037d037d037d 5,
  .win .white (.node 20 11 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05fe0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff002003ff057f0eff0fff03ff03ff03ff03ff0f8103ff03ff03ff0f7d0f7d0e7d00281000057d0e7d0f7d 3,
  .win .white (.node 1 17 none (.line 2) (.line 0) [])
    0x0f7d057d0f7d0f7d0f7d0f7d037d0f7d0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff00040fff0fff0fff0fff0eff057f03ff057f0fff0fff0fff0fff0fff03fe0f8110000fff0fff0fff0fff0eff05ff000105ff0f7d0f7d0f7d0f7d057d0e7d00200e7d 16,
  .win .white (.node 21 13 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff00300fff0fff0fff0fff05ff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00310fff0fff05ff0fff0fff05ff0eff00310eff05ff0fff0fff0fff0eff057f0020057f0eff0fff0fff0fff03ff03ff0f8103fe0fff0fff0fff0fff0e7d057d1000057d0e7d0f7d0f7d0f7d 5,
  .win .white (.node 46 62 none (.line 2) (.line 0) [])
    0x037d0f01003110000f7d0f7d0f7d0f7d00300001003100310eff0fff0fff0fff04ff003002ff04ff05ff0fff0fff0fff0fff03ff03fe0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff0fff0fff05ff05ff0fff03ff0fff0fff0fff0fff0fff05ff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .black (.node 39 53 none (.line 6) (.line 3) [])
    0x1f391f1500401f151f391f3d1f3d1f3d0c000c01003f1f8f1f8f1f8f1f8f1f8f1fbb00011f8f1f951fbb1fbf1fbf1fbf08001fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb0c001fbb1f971fbf1fbf1fbf1fbb1f970c011f971fbb1fbf1fbf0a001f3d004008001f0d1f0d1f0d1f0d 5,
  .lost .black (.line 3) [(4023, (.node 47 54 none (.line 6) (.line 3) []))]
    0x1f151f391f151f391f3d1f3d1f3d1f3d004000171f8b1f8f1f8f1f8f1f8f1f8f08000c0108001fbb1fbf1fbf1fbf1fbf1f8b1f851fbb1fbf1fbf1fbf1fbf1fbf1f8f1f8b1f971fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1f971fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1f0d1f0d1f3d1f3d1f3d1f151f3d1f3d 55,
  .win .white (.node 41 48 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d10000fff0fff0fff0fff03fe03ff03ff0f810fff0fff0fff0fff0fff0eff002000310fff0fff0fff0fff0fff05ff0eff00310fff0fff0fff0fff05ff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00310fff0fff05ff0fff0fff0fff0fff00300f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 36 50 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d01001f1500401f151f391fbf1fbf1fbf1fbf1f8e003f1f8f1f8f1fbf1fbf1fbf1fbb00011f8f1f951fbb1fbf1fbf1fbf08001fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 58,
  .win .white (.node 0 2 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0eff00281000057f0eff037d037d037d037d037d0f0100010020 10,
  .win .white (.node 36 57 none (.line 6) (.line 0) [])
    0x037d037d037d037d037d037d0f0110000fff0fff0fff0fff0eff000103ff00020fff0fff0fff0fff00010eff03ff0eff0fff0fff0fff00200fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d00400c001f0d1f0d1f0d1fbf0c001fbb0a011f8f1f951fbb1fbf1fbf1fbf0a001fbb1f8e1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .white (.node 25 10 none .knight (.knight 10) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05fe0eff03ff00040fff0fff0fff0fff0eff057f03ff00200eff03ff03ff03ff03ff03ff0f81003103ff0f7d0f7d0f7d0e7d057d037d057d1000 0,
  .win .white (.node 46 62 none (.line 2) (.line 0) [])
    0x037d0f01003110000f7d0f7d0f7d0f7d00300001003100310eff0fff0fff0fff04ff003002fe04ff05ff0fff0fff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff0fff0fff05ff05ff0fff03ff0fff0fff0fff0fff0fff05ff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .white (.line 1) []
    0x0f7d0f7d10000030037d037d037d037d0fff0e80002903ff05fe0eff0fff0fff0fff00290eff03ff0eff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 25 33 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0a001f8f1f971fbf1fbf1fbf1fbf1fbf0100003f00401fbf1fbf1fbf1fbf1fbb1f950c001f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d 32,
  .win .black (.node 56 48 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f150c001fbf1fbf1fbf1fbf1fbf08000c01003f1fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0a001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 40,
  .lost .white (.line 7) []
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff0031003100200fff0fff0fff0fff100003ff00290eff0fff0fff0fff0fff037d0020037c0f7d0f7d0f7d0f7d0f7d 15,
  .lost .black (.line 2) [(2618, (.node 48 40 none (.line 3) (.line 2) [])), (2618, (.node 48 40 none (.line 3) (.line 2) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f391f111f0d1f8f1f8f1f8f1f8f1f8f1f8b1f830c001fbf1fbf1fbf1fbf1fbf1fbb0c000c011fbf1fbf1fbf1fbf1fbf1f8a0c010c011fbf1fbf1fbf1fbf1fbf1f930c0100401fbf1fbf1fbf1fbf1f971f971fbb1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1f3d1f3d1f151f151f3d1f3d1f3d1f3d 24,
  .win .white (.node 9 8 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0eff003003ff0fff03fe03ff03ff03ff03ff00300f810f7d0f7d0f7d0f7d0f7d0e7d00281000 0,
  .win .black (.node 26 5 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1f9708001fbf1fbf1f930a001f8b1f9300011fbf1fbf1fbf1f931f871f8700011fbb1fbf1fbf1fbf00400c01003d1f0d1f0d1f0d1f0d1f0d 7,
  .win .black (.node 62 55 none (.line 5) (.line 2) [])
    0x1f0d08001f391f3d1f3d1f3d1f3d1f3d003f0c010c0108001fbf1fbf1fbf1fbf00401f950a011fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .win .white (.node 28 14 none (.line 5) (.line 4) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d057d0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff00200fff0fff0fff0fff057f03ff00010eff0fff0fff0fff0fff03ff0f810031003100200fff0fff0fff057d037d10000e7d0f7d0f7d0f7d0f7d 5,
  .lost .white (.line 1) [(3938, (.node 60 61 none (.line 0) (.line 1) [])), (3938, (.node 60 61 none (.line 0) (.line 1) []))]
    0x1000003100310030037d037c0f7d0f7d04ff0031003000ff04ff0eff0fff0fff04ff02ff0eff02ff04ff05ff0fff0fff0fff03ff0fff03ff0fff0fff05ff0fff0fff03ff0fff03ff0fff0fff05ff05ff0fff03ff0fff03ff0fff0fff0fff05ff0fff03ff0fff03ff0fff0fff0fff0fff0f7d037d0f7d037d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 2) [(261, (.node 13 5 none (.line 3) (.line 0) []))]
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff00290fff0fff0fff0eff03ff0eff00290fff0fff0fff0eff0030003000210eff0fff0fff0fff037d037d10000f7d0f7d0f7d0f7d0f7d 5,
  .win .white (.node 11 15 none (.line 0) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05fe0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff057f00040fff0fff0fff0fff0fff0f81000100010001003003ff03ff03ff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .lost .white (.line 2) []
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d037d0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff00280eff057f03ff0fff0fff0fff0fff00300021003100300f7d0f7d0f7d0f7d0f7d0e7d057d1000 0,
  .win .black (.node 51 49 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d01001f151f0d1f151f8f1f8f1f8f1f8f08000001003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .black (.node 23 39 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d0a001f3d1f3d1f3d1f3d1fbf003a0a011fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f00011f951fbb1fbf1fbf1fbf1fbf1fbf0c001fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f151f3d1f3d1f3d 47,
  .win .white (.node 38 54 none (.line 2) (.line 1) [])
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d10000f8103ff03ff03fe0fff0fff0fff05ff000105ff0eff0fff0fff0fff0fff0eff00200eff05ff0fff0fff0fff0fff0fff00310fff0fff05ff0fff0fff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00300fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 55,
  .win .white (.node 8 1 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff000403ff0eff0fff0fff0fff0fff0e80057f03ff00200f7d0f7d0f7d0f7d0f7d10000f01037d 2,
  .win .black (.node 9 8 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf0a011fbb0a001f8f1f8f1f8f1f8f1f8f1f8f0a010c00003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .black (.node 55 62 none (.line 6) (.line 0) [])
    0x1f0d003d0c0100401f3d1f3d1f3d1f3d08001f851f841f911fbb1fbf1fbf1fbf1f931f8b1fbb1fbb08001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .white (.node 9 11 none (.line 0) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0fff05ff0eff0fff000405ff0fff0fff0fff0eff057f03fe057f0eff0fff03ff03ff03ff03ff0f810001002003ff0f7d0f7d0e7d057d1000057d0e7d0f7d 3,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d10000030037d037d037d0fff0fff0eff002903ff05ff0eff0fff00040fff00280eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 60,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d00280fff0fff05ff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff1000057f0eff0fff0fff0fff0fff0fff003003ff03ff03ff03ff03ff03ff03ff03ff05ff00040fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff037d0f7d0f7d057d0f7d0f7d0f7d0f7d 39,
  .win .white (.node 52 55 none (.line 0) (.line 3) [])
    0x1000057d00040f7d0f7d0f7d0f7d0f7d0f8100010001002003ff03ff03ff03ff03ff05fe0eff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f151f391f3d00381fbf1fbf1fbf1fbf1fbb0c0100401f971fbf1fbf1fbf1fbf1fbf0c0008001f8f1fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 49,
  .win .white (.node 10 8 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff0029050010000fff0fff0fff0fff0020003000010f810f7d0f7d0f7d0f7d0f7d0e7d057d037d 16,
  .win .white (.node 18 2 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d037d037d0f7d05ff0fff0fff0fff0fff03ff03ff0fff0fff05ff0fff0fff0fff03ff03ff0fff0fff0fff05ff0fff0fff03ff03ff0fff0fff0fff0fff05ff0fff03ff03ff0fff0fff0fff0fff0fff04ff003002ff04ff0fff0fff0fff0eff003000010031047f0f7d0f7d037c037d037d0f0100311000 0,
  .win .white (.node 38 54 none (.line 2) (.line 1) [])
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d10000f8100400fff0fff0fff0fff0fff05ff000105ff0eff0fff0fff0fff0fff0eff00200eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 55,
  .lost .white (.line 1) []
    0x00280f7d10000030037d037d037d037d0fff0eff05ff003105ff0eff0fff0fff0fff05ff0eff00200eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .white (.line 0) []
    0x0e7d037d00200f7d0f7d0f7d0f7d0f7d057f03ff0fff0eff0fff0fff0fff0fff03ff003010000fff0fff0fff0fff0fff05ff003000310eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 45,
  .win .black (.node 29 5 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1f961fbf1fbf08001fbb00011fbb1f971fbf1fbf1fbf1fbb0a0100011f971fbb1fbf1fbf1fbf1f3d0040003d1f0d1f0d1f0d1f0d1f0d 6,
  .win .black (.node 31 13 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf08001fbb1f8e1fbb1f971fbf1fbf1fbf010000011f8f1f971fbb1fbf1fbf1fbf1f8f1f8f003f1f8f1f8f1f8f1f8f1f8f1f391f1500401f151f391f3d1f3d1f3d 5,
  .win .white (.node 51 49 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d10000fff003000310031002000010f8103ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .white (.node 39 55 none (.line 2) (.line 5) [])
    0x037d10000e7d0f7d0f7d0f7d0f7d0f7d0f8103ff003103ff03ff03ff03ff03ff0001002900310fff0fff0fff0fff0fff00200eff00200fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .white (.node 54 62 none (.line 2) (.line 0) [])
    0x037d0f0110000f7d0f7d0f7d0f7d0f7d05ff003005ff0eff0fff0fff0fff0fff0eff0020002905ff0fff0fff0fff0fff0fff00280fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0eff05ff0fff0fff0fff0fff0fff0030057f0eff0fff0fff0fff0fff0fff002003ff03ff00280fff0fff0fff0fff100005ff00290fff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 31,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0fff0fff0fff05ff0eff03fe0eff0fff0fff0fff0fff0eff057f03ff057f0fff0fff0fff03fe03ff03ff002010000fff0fff0fff0fff0eff05ff003105ff0fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff05ff0fff0fff0fff0fff0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d 32,
  .win .black (.node 19 33 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf01001f971f8f1f971fbf1fbf1fbf1fbf1fbf1f8e003f00401fbf1fbf1fbf1fbf1fbb00011f8f1f951fbf1fbf1fbf1fbf08001fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d 32,
  .win .black (.node 63 61 none (.line 1) (.line 4) [])
    0x08000001003d0c011f0d1f0d1f0d1f0d1fbb1f950c010040003a1fbf1fbf1fbf1f971fbb0c001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 52,
  .win .white (.node 2 0 none (.line 1) (.line 3) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff00200eff0fff0fff0fff0fff0fff0fff04ff04ff100003ff03ff03ff03ff03ff02ff017f0001037d037d037d037d037d002000010f01 16,
  .win .white (.node 62 55 none (.line 5) (.line 2) [])
    0x037d00200e7d0f7d0f7d0f7d0f7d0f7d0f81003100300fff0fff0fff0fff0fff100005ff0eff0fff0fff0fff0fff0fff0fff0e8005ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05fe0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .win .black (.node 23 7 none (.line 3) (.line 0) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf0c000a001fbf1fbf1fbf1fbf0c001fbb08011fbf1fbf1fbf1fbf1fbf00010a011fbb1fbf1fbf1fbf1fbf1fbf003d00401f3d1f3d1f3d1f3d1f3d1f3d 6,
  .win .black (.node 9 1 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f0c001fbf1fbf1fbf1fbf0a001fbb1f8f0c011fbf1fbf1fbf1fbf1fbb0a010c001fbf1f0d1f0d1f0d1f0d1f0d1f0d003d0040 0,
  .win .white (.node 25 9 none (.line 3) (.line 0) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff0fff0fff05ff0eff00200eff0fff0fff0fff0fff0eff057f0001057f0fff0fff0fff0fff03fe03ff0f8110000f7d0f7d0f7d0f7d0e7d0028037d057d 8,
  .win .white (.node 18 25 none (.line 6) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0020003100310eff0fff0fff0fff0fff0eff002903ff100003ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff002003ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 32,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff00040fff0fff0fff0fff05ff0eff03ff0eff00280fff0fff0fff0eff057f03ff00290eff0fff0fff037d037d037d003010000f7d0f7d0f7d 3,
  .win .black (.node 37 5 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f0d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf0c001f8f1fbf1fbf1fbf1fbf1f971fbf00011f8f1fbf1fbf1fbf1fbf1f971f9300011f8b08001fbf1fbf1fbf1fbb1f9300011f871fbf1fbb1fbf1fbf1f0d1f0d003d0c0100401f3d1f3d1f3d 3,
  .win .black (.node 49 48 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401fbf1fbf1fbf1fbf0c000c010c00003f1fbf1fbf1fbf1fbf1fbf1fbb0c011f8f1fbf1fbf1fbf1fbf1fbf1f970c001f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1f3d1f151f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .white (.node 54 46 none (.line 3) (.line 1) [])
    0x0f7d0f7d00280f7d0f7d0f7d0f7d0f7d0f8000300fff0fff0fff0fff0fff0fff10000f810fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .lost .white (.line 1) []
    0x100000310020037d037d037d037d037d04ff01ff01ff04fe0eff0fff0fff0fff04ff002902ff04ff0fff0fff0fff0fff0fff03ff00280fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 29 30 none (.line 0) (.line 7) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0eff0031003100200fff0fff0fff0fff100003ff00290eff0fff0fff0fff0fff03ff0f81002003ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0f7d037d0f7d0f7d057d0f7d0f7d0f7d 39,
  .lost .black (.line 3) [(2532, (.node 31 39 none (.line 2) (.line 3) [])), (2532, (.node 31 39 none (.line 2) (.line 3) []))]
    0x1f3d1f3d1f3d1f151f151f3d1f3d1f3d1fbf1fbb1f971f971fbf1fbf1fbf1fbf00400c011f931fbf1fbf1fbf1fbf1fbf0c010c011f8b1fbf1f8f1f8f1f8f1f8f0c0008001fbb1fbf1fbf1fbf1fbf1fbf1f8f1f911fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f961fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .win .white (.node 14 15 none (.line 0) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0030003005ff0fff0fff0fff0fff0fff003100310eff0fff0fff0fff0fff0fff0f81003003ff03ff03ff03ff03ff03ff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 25 41 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f151f391f0d1f391fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf1fbf1fbf0c00003f00401fbf1fbf1fbf1fbf1fbb1f9500011f951fbf1fbf1fbf1fbf1f961fbb08001fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 40,
  .lost .white (.line 6) []
    0x017d037d0028027d037d037d037d037d02ff002903ff01ff02ff03ff03ff03ff1000002901ff0eff05ff0fff0fff0fff0eff0031002005ff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff05ff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 47,
  .win .black (.node 26 24 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf0a011f9700401fbf1fbf1fbf1fbf080008000001003f1fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8e1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 32,
  .lost .white (.line 6) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff03fe0fff0fff0fff0fff0fff0eff002803ff0fff0fff0fff0fff002803ff03ff00200f7d0f7d0f7d0f7d0f7d0e7d1000037d 1,
  .win .black (.node 35 14 none (.line 5) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf08001fbf1fbf1fbf1fbb0c011fbb00011fbf1fbf1fbf1fbf1f970c0100011fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f00401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .lost .black (.line 1) [(967, (.node 6 7 none (.line 0) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbb0a011fbf1fbf1fbf1fbf1fbf1fbf0a010a001fbf1fbf1fbf1fbf1fbf00400c001f0d1f0d1f0d1f0c1f3d1f3d 7,
  .lost .black (.line 1) [(3665, (.node 56 57 none (.line 0) (.line 1) [])), (3665, (.node 56 57 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d00400c010c010c001fbf1fbf1fbf1fbb0c010c010c010c001fbf1fbf1fbf1f971f931f821f8b1f931fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 59,
  .lost .black (.line 1) [(3657, (.node 56 57 none (.line 0) (.line 1) [])), (3657, (.node 56 57 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d00400c010c010c001fbf1fbf1fbf1fbb0c010c010c010c001fbf1fbf1fbf1f971f931f821f8b1f931fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1f971f971fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 59,
  .win .black (.node 44 53 none (.line 4) (.line 3) [])
    0x1f391f1500401f151f391f3d1f3d1f3d1f8f1f8f003f1f8e1fbf1fbf1fbf1fbf1fbb0a011f8f08001fbb1fbf1fbf1fbf0a001fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f961fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 61,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d0c000c010c011f3d00401f8f1f8f1f8f1f8f1f8f1f8f1f8f0c001fbf1fbf1fbf1fbf1fbf1fbb0a011f8f1fbf1fbf1fbf1fbf1fbf0a001fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .white (.node 2 1 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0e800fff0fff0fff0fff0eff057f003110000f7d0f7d0f7d0030003100200f01037d 8,
  .lost .white (.line 0) [(3691, (.node 58 57 none (.line 1) (.line 0) [])), (3691, (.node 58 57 none (.line 1) (.line 0) []))]
    0x037d037d037d037d037d0020003110000fff0fff0fff0eff04ff01ff003004ff0fff0fff0fff05ff0eff02ff0eff0eff0fff0fff05ff05fe0fff03ff0fff0fff0fff05ff0fff0fff0fff03fe0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 14 11 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb0a001fbf1fbf1fbf1fbb1f971f8e0a011fbb1fbf1f8f080000010001003f1f8f1f8f1f8f1f3d1f3d1f391f1500401f151f391f3d 3,
  .win .black (.node 8 1 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1f971fbb0c011fbb1fbf1fbf1fbf1fbf003a1f970c0108001f3d1f3d1f3d1f3d1f3d0040003d1f0d 2,
  .win .white (.node 22 23 none (.line 0) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0eff0fff05fe0fff0fff0fff0fff03ff003004ff0fff0fff0fff0fff0fff0f81003002ff03ff03ff03ff03ff03ff0031003102ff03fe0fff0fff0fff0fff1000047d047d0f7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 32 11 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff00200fff0fff05ff0eff03ff0eff00010fff0fff0fff0eff057f03ff00010eff0fff03ff03ff03ff03ff0f810031003100300f7d0f7d0e7d057d1000057d0e7d0f7d 3,
  .win .white (.node 57 59 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d10000f0100010020037d0fff0fff0e8005ff03fe00280eff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .white (.node 49 50 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0e7d057d037d057d0e7d0fff0fff00280fff10000f81002003ff0fff0fff0fff0eff05ff003005ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 51,
  .lost .white (.line 0) []
    0x037d037d037d037d037d002010000f7d0fff0fff0fff0eff05ff03ff05ff0e800fff0fff0fff05ff0eff03ff000405ff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 57,
  .win .white (.node 46 62 none (.line 2) (.line 1) [])
    0x10000f01037d037d037d037d037d037d0fff000100280eff0fff0fff0fff0fff003100300eff0fff0fff0fff0fff0fff003003ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 33 17 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbb1fbf1fbf1fbf1fbf1fbb1f9600011f971fbf1fbf1fbf1f8e1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb0a001f8f1f951f3d1f3d1f3d1f3d1f3d1f391f0d1f39 16,
  .win .black (.node 38 52 none (.line 6) (.line 3) [])
    0x1f3d1f391f1500400a001f391f3d1f3d1f8f1f8f1f8f003f1f8e1fbf1fbf1fbf1fbf1fbb00011f8f1f951fbb1fbf1fbf1fbf08001fbb1f8e1fbb1f971fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .white (.node 10 1 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d00280fff0fff0fff0fff0fff03ff0fff0fff00290fff0fff0fff0fff03ff0fff0fff0fff00290fff0fff0fff03ff0fff0fff0fff0fff00290fff0fff03ff0fff0fff0fff0fff0fff00290eff03ff0eff0fff0fff0fff0fff0eff002003ff057f0f7d0f7d0f7d0f7d0f7d037c0f011000 0,
  .win .black (.node 13 11 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1f8f1f8f0c000001003f0c001fbf1fbf1f3d1f3d1f39001400401f151f391f3d 3,
  .win .black (.node 9 8 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0c001f8f1fbf1fbf0c000c010c010c010c00003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .white (.node 5 4 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0eff002803ff057f0eff00300fff037d037d00200f0110000f7d0f7d0f7d 3,
  .win .white (.node 50 59 none (.line 4) (.line 1) [])
    0x0f7d0f7d0f7d10000f01003100300f7d0fff0fff0e8005ff03fe00200eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .white (.node 58 59 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d10000f010030037d037d0fff00300eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff000405ff0fff0fff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 60,
  .win .white (.node 1 17 none (.line 2) (.line 0) [])
    0x0f7d057d0f7d0f7d0f7d0f7d037d0f7d0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff00040fff0fff0fff0fff0eff057f03ff057f0fff0fff0fff0fff03fe03ff0f8110000fff0fff0fff0fff0eff05ff000105ff0f7d0f7d0f7d0f7d057d0e7d00200e7d 16,
  .win .black (.node 16 0 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbf1fbf1fbf1fbf1fbf003a008000011f3d1f3d1f3d1f3d1f3d1f3d0040003d 1,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1f971fbf1fbf1fbf08000c011fbb1f971fbf1fbf1fbf1fbb1fbf0c011f971fbb1fbf1f3d1f3d1f3d00400c001f0d1f0d1f0d 4,
  .win .white (.node 15 7 none (.line 3) (.line 0) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff00040fff00280fff0fff0fff0fff03ff0eff00290fff0fff0fff0fff0fff003000290eff0fff0fff0fff0fff0fff0f0110000f7d0f7d0f7d0f7d0f7d0f7d 6,
  .win .white (.node 34 33 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d057d0f7d0f7d037d0f7d0fff0fff0fff0fff05ff0eff03ff0e800fff0fff0fff0fff0eff057f003110000fff0fff0fff0fff003000200f8103ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 40,
  .win .white (.node 61 46 none .knight (.knight 46) [])
    0x100000310004003100300f7d0f7d0f7d0fff0031003100300fff0fff0fff0fff0fff0f810fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 29 5 none (.line 3) (.line 1) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff00200fff05ff05ff0fff0fff04ff0028000104ff05ff0fff0fff0fff047f017f0001047f0eff0fff0fff0fff100000310f01037d037d037d037d037d 7]

theorem lib9_ok : lib9.all Entry.ok = true := by decide +kernel

end Chess.Box
