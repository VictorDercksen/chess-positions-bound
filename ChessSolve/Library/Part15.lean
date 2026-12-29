import ChessSolve.BoxLost

set_option maxRecDepth 100000

namespace Chess.Box

def lib15 : List Entry := [
  .win .white (.node 61 54 none (.line 5) (.line 7) [])
    0x10000031002800300f7d0f7d0f7d0f7d0f800f8100300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 46 47 none (.line 0) (.line 3) [])
    0x1f3d1f391f151f3d1f3d1f3d1f3d1f3d00400c011fbb1fbf1fbf1fbf1fbf1fbf003f0c000c001fbf1fbf1fbf1fbf1fbf1f8e0c001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .white (.node 5 7 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff00280fff0fff0fff0fff0fff1000057f00290fff0fff0fff0fff0fff0f010001003000200f7d0f7d0f7d0f7d 15,
  .win .white (.node 14 15 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff10000fff00200fff0fff0fff0fff0fff00310fff0eff0fff0fff0fff0fff0fff0f81003000280fff0fff0fff0fff0fff037d047d047d0f7d0f7d0f7d0f7d0f7d 31,
  .win .black (.node 20 41 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f151f391f0d1f391fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf1fbf1fbf1f8e003f00401fbf1fbf1fbf1fbf1fbb00011f8f1f951fbf1fbf1fbf1fbf00011fbb1f8f1fbb1fbf1fbf1fbf08001fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 40,
  .win .black (.node 24 3 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf08001fbf1fbf08001fbb1f8f1fbb00011fbf1fbf1fbf1fbb0a011f8f00011fbb1fbf1f3d1f3d1f3d0040003d1f0d1f0d1f0d 4,
  .win .black (.node 29 30 none (.line 0) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f08001f8f1f8f1f8f1f8f1f8f00400c011f951fbb1fbf1fbf1fbf1fbf1fbb0c011fbb1f971fbf1fbf1fbf1fbf1f3d08001f3d1f3d1f151f3d1f3d1f3d 23,
  .win .black (.node 0 1 none (.line 0) (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb00400c011f971f3d1f3d1f3d1f3d0c000c01003d0800 10,
  .lost .black (.line 6) []
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f08001f8f1f8e1fbf1fbf1fbf1fbf00400c011f941fbb1fbf1fbf1fbf1fbf1fbb0c001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 31,
  .win .white (.node 30 31 none (.line 0) (.line 2) [])
    0x037d0f7d0f7d0f7d057d0f7d0f7d0f7d03ff0fff0fff05ff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff057f0eff0fff0fff0fff0fff0fff0f81003003ff03ff03ff03ff03ff03ff100000280eff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0f7d00300f7d0f7d0f7d0f7d0f7d0f7d 23,
  .win .white (.node 1 0 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280eff0fff0fff0fff0fff0fff0fff0028002910000f7d0f7d0f7d037c037d037d00300f01 8,
  .win .black (.node 40 32 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f151f151f3d1f3d1f0d1fbf1fbf1fbf1fbf1f971f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1f931f930c001f8f1f8f1f8f1f8f1f8f1f8b1f87003f1fbf1fbf1fbf1fbf1f8e1f8b1f850c011fbf1fbf1fbf1fbf1fbf08001fbf00401fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 16,
  .lost .black (.line 1) [(967, (.node 5 14 none (.line 4) (.line 1) [])), (407, (.node 5 14 none (.line 4) (.line 6) [])), (405, (.node 5 14 none (.line 4) (.line 6) [])), (396, (.node 5 14 none (.line 4) (.line 6) [])), (399, (.node 5 14 none (.line 4) (.line 6) [])), (397, (.node 5 14 none (.line 4) (.line 6) [])), (404, (.node 5 14 none (.line 4) (.line 6) [])), (411, (.node 5 14 none (.line 4) (.line 6) [])), (418, (.node 5 14 none (.line 4) (.line 6) [])), (425, (.node 5 14 none (.line 4) (.line 6) [])), (432, (.node 5 14 none (.line 4) (.line 6) []))]
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f151fbf1fbf1f8f1fbf1fbf1fbf1f971f9f1fbf1fbf1f8f1fbf1fbf1f971f9f1f971fbf1fbf1f8f1fbf1f971f9f1f971fbf1fbb1fbf1f8b1f971f9f1f971fbf1fbf1f970c001f871f9b1f971fbf1fbf1fbf1f8b00071f8f1f871f8b1f8f1f8f1f8f00400c0108001f091f0d1f0d1f0d1f0d 7,
  .win .white (.node 14 46 none (.line 2) (.line 1) [])
    0x0e7d0f7d0e7d057d0f7d0f7d0f7d0f7d057f0030057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff000105ff0eff0fff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff0fff00010fff0fff05ff0fff0fff0fff0fff00200fff0fff0fff05ff0fff0fff0f7d037d0f7d0f7d0f7d0f7d057d0f7d 47,
  .lost .white (.line 0) []
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff0fff0eff057f0030057f03ff03ff03ff03ff03ff03ff003010000fff0fff0fff0fff0eff0030003105ff0f7d0f7d0f7d0f7d0f7d0e7d037d0e7d 16,
  .win .black (.node 61 63 none (.line 0) (.line 2) [])
    0x003d000108000c010c001f3d1f3d1f3d00401f951fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .white (.node 53 46 none (.line 5) (.line 1) [])
    0x0e7d037d0e7d057d0f7d0f7d0f7d0f7d057f03ff00200eff0fff0fff0fff0fff10000f8103fe0fff0fff0fff0fff0fff002803ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05fe0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .win .black (.node 56 58 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d00400c01003d00010c001fbf0c000c010c011f851f851f911fbb1fbf1fbf1f971f931f8b1f8b1f931f971fbf1f971f971fbf1f8f1f8f1fbf1f971f971f971fbf1fbf1f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f0d1f3d1f3d 60,
  .win .black (.node 12 15 none (.line 0) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1fbf1fbf1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8f0a011fbb1fbf1fbf1fbf1fbf1fbf003f0001000108001f8f1f8f1f8f1f8f00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 7 6 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff057f003110000eff0fff0fff0fff0fff00200f01003100300f7d0f7d0f7d0f7d 13,
  .win .black (.node 12 9 none (.line 1) (.line 4) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf01001f971f8f1f971f8f1f8f1f8f080000010001003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d0040 0,
  .win .black (.node 44 53 none (.line 4) (.line 7) [])
    0x1f3900401f0d1f151f391f3d1f3d1f3d1f8f0801003f1f8e1fbf1fbf1fbf1fbf1fbb1f95080008001fbb1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .black (.node 20 41 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f0d1f391fbf1fbf1fbf1fbf1fbb0a001f8f1f971fbf1fbf1fbf1fbf1fbf1f8e003f00401fbf1fbf1fbf1fbf1fbb00011f8f1f951fbf1fbf1fbf1fbf00011fbb1f8f1fbb1fbf1fbf1fbf08001fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 40,
  .win .white (.node 9 25 none (.line 2) (.line 5) [])
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff0fff0eff057f0031100003ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff05fe000105ff0fff0fff0fff0fff0fff0eff00200eff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 32,
  .lost .black (.line 2) []
    0x0c001f0d1f0d1f0d1f0d1f0d1f0d1f0d00400a0100801fbf1fbf1fbf1fbf1fbf1fbf1fbb0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .white (.node 48 49 none (.line 0) (.line 7) [])
    0x0f7d0f7d0f7d0f7d0e7d1000037d057d03ff03ff03ff03ff003103ff0f8100200fff0fff0fff0fff0031002903ff05ff0fff0fff0fff0fff00200eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 58,
  .win .white (.node 10 24 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d057d057d0f7d0f7d0f7d0fff0fff0fff0fff05ff05ff0eff0fff0fff0fff0fff0fff0fff04ff0031100003ff03ff03ff03ff03ff02ff003100310fff0fff0fff0fff0fff0eff00300f810fff0fff0fff0fff0fff0eff000103ff0fff0fff0fff0fff0fff00200eff03ff0f7d0f7d0f7d0f7d057d0f7d0f7d037d 40,
  .win .white (.node 50 32 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d037d0fff0fff0fff0fff0fff00200eff03ff0fff0fff0fff0fff0fff0eff000103ff03ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff002810000fff0fff0fff0fff0fff0fff0e800fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 24,
  .win .white (.node 46 53 none (.line 6) (.line 3) [])
    0x0e7d057d1000057d0e7d0f7d0f7d0f7d03ff03ff0f8103ff03ff03ff03ff03ff0004002003ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03fe0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff002800290fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff1000003100300f7d0f7d0f7d0f7d0f7d 7,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf003a0a011fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf0c001f0d1f0d1f0d1f0d1f0d1f0d1f0d 15,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf0c001fbb1f971fbf1fbf1fbf1fbf1fbf0c011f971fbb1fbf1fbf1fbf1fbf1fbf080000401f3d1f3d1f3d1f3d1f3d1f3d 6,
  .win .white (.node 19 1 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff00200eff03ff00040fff0fff0fff0fff0eff000103ff057f0f7d0f7d0f7d0f7d0f7d037c0f011000 0,
  .lost .white (.line 3) [(2618, (.node 32 40 none (.line 2) (.line 3) [])), (2618, (.node 32 40 none (.line 2) (.line 3) []))]
    0x0f7d0f7d0f7d0f7d057d0e7d047d100003ff03ff03ff03ff03ff00ff0031003103ff03ff03ff03ff03ff02ff003100310fff0fff0fff0fff0fff04ff003000300fff0fff0fff0fff05ff0eff04ff03ff0fff0fff0fff05ff0fff05ff0eff03ff0fff0fff05ff0fff05ff0fff0fff03ff0f7d057d0f7d057d0f7d0f7d0f7d037d 56,
  .win .black (.node 18 9 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbb1f8e1fbb1fbf1fbf1fbf1fbf1fbb08001f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .win .black (.node 50 55 none (.line 0) (.line 3) [])
    0x00401f151f391f3d1f3d1f3d1f3d1f3d003f00010001000100010c001f8f1f8f1f8f1f9501001fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f151f3d 63,
  .win .white (.node 22 4 none (.line 7) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff00200eff03fe0eff0fff0fff0fff0fff0eff0001003100200eff0fff0fff0f7d0f7d10000f01037d037d037d037d 5,
  .lost .black (.line 5) []
    0x1f3d1f391f151f0d00401f391f3d1f3d1f8f1f8f1f8f080008011f8f1f8f1f8f1fbf1fbb1f9508001f941fbb1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .lost .white (.line 0) []
    0x037d003010000f7d0f7d0f7d0f7d0f7d05ff003105ff003100300fff0fff0fff0eff00310eff05ff0fff0fff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf08001fbb1f971fbf1fbf1fbf1fbf1fbf0c011f971fbb1fbf1fbf1fbf1fbf1fbf0c0000401f3d1f3d1f3d1f3d1f3d1f3d 6,
  .lost .black (.line 2) [(391, (.node 15 7 none (.line 3) (.line 0) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf0a001fbf1fbf1fbf1fbf1f8f0a000a011fbf1fbf1fbf1fbf1fbf0c000a011fbb1fbf1fbf1fbf1fbf1fbf00401f3d1f3d1f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 44 58 none (.line 6) (.line 1) [])
    0x0f7d0f7d0f7d0f7d10000f01037d037d0fff0fff0fff0e80000103ff00280eff0fff0fff0fff00200eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 59,
  .win .white (.node 47 55 none (.line 2) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f8103ff00280fff0fff0fff0fff0fff003005ff0eff0fff0fff0fff0fff0fff03ff000405ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff037d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .black (.node 27 17 none .knight (.knight 17) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf01001f971f8f1f971fbf1fbf1fbf1fbf1fbf1f8e003f1f8f1fbf1fbf1fbf1fbf1fbb08000c011f951f3d1f3d1f3d1f3d1f3d1f391f0d0040 0,
  .win .black (.node 58 62 none (.line 0) (.line 6) [])
    0x1f0d003d00010001000108001f0d1f0d00400c011f951fbb1fbf1fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .lost .white (.line 0) []
    0x037d037d002010000f7d0f7d0f7d0f7d0eff05ff03ff05ff0e800fff0fff0fff05ff0eff03ff000405ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .white (.line 6) []
    0x0f7d0f7d0f7d0f7d0f7d0030003100200fff0fff0fff0fff0fff0eff100000310fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff003003ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 49,
  .lost .white (.line 1) []
    0x057d037d057d00040f7d0f7d0f7d0f7d1000002003fe0fff0fff0fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05fe0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .black (.node 57 48 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3908001f0d1fbf1fbf1fbf1fbf1fbf1fbf0c00003f1fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 40,
  .win .white (.node 28 49 none (.line 6) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d100003ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff000103ff05ff0fff0fff0fff0fff00010eff03ff00040fff0fff0fff00200fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 39 12 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff00200fff0fff0fff0fff0fff05ff0fff0fff00010eff03fe0eff05ff0fff0fff0fff0eff000103ff057f0eff0fff0fff0fff0fff00300f8103ff03ff03ff03ff0f7d0e7d057d1000057d0e7d0f7d0f7d 4,
  .win .white (.node 14 15 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0eff002100300fff0fff0fff0fff100000290eff0fff0fff0fff0fff0fff0f81003003ff03ff03ff03ff03ff03ff037d057d0e7d0f7d0f7d0f7d0f7d0f7d 23,
  .lost .white (.line 1) [(3063, (.node 54 55 none (.line 0) (.line 2) []))]
    0x037d00300e7d0f7d0f7d0f7d0f7d0f7d1000003003ff03ff03ff03ff03ff03ff0fff00210eff0fff0fff0fff0fff0fff0fff0eff00290fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .black (.node 53 49 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f391f1500401f151f8f1f8f0800000100010001003f1f8f1fbf1fbf1fbf1fbf1fbb0a001f8e1f951fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .win .black (.node 55 62 none (.line 6) (.line 0) [])
    0x1f0d003d00401f3d1f3d1f3d1f3d1f3d08000c001f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .white (.node 49 9 none (.line 3) (.line 4) [])
    0x057d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff05ff0fff0fff0fff0fff00200fff0fff0fff05ff0fff0fff0fff00010fff0fff0fff0fff05ff0fff0fff00010fff0fff0fff0fff0fff05ff0eff00010eff0fff0fff0fff0fff0eff057f0001057f0fff0fff0fff0fff0fff00300f8103ff0f7d0f7d0f7d0f7d0e7d057d037d1000 0,
  .win .black (.node 3 1 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1f971fbb0c011fbb1fbf1fbf1fbf1fbf1fbb1f970c0100161f0d1f0d1f0d1f0d0c000001003d0040 0,
  .win .black (.node 34 16 none (.line 7) (.line 3) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbb1fbf1fbf1fbf1fbf1fbf1fbf0a01000100401fbf1fbf1fbf1fbf08000c010c01003f1fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1f3d1f3d1f3d1f3d1f3d1f151f391f0d 24,
  .win .black (.node 22 6 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf01001fbf1fbf1f971fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1f9700011f971fbb1fbf1fbf1fbf1fbf0040003d0c001f3d1f3d1f3d1f3d1f3d 7,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d037d03ff03ff03ff03ff03ff03ff03ff00200fff0fff0fff0fff0fff000405ff10000fff0fff0fff0fff0fff05ff0e800fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .black (.node 60 63 none (.line 0) (.line 2) [])
    0x003d000100010c001f0d1f0d1f0d1f0d0c011f851f8b1f8f1f8f1f8f1f8f1f8f00400c011f931fbf1fbf1fbf1fbf1fbf1fbf0c011f971f971fbf1fbf1fbf1fbf1fbf0c001fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f15 47,
  .win .black (.node 45 38 none (.line 5) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb1f8f01001f971fbf1fbf1fbf1fbf1f971f8f08001fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f961fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 39,
  .lost .white (.knight 50) []
    0x0f7d0f7d0f7d0e7d057d037d057d100003ff03ff03ff03ff03ff0004003103ff0fff0fff0fff0eff05ff03ff00200eff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05fe0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 56,
  .win .white (.node 51 49 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0004057d1000057d03ff03ff03ff03ff002000010f8103ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05fe0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 57,
  .win .white (.node 53 61 (some .queen) .push (.line 4) [])
    0x037d037d0001003100300f7d0f7d0f7d0eff05ff000210000eff0fff0fff0fff05ff0eff03ff0e800fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 52,
  .win .black (.node 34 48 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf010000011f8f1fbf1fbf1fbf1fbf1fbf08001fbb1f8f1fbf1fbf1fbf1fbf1f961fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .black (.node 7 14 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1fbf003a1f971fbf1fbf1fbf1fbf0c0100401f971fbb1fbf1fbf1fbf1fbf0c00003f1f8f1f8f1f8f1f8f1f8f1f8f08001f0d1f151f391f3d1f3d1f3d1f3d 22,
  .win .white (.node 40 50 none .knight (.knight 50) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f0010000fff0fff0fff0fff0fff0f810f8000310fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .white (.node 19 10 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff03fe0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff00290fff0fff03ff0fff0fff0fff0fff0fff00290eff03ff0eff05ff0fff0fff0fff0eff002003ff057f0eff03ff03ff03ff03ff03ff0f8103ff03ff0f7d0f7d0f7d0e7d057d1000057d0e7d 2,
  .lost .white (.line 1) []
    0x10000030037d037d037d037d037d037d0fff03ff00290eff0fff0fff0fff0fff003103ff0eff00280fff0fff0fff0fff003003ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 32 17 none .knight (.knight 17) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f01001fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf1fbf1fbf1f8e003f1f8f1fbf1fbf1fbf1fbf1fbb08000c011f951f3d1f3d1f3d1f3d1f3d1f391f0d0040 0,
  .win .white (.node 29 53 none (.line 2) (.line 3) [])
    0x0004057d1000057d0e7d0f7d0f7d0f7d03ff03ff0f8103ff03ff03ff03ff03ff0eff05ff000105ff0eff0fff0fff0fff05ff0eff00010eff05ff0fff0fff0fff0fff0fff00200fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 61,
  .win .white (.node 53 54 none (.line 0) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f81002003ff03ff03ff03ff03ff000203ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05fe0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 47 38 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0eff0fff0eff05ff0fff0fff0fff0fff0020003000310eff0fff0fff0fff0fff03ff0f8110000fff0fff0fff0fff0fff05ff03ff05ff0e800fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0f7d037d0f7d0f7d0f7d057d0f7d0f7d 37,
  .win .black (.node 39 46 none (.line 6) (.line 0) [])
    0x1f391f0d1f3908001f3d1f3d1f3d1f3d1f971f8f0a010c011fbf1fbf1fbf1fbf1f8f003f00400c011fbf1fbf1fbf1fbf08001f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d 45,
  .win .black (.node 19 13 none .knight (.knight 13) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb08001f8f1f9601001fbf1fbf1fbf1f8f0c01003f1f8f1f8f1f8f1f8f1f8f00401f151f0d1f151f391f3d1f3d1f3d 7,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f971fbb1fbf003a1fbf1fbf1fbf1fbf1fbb0c0100401f971fbf1fbf1fbf1fbf1fbf0c0008001f8f1fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d 41,
  .win .white (.node 51 54 none (.line 0) (.line 7) [])
    0x10000f7d00200e7d0f7d0f7d0f7d0f7d03ff0f8100010001002003ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 63,
  .win .black (.node 50 58 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d0040003d1f0d1f0d1fbf1fbf1fbf003a0a010c001f951fbb1fbf1fbf1fbf0a011fbb1f8f1fbb1f971fbf1fbf0a001fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .win .white (.node 6 7 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff00310fff05ff0fff0fff0fff0fff0fff003105ff0fff0fff0fff0fff0fff1000057f0eff0fff0fff0fff0fff0fff0f010030003100300f7d0f7d0f7d0f7d 15,
  .win .white (.node 55 54 none (.line 1) (.line 5) [])
    0x057d037d10000e7d0f7d0f7d0f7d0f7d00200f81003100300fff0fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03fe0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 57 48 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3908001f0d1fbf1fbf1fbf1fbf1fbf1fbb0c00003f1fbf1fbf1fbf1fbf1fbf1f8a0c010c011fbf1fbf1fbf1fbf1fbf1f930c0100401fbf1fbf1fbf1fbf1f971f971fbb1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1f3d1f151f151f3d1f3d1f3d1f3d1f3d 32,
  .lost .white (.line 4) []
    0x0020003100300f7d0f7d0f7d0f7d0f7d003110000eff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff00280fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 54,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f0c001fbf1fbf1fbf1fbf1fbf1fbb0a0000401fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1f3d1f3d1f3d1f3d1f3d1f3d0c001f3d 24,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d10000030037d0fff0fff0fff0fff0fff002903ff05ff0fff0fff0fff002800290eff03ff0eff0fff0fff0fff00290fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 58,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff05fe0fff0fff0fff0fff0fff1000057f00020fff0fff0fff0fff0fff003000300fff0fff0fff0fff0fff0fff037d057d0e7d0f7d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 31 23 none (.line 3) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f151f3d1f3d1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf08001f971fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f00400a001fbb1fbf1fbf1fbf1fbf1fbf1f3d00381f3d1f3d1f3d1f3d1f3d1f3d 15,
  .win .white (.node 30 13 none .knight (.knight 13) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00040fff0eff05ff0fff0fff0fff0eff002003fe057f0eff0fff0fff0fff03ff00310f8103ff03ff03ff03ff03ff1000057d037d057d0e7d0f7d0f7d0f7d 7,
  .win .black (.node 2 9 none (.line 6) (.line 3) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f97003a1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f9700400c011f8f1f8f1f8f1f8f1f8f1f8f003f0c001f3d1f3d1f3d1f3d1f3908001f0d1f15 17,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f0c001fbf1fbf1fbf1fbf1fbf08000a0000401fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 24,
  .lost .black (.line 0) []
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f0080003a1fbf1fbf1fbf1f0d1f0d080000401f3d1f3d1f3d1f3d 4,
  .win .white (.node 8 56 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d10000f010fff0fff0fff0fff0fff0eff002900010fff0fff0fff0fff0fff00200eff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00300f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 57,
  .win .white (.node 54 62 none (.line 2) (.line 1) [])
    0x10000f01037d037c0f7d0f7d0f7d0f7d0580003000290eff0fff0fff0fff0fff0eff03ff0eff00280fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d037d0fff0fff0fff0fff03fe03ff03ff00300fff0fff0fff0fff0fff0eff002910000fff0fff0fff0fff0fff00290e800fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .black (.node 10 3 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb0a001fbf1fbf1fbf003a1f971f8e08001fbb1fbf1f3d1f3d1f3d0040003d1f0d1f0d1f0d 4,
  .win .white (.node 38 14 none (.line 3) (.line 2) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d057d0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff00200fff0fff05ff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff00300f8103fe0fff0fff0fff0fff0fff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .lost .white (.knight 17) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff000400200fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0030003100311000 0,
  .win .black (.node 6 14 none (.line 2) (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf00401f8f0a001fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f1508001f151f391f3d1f3d1f3d1f3d 23,
  .win .black (.node 47 15 none (.line 3) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbb1fbf1fbf1fbf1fbf1fbf1fbf00011f9601001fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 60 63 none (.line 0) (.line 4) [])
    0x0f01000100010020037d037d037d037d003110000e800fff0fff0fff0fff0fff00300eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 54,
  .win .black (.node 45 47 none (.line 0) (.line 3) [])
    0x1f3d00380a001f3d1f3d1f3d1f3d1f3d00400a011fbb1fbf1fbf1fbf1fbf1fbf003f00010c001f8f1f8f1f8f1f8f1f8f1f8f1f951fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f151f3d1f3d 55,
  .win .black (.node 1 6 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1fbf01001f971fbf1fbf1fbf1fbf1f971f8e1f971fbb1fbf1fbf1fbf1fbf0040003d00010001000100010c001f0d 7,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f391f1500401f151f8f1f8f1f8f1f8f1f8f1f8f0c001f8f1fbf1fbf1fbf1fbf1fbb1f9501000a001fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .win .white (.node 58 62 none (.line 0) (.line 6) [])
    0x037d0f010001000100010020037d037d1000003105ff0eff0fff0fff0fff0fff0eff00300eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .white (.node 0 3 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0e80057e0030057f0eff0fff0f7d0f7d0f7d10000f01000100010030 4,
  .win .white (.node 18 16 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0028003000010f810fff0fff0fff0fff0fff0029002900310f7d0f7d0f7d0f7d0f7d0f7d0f7d1000 0,
  .win .white (.node 21 30 none (.line 4) (.line 6) [])
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff100003ff00200eff0fff0fff0fff0fff0eff0031003100200fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 11 9 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf01001f8f1fbb1fbf1fbf1fbf1fbf1fbb1f961f8f1f971f8f1f8f1f8f1f8f08000001003f1f8f1f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .win .white (.node 12 14 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff057f03fe057f0eff0fff0fff0fff0fff10000f810001002003ff03ff03ff03ff057d037d057d00040f7d0f7d0f7d0f7d 15,
  .win .white (.node 9 1 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff00040fff0fff0fff0fff0eff00300030057f037d037d037d037d037d037d0f011000 0,
  .win .black (.node 35 62 none (.line 4) (.line 1) [])
    0x0040003d1f0d1f0d1f0d1f0d1f0d1f0d1f951f8f00011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb00011fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 11 9 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f01001fbf1fbf1fbf1fbf1fbb1f961f8f1f971f8f1f8f1f8f1f8f08000001003f1f8f1f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .win .black (.node 3 11 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb1f970c000c011fbb1fbf1f8f1f8f1f8f1f8f003f00401fbf1fbf1f3d1f3d1f390c000c000c011f391f3d 10,
  .lost .black (.line 0) [(512, (.node 2 9 none (.line 6) (.line 0) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a011fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0a011f8f1f971f8f1f8f1f8f1f8f1f8f1f8f00011fbf1f3d1f3d1f3d1f3d1f3908000c010040 0,
  .win .white (.node 4 21 none .knight (.knight 21) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f810fff0fff0fff0fff0fff0fff0f800f800fff0fff0fff0fff0fff0f7d100000310004003100300f7d0f7d 6,
  .win .black (.node 27 54 none (.line 4) (.line 7) [])
    0x00401f0d1f151f391f3d1f3d1f3d1f3d1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f00011fbb1fbf1fbf1fbf1fbf1fbb1f8f010000011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf08001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 63,
  .win .black (.node 55 47 none (.line 3) (.line 0) [])
    0x1f0d08001f3d1f3d1f3d1f3d1f3d1f3d0c001fbf1fbb1fbf1fbf1fbf1fbf1fbf003f00401fbf1fbf1fbf1fbf1fbf1fbf0c000c011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 46,
  .win .white (.node 48 40 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d057d0e7d037d0fff0fff0fff0fff0fff0eff057f00300fff0fff0fff0fff03fe03ff03ff0f810fff0fff0fff0fff0fff0eff002910000fff0fff0fff0fff0fff00290e800fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 32,
  .win .black (.node 46 62 none (.line 2) (.line 0) [])
    0x1f0d003d00401f3d1f3d1f3d1f3d1f3d1f9500011f950c010c001fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .lost .black (.line 3) [(3130, (.node 49 48 none (.line 1) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f1500401fbf1fbf1fbf1fbf1fbf08000c000c001fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1f3d1f151f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .black (.node 14 11 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbb00801f8f1f971fbb1fbf1f8f080000010001003f1f8f1f8f1f8f1f3d1f3d1f391f1500401f151f391f3d 3,
  .lost .black (.line 1) [(3689, (.node 56 57 none (.line 0) (.line 1) [])), (3689, (.node 56 57 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d00400c010c001fbf1fbf1fbf1fbf1fbb1fbf1f851f851fbf1fbf1fbf1fbf1fbf08001fbb1f8b1fbf1fbf1fbf1fbf1fbf1fbf0c001f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 58,
  .win .white (.node 33 12 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff00200fff0fff05ff0eff03ff0eff00010fff0fff0fff0eff057f03ff00010eff0fff0fff03ff03ff03ff0f8103ff03ff03ff03ff0f7d0e7d057d1000057d00040f7d0f7d 4,
  .win .white (.node 28 30 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff057f0030057f0eff0fff0fff0fff0fff10000f810001003003ff03ff03ff03ff058003ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0f7d037d0f7d0f7d057d0f7d0f7d0f7d 31,
  .win .black (.node 4 6 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf01001fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003d00010c000c001f3d1f3d1f3d 7,
  .win .black (.node 12 14 none (.line 0) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f971f8e1f971fbb1fbf1fbf1fbf1fbf1f8f003f000108000c010c010c001fbf00401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .lost .black (.knight 21) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf0c000c011fbf1fbf1fbf1fbf1fbf1fbf1f3d00400c010c010c010c001f3d1f3d 6,
  .win .white (.node 14 15 none (.line 0) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff00280fff0fff0fff0fff03ff0eff00290fff0fff0fff0fff0fff03ff00290eff0fff0fff0fff0fff0fff0f81003003ff03ff03ff03ff03ff03ff100005000e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 13 22 none (.line 4) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf1f971fbf1fbf1fbf1fbb0c011fbb1f971fbf1fbf1fbf1fbf1f970c011f971fbb1fbf1fbf1fbf1fbf0040003f1f8e1fbf1fbf1fbf1fbf1fbf1f951f8f08001fbb1fbf1fbf1fbf1fbf1f391f0d1f391f151f3d1f3d1f3d1f3d 23,
  .win .white (.node 12 8 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff00290eff03ff0fff0fff0fff0fff0fff0eff002903ff03ff03ff03ff00200001000100010f810f7d0f7d0f7d0f7d0f7d0e7d057d1000 0,
  .lost .white (.line 6) []
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff03ff002003ff03ff03ff03ff03ff03ff100003ff00280eff0fff0fff0fff0fff0e8003ff0eff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 23,
  .win .white (.node 57 56 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d003000300f010fff0fff0fff0fff0fff0eff05fe10000fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf003a00161f8f0a001fbb1f3d1f3d1f3d1f3d00400c001f0d1f0d 3,
  .win .white (.node 9 25 none (.line 2) (.line 5) [])
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff0fff0eff057f0031100003ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff05ff000105ff0fff0fff0fff0fff05fe0eff00200eff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 32,
  .win .black (.node 58 49 none (.line 7) (.line 5) [])
    0x1f3d1f3d1f3d1f3d0c000a000c0100401fbf1fbf1fbf1fbf1fbf1fbf003f003e1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .black (.node 43 50 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f391f1500401f151f391fbf1fbf1fbf1fbf1f8e003f1f8f1f8f1fbf1fbf1fbf1fbb08000c011f951fbb1fbf1fbf1fbf1f971fbb0c011fbb1f971fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .win .white (.node 45 61 none (.line 2) (.line 1) [])
    0x100000310f010f7d0f7d0f7d0f7d0f7d0fff00210001003100300fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 0) []
    0x037d037d037d037d003010000f7d00280fff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff000403ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 58,
  .win .black (.node 27 17 none .knight (.knight 17) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf01001f971f8f1f971fbf1fbf1fbf1fbf1f8e1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb08000c011f951f3d1f3d1f3d1f3d1f3d1f391f0d0040 0,
  .win .black (.node 12 15 none (.line 0) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf1f971fbf1fbf1fbf1fbf0c011fbb1f971fbf1fbf1fbf1fbf1fbf0c011f971fbb1fbf1fbf1fbf1fbf1fbf003f0001000108001f8f1f8f1f8f1f8f00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .lost .black (.line 1) []
    0x1f3d1f3d00400c0108001f0d1f0d1f0d0c000c011f911f851f851f911fbb1fbf1fbf1f971f931f8b1f8b1f931f971fbf1f971f971fbf1f8f1f8f1fbf1f971f971f971fbf1fbf1f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f0d1f3d1f3d1f3d 61,
  .win .black (.node 53 50 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d01001f1500401f151f391f8f1f8f080000010001003f1f8f1f8f1fbf1fbf1fbf1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 58,
  .win .black (.node 48 51 none (.line 0) (.line 3) [])
    0x1f3d1f3d01001f1500401f151f391f3d1f8f1f8f1f8f1f8f003f0001000108001fbf1fbf1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 59,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0c000c0108010c011fbf1fbf1fbf1fbf1f3d0c000c0100401f3d1f3d1f3d1f3d 4,
  .lost .black (.line 6) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbb0c011fbb1f961fbf1fbf1fbf1fbf1f970c011f971fbb1fbf1fbf1fbf1fbf1f8f08001f8f1f8f1f8f1f8e1fbf1fbf00401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .win .white (.node 35 14 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d057d0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff00200fff0fff0fff0eff03ff0eff00010fff0fff0fff0fff057f03ff000100040fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff057d037d057d0e7d0f7d0f7d0f7d0f7d 15,
  .win .white (.node 13 15 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff00300fff0fff0fff0fff0fff1000057f0eff0fff0fff0fff0fff0fff0f810001002000300fff0fff0fff0fff037d057d0e7d0f7d0f7d0f7d0f7d0f7d 23,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d10000030037d0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff00040fff0fff0fff00040fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 58,
  .win .black (.node 52 49 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d00401f8f1f8f1f8f080000010001003f1f8f1fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f9701001f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .black (.node 21 49 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f391f1500401f151fbf1fbf1fbf1fbf1fbf0c00003f1f8f1fbf1fbf1fbf1fbf1fbb00011f8e1f951fbf1fbf1fbf1fbf00011fbb1fbf1fbb1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .win .black (.node 4 0 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a01003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a0100401f0d1f0d1f0d0c00000100010001003d 8,
  .win .black (.node 13 15 none (.line 0) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbb0a001fbf1fbf1fbf1fbf1fbf1f8f0a011fbb1fbf1fbf1fbf1fbf1fbf003f00010c001f8f1f8f1f8f1f8f1f8f004000141f391f3d1f3d1f3d1f3d1f3d 7,
  .lost .black (.line 4) []
    0x1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf1fbf1fbf080008001f8f1fbf1fbf1fbf1fbf1fbb1f94080100401fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 16,
  .win .white (.node 46 60 none (.line 6) (.line 0) [])
    0x037d037d037d0f0110000f7d0f7d0f7d0fff0eff000103ff00290eff0fff0fff0fff00200eff03ff0eff00200fff0fff05ff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .win .white (.node 12 8 none (.line 1) (.line 6) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff057f002003ff03ff03ff00200001000100010f810f7d0f7d0f7d0f7d0f7d0e7d1000037d 1,
  .lost .white (.line 1) []
    0x100000300f7d0f7d0f7d0f7d0f7d0f7d0fff00210fff0fff0fff0fff0fff0fff0fff002000290fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 30 54 none (.line 2) (.line 1) [])
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f9500011f951fbb1fbf1fbf1fbf1fbf010000011fbb1f971fbf1fbf1fbf1fbf1fbf08001fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 55,
  .win .white (.node 6 7 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0e8000290fff0fff0fff0fff0fff100000290eff0fff0fff0fff0fff0fff0f010030037d037c0f7d0f7d0f7d0f7d 15,
  .win .white (.node 37 32 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0eff002003ff03ff03ff003000010001000100010f810fff0fff0fff0fff0fff0eff003110000fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff05ff0fff0fff0fff0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d 24,
  .lost .white (.line 6) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00200eff0fff0fff0fff0fff0fff0fff0031002903fe03ff03ff03ff03ff03ff003103ff00200f7d0f7d0f7d0f7d0f7d0e7d1000037d 1,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0031002100200fff0fff0fff0fff0f7d100000300f7d0f7d0f7d0f7d0f7d 6,
  .lost .black (.line 5) []
    0x1f3d1f3d1f3d1f3d08000c010c011f391fbf1fbf1fbf1fbf1fbb0a011f8f00401f8f1f8f1f8f1f8f1f8f1f8f08001f8f1fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 48,
  .win .white (.node 45 61 none (.line 2) (.line 0) [])
    0x037d037d0f0110000f7d0f7d0f7d0f7d0eff05ff00010fff0eff0fff0fff0fff05ff0eff003000200fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .black (.line 0) []
    0x1f0d1f0d1f0d1f0d0c0000401f3d1f3d1fbf1fbf1fbb1f951f8f0a01003a1fbf1fbf1fbf1f971fbb1f8e1fbb0a011fbf1fbf1f971fbf1fbf1fbf1fbf1fbf0a001f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .lost .black (.knight 46) []
    0x00400c010c010c001f3d1f3d1f3d1f3d1fbf0c010c010c001fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 34 16 none (.line 7) (.line 2) [])
    0x0f7d057d057d0f7d0f7d0f7d0f7d037d0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff0fff0fff05ff00200eff03ff0fff0fff0fff0fff0fff04ff000103ff03ff03ff03ff03ff03ff02ff017f0f8103ff03ff03ff03ff03ff02ff01ff00310f7d0f7d0f7d0f7d0f7d00300f7d1000 0,
  .win .black (.node 50 59 none (.line 4) (.line 1) [])
    0x1f3d1f3d1f3d0040003d1f0d1f0d1f0d1fbf1fbf003a1f940c0008001fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 8 24 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f97003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f9700401f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb0a0000011fbf1fbf1fbf1fbf1fbf1fbf1fbb08001f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 32,
  .win .black (.node 23 7 none (.line 3) (.line 0) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f971f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbb1fbb1f971fbf1fbf1fbf1fbf00011f860c010c010c010c001fbf1fbf003d0c0100401f3d1f3d1f3d1f3d1f3d 5,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1f971fbb0c0108001fbf1fbf1fbf1fbf1fbb1f970c011fbf1fbb1fbf1fbf1fbf1f0d1f0d0c0000401f3d1f3d1f3d1f3d 4,
  .win .white (.node 55 54 none (.line 1) (.line 3) [])
    0x057d100000280e7d0f7d0f7d0f7d0f7d00300f8103ff03ff03ff03ff03ff03ff05ff000405ff0eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 62,
  .win .white (.node 12 14 none (.line 0) (.line 2) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff00280fff0fff0fff0eff03ff0eff00290fff0fff0fff0fff057f03ff00290eff0fff0fff0fff0fff03ff0f810001002003fe0fff0fff0fff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .lost .white (.line 2) []
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0eff0fff0fff0fff0fff0fff0fff03ff00280eff0fff0fff0fff0fff0fff002003ff03ff03ff03ff03ff03ff03ff100005ff00280fff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 31,
  .win .black (.node 61 52 none (.line 7) (.line 0) [])
    0x1f3d1f3908001f0d1f1500381f3d1f3d1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f950c000c011fbb1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 51,
  .win .black (.node 62 38 none (.line 3) (.line 1) [])
    0x1f3d08001f3d1f3d1f151f3d1f3d1f3d1fbb00011fbb1f971fbf1fbf1fbf1fbf1f9700011f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f9501001fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d 39,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971fbf0a001f971fbb1f8f01001f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1f3d1f3d00400c001f0d1f0d1f0d1f0d 5,
  .win .white (.node 56 57 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d10000f0100200fff0fff0fff0fff0fff002803ff05ff0fff0fff0fff00290fff0eff03ff0eff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 58,
  .win .black (.node 38 54 none (.line 2) (.line 1) [])
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d0040003f1f8e1fbf1fbf1fbf1fbf1fbf0a0000011f951fbb1fbf1fbf1fbf1fbf1fbb08001fbb1f961fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .black (.node 19 13 none .knight (.knight 13) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f961fbf1fbf1fbf1fbb08001f8f1f9701001fbf1fbf1fbf1f8f0c01003f1f8f1f8f1f8f1f8f1f8f00401f151f0d1f151f391f3d1f3d1f3d 7,
  .lost .black (.line 0) [(3882, (.node 61 60 none (.line 1) (.line 0) [])), (3882, (.node 61 60 none (.line 1) (.line 0) []))]
    0x1f0d1f0d0c000c010c0100401f3d1f3d1fbb1f911f800c000c010c011fbb1fbf1f971fbb1fbb1fbb1f8b1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1f971f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 58,
  .lost .black (.line 4) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf0a000c011fbf1fbf1fbf1fbf1fbf1fbf0c0100401fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1f3d1f3d1f3d1f3d1f3d1f3d0c001f3d 24,
  .win .black (.node 32 17 none .knight (.knight 17) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f01001fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf1fbf1f8e1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb08000c011f951f3d1f3d1f3d1f3d1f3d1f391f0d0040 0,
  .lost .black (.line 1) [(386, (.node 1 6 none (.line 0) (.line 1) [])), (386, (.node 1 6 none (.line 0) (.line 1) []))]
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f01001f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf00400c001f0d1f0d1f0d1f3d0c001f0d 7,
  .win .white (.node 24 10 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff0fff0fff05ff0eff03ff0eff00200fff0fff0fff0eff057f03ff00010eff03ff03ff03ff03ff03ff0f81003100300f7d0f7d0f7d0e7d057d1000057d0e7d 2,
  .win .white (.node 42 47 none (.line 0) (.line 2) [])
    0x037d0e7d0f7d0f7d0f7d0f7d0f7d0f7d03ff00200eff0fff0fff0fff0fff0fff0f810001000100010001003003ff03ff100000310eff0fff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d 39,
  .lost .white (.line 4) []
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff00200fff0fff0fff0eff057f03ff002900310fff0fff03ff03ff03ff002003ff003103ff03ff0f7d0e7d057d037d10000e7d0f7d0f7d 3,
  .win .black (.node 42 40 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d003c00401fbf1fbf1fbf1fbf1fbf1fbf0a010c011fbf1fbf1fbf1fbf1fbf0c000001003f1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .black (.node 40 34 none .knight (.knight 34) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf003f1fbf0c011fbf1fbf1fbf1fbf1fbf08001fbf00401fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 24,
  .win .black (.node 3 0 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a01003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a0100401f0d1f0d1f0d1f0d0c0000010001003d 8,
  .win .white (.node 31 21 none .knight (.knight 21) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff00310fff0f810fff0fff0fff0fff0fff10000fff00200fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 15,
  .win .black (.node 58 49 none (.line 7) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3908001f0d00401fbf1fbf0c000c010c010c01003f1f8f1fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .black (.node 50 58 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d0040003d1f0d1f0d1fbf1fbf1fbf003a0a010c001f951fbb1fbf1fbf1fbf0a011fbb1f8f1fbb1f971fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .win .black (.node 48 51 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f391f1500401f151f391f3d1f8f1f8f1f8f1f8f003f0001000108001fbf1fbf1fbb1f951f8f0a001fbb1fbf1fbf1fbf1f961fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 59,
  .win .black (.node 57 48 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3908001f0d1fbf1fbf1fbf1fbf1fbf1fbb0c00003f1fbf1fbf1fbf1f8e1f8f1f8b0c010c011fbf1fbf1fbf1fbf1fbf1f930c0100401fbf1fbf1fbf1fbf1f971f971fbb1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1f3d1f151f151f3d1f3d1f3d1f3d1f3d 32,
  .win .black (.node 34 48 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf010000011f8f1fbf1fbf1fbf1fbf1fbf08001fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f961fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .black (.node 25 49 none (.line 2) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3908001f3d00401f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb1f9500011f951fbf1fbf1fbf1fbf1f971fbb00011fbb1fbf1fbf1fbf1f971fbf1fbf08001fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .black (.node 41 57 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d0040003d1f0d1fbf1fbf1fbf1fbf003a0a0100011f951fbf1fbf1fbf1fbf0a011fbb0c001fbb1fbf1fbf1fbf0a011fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 58,
  .win .black (.node 54 55 none (.line 0) (.line 3) [])
    0x00400a001f391f3d1f3d1f3d1f3d1f3d003f0c001f8f1f8f1f8f1f8e1fbf1fbf1f8f0c001fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 40 32 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbf1fbf1fbf1fbf1fbf1fbb1f970c001f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f970c011fbf1fbf1fbf1fbf1fbf1f971fbf0c001fbf1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 24,
  .win .black (.node 27 6 none (.line 5) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf08001fbf1fbf1fbf1fbb1f8f1fbb00011fbf1fbf1fbf1fbf1f971f8f00011fbb1fbf1fbf1fbf1fbf0040003d0c010c010c010c010c001f3d 7,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb0a001fbf1fbf1fbf1fbb1f971f8e0a011fbb0c001fbf1f0d1f0d1f0d0c0000401f3d1f3d1f3d 3,
  .win .white (.node 9 8 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0e800fff0fff0fff0fff0fff0fff0eff057f100003ff03ff03ff03ff03ff03ff00300f810f7d0f7d0f7d0f7d0f7d0004057d037d 16,
  .win .black (.node 19 59 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d0040003d1f0d1f0d1f0d1fbf1fbf1fbb0a0100011f951fbb1fbf1fbf1fbf08001fbb00011fbb1f971fbf1fbf1fbf1fbf1fbf00011fbf1fbf1f971fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 60,
  .win .black (.node 54 62 none (.line 2) (.line 1) [])
    0x0040003d1f0d1f0d1f0c1f3d1f3d1f3d00140c000a001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 41 6 none (.line 5) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf08001fbf1fbf1f8f1fbf1fbf1fbf00011fbf1fbf1fbf1f8f1fbf1fbf00011fbf1fbf1fbf1fbb1f8f1fbb00011fbf1fbf1fbf1fbf0a001f8f00011fbb1fbf1fbf1fbf1fbf0040003d1f0d1f0d1f0d1f0d1f0d1f0d 7,
  .win .white (.node 35 8 none (.line 7) (.line 2) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00300fff0fff0fff0fff00200fff0fff00310fff0fff0fff0fff0fff00010eff00310fff0fff0fff0fff0fff0eff0001003103ff03ff03ff03ff03ff03ff03ff0f810f7d0f7d0f7d0f7d0f7d0e7d057d1000 0,
  .lost .white (.line 4) [(2608, (.node 50 41 none (.line 7) (.line 0) []))]
    0x0f7d0f7d0f7d0f7d057d0e7d00200e7d0fff0fff0fff0fff0eff00200031100003ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff05fe03ff05ff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 48,
  .lost .white (.line 6) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00310fff00280fff0fff0fff0fff0fff003100290fff0fff0fff0fff0fff0fff10000f7d00300f7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 35 11 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff00200fff0fff05ff0fff0fff05ff0eff00010eff05ff0fff0fff0fff0eff057f0001057f0eff0fff03ff03ff03ff03ff0f8103ff03ff03ff0f7d0f7d0e7d057d1000057d00040f7d 3,
  .lost .white (.line 0) []
    0x037d037d003010000f7d0f7d0f7d0f7d0eff002803ff05ff0031003100300fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .white (.line 1) []
    0x0f7d10000020037d037c0f7d0f7d0f7d0e8005ff03ff00280eff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 62,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff05ff0fff0fff05ff002803ff000405ff0fff0fff0fff0eff057f03ff057f0eff0fff0f7d0f7d0f7d10000030037d037d037d 4,
  .win .black (.node 25 1 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1f971fbb00011fbb1fbf1fbf1fbf1fbf1fbb1f97000100161f3d1f3d1f3d1f3d0c000c01003d0040 0,
  .win .black (.node 58 63 none (.line 0) (.line 2) [])
    0x003d00010001000100010c001f0c1f3d00400a011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .lost .white (.knight 45) []
    0x0f7d10000031003100300f7d0f7d0f7d0fff0fff0031003100300fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .black (.node 36 9 none (.line 7) (.line 0) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf08001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf00011fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb00011f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401f3d1f3d1f3d1f3d1f391f150c001f15 8,
  .win .black (.node 35 8 none (.line 7) (.line 2) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbb1f8e1fbf1fbf1fbf1fbf1fbf1fbb00011f8f1fbf1fbf1fbf1fbf0c000c010c01003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .lost .white (.knight 18) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0031003100300f7d0f7d0f7d0f7d1000003100310030 3,
  .win .white (.node 26 33 none (.line 6) (.line 0) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff0fff0eff057f0031057f0fff0fff0fff0fff0fff03fe0f8110000fff0fff0fff0fff0eff002003fe05ff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff05ff0fff0fff0fff0fff0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d 32,
  .win .black (.node 52 48 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401f8f1f8f1f8f0c00000100010001003f1fbf1fbf1fbf1fbf1fbf01001f951f8f1fbf1fbf1fbf1fbf1fbf1f961fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .black (.node 51 54 none (.line 0) (.line 1) [])
    0x1f150c001f151f391f3d1f3d1f3d1f3d0040003f0001000108001f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 55,
  .win .black (.node 49 25 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf0a001fbf1fbf08001fbf1fbf1fbf1fbf1fbf0a011fbb00011fbb1fbf1fbf1fbf1fbf1fbb0a0100011f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d 24,
  .win .black (.node 11 13 none (.line 0) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f9701001fbf1fbb1f971fbf1fbf1fbf1fbb1f971f8e1f971fbb1fbf1fbf1fbf1f8f1f8f003f000108001f8f1f8f1f8f1f391f1500401f151f391f3d1f3d1f3d 5,
  .win .white (.node 37 46 none (.line 4) (.line 1) [])
    0x0e7d037d0e7d057d0f7d0f7d0f7d0f7d057f03ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff03ff00200eff0fff0fff0fff0fff0eff03ff000405ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03fe0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 47,
  .win .white (.node 30 39 none (.line 4) (.line 3) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0e8005ff0fff0fff0fff0fff0fff1000057f0eff0fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03ff03ff03ff03ff00200eff0fff0fff0fff0fff0fff03ff0eff00290fff0fff0fff0fff0fff03ff0fff0fff00280fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .win .white (.node 11 15 none (.line 0) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff03ff057e0eff0fff0fff0fff0fff0fff0f81000100010001002000300fff0fff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 51 54 none (.line 0) (.line 1) [])
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d0040003f0001000108001f8f1f8f1f8f1f951f8f0a011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a001fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .black (.node 30 39 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d1fbf003a1f971fbf1fbf1fbf1fbf1fbf00401f971fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f08001fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .win .white (.node 45 61 none (.line 2) (.line 1) [])
    0x100000310f010f7d0f7d0f7d0f7d0f7d0fff002900010fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff00040fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 35 33 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d057d0f7d0f7d037d0f7d0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f0fff03fe03ff03ff002000010f8110000fff0fff0fff0fff0eff002903ff05ff0fff0fff0fff0fff00280eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 32,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbb1f971fbf1fbf0c001fbb1f970c011f971fbb1f3d1f3d1f3d1f3d004008001f0d1f0d 3,
  .lost .black (.line 3) [(1085, (.node 8 16 none (.line 2) (.line 3) [])), (1085, (.node 8 16 none (.line 2) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f97003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f9300401fbf1fbf1fbf1fbf1fbf1fbb0c000c011f8f1f8f1f8f1f8f1f8f1f8b1f8508001f3d1f3d1f3d1f3d1f3d1f111f111f0d 24,
  .win .white (.node 16 52 none (.line 4) (.line 5) [])
    0x0f7d0e7d057d037d10000e7d0f7d0f7d03ff03ff03ff0f81003100300fff0fff0fff0eff05ff03ff00010eff0fff0fff0fff05ff0eff03ff0eff00010fff0fff05ff0fff0fff03ff0fff0fff00010fff0fff0fff0fff03ff0fff0fff0fff00200fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 59,
  .win .white (.node 35 33 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d057d0f7d0f7d037d0f7d0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff03ff002000010f8110000fff0fff0fff0fff0eff002903ff05ff0fff0fff0fff0fff00280eff03ff0eff0fff0fff0fff0fff0fff0fff03fe0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 32,
  .win .black (.node 43 53 none .knight (.knight 53) [])
    0x00401f151f0d1f151f391f3d1f3d1f3d1f8f0c01003f1f8e1fbf1fbf1fbf1fbf1fbb08001f8f1f9501001fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 51 55 none (.line 0) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f81000100010001002003ff03ff03ff03fe00290eff0fff0fff0fff0fff0fff0fff0eff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 50 49 none (.line 1) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d057d03ff03ff03ff03ff03ff00200f8103ff0fff0fff0fff0fff0eff002803ff10000fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .white (.node 20 4 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff0fff0fff05ff000400300eff05ff0fff0fff0fff0eff057f0001057f0e800fff0fff037d037d037d0f0110000f7d0f7d0f7d 3,
  .win .black (.node 36 63 none (.line 4) (.line 0) [])
    0x003d00401f3d1f3d1f3d1f3d1f3d1f3d0c0100011fbb1fbf1fbf1fbf1fbf1fbf0c010a0100011fbf1fbf1fbf1fbf1fbf08001fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .win .black (.node 45 31 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbb08001fbf1fbf1fbf1fbf1fbf0c0000011fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f00401f951fbb1fbf1fbf1fbf1fbf1fbf1fbf003a1f971fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 23,
  .win .black (.node 11 13 none (.line 0) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf01001f971f8e1f971fbb1fbf1fbf1fbf1f8f1f8f003f000108001f8f1f8f1f8f1f391f1500401f151f391f3d1f3d1f3d 5,
  .lost .black (.line 5) []
    0x1f0d004000381f3d1f3d1f3d1f3d1f3d08001f8f1f8f1f8e1fbf1fbf1fbf1fbf1f8f0a001fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .black (.node 40 32 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f151f151f3d1f3d1f0d1fbf1fbf1fbf1fbf1f971f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1f931f930c001f8f1f8f1f8f1f8f1f8f1f8b1f87003f1fbf1fbf1f8e1f8f1f8f1f8b1f850c011fbf1fbf1fbf1fbf1fbf08001fbf00401fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 16,
  .win .white (.node 36 46 none .knight (.knight 46) [])
    0x1000037d0e7d0f7d0f7d0f7d0f7d0f7d057f003100200eff0fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff05ff03ff05ff00040fff0fff0fff0fff0eff03ff0eff05fe0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 48 40 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d057d0e7d037d0fff0fff0fff0fff0fff0eff057f00300fff0fff0fff03fe03ff03ff03ff0f810fff0fff0fff0fff0fff0eff002910000fff0fff0fff0fff0fff00290e800fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 32,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00280fff0fff05ff0fff0fff05ff002903ff000405ff0fff0fff0fff0eff057f03ff057f0eff0fff0f7d0f7d0f7d10000030037d037d037d 4,
  .lost .black (.line 0) [(3128, (.node 58 57 none (.line 1) (.line 4) [])), (3696, (.node 58 57 none (.line 1) (.line 0) [])), (3696, (.node 58 57 none (.line 1) (.line 0) []))]
    0x1f0d1f0d1f0d1f0d1f0d0800000100401fbf1fbf1fbf1fbb1f911f850c011fbb1fbf1fbf1fbf1f971f931f8b0c001f931fbf1fbf1f971f971fbf1f8e1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 49 51 none (.line 0) (.line 3) [])
    0x0f7d0f7d0e7d057d1000057d0e7d0f7d0fff03fe03ff03ff0f810001002003ff0fff0fff0eff002803fe05ff0eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .lost .white (.line 4) [(398, (.node 23 7 none (.line 3) (.line 0) []))]
    0x0f7d0f7d0f7d0f7d0f7d057d0f7d057d0fff0fff0fff0fff05ff0fff05ff0fff0fff0fff0fff05ff0fff05ff0fff0fff0fff0eff05ff0fff05ff0fff0fff0fff0020057f0eff05ff0fff0fff0fff0fff0020002101ff03ff03ff03ff03ff03ff000110000eff0fff0fff0fff0fff0fff03010e7d0f7d0f7d0f7d0f7d0f7d0f7d 14,
  .win .black (.node 32 26 none .knight (.knight 26) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf0c0001001fbf1fbf1fbf1fbf1fbf003f0c010c011fbf1fbf1fbf1fbf1fbf1fbf1fbf00401fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 16,
  .win .black (.node 6 7 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f151fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf0c001fbf1fbf1f971f971fbf1fbf1fbf0c011fbf1f971f971fbf1fbf1fbf1fbf0c011f971f971fbf1fbf1fbf1fbf00401f931f931fbf1fbf1fbf1fbf1fbf0c011f871f8b1f8f1f8f1f8f1f8f1f8f003d08001f091f0d1f0d1f0d1f0d1f0d 23,
  .win .black (.node 12 14 none (.line 0) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1f8e1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f000108000c010c010c001fbf00401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .win .black (.node 38 54 none (.line 2) (.line 1) [])
    0x1f151f0d0a001f391f3d1f3d1f3d1f3d0040003f1f8e1fbf1fbf1fbf1fbf1fbf1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb08001fbb1f971fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 55,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f0c001fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f970c011fbf1fbf1fbf1fbf1fbf1f971fbf0c011fbf1f3d1f3d1f3d1f151f3d1f3d0c001f3d 24,
  .lost .black (.line 6) []
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f08001f8f1f8f1f8f1f8e1fbf1fbf00400c011f951fbb1fbf1fbf1fbf1fbf1fbb0c001fbb1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 31,
  .win .white (.node 16 26 none .knight (.knight 26) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff10000fff0fff0fff0fff0fff0f81003100310fff0fff0fff0fff0fff0fff003100040fff0fff0fff0fff0fff0fff003000300f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 32,
  .win .white (.node 14 38 none (.line 2) (.line 1) [])
    0x0f7d037d0f7d0f7d057d0f7d0f7d0f7d0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff000105ff00040fff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff0fff00200fff0fff05ff0fff0fff0fff0f7d037d0f7d0f7d0f7d057d0f7d0f7d 39,
  .win .white (.node 12 15 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0e8000290fff0fff0fff0fff0fff100000290eff0fff0fff0fff0fff0fff0f8100010001003003ff03ff03ff03ff037d057d0e7d0f7d0f7d0f7d0f7d0f7d 23,
  .lost .white (.line 4) [(2608, (.node 57 41 none (.line 3) (.line 0) []))]
    0x0f7d0f7d0f7d0f7d0f7d0e7d00200e7d0fff0fff0fff0fff0eff00200001100003ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff05fe03ff05ff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 48,
  .win .black (.node 52 54 none (.line 0) (.line 3) [])
    0x1f1500401f151f391f3d1f3d1f3d1f3d1f8f003f000108001f8f1f8f1f8f1f8f1f951f8e1f951fbb1fbf1fbf1fbf1fbf1fbb1fbf01001f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .win .black (.node 13 22 none (.line 4) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c001fbb1f961fbf1fbf1fbf1fbf1f970c011f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8e1fbf1fbf1f951f8f08001fbb1fbf1fbf1fbf1fbf1f391f0d1f391f151f3d1f3d1f3d1f3d 23,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb08001fbb0c001fbf1fbf1fbf1fbb1f970c011f971fbb1fbf1f0d1f0d1f0d1f0d0c0000401f3d1f3d 2,
  .win .white (.node 18 16 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff00290fff00300fff0fff0fff0fff0fff0fff003000010f810fff0fff0fff0fff0fff0fff002100310f7d0f7d0f7d0f7d0f7d0f7d0f7d1000 0,
  .win .white (.node 21 22 none (.line 0) (.line 7) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff0031003100200fff0fff0fff0fff100003ff00290eff0fff0fff0fff0fff03ff0f81002003ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 31,
  .lost .white (.line 3) []
    0x0f7d00300f7d057d0f7d0f7d0f7d0f7d0fff003105ff0fff0fff0fff0fff0fff1000057f0eff0fff0fff0fff0fff0fff003003ff03ff03ff03ff03ff03ff03ff03ff00290eff0fff0fff0fff0fff0fff03ff0eff00280fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .win .black (.node 8 1 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a001fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0a011f8f08001f3d1f3d1f3d0a001f3d0040003d1f0d 2,
  .lost .black (.line 2) []
    0x1f0d1f3d1f3d1f3d1f151f3d1f3d1f3d1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf0c001f8f1f8f1f8f1f8f1f8f1f8f1f8f00400a011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a011fbf1fbf1fbf1fbf1fbf1f3d0c001f3d0a001f3d1f3d1f3d1f3d 23,
  .win .white (.node 17 16 none (.line 1) (.line 3) [])
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0e800fff0fff0fff0fff0fff0fff0eff057f10000fff0fff0fff0fff03fe03ff00300f810fff0fff0fff0fff0fff000405ff03ff0f7d0f7d0f7d0f7d0f7d057d0e7d037d 24,
  .win .white (.node 35 8 none (.line 7) (.line 2) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff0fff00010eff03fe0fff0fff0fff0fff0fff0eff000103ff0fff0fff0fff0fff0030003100310f810f7d0f7d0f7d0f7d0f7d0e7d057d1000 0,
  .win .white (.node 7 15 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff1000057f00280fff0fff0fff0fff0fff0f81003100200fff0fff0fff0fff0fff0030057d0e7d0f7d0f7d0f7d0f7d0f7d 23,
  .lost .white (.knight 41) []
    0x0f7d0f7d0f7d003000310031003110000fff0fff0fff0fff0fff0fff0f800f800fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 22 14 none (.line 3) (.line 0) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f08001fbf1fbf1fbf1fbf1fbf1f970c001fbf1fbb1fbf1fbf1fbf1fbf1f8f003f00401fbf1fbf1fbf1fbf1fbf1f150c000c011f391f3d1f3d1f3d1f3d 13,
  .lost .black (.line 1) []
    0x1f3d00400c001f0d1f0c1f3d1f3d1f3d003a0a011f8f1f951fbb1fbf1fbf1fbf0a001fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 62,
  .win .white (.node 37 58 none (.line 6) (.line 0) [])
    0x037d037d037d037d037d0f01003110000fff0fff0fff0eff000101fe003004ff0fff0fff0fff00010eff0eff0eff0eff0fff0fff00200fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .white (.node 3 17 none (.line 6) (.line 0) [])
    0x0f7d057d0f7d0f7d0f7d0f7d037d0f7d0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff00040fff0fff0fff0fff0eff057f03ff057f0fff0fff0fff0fff0fff03fe0f8110000fff0fff0fff0fff0eff000103ff05ff0f7d0f7d0f7d0f7d00200e7d037d0e7d 16,
  .lost .white (.line 6) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00200eff03fe0fff0fff0fff0fff0fff0031002903ff03ff03ff03ff03ff03ff003103ff00200f7d0f7d0f7d0f7d0f7d0e7d1000037d 1,
  .lost .white (.line 1) []
    0x0f7d10000030037d037d037d037d037d0e8005ff03ff05ff0eff0fff0fff0fff05ff0eff03ff000405fe0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 62,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c0100401fbf1fbf1fbf1fbf1fbf1fbf08010c001fbf1fbf1fbf1fbf1fbf0a0108001fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 40,
  .lost .black (.line 6) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1f961fbf1fbf1fbf1fbb0c011fbb1f971fbf1fbf1fbf1fbf1f970c011f971fbb1fbf1fbf1fbf1fbf1f8f08001f8f1f8f1f8f1f8e1fbf1fbf00401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .win .white (.node 19 10 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05fe0eff03ff0eff00280fff0fff0fff0eff002003ff00290eff0fff0fff0fff0fff03fe0f8103ff03ff0f7d0f7d0f7d0e7d057d1000057d0e7d 2,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb08001fbb1f971fbf1fbf0c001fbb1f970c011f971fbb1f3d1f3d1f3d1f3d00400c001f0d1f0d 3,
  .win .white (.node 52 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0004057d100003ff03ff03ff00200001000100010f810fff0fff0fff0fff0fff0eff05ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0f7d057d0f7d0f7d0f7d0f7d0f7d037d 56,
  .win .white (.node 49 1 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff00200eff00010eff0fff0fff0fff0fff0eff00290001057f0f7d0f7d0f7d0f7d0f7d10000f01037d 2,
  .win .black (.node 35 8 none (.line 7) (.line 2) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb000110001f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .black (.node 60 62 none (.line 0) (.line 1) [])
    0x0040003d00010c000c001f3d1f3d1f3d1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf01001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .black (.line 2) [(64, (.node 8 0 none (.line 3) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a001fbb1f8f1fbf1fbf1fbf1fbf0c000c0108010c001f3d1f3d1f3d1f3d1f3d1f3d1f3d0040 0,
  .win .black (.node 19 33 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf0a001fbb1f8e1fbb1fbf1fbf1fbf1fbf1fbb0a011f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb00011f8f1f951fbf1fbf1fbf1fbf08001fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d 32,
  .win .black (.node 8 26 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003f1fbb1fbf1fbf1fbf1fbf1fbf1fbf0a00000100401f8f1f8f1f8f1f8f1f8f1f8b1f870a001f0d1f0d1f0d1f0d1f0d1f091f050c00 16,
  .win .white (.node 56 57 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d10000f0100300fff0fff0fff0fff0fff002903ff05ff0fff0fff0fff002800290eff03ff0eff0fff0fff0fff00290fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 58,
  .win .white (.node 41 33 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d057d0f7d0f7d037d0f7d0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff0031003000300fff0fff0fff0fff0fff10000f8103ff0fff0fff0fff0fff0eff0031003005ff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff05ff0fff0fff0fff0fff0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d 34,
  .win .white (.node 29 15 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff00200fff0fff0fff0fff0fff004000010eff0fff0fff0fff0fff0fff0f8103fe0fff0fff0fff0fff0fff0fff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 20 2 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1f971f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf0a001f8f1fbf1fbf1fbf1fbf08001f931f8b0a011f931fbf1fbf1fbf1fbb00011f871f871f931f0d1f0d1f0d1f0d1f0d003d0c010040 0,
  .win .black (.node 51 30 none (.line 5) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf08001fbf1fbf1fbf1fbb1f8f1fbb00011fbf1fbf1fbf1fbf1f971f8f000101001fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 31,
  .lost .black (.line 0) [(3920, (.node 62 61 none (.line 1) (.line 0) [])), (3920, (.node 62 61 none (.line 1) (.line 0) []))]
    0x1f0d0800000100401f3d1f3d1f3d1f3d1f911f850c001f93003a1fbf1fbf1fbf1f931f8b1fbb1fbb1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .white (.node 25 11 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0fff05ff0eff0fff0eff00200fff0fff0fff0eff057f03fe00010eff0fff0fff0fff0fff03fe0f8103ff03ff03ff0f7d0f7d0e7d00281000057d0e7d0f7d 3,
  .win .white (.node 33 32 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d037d0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0eff057f03ff0fff0fff0fff0fff0020003100300f810fff0fff0fff0fff0fff0029058010000fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 24,
  .win .white (.node 54 30 none (.line 3) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff00200fff0fff05ff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff000403ff0eff05ff0fff0fff0fff0fff0f7d037d0f7d0f7d057d0f7d0f7d0f7d 31,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff00280fff0eff00200fff0fff0fff0eff057f0fff00290eff037d037d037d037d037d003010000f7d 1,
  .win .black (.node 58 49 none (.line 7) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f390a001f0d00401fbf1fbf1fbf1fbf0c000c01003f1f8f1fbf1fbf1fbf1fbf1fbb01001f8f1f951fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .black (.node 36 9 none (.line 7) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f961fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf08001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf00011fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb00011f8f1f971fbf1fbf1fbf1fbf0c000c01003f1f8f1f3d1f3d1f3d1f3d1f3900401f0d1f15 2,
  .win .white (.node 16 2 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d037d037d0f7d0f7d0fff0fff0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff05ff0fff0fff0fff002002ff02ff04ff00200fff0fff0eff0fff017f017f00010eff0f7d0f7d0f7d100000310f01037d037d 4,
  .win .white (.node 22 15 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff000405ff0fff0fff0fff0fff0fff03fe00200eff0fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03fe0fff0fff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 34 48 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401fbf1fbf1fbf0c000c010c010c01003f1fbf1fbf1fbf1fbf1fbf1fbb00011f8f1fbf1fbf1fbf1fbf1fbf08001fbb1f8f1fbf1fbf1fbf1fbf1f961fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .white (.node 30 62 none (.line 2) (.line 1) [])
    0x10000f01037d037d037d037d037c0f7d05ff000100280eff0fff0fff0fff0fff0eff00010eff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 54 55 none (.line 0) (.line 3) [])
    0x1000050000040f7d0f7d0f7d0f7d0f7d0f81003003ff03ff03ff03ff03ff03ff03ff05ff0eff0fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff037d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .white (.node 60 33 none (.line 7) (.line 5) [])
    0x0f7d0f7d0f7d00200f7d0f7d037d0f7d0fff0fff0fff0fff00010eff03ff0eff0fff0fff0fff0fff0eff0001002110000fff0fff0fff0fff0fff00200f8103ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 40,
  .win .black (.node 41 57 none (.line 2) (.line 0) [])
    0x1f0d1f0d1f0d1f0d1f0d1f0d003d00401fbf1fbf1fbf1fbf1fbb0a01000100141fbf1fbf1fbf1fbf0a001fbb0c001fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .black (.node 19 13 none .knight (.knight 13) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f961fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbb08001f8f1f9701001fbf1fbf1fbf1f8f0c01003f1f8f1f8f1f8f1f8f1f8f00401f151f0d1f151f391f3d1f3d1f3d 7,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f971f8e1f971fbb1fbf1fbf1fbf1fbf004008001f8e1fbf1fbf1fbf1fbf1fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf01001f0d1f391f151f3d1f3d1f3d1f3d 23,
  .win .white (.node 59 60 none (.line 0) (.line 1) [])
    0x0f7d0f7d10000f010030037d037d037d0fff0e8005ff03ff05ff0eff0fff0fff0fff05ff0eff03ff000405ff0fff0fff05ff0fff0fff03fe0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .white (.node 60 62 none (.line 0) (.line 1) [])
    0x10000f0100010020037c0f7d0f7d0f7d05ff03ff00290eff0fff0fff0fff0fff0eff03ff0eff00290fff0fff0fff0fff0fff03ff0fff0fff00290fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 38 53 none .knight (.knight 53) [])
    0x00401f151f0d1f151f391f3d1f3d1f3d1f8f0c01003f1f8f1f8f1f8f1f8f1f8f1fbb08001f8f1f941fbb1fbf1fbf1fbf1fbf01001f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 18 22 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1f970c011f971fbb1fbf1fbf1fbf1fbf0040003f00010001000108001f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1f391f0d1f391f151f3d1f3d1f3d1f3d 23,
  .lost .black (.line 0) []
    0x1f0d1f0d1f0d1f0d0c0000401f3d0a001fbf1fbf1fbb1f951f8f0a011fbb1fbf1fbf1fbf1f971fbb1f8f1fbb0a011fbf1fbf1f971fbf1fbf1f8f1fbf1fbf0a001f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 58,
  .win .black (.node 43 59 none (.line 2) (.line 0) [])
    0x1f0d1f0d1f0d1f0d003d00401f3d1f3d1fbf1fbf1fbb1f9500010a00003a1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 58,
  .win .black (.node 43 52 none (.line 4) (.line 3) [])
    0x1f3d1f391f1500400a001f391f3d1f3d1f8f1f8f1f8f003f1f8f1f8f1f8f1f8f1fbf1fbb1f951f8f08001fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f961fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 62 46 none (.line 3) (.line 1) [])
    0x1f3908001f391f151f3d1f3d1f3d1f3d1f9700011f971fbb1fbf1fbf1fbf1fbf0040003f1f8e1fbf1fbf1fbf1fbf1fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf01001f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d 47,
  .win .black (.node 42 50 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f391f1500401f151f391fbf1fbf1fbf1fbf1f8e003f1f8f1f8f1fbf1fbf1fbf1fbb1f9508001f951fbb1fbf1fbf1fbf1f971fbb0c011fbb1f971fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf1f971fbf1fbf1fbf1fbf0c001fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .win .black (.node 17 1 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1f971f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1f8e1f8f1fbf1fbf1fbf1fbf1f971f931f8b0c001f931fbf1fbf1fbf1fbb0c010c0100010c001f3d1f3d1f3d1f3d00400c01003d1f0d 3,
  .win .white (.node 24 10 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff03fe0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff00200fff0fff0fff0eff057f03ff00010eff03ff03ff03ff03ff03ff0f81003100300f7d0f7d0f7d0e7d057d1000057d0e7d 2,
  .lost .white (.line 0) []
    0x037d037d037d037d002010000f7d00280fff0fff0eff05ff003105ff0eff0fff0fff0fff05ff0eff00300eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .lost .white (.line 2) [(72, (.node 16 9 none (.line 5) (.line 2) []))]
    0x0f7d0f7d057d0f7d0f7d0f7d037d037d0fff0fff0fff05ff0fff0fff03ff03ff0fff0fff0fff0fff05ff0fff03ff03ff0fff0fff0fff0fff0fff05ff02ff03ff0fff0fff0fff0fff0fff0eff017f02ff0fff0fff0fff0fff0eff00200031002003ff03ff03ff03ff03ff02ff058110000f7d0f7d0f7d0f7d0e7d057d0e7d057d 8,
  .win .black (.node 22 15 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d0c001fbf1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf1f971fbf1fbf1fbf1fbf0c011fbb1f971fbf1fbf1fbf1fbf1fbf0c0108001fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8e1fbf1fbf1fbf1fbf00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 27 13 none (.line 5) (.line 2) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff00200fff0fff0fff0eff057f03ff00010eff0fff0fff0fff03ff03ff0f8103fe0fff0fff0fff0fff0e7d057d1000057d00040f7d0f7d0f7d 5,
  .win .black (.node 63 61 none (.line 1) (.line 2) [])
    0x08000001003d1f0d1f0d1f0d1f0d1f0d1fbb1f9500400a001fbb1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 53,
  .win .black (.node 27 6 none (.line 5) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf08001fbf1fbf1fbf1fbb1f8f1fbb00011fbf1fbf1fbf1fbf00801f8f00011fbb1fbf1fbf1fbf1fbf0040003d1f0d1f0d1f0d1f0d1f0d1f0d 7,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff03fe0eff00280fff0fff0fff0eff057f03ff00290eff00300fff037d037d037d003010000f7d0f7d0f7d 3,
  .win .black (.node 38 53 none .knight (.knight 53) [])
    0x00401f151f0d1f151f391f3d1f3d1f3d1f8f0c01003f1f8f1f8f1f8f1f8f1f8f1fbb08001f8f1f951fbb1fbf1fbf1fbf1fbf01001f8f1fbb1f961fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 17 1 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1f971f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f931f8a0c001f931fbf1fbf1fbf1fbb0c010c0100010c001f3d1f3d1f3d1f3d00400c01003d1f0d 3,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbb1f8f1fbb0a011fbf1fbf1fbf1fbb1f961f8f0a01003a1fbf1f0d1f0d1f0d1f0d0c0000401f3d1f3d 2,
  .win .white (.node 38 30 none (.line 3) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f0030057f0eff0fff0fff0fff0fff10000f8100040fff0fff0fff0fff0fff05ff03ff00280eff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 31,
  .win .white (.node 7 15 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00280fff0fff05ff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff1000057f0eff0fff0fff0fff0fff0fff0f81003100200fff0fff0fff0fff0fff0030057d0e7d0f7d0f7d0f7d0f7d0f7d 23,
  .lost .black (.line 4) []
    0x1f3d1f3d1f3d1f3d1f3d1f0c08001f0d1fbf1fbf1fbf1fbf1fbb0a011f8f00401fbf1fbf1fbf1fbf08000c010c011fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 48,
  .lost .white (.line 3) [(1477, (.node 15 23 none (.line 2) (.line 3) [])), (1477, (.node 15 23 none (.line 2) (.line 3) []))]
    0x0f7d0f7d0f7d0f7d057d057d0f7d0f7d0fff0fff0fff05ff05ff0fff0fff0fff0fff0eff05ff05ff0fff0fff0fff0fff1000003104ff0fff0fff0fff0fff0fff0031003102fe0fff0fff0fff0fff0fff003100300eff0fff0fff0fff0fff0fff003000ff02ff03ff03ff03ff03ff03ff037d047d0e7d0f7d0f7d0f7d0f7d0f7d 39,
  .win .black (.node 54 55 none (.line 0) (.line 3) [])
    0x00400a001f391f3d1f3d1f3d1f3d1f3d003f0c001f8f1f8f1f8f1f8f1f8e1fbf1f8f0c001fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 37 58 none (.line 6) (.line 0) [])
    0x037d037d037d037d037d0f01003110000fff0fff0fff0eff000101ff01ff04ff0fff0fff0fff000104ff02ff002804ff0fff0fff002005ff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 56,
  .win .white (.node 1 8 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0029057f10000fff0fff0fff0fff0020003100310f810f7d0f7d0f7d0f7d0f7d0e7d0020037d 16,
  .win .black (.node 35 49 none (.line 6) (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3900401f0d1f151fbf1fbf1fbf08000c010c01003f1f8f1fbf1fbf1fbf1fbf1fbb00011f8f1f951fbf1fbf1fbf1fbf08001fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 58,
  .lost .black (.line 0) [(157, (.node 3 2 none (.line 1) (.line 0) [])), (157, (.node 3 2 none (.line 1) (.line 0) []))]
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1f8f1fbf1f971fbf1fbf1fbf1f8f1fbf1f8f1fbf1f971f971fbf1fbf1f8f1fbf1f8f1fbf1fbf1f971fbf1fbf1f8f1fbf1f8f1fbf1fbf1fbf1f971f931f8b1fbb1f8b1f931fbf1fbf1fbb1f931f830c000c011f931f3d1f3d1f0c1f0d0c000c010c010040 0,
  .lost .black (.line 3) [(3834, (.node 50 58 none (.line 2) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d00401f0d1f0d1fbf1fbf1fbf1fbb08010c000c001fbb1fbf1fbf1fbf0a011fbb1f8f1fbb1fbf1fbf1fbf0a011fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 58,
  .win .black (.node 52 48 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401f8f1f8f1f8f0c00000100010001003f1fbf1fbf1fbf1fbf1fbf01001f951f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1f961fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .lost .black (.line 3) []
    0x00401f151f391f3d1f3d1f3d1f3d1f3d0c000c0108010c001fbf1fbf1fbf1fbf1f8f1f951fbb0a001fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f151f3d 63,
  .win .white (.node 12 14 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff03fe0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f810001002003ff03ff03ff03ff057d037d057d00040f7d0f7d0f7d0f7d 15,
  .win .white (.node 40 24 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d037d0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff00300fff0fff0fff0fff0fff0eff057f000103ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff002910000fff0fff0fff0fff0fff00290e800fff0f7d0f7d0f7d0f7d00280f7d0f7d0f7d 16,
  .win .black (.node 25 9 none (.line 3) (.line 0) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1fbf1fbb1f9700011f971fbf1fbf1fbf1f8e1f8f1f8f003f00401f3d1f3d1f3d1f3d1f391f151f0d1f15 8,
  .win .black (.node 55 62 none (.line 6) (.line 0) [])
    0x1f0d003d00401f3d1f3d1f3d1f3d1f3d08001f8f1f95003a1fbf1fbf1fbf1fbf1fbb1f8f01001f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .white (.node 54 55 none (.line 0) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f810030002903ff03ff03ff03ff03ff03ff00280eff00290fff0fff0fff0fff03ff0eff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 8 1 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff00200eff0eff02ff04ff0fff0fff0fff0eff047f017e017f00200f7d0f7d0f7d0f7d100000310f01037d 3,
  .win .black (.node 54 52 none (.line 1) (.line 3) [])
    0x1f3d1f391f1500401f151f391f3d1f3d1f8f08000001003f1f8f1f8f1f8f1f8f1fbf1fbb1f951f8e1f951fbb1fbf1fbf1fbf1f9701001fbf1fbb1f971fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb0a001fbf01001fbf1fbb1f971f8f0a011fbb1fbf1fbf1f0d1f0d1f0d0c0000401f3d1f3d1f3d 3,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf01001f971f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f0c001fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0a001f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 24,
  .win .black (.node 11 8 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f961f8f1f8f1f8f1f8f1f8f080000010001003f1f3d1f3d1f3d1f3d1f3d01001f150040 0,
  .lost .white (.line 2) []
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff03ff002000300fff0fff0fff0fff0fff05ff100000310eff0fff0fff0fff0fff0e000f7d0e7d057d0f7d0f7d0f7d0f7d 14,
  .win .black (.node 53 55 none (.line 0) (.line 2) [])
    0x1f0d1f151f391f3d1f3d1f3d1f3d1f3d003f00010c0008001fbf1fbf1fbf1fbf004000140a011fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .win .black (.node 45 61 none (.line 2) (.line 1) [])
    0x00400c01003d1f0d1f0d1f0c1f3d1f3d1f910c0100010c001fbb1fbf1fbf1fbf1f931f8b0c001f931fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1f971fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1f971fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1f971f3d1f0d1f0d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 25 9 none (.line 3) (.line 0) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1fbf1fbb1f9700011f971fbf1fbf1fbf1fbf1fbf1000003f00401f3d1f3d1f3d1f3d1f391f151f0d1f15 8,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb08001fbb1f971fbf1fbf1fbf1fbb1f970c011f971fbb1fbf1f0d1f0d1f0d1f0d0c0000401f3d0a00 2,
  .lost .black (.line 1) []
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb0c010c001f971fbf1fbf1fbf1fbf1fbf00400c001f8f1fbf1fbf1fbf1fbf1fbb1fbf1f8f1f951f3d1f3d1f3d1f3d1f3d08001f0d1f39 18,
  .win .white (.node 34 58 none (.line 2) (.line 0) [])
    0x037d037d037d037d037d0f0110000f7d0fff0fff0fff0eff05ff000100290eff0fff0fff0fff05ff0eff00010eff00200fff0fff05fe0fff0fff00300fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 57,
  .win .white (.node 32 50 none (.line 4) (.line 3) [])
    0x0f7d0f7d0f7d0e7d057d1000057d0e7d03ff03ff03ff03ff03ff0f8103ff03ff0fff0fff0fff0eff05ff03ff000100040fff0fff0fff05ff0eff03fe0eff00200fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .win .black (.node 12 14 none (.line 0) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f000108000c010c010c001fbf00401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .win .black (.node 24 8 none (.line 3) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf08001fbb08001fbf1fbf1fbf1fbf1fbf0c010a0100011f8f1f8f1f8f1f8f1f8f0c011f8f003f1f3d1f3d1f3d1f3d1f3d1f3900401f0d 1,
  .win .black (.node 9 1 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1f970a0108001fbb1fbf1fbf1fbf1fbf1fbb1f970c001f971f3d1f3d1f3d1f3d1f3d0040003d1f0d 2,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf0a011f9700401fbf1fbf1fbf1fbf0a001f8f1f8f08001fbf1fbf1fbf1fbf1fbf1fbb1f950c001fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 32,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1f970c011f971fbb1fbf1fbf1fbf1fbf004008001f8f1f8f1f8e1fbf1fbf1fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8e1fbb1f971fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 31,
  .win .white (.node 44 30 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff00200fff0fff0fff0fff057f03ff00010eff0fff0fff0fff0fff10000f8103fe0fff0fff0fff0fff0fff05ff03ff05ff00040fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0f7d037d0f7d0f7d057d0f7d0f7d0f7d 31,
  .win .white (.node 0 2 none (.line 0) (.line 7) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff00300eff05ff0fff0fff0fff0e8010000031057f0eff037d037d037d037d00310f0100010020 11,
  .win .black (.node 61 63 none (.line 0) (.line 2) [])
    0x003d000108001f0d1f0d1f0d1f0d1f0d00011f851f8b1f8f1f8f1f8f1f8f1f8f00401f931f931fbf1fbf1fbf1fbf1fbf1fbf1fbb08001f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 47,
  .win .black (.node 1 8 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f97003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f9700401fbf1fbf1fbf1fbf1fbf0c000c01003f1f3d1f3d1f3d1f3d1f3d1f3908001f0d 16,
  .win .white (.node 40 56 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d10000f010fff0fff0fff0fff0fff0eff002900010fff0fff0fff0fff0fff00210eff00300fff0fff0fff0fff002800300fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 57,
  .win .white (.node 54 62 none (.line 2) (.line 1) [])
    0x10000f01037d037d037d037d037d037d0fff003000290eff0fff0fff0fff0fff003103ff0eff00280fff0fff0fff0fff003003ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 38 54 none (.line 2) (.line 1) [])
    0x1f151f0d0a001f391f3d1f3d1f3d1f3d0040003f1f8f1f8e1fbf1fbf1fbf1fbf1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb08001fbb1f971fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 55,
  .win .black (.node 45 38 none (.line 5) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f08001fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f00401f8f0a011fbb1fbf1fbf1fbf1fbf1fbb0c010c0108001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 31,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d00400c001f0d1f0d1f0d1fbf1fbf1fbb0a011f8f1f951fbb1fbf1fbf1fbf0a001fbb1f8f1fbb1f971fbf1fbf1fbf1fbf01001f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 60,
  .win .white (.node 26 58 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d100000310f01037d037d0fff0fff0eff0fff01ff000104ff0eff0fff0fff0fff002002ff000104ff05ff0fff0fff0fff0fff03ff00010fff05ff0fff0fff0fff0fff03ff00300fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0f7d0f7d0f7d0f7d037d037d0f7d0f7d 60,
  .win .white (.node 14 15 none (.line 0) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d057d0f7d03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff003005ff0fff0fff0fff0fff0fff03ff00310eff0fff0fff0fff0fff0fff0f810030003100300fff0fff0fff0fff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 9 17 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003f00401fbf1fbf1fbf1fbf1fbf1fbf0c00003e1f3d1f3d1f3d1f3d1f3d0a001f3d1f3d 16,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf0a001f8f1fbf1fbf1fbf1fbf1fbf1f931f8b0a011f931fbf1fbf1fbf1fbb1f921f871f871f931f0d1f0d1f0d1f0d1f0d08000c010040 0,
  .win .black (.node 34 33 none (.line 1) (.line 4) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f0800003f1f8f1fbf1fbf1fbf1fbf1fbb0a011f8f00401fbf1fbf1fbf1fbf08000c010c011fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 24,
  .lost .white (.line 2) [(1563, (.node 32 24 none (.line 3) (.line 2) [])), (1563, (.node 32 24 none (.line 3) (.line 2) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff05fe0eff03ff0fff0fff0fff0fff0fff0eff047f03ff0fff0fff0fff0fff0fff0eff0020003003ff03ff03ff03ff0fff02ff003100310fff0fff0fff0fff0fff04ff003110000fff0fff0fff0fff05ff05ff0eff0fff0f7d0f7d0f7d057d057d0f7d0f7d0f7d 16,
  .win .black (.node 49 48 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401f8f1f8f1f8f1f8f1f8f1f8f0c00003f1fbf1fbf1fbf1fbf1fbf1fbb0c010c011fbf1fbf1fbf1fbf1fbf1f970c000c001fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 38 22 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff03fe0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff00200eff05fe0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff10000f8100300fff0fff0fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 23,
  .lost .black (.line 5) []
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1f9708000c011fbb1fbf1fbf1fbf1f971fbb1f870a0100401f8f1f8f1f8f1f8b1f871f8f0a011f8b1f0d1f0d1f0d1f0d1f090a001f0d1f05 16,
  .win .white (.node 37 39 none (.line 0) (.line 2) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d03fe0eff05ff0fff0fff0fff0fff0fff03ff057f0eff0fff0fff0fff0fff0fff0f810001002000200fff0fff0fff0fff100005ff00290fff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 31,
  .lost .black (.line 5) []
    0x1f0d00401f391f3d1f3d1f3d1f3d1f3d08001f8f1f8f0a001fbf1fbf1fbf1fbf1f8f0a001fbb1fbf1fbf1fbf1fbf1fbf1f8e1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .white (.node 28 49 none (.line 6) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d100003ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff0001003105ff0fff0fff0fff0fff00010eff00310eff0fff0fff0fff00200fff0fff00310fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 0) [(3128, (.node 57 56 none (.line 1) (.line 2) []))]
    0x0f7d0f7d037c037d037d037d003010000fff0fff0fff0fff0fff002800290fff0fff0fff0fff0fff0fff00290eff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 0) [(430, (.node 7 6 none (.line 1) (.line 0) [])), (430, (.node 7 6 none (.line 1) (.line 0) []))]
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff05ff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff04ff02ff00fe04ff05ff0fff0fff0fff00300031003100310eff0fff0fff0fff00300031003110000f7d0f7d0f7d0f7d 4,
  .lost .white (.line 0) [(438, (.node 7 6 none (.line 1) (.line 0) [])), (438, (.node 7 6 none (.line 1) (.line 0) []))]
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff03ff0fff0fff0fff0fff05ff05ff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff04ff02ff00fe04ff05ff0fff0fff0fff00300031003100310eff0fff0fff0fff00300031003110000f7d0f7d0f7d0f7d 4,
  .win .white (.node 19 10 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05fe0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff00280fff0fff0fff0eff002003ff00290eff0fff0fff0fff0fff03fe0f8103ff03ff0f7d0f7d0f7d0e7d057d1000057d0e7d 2,
  .lost .white (.line 2) []
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0eff00280fff0fff0fff0fff0fff03ff00290eff0fff0fff0fff0fff0fff003003ff03ff03ff03ff03ff03ff03ff10000f7d0031003100300f7d0f7d0f7d 7,
  .win .black (.node 61 62 none (.line 0) (.line 6) [])
    0x1f0d003d08000c010c001f3d1f3d1f3d00400c011f951fbb1fbf1fbf1fbf1fbf003a1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .lost .black (.line 1) [(404, (.node 5 6 none (.line 0) (.line 1) [])), (404, (.node 5 6 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f961f971fbf1fbf1fbb1fbb1f8b1fbb1f971fbf1fbf1fbf1f930c001f871f931fbb1fbf1fbf1fbf00400c0108001f0d1f0d1f0d1f0d1f0d 7,
  .win .white (.node 49 52 none (.line 0) (.line 3) [])
    0x0f7d0e7d057d1000057d0e7d0f7d0f7d03ff03ff03ff0f8100010001002003ff0fff0eff002903fe05ff0eff0fff0fff0fff00280eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .white (.node 55 62 none (.line 6) (.line 0) [])
    0x037d0f0110000f7d0f7d0f7d0f7d0f7d0020003105ff0e800fff0fff0fff0fff0eff00310eff05ff0fff0fff0fff0fff0fff00310fff0fff05ff0fff0fff0fff0fff00300fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 41 40 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f111f1100401fbf1fbf1fbf1fbf1f8e1f8b0c010c011f8f1f8f1f8f1f8f1f8f1f8b0c00003f1fbf1fbf1fbf1fbf1fbf1f930c001f8f1fbf1fbf1fbf1fbf1f961fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .black (.node 31 52 none (.line 6) (.line 3) [])
    0x1f3d1f391f1500401f151f391f3d1f3d0c000c010c01003f1f8f1f8f1f8f1f8f1fbf1fbb00011f8f1f951fbb1fbf1fbf1fbf00011fbb1f8f1fbb1f971fbf1fbf08001fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 6 4 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbb0a001f8e1f97003a1fbf1fbf1f0d08000001003d00401f3d1f3d1f3d 3,
  .win .black (.node 14 13 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb1f970c001f971fbb1fbf1fbf1fbf1f8f0800003f00401fbf0a001fbf1fbf1f391f151f0d1f151f391f3d1f3d1f3d 12,
  .lost .black (.line 1) []
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f9701001f8f1fbb1f971fbf1fbf1fbf003a1f971f8f1f971fbb1fbf1fbf1fbf1f3d004008001f0d1f0d1f0d1f0d1f0d 6,
  .win .black (.node 17 1 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f0c001fbf1fbf1fbf1fbf1fbf1fbb0c000c011fbf1fbf1fbf1fbf1fbb0a0000011fbf1f0d1f0d1f0d1f0d1f0d1f0d003d0040 0,
  .win .white (.node 30 46 none (.line 2) (.line 1) [])
    0x0e7d037d0e7d0f7d0f7d0f7d0f7d0f7d057f03ff00280eff0fff0fff0fff0fff10000f8103ff03ff03fe0fff0fff0fff05ff000105fe0eff0fff0fff0fff0fff0eff00200eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .win .white (.node 25 11 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0fff05ff0eff03fe0eff00200fff0fff0fff0eff057f03ff00010eff0fff0fff0fff0fff03fe0f8103ff03ff03ff0f7d0f7d0e7d00281000057d0e7d0f7d 3,
  .win .black (.node 53 62 none (.line 4) (.line 1) [])
    0x0040003d1f0c1f3d1f3d1f3d1f3d1f3d1f951f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a011fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a011fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a001f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 50 52 none (.line 0) (.line 3) [])
    0x0f7d0e7d057d100005000e7d0f7d0f7d0fff0fff00300f810001003003ff03ff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 60,
  .win .white (.node 54 55 none (.line 0) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f81003000310031003100300fff0fff03ff00300eff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 58 59 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d0040003d08001f0d1f0d1fbf0c001fbb1f951f8f0a001fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 60,
  .win .black (.node 13 4 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb08001f8e1f97003a1fbf1fbf1f3d0c000c01003d00401f3d1f3d1f3d 3,
  .win .black (.node 5 4 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f9701001f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb0c001fbf1f0d1f0d0c00003d00401f3d1f3d1f3d 3,
  .win .black (.node 62 46 none (.line 3) (.line 1) [])
    0x1f3908001f391f151f3d1f3d1f3d1f3d1f9700011f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8e1fbf1fbf1fbf1fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf01001f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d 47,
  .win .white (.node 47 63 none (.line 2) (.line 0) [])
    0x0f0110000f7d0f7d0f7d0f7d0f7d0f7d000100020e800fff0fff0fff0fff0fff00200eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .lost .white (.line 0) []
    0x037d037d037d003010000f7d0f7d0f7d0fff0eff05ff00310fff0eff0fff0fff0fff05ff0eff003100200fff0fff0fff05ff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .win .black (.node 48 56 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d0040003d1fbf1fbf1fbf1fbf1fbf1fbb0a010c001fbf1fbf1fbf1fbf1fbf0a011fbb1f8f1fbf1fbf1fbf1fbf0a001fbf01001f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 57,
  .win .black (.node 29 30 none (.line 0) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f08000c001fbf1fbf1fbf1fbf00400c011f951fbb1fbf1fbf1fbf1fbf003a1f8f1fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 23,
  .win .black (.node 2 17 none .knight (.knight 17) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003f1fbf1fbf1fbf1fbf1fbf0c000c010c011fbf1f3d1f3d1f3d0c000c0101000c010040 0,
  .win .black (.node 34 58 none (.line 2) (.line 0) [])
    0x1f0d1f0d1f0d1f0d1f0d003d0c0100401fbf1fbf1fbf1fbb1f9100011f851f911fbf1fbf1fbf1f971f9300010a001f931fbf1fbf1f971f971fbf08001fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 56,
  .win .black (.node 47 63 none (.line 2) (.line 0) [])
    0x003d0c0100401f3d1f3d1f3d1f3d1f3d00011f850c010c010c001fbf1fbf1fbf0c001f8b1f931f971fbf1fbf1fbf1fbf1f8f1f8f1fbf1f961f971fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1f971fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1f971fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1f971f0d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d003010000fff0fff0fff0fff0fff002800290f800fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 17 1 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1f971f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1f8e1f8f1fbf1fbf1fbf1f971f971fbf1f8f1f8f1fbf1fbf1fbf1fbf1f971f931f8b0c001f931fbf1fbf1fbf1fbb0c010c0100010c001f3d1f3d1f3d1f3d00400c01003d1f0d 3,
  .lost .black (.knight 37) []
    0x1f3d0c001f3d1f3d1f3d1f3d1f3d1f3d1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf00400c011fbf1fbf1fbf1fbf1fbf1fbf0c011fbf01001fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .win .white (.node 42 46 none (.line 0) (.line 1) [])
    0x0e7d037d0e7d00280f7d0f7d0f7d0f7d057f03ff00290eff0fff0fff0fff0fff10000f81000100010001002003ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0f7d037d0f7d0f7d0f7d0f7d057d0f7d 47,
  .lost .white (.line 7) []
    0x10000f7d00400f7d0f7d0f7d0f7d0f7d003100280fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 1) []
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff00280fff05fe0fff0fff0fff0eff00290eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff1000003000300f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 15 23 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf00401f970a001fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f08000a001fbb1fbf1fbf1fbf1fbf1fbf1f0d1f391f3d1f3d1f3d1f3d1f3d1f3d 31,
  .win .white (.node 28 55 none (.line 4) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f8103ff03ff03ff03ff03ff03ff03ff03fe00010eff0fff0fff0fff0fff0fff0fff000400010fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .white (.node 26 62 none (.line 4) (.line 1) [])
    0x10000f01037d037d037d037d037d037d05ff03ff00010eff0fff0fff0fff0fff0eff03ff000400010fff0fff0fff0fff0fff03ff0fff0fff00010fff0fff0fff0fff03ff0fff0fff0fff00200fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 24 10 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff03fe000400200fff0fff0fff0eff057f03ff00010eff03ff03ff03ff03ff03ff0f8103ff03ff0f7d0f7d0f7d0e7d057d1000057d0e7d 2,
  .win .white (.node 53 60 none (.line 6) (.line 0) [])
    0x037d037d037d0f0110000f7d0f7d0f7d0fff0eff002003ff00290e800fff0fff0fff05ff0eff03ff0eff00290fff0fff05ff0fff0fff03ff0fff0fff00280fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 59,
  .win .white (.node 3 17 none (.line 6) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0eff0fff0eff0fff0fff0fff0fff0eff057f03fe057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff000103ff00280f7d0f7d0f7d0f7d00200e7d037d0e7d 16,
  .win .black (.node 9 1 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf0c000c011fbb1f970c001f971f3d1f3d1f3d1f3d1f3d0040003d1f0d 2,
  .lost .white (.line 0) []
    0x037d037d037d037d003010000f7d0f7d0fff0fff0eff002803ff05800e800fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 58,
  .lost .white (.line 3) [(1477, (.node 15 23 none (.line 2) (.line 3) [])), (1477, (.node 15 23 none (.line 2) (.line 3) []))]
    0x0f7d0f7d0f7d0f7d057d057d0f7d0f7d0fff0fff0fff05ff05ff0fff0fff0fff0fff0eff05ff05ff0fff0fff0fff0fff1000003104ff0fff0fff0fff0fff0fff0031003102ff03ff03fe0fff0fff0fff003100300eff0fff0fff0fff0fff0fff003000ff02ff03ff03ff03ff03ff03ff037d047d0e7d0f7d0f7d0f7d0f7d0f7d 39,
  .win .black (.node 53 55 none (.line 0) (.line 3) [])
    0x00401f151f391f3d1f3d1f3d1f3d1f3d003f000108000c010c010c010c001fbf1f8f1f941fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 17 1 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a010a001fbb0c001fbb1fbf1fbf1fbf1fbf1fbf0a0100011f971f3d1f3d1f3d1f3d1f3d0040003d1f0d 2,
  .win .black (.node 11 13 none (.line 0) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1f9701001f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1fbf1fbf1f8f1f8f003f000108001f8f1f8f1f8f1f391f1500401f151f391f3d1f3d1f3d 5,
  .lost .black (.line 2) []
    0x1f3d1f151f151f3d1f3d1f3d1f3d1f0d1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1f931f931f8f1f8f1f8f1f8f1f8f1f8f1f8b1f8708001fbf1fbf1fbf1fbf1fbf00801f850c011f3d1f3d1f3d1f3d1f3d1f111f110040 0,
  .lost .black (.line 2) []
    0x1f0d1f3d1f3d1f151f3d1f3d1f3d1f3d1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf08000c010c001fbf1fbf1fbf1fbf1fbf00401f951fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 31,
  .win .white (.node 10 24 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00200eff0fff0fff0fff0fff0fff0fff0eff002910000fff0fff03fe03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff000103ff0fff0fff0fff0fff0fff00200eff03ff0f7d0f7d0f7d0f7d057d0f7d0f7d037d 32,
  .win .black (.node 18 17 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf08000c010c011fbb1fbf1fbf1fbf1fbf1fbb0a011f8f00401f8f1f8f1f8f1f8f1f8f0800003f1f8f1fbf1fbf1fbf1fbf1fbb1f951f8f1f951f3d1f3d1f3d1f3d1f151f391f0d1f39 24,
  .win .white (.node 28 49 none (.line 6) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d100003ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff000103ff00020fff0fff0fff0fff00010eff03ff0eff0fff0fff0fff00200fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 51 55 none (.line 0) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f81000100010001002003ff03ff03ff03ff00290eff0fff0fff0fff0fff0fff03ff0eff00280fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 2) []
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d03ff002003ff03ff03ff03ff03ff03ff0028100005ff0eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff00280fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 46,
  .win .black (.node 49 48 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401fbf1fbf0c000c010c010c010c00003f1fbf1fbf1fbf1fbf1fbf1fbb0c001f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .lost .black (.line 5) [(1552, (.node 9 25 none (.line 2) (.line 0) []))]
    0x1f151f3d1f151f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1f971fbb1f970c001f971f8f1f8f1f8f1f8f1f871f8b00011fbb1fbf1fbf1fbf1fbf1fbb1f95000100401f8f1f8f1f8f1f8f1f871f8b08001f8b1f3d1f3d1f3d1f151f391f151f0d1f15 16,
  .win .white (.node 54 9 none (.line 7) (.line 2) [])
    0x057d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff00200fff0fff0fff0fff03ff0fff0fff0fff00010fff0fff0fff03ff0fff0fff0fff0fff00010fff0fff03ff0fff0fff0fff0fff0fff00010eff03ff0eff0fff0fff0fff0fff0eff000103ff057f03ff03ff03ff03ff03ff03ff0f8103ff0f7d0f7d0f7d0f7d0e7d00281000057d 1,
  .win .white (.node 25 11 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff00200fff0fff0fff0eff057f03ff00010eff0fff0fff0fff0fff03fe0f8103ff03ff03ff0f7d0f7d0004057d1000057d0e7d0f7d 3,
  .win .white (.node 43 46 none (.line 0) (.line 6) [])
    0x0e7d037d0e7d057d0f7d0f7d0f7d0f7d057f03ff057f0eff0fff0fff0fff0fff03ff0f8100010001002003ff03ff03ff1000003105fe0eff0fff0fff0fff0fff0eff00300eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .win .black (.node 11 8 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f961fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1f8f1f8f1f8f1f8f080000010001003f1f3d1f3d1f3d1f3d1f3d01001f150040 0,
  .win .black (.node 43 53 none .knight (.knight 53) [])
    0x00401f151f0d1f151f391f3d1f3d1f3d1f8f0c01003f1f8f1f8f1f8e1fbf1fbf1fbb08001f8f1f9501001fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 17 1 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c001fbb1fbf1fbf0c000c010c010a0000011f971f3d1f3d1f3d1f3d1f3d0040003d1f0d 2,
  .win .white (.node 60 56 none (.line 1) (.line 2) [])
    0x0f7d0f7d003000200001000100010f010fff0fff0fff0fff0fff0eff05ff10000fff0fff0fff0fff0fff05ff0e800fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .win .black (.node 11 13 none (.line 0) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf01001f971f8f1f971fbb1fbf1fbf1fbf1f8f1f8f003f000108001f8f1f8f1f8f1f391f1500401f151f391f3d1f3d1f3d 5,
  .win .black (.node 36 15 none (.line 5) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbb00011fbf1fbf1fbf1fbf1fbf004000010a011fbf1fbf1fbf1fbf1fbf003f0c010c0108001fbf1fbf1fbf1fbf1f0d1f151f391f3d1f3d1f3d1f3d1f3d 23,
  .win .black (.node 21 5 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf08001fbb0c001fbb1f961fbf1fbf1fbf1fbb0a0100011f971fbb1fbf1fbf1fbf1f3d0040003d1f0d1f0d1f0d1f0d1f0d 6,
  .win .white (.node 30 13 none .knight (.knight 13) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff000403ff0eff05ff0fff0fff0fff0eff002003ff057f0eff0fff0fff0fff03ff00310f8103ff03ff03fe0fff0fff1000057d037d057d0e7d0f7d0f7d0f7d 7,
  .lost .black (.line 6) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a001fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a011f8f1f8f1f8f1f8f1f8f1f8f1f8f0c0108001f3d1f3d1f3d1f3d1f3d003800401f0d 1,
  .lost .white (.line 3) [(3899, (.node 51 59 none (.line 2) (.line 1) [])), (3771, (.node 45 59 none (.line 6) (.line 0) []))]
    0x037d037d037d037d10000f7d0f7d0f7d0fff0fff0eff0001003005ff0eff0fff0fff0fff00200eff0fff002805ff0fff0fff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .win .black (.node 52 48 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401f8f1f8f1f8f0c00000100010001003f1fbf1fbf1fbf1fbf1fbf01001f951f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f961fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .white (.node 21 12 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff002003ff00400eff0fff0fff03ff03ff03ff0f8103ff03ff03ff03ff0f7d0e7d057d1000057d0e7d0f7d0f7d 4,
  .win .black (.node 58 41 none .knight (.knight 41) [])
    0x1f3d1f3d1f3d1f3d1f3d01001f0d00401fbf1fbf1fbf1fbf1fbb08000c011f971f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 56,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f971fbb1f8e1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f080000401fbf1fbf1fbf1fbf1fbb1f950c011f951fbf1fbf1fbf1fbf1f971fbb0c011fbb1fbf1fbf1fbf1f971fbf1fbf0c011fbf1f3d1f3d1f151f3d1f3d1f3d0c001f3d 32,
  .win .white (.node 51 49 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d100003ff03ff03ff03ff002000010f8103ff0fff0fff0fff0fff0eff05ff004005ff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .black (.line 0) []
    0x1f0d1f0d1f0d1f0d0c0000401f3d1f3d1fbf1fbf1fbb1f950c011f951fbb1fbf1fbf1fbf1f971fbb08000a001f971fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .win .white (.node 14 5 none (.line 7) (.line 0) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff000403ff0eff05ff0fff0fff0fff0eff002003ff057f0e800fff0fff0fff037d037d0f0110000f7d0f7d0f7d0f7d 4,
  .win .black (.node 17 16 none (.line 1) (.line 2) [])
    0x1f3d1f151f151f3d1f3d1f3d1f3d1f0d1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1f931f931f8f1fbf1f8e1f8f1f8f1f8f1f8b0c00003f1fbf1fbf1fbf1fbf1fbf08001f850c011f3d1f3d1f3d1f3d1f3d1f111f110040 0,
  .win .white (.node 55 45 none .knight (.line 3) [])
    0x1000047d047d0f7d0f7d0f7d0f7d0f7d0004017f02fe0fff0fff0fff0fff0fff002001ff0f810fff0fff0fff0fff0fff03ff04ff04ff0fff0fff0fff0fff0fff03ff0eff05ff05ff0fff0fff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff037d0f7d0f7d0f7d0f7d057d057d0f7d 63,
  .win .white (.node 14 6 none (.line 3) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff00280fff0fff0fff0eff03ff0eff00290fff0fff0fff0fff057f003000290eff0fff0fff0fff0fff10000f0100040f7d0f7d0f7d0f7d0f7d 7,
  .lost .white (.line 0) []
    0x037d002010000f7d0f7d0f7d0f7d0f7d002803ff05ff0eff0fff0fff0fff0fff0eff03ff0eff00300fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 54 47 none (.line 5) (.line 2) [])
    0x1f0d1f391f151f3d1f3d1f3d1f3d1f3d1f8f08001fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f00401f9501001fbf1fbf1fbf1fbf1fbf1fbf003a1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 39,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d10000030037d0fff0fff0fff0fff0eff0fff003105ff0fff0fff0fff0fff0fff002000310eff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .win .white (.node 34 13 none (.line 5) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff00200fff0fff05ff0eff0fff0eff00010fff0fff0fff0eff057f002000010eff0fff0fff0fff03ff03ff0f81002103ff03ff03ff03ff0e7d057d037d10000e7d0f7d0f7d0f7d 4,
  .win .white (.node 29 22 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff00200eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff03ff00400eff0fff0fff0fff0fff0e7d037d0e7d0f7d0f7d0f7d0f7d0f7d 23,
  .lost .white (.line 0) [(269, (.node 5 4 none (.line 1) (.line 0) [])), (20749, (.node 5 4 none (.line 1) (.line 0) [])), (16653, (.node 5 4 none (.line 1) (.line 0) [])), (12557, (.node 5 4 none (.line 1) (.line 0) [])), (8461, (.node 5 4 none (.line 1) (.line 0) []))]
    0x0f7d0f7d037d037d0f7d0f7d0f7d0f7d0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff05ff0fff0fff03ff03ff0fff0fff05ff0fff05ff0fff03ff03ff0fff05ff0fff0fff05ff04ff02ff02ff04ff00200fff0fff0eff047f03ff017f00290eff0fff0fff037d037d0020003110000f7d0f7d0f7d 3,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbb1f8f1fbb0a011fbf1fbf1fbf1fbb0c000c0108011fbb1fbf1f0d1f0d1f0d1f0d0c0000401f3d1f3d 2,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001f961fbf1fbf1fbf1fbf1fbf1f8e1f971fbb1fbf1fbf1fbf1fbf1fbf08001f8f1f8e1fbf1fbf1fbf1fbf1fbf00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 35 38 none (.line 0) (.line 1) [])
    0x0f7d037d0f7d0f7d057d0f7d0f7d0f7d0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f8100010001002000310031003005ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0f7d037d0f7d0f7d0f7d057d0f7d0f7d 39,
  .win .white (.node 26 5 none (.line 5) (.line 1) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff05ff00200fff0fff04ff002802ff04ff00010fff0fff0fff047f017f017f00010eff0fff0fff0fff100000310f01037d037d037d037d037d 7,
  .lost .white (.line 0) [(287, (.node 5 4 none (.line 1) (.line 0) [])), (287, (.node 5 4 none (.line 1) (.line 0) []))]
    0x0f7d0f7d037d037d0f7d0f7d0f7d0f7d0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff05ff0fff0fff03ff03ff0fff0fff05ff0fff0fff0fff03ff03ff0fff05ff0fff0fff05ff04ff02ff02ff04ff00200fff0fff0eff047f017f017f00290eff0fff0fff037d037d0020003110000f7d0f7d0f7d 3,
  .lost .white (.line 0) [(300, (.node 5 4 none (.line 1) (.line 0) [])), (300, (.node 5 4 none (.line 1) (.line 0) []))]
    0x0f7d0f7d037d037d0f7d0f7d0f7d0f7d0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff03ff0fff0fff05ff0fff05ff0fff03ff03ff0fff05ff0fff0fff05ff04ff02ff02ff04ff00200fff0fff0eff047f017f017f00290eff0fff0fff037d037d0020003110000f7d0f7d0f7d 3,
  .win .black (.node 62 57 none (.line 1) (.line 0) [])
    0x1f0d0c000001000100010001003d00401fbf1fbf1fbf1fbf1fbb08000c011f951fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .black (.node 62 17 none (.line 7) (.line 0) [])
    0x1f3d08001f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf00011fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf00011fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf00011fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb00011f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb0a001f8f1f951f3d1f3d1f3d1f3d1f3d1f391f0d1f39 16,
  .win .black (.node 13 22 none (.line 4) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf1f971fbf1fbf1fbf1fbb0c011fbb1f971fbf1fbf1fbf1fbf1f970c011f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8e1fbf1fbf1f951f8f08001fbb1fbf1fbf1fbf1fbf1f391f0d1f391f151f3d1f3d1f3d1f3d 23,
  .lost .black (.line 7) []
    0x00401f0d1f151f391f3d1f3d1f3d1f3d1f8f08001f8f1f8f1f8f1f8f1f8f1f8f1f9510001f941fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .white (.line 0) [(292, (.node 5 4 none (.line 1) (.line 0) [])), (292, (.node 5 4 none (.line 1) (.line 0) []))]
    0x0f7d0f7d037d037d0f7d0f7d0f7d0f7d0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff05ff0fff03ff03ff0fff05ff0fff0fff05ff04ff02ff02ff04ff00200fff0fff0eff047f017f017f00290eff0fff0fff037d037d0020003110000f7d0f7d0f7d 3,
  .lost .black (.line 2) [(64, (.node 18 0 none (.line 7) (.line 1) []))]
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbb1fbf1fbf1fbf1fbf1fbf0c000c0100010c001f3d1f3d1f3d1f3d1f3d1f3d1f3d0040 0,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb001600401fbf1fbf1fbf1fbf1fbf0c000c010c001fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1f3d1f3d1f3d1f3d1f3d1f151f391f0d 24,
  .win .white (.node 45 54 none (.line 4) (.line 3) [])
    0x057d1000057d0e7d0f7d0f7d0f7d0f7d03ff0f8103ff03fe0fff0fff0fff0fff05ff03ff00200eff0fff0fff0fff0fff000403fe0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 62,
  .win .black (.node 38 54 none (.line 2) (.line 1) [])
    0x1f151f0d0a001f391f3d1f3d1f3d1f3d0040003f1f8e1fbf1fbf1fbf1fbf1fbf1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb08001fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 55,
  .win .white (.node 3 17 none (.line 6) (.line 0) [])
    0x0f7d057d0f7d0f7d0f7d0f7d037d0f7d0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff00040fff0fff0fff0fff0eff057f03ff057f0fff0fff0fff03fe03ff03ff0f8110000fff0fff0fff0fff0eff000103ff05ff0f7d0f7d0f7d0f7d00200e7d037d0e7d 16,
  .lost .white (.line 1) []
    0x00280f7d10000030037d037d037d037d0fff0eff002903ff05ff0eff0fff0fff0fff00280eff03ff0eff05ff0fff0fff0fff0fff0fff03fe0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .black (.line 0) []
    0x1f0d1f0d0c000c0100401f3d1f3d1f3d1fbb1f911f841f850c010c010c010c001f971fbb1fbb1f8b1f931f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1f971f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 59,
  .win .black (.node 35 51 none (.line 2) (.line 3) [])
    0x1f3d1f3d01001f1500401f151f391f3d1fbf1fbf1fbf1f8e003f1f8f1f8f1f8f1fbf1fbf1fbb1f9500011f951fbb1fbf1fbf1fbf1f971fbb08001fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 59,
  .win .black (.node 32 41 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f151f391f3d00381fbf1fbf1fbf1fbf1fbb0c0100401f971fbf1fbf1fbf1fbf1fbf0c00003f1f8f1fbf1fbf1fbf1fbf1fbb1f951f8f08001fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 49,
  .win .black (.node 37 46 none (.line 4) (.line 1) [])
    0x1f391f0d1f391f3d1f3d1f3d1f3d1f3d1f971f8f00801fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8e08001fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d037d03ff03ff03ff03ff03ff03ff03ff00200fff0fff0fff0fff0fff000405ff10000fff0fff0fff0fff0fff00300eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .black (.node 28 14 none (.line 5) (.line 2) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb08001fbf1fbf1fbf1fbf10001f8f00011fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f1500401f151f391f3d1f3d1f3d1f3d 6,
  .lost .black (.line 0) [(3699, (.node 58 57 none (.line 1) (.line 0) []))]
    0x1f0d1f0d1f0d1f0d1f0d0c000c0100401fbf1fbf1fbf1fbb1f941f840c011f911fbf1fbf1fbf1fbf1fbb1fbb08001f931fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 13 53 none (.line 2) (.line 3) [])
    0x0e7d057d1000057d0e7d0f7d0f7d0f7d03ff03ff0f8103ff03ff03ff03ff03ff0eff0028000105ff0eff0fff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff0fff00010fff0fff05ff0fff0fff0fff0fff00010fff0fff0fff05ff0fff0fff0fff00200fff0fff0fff0fff05ff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 53 55 none (.line 0) (.line 3) [])
    0x00401f151f391f3d1f3d1f3d1f3d1f3d003f000108001f8f1f8f1f8f1f8f1f8f10001f941fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 46 62 none (.line 2) (.line 0) [])
    0x037d0f0110000f7d0f7d0f7d0f7d0f7d05ff000105ff0fff0fff0fff0fff0fff0eff00200eff05ff00280fff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61]

theorem lib15_ok : lib15.all Entry.ok = true := by decide +kernel

end Chess.Box
