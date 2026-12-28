import ChessSolve.BoxLost

set_option maxRecDepth 100000

namespace Chess.Box

def lib23 : List Entry := [
  .win .white (.node 27 0 none (.line 7) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff00200fff0fff03ff0fff0fff0fff0fff0fff0001002803ff0fff0fff0fff0fff0fff0eff000103ff0f7d0f7d0f7d0f7d0f7d0f7d10000f01 1,
  .win .white (.node 12 19 none (.line 6) (.line 0) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff057f0e800fff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff0020003000310eff0fff0f7d0f7d057d0e7d0f7d0e7d057d0f7d 18,
  .win .white (.node 25 24 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d057d0f7d0f7d00300f7d0fff0fff0fff0fff05ff0fff00310fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff057f100003ff03ff03ff03ff03ff03ff00300f810fff0fff0fff0fff0fff000405ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0f7d0f7d0f7d0f7d057d0f7d0f7d037d 32,
  .win .white (.node 35 34 none (.line 1) (.line 0) [])
    0x0f7d0f7d057d0f7d0f7d037d0f7d0f7d0fff0fff0fff05ff0eff03ff0eff00200fff0fff0fff0eff057f03ff0029003103ff03ff03ff03ff00200f81100000310fff0fff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff0f7d057d0f7d0f7d0f7d037d0f7d0f7d 33,
  .lost .white (.line 5) []
    0x0f7d0f7d0f7d00300031003110000f7d0fff0fff0fff0fff0fff00280f800fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .lost .white (.line 5) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0020003100310eff0fff0fff0fff0fff0eff002903fe10000f7d0f7d0f7d0f7d0f7d037c0020037d 8,
  .lost .white (.line 3) [(521, (.node 0 8 none (.line 2) (.line 3) []))]
    0x057d057d057d0f7d0f7d0f7d0f7d0f7d0fff05ff05ff05ff0fff0fff0fff0fff0fff0fff05ff05ff05ff0fff00300fff0fff0fff0fff05ff05ff05ff00310fff0fff0fff0fff0fff05ff04ff0031100003ff03ff03ff03ff03ff00ff007f003103ff03ff03ff03ff03ff02ff057f0031037d037d037d037d037d007d007d0030 24,
  .win .black (.node 12 22 none .knight (.knight 22) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f950c001f9501001fbf1fbf1fbf1fbf00401f3d0a001f151f3d1f3d1f3d1f3d 7,
  .win .white (.node 63 62 none (.line 1) (.line 0) [])
    0x00300f01003110000f7d0f7d0f7d0f7d04ff01ff01ff0031003100300fff0fff04ff02fe02ff04ff05ff0fff0fff0fff0fff0fff03ff0fff05ff05fe0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .black (.line 2) []
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1fbf1f8e1f8f1f8f1f8f1f8f1f8f0c001fbf1fbf1fbf1fbf1fbf0a000a0100401f3d1f3d1f3d1f3d1f3d0a001f391f3d 8,
  .lost .black (.line 3) []
    0x1f151f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971f971fbf1fbf1fbf0c001fbf1fbf1fbf1f971f971fbf1fbf0c011fbf1fbf1fbf1fbf1f971f971fbf0c011fbf1fbf1fbf1fbf1fbf1f971f970c011fbf1fbf1fbf1fbf1fbf1fbf1f930c0100401f8f1f8f1f8f1f8f1f8f1f8b1f870c011f3d1f3d1f3d1f3d1f3d1f081f050c00 16,
  .lost .black (.line 2) []
    0x1f0d1f111f111f3d1f3d1f3d1f3d1f3d0c001f871f8b1f8f1f8f1f8f1f8f1f8f0c011f851f8b1f8f1f8f1f8f1f8f1f8f00401f910a001fbf1fbf1fbf1fbf1fbf0a001fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 39,
  .win .white (.node 21 23 none (.line 0) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff00300eff05ff0fff0fff0fff0fff0fff0031057f0eff0fff0fff0fff0fff0fff0f810001002003ff03ff03ff03ff03ff100005ff0eff0fff0fff0fff0fff0fff0f7d0e00057d0f7d0f7d0f7d0f7d0f7d 15,
  .win .white (.node 20 29 none (.line 4) (.line 1) [])
    0x0f7d0f7d037d0f7d0f7d0f7d057d0f7d0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff057f0eff0fff0fff0fff003110000f8103ff03ff03ff03ff03ff0031002903ff00200eff0fff0fff0fff00200eff03ff0eff05ff0fff0fff0fff0f7d0f7d037d0f7d0f7d057d0f7d0f7d 30,
  .win .white (.node 57 50 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0e7d0031003000200e7d0fff0fff0fff0fff10000f8103ff03ff0fff0fff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff002803ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 51,
  .win .black (.node 20 4 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1f971f971fbf1fbf0c011fbf1fbf1f971fbf1fbf1f971fbb0c001fbb1f971fbf1fbf0c000c011f9700011f971fbb1fbf1fbf1f3d1f3d0040003d1f0d1f0d1f0d1f0d 5,
  .lost .black (.knight 50) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d00401fbf1fbf1fbf1fbf1fbf01000c010c011fbf1fbf1fbf1fbf1fbf1fbf0c010c011fbf1fbf1fbf1fbf1fbf1fbf0c000c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a001fbf1fbf1fbf1fbf1f971f8f0a011fbb1fbf1fbf1fbf1fbf00400c0001001fbf1fbf1fbf1fbf1fbf1f151f0d1f151f391f3d1f3d1f3d1f3d 15,
  .lost .black (.line 7) [(4031, (.node 45 54 none (.line 4) (.line 3) [])), (3583, (.node 45 54 none (.line 4) (.line 1) [])), (3502, (.node 45 54 none (.line 4) (.line 7) []))]
    0x00401f091f051f391f151f3d1f3d1f3d1f8b00011f8f1f871f8b1f8f1f8f1f8f1f851f8f08001f8b1f8f1f8f1f8f1f8f1fbb1f851f8b0a001fbb1fbf1fbf1fbf1f971f8a1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 33 9 none (.line 3) (.line 4) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff03fe0fff0fff0fff0fff05ff0fff0fff00200fff0fff0fff0fff0fff05ff0eff00010eff0fff0fff0fff0fff0eff057f0001057f03ff03ff03ff03ff03ff03ff0f8103ff0f7d0f7d0f7d0f7d0004057d037d1000 0,
  .lost .black (.line 2) []
    0x1f0d1f151f391f3d1f3d1f3d1f3d1f3d08001f8f1f8e1fbf1fbf1fbf1fbf1fbf00400a0000801fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0040002010000f7d0f7d0fff0fff0eff05ff03ff05ff0e800fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 58,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f391f0d1fbf1fbf1fbf1fbf1fbf1fbb0a001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f08001fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf01001f3d1f3d1f151f3d1f3d1f3d1f3d1f3d 32,
  .win .black (.node 12 3 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f0a000a001fbf1fbf1fbf1fbb08001f8f0a011fbb1fbf1f0d1f0d1f0d1f0d003d00401f3d1f3d 2,
  .win .black (.node 16 25 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb0c0100401f971fbf1fbf1fbf1fbf1fbf0c00003f1f8f1fbf1fbf1fbf1fbf1fbb1f951f8f08001fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d 33,
  .win .white (.node 18 54 none (.line 4) (.line 2) [])
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d03ff0f8100300fff0fff0fff0fff0fff05ff100000010eff0fff0fff0fff0fff0e800fff0eff00010fff0fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 46,
  .lost .white (.line 0) [(2592, (.node 33 32 none (.line 1) (.line 3) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff003010000fff0fff0fff0fff0fff00280fff0f800fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 32,
  .win .black (.node 36 63 none (.line 4) (.line 0) [])
    0x003d00401f3d1f3d1f3d1f3d1f3d1f3d0c010001003a1fbf1fbf1fbf1fbf1fbf0c011fbb00011fbf1fbf1fbf1fbf1fbf0c001fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .win .white (.node 10 2 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff000405ff0fff0fff0fff0eff057f0030057f0eff0f7d00040f7d0f7d10000f01037d037d 3,
  .lost .white (.line 3) [(1510, (.node 15 23 none (.line 2) (.line 3) []))]
    0x0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff100000310eff0fff0fff0fff0fff0fff00310030003100300fff0fff0fff0fff003001ff02ff03ff03ff03ff03ff03ff037d047d047d0f7d0f7d0f7d0f7d0f7d 31,
  .win .black (.node 21 13 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf0c000c010c000c011fbb1fbf1fbf1fbf1f8f1f8f003f00401fbf1fbf1fbf1fbf1f391f150c000c011f391f3d1f3d1f3d 12,
  .win .black (.node 29 47 none (.line 4) (.line 2) [])
    0x1f0d1f391f3d1f3d1f3d1f3d1f3d1f3d1f8f0a001fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f004000011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb08000c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 39,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d00280f7d0f7d0f7d0f7d0fff0eff00290fff0fff0fff0fff0fff100000290eff00040fff0fff0fff0fff003003ff03ff03ff03ff03ff03ff03ff03ff05ff0eff0fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff037d0f7d0f7d0f7d057d0f7d0f7d0f7d 47,
  .win .black (.node 18 16 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf0a001f9700401f8f1f8f1f8f1f8f1f8f08000001003f1fbf1fbf1fbf1fbf1fbf1fbb0a001f8f1f3d1f3d1f3d1f3d1f3d1f3d1f391f0d 24,
  .win .white (.node 17 3 none (.line 5) (.line 0) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff003005ff0fff0fff0fff0eff03ff0eff00200fff0fff0fff0eff002803ff00010eff0fff037d037d037d037d0f0110000f7d0f7d 2,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0a001fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f9700401f971fbb1fbf1fbf1fbf1fbf1f8f08000c010c010c001fbf1fbf1fbf1f151f0d1f151f391f3d1f3d1f3d1f3d 22,
  .win .white (.node 42 56 none (.line 6) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d100000310f010fff0fff0fff0fff0e800480000101ff0fff0fff0fff0fff0fff002002ff02ff0fff0fff0fff0fff05ff0fff03ff03ff0fff0fff0fff05ff0fff0fff03ff03ff0fff0fff05ff0fff0fff0fff03ff03ff0fff05ff0fff0fff0fff0fff03ff03ff057d0f7d0f7d0f7d0f7d0f7d037d037d 58,
  .win .black (.node 43 59 none (.line 2) (.line 0) [])
    0x1f0d1f0d1f0d1f0d003d00401f3d1f3d1fbf1fbf1fbb080000011f951fbb1fbf1fbf1fbf1fbf1fbb0c000a011f971fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .win .black (.node 23 39 none (.line 2) (.line 3) [])
    0x00401f111f111f151f3d1f3d1f3d1f3d0c010c011f831f8f1f8f1f8f1f8f1f8f0c010c011f8b1f8f1f8f1f8f1f8f1f8f003f0c001f931fbf1fbf1fbf1fbf1fbf00011f911fbb1f971fbf1fbf1fbf1fbf0c001fbb1f971fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1f971fbf1fbf1f0d1f3d1f3d1f3d1f151f3d1f151f3d 63,
  .lost .black (.knight 13) []
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f970c001f8f1fbb1f971fbf1fbf1fbf1fbb0c011f8f1f971fbb1fbf1fbf1fbf000e0c0101001f8f1f8f1f8f1f8f1f8f00401f151f0d1f151f391f3d1f3d1f3d 7,
  .win .white (.node 62 63 none (.line 0) (.line 2) [])
    0x0f0100300031003100300f7d0f7d0f7d100005ff0eff0fff0fff0fff0fff0fff0fff003105ff0fff0fff0fff0fff0fff0fff00310fff05ff0fff0fff0fff0fff0fff00310fff0fff05ff0fff0fff0fff0fff00300fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 55,
  .win .white (.node 10 9 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0eff0fff0eff0fff0fff0fff0fff0eff057f0004057f03ff03ff03ff03ff03ff00300f8103ff0f7d0f7d0f7d0f7d0e7d00281000057d 1,
  .win .white (.node 33 12 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff00200fff0fff05ff0eff03fe0eff00010fff0fff0fff0eff057f03ff000100040fff0fff03ff03ff03ff0f8103ff03ff03ff03ff0f7d0e7d057d1000057d0e7d0f7d0f7d 4,
  .lost .white (.knight 46) [(3005, (.node 53 62 none (.line 4) (.line 1) [])), (2975, (.node 53 62 none (.line 4) (.line 1) [])), (2973, (.node 53 62 none (.line 4) (.line 1) [])), (2980, (.node 53 62 none (.line 4) (.line 1) [])), (2991, (.node 53 62 none (.line 4) (.line 1) [])), (2991, (.node 53 62 none (.line 4) (.line 1) [])), (2989, (.node 53 62 none (.line 4) (.line 1) [])), (2989, (.node 53 62 none (.line 4) (.line 1) [])), (2988, (.node 53 62 none (.line 4) (.line 1) [])), (2987, (.node 53 62 none (.line 4) (.line 1) [])), (2987, (.node 53 62 none (.line 4) (.line 1) [])), (2986, (.node 53 62 none (.line 4) (.line 1) [])), (2986, (.node 53 62 none (.line 4) (.line 1) [])), (2985, (.node 53 62 none (.line 4) (.line 1) [])), (2985, (.node 53 62 none (.line 4) (.line 1) [])), (2984, (.node 53 62 none (.line 4) (.line 1) [])), (2984, (.node 53 62 none (.line 4) (.line 1) [])), (2982, (.node 53 62 none (.line 4) (.line 1) [])), (2982, (.node 53 62 none (.line 4) (.line 1) [])), (2974, (.node 53 62 none (.line 4) (.line 1) [])), (2974, (.node 53 62 none (.line 4) (.line 1) [])), (2966, (.node 53 62 none (.line 4) (.line 1) [])), (2966, (.node 53 62 none (.line 4) (.line 1) [])), (2958, (.node 53 62 none (.line 4) (.line 1) [])), (2958, (.node 53 62 none (.line 4) (.line 1) [])), (2950, (.node 53 62 none (.line 4) (.line 1) [])), (2950, (.node 53 62 none (.line 4) (.line 1) [])), (2983, (.node 53 62 none (.line 4) (.line 1) [])), (2983, (.node 53 62 none (.line 4) (.line 1) [])), (2981, (.node 53 62 none (.line 4) (.line 1) [])), (2981, (.node 53 62 none (.line 4) (.line 1) [])), (2972, (.node 53 62 none (.line 4) (.line 1) [])), (2972, (.node 53 62 none (.line 4) (.line 1) [])), (2963, (.node 53 62 none (.line 4) (.line 1) [])), (2963, (.node 53 62 none (.line 4) (.line 1) [])), (2954, (.node 53 62 none (.line 4) (.line 1) [])), (2954, (.node 53 62 none (.line 4) (.line 1) [])), (2945, (.node 53 62 none (.line 4) (.line 1) [])), (2945, (.node 53 62 none (.line 4) (.line 1) [])), (2999, (.node 53 62 none (.line 4) (.line 1) []))]
    0x10000f01037d037d037d037d037d037d05ff003000200eff0fff0fff0fff0fff0eff00040eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 16 25 none (.line 4) (.line 1) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf0c001fbb1f971f8f1f971fbf1fbf1fbf1fbf1fbf0040003f1f8f1fbf1fbf1fbf1fbf1fbb0c010c0008001fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 26,
  .win .white (.node 42 40 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d057d0e7d037d0fff0fff0fff0fff0fff0eff057f03ff0fff0fff0fff0fff0030002000010f810fff0fff0fff0fff0fff0eff05ff10000fff0fff0fff0fff0fff05ff0e800fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 32,
  .win .white (.node 54 55 none (.line 0) (.line 2) [])
    0x037d057d0e7d0f7d0f7d0f7d0f7d0f7d0f81003003ff03ff03ff03ff03ff03ff100000020eff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .lost .white (.line 0) [(3956, (.node 62 61 none (.line 1) (.line 0) [])), (3956, (.node 62 61 none (.line 1) (.line 0) []))]
    0x037d0030003110000f7d0f7d0f7d0f7d04ff01ff01ff0eff0eff0fff0fff0fff04ff02ff02ff002800280fff0fff0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03fe0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .black (.line 2) []
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1fbf1fbf1fbf0c000c010c010c0108001fbf1fbf1fbf1fbf1fbf1fbb1f9500401f3d1f3d1f3d1f3d1f3d1f1500381f3d 8,
  .win .white (.node 23 30 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d0fff00280fff0fff05ff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff00281000057f0eff0fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff002003ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0f7d037d0f7d0f7d057d0f7d0f7d0f7d 38,
  .win .black (.node 6 13 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f0a001fbb1fbf1fbf1fbf1f8f1f8f003f00401fbf1fbf01001fbf1f3908001f0d1f151f391f3d1f3d1f3d 12,
  .win .white (.node 56 49 none (.line 5) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d002003ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff002803ff10000fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff00020fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .white (.node 54 55 none (.line 0) (.line 3) [])
    0x1000050000040f7d0f7d0f7d0f7d0f7d0f81003003ff03ff03ff03ff03ff03ff03ff05ff0eff0fff0fff0fff0fff0fff03fe0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .black (.node 32 40 none (.line 2) (.line 3) [])
    0x1f3d1f3d0c000c010c010c011f3d00401f8f1f8f1f8f1f8f1f8f1f8b1f870c011f8f1f8f1f8f1f8f1f8f1f8b1f85003f1fbf1fbf1fbf1fbf1fbf1f931f9108001fbf1fbf1fbf1fbf1f971f971fbb1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1f3d1f151f151f3d1f3d1f3d1f3d1f0d 56,
  .win .black (.node 14 15 none (.line 0) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f0a001fbb1fbf1fbf1fbf1fbf1fbf003f0c0000801fbf1fbf1fbf1fbf1fbf00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .win .black (.node 36 15 none (.line 5) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f151f3d1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbb1f9708001fbf1fbf1fbf1fbf00400c0100011fbf1fbf1fbf1fbf1fbf0c0100011f8b1f8f1f8e1fbf1fbf1fbf003f0c001fbb1fbf1fbf1fbf1fbf1fbf1f0d1f111f391f3d1f3d1f3d1f3d1f3d 31,
  .win .black (.node 25 52 none (.line 4) (.line 0) [])
    0x1f3d1f391f151f0d1f1500381f3d1f3d1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f950c0000011fbb1fbf1fbf1fbf1f971fbb1fbf1fbb00011fbf1fbf1f971fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 51,
  .win .white (.node 60 62 none (.line 0) (.line 2) [])
    0x037d0f0100010030037d037d037d037d0580100000290eff0fff0fff0fff0fff0eff0031003100200fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 54,
  .win .white (.node 60 56 none (.line 1) (.line 2) [])
    0x037d037d037d00300001000100010f010fff0fff0fff0fff0fff0eff002910000fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff002800280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .win .black (.node 2 4 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf003a1f971f8f1f9701001fbf1fbf1f3d1f3d0040003d000108001f0d1f0d 5,
  .win .black (.node 14 23 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d1fbf0c001fbf1fbf1f971fbf1fbf1fbf1fbf0c011fbf1f971fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf00401f971fbb1fbf1fbf1fbf1fbf1fbf003f0c010c001fbf1fbf1fbf1fbf1fbf1f8f08001fbb1fbf1fbf1fbf1fbf1fbf1f0d1f391f151f3d1f3d1f3d1f3d1f3d 31,
  .win .black (.node 16 9 none (.line 5) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf0c000a001fbf1fbf1fbf1fbf1fbf1fbf003f0c011f3d1f3d1f3d1f3d1f3d1f3d003c0040 0,
  .win .black (.node 3 10 none (.line 6) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf003f1fbf003e1f3d1f3d1f3d0c000a000c0100401f3d 1,
  .lost .black (.line 5) [(3128, (.node 42 49 none (.line 6) (.line 0) [])), (3184, (.node 42 49 none (.line 6) (.line 5) [])), (3184, (.node 42 49 none (.line 6) (.line 5) []))]
    0x1f3d1f3d1f3d1f151f391f051f0900401f8f1f8f1f8f1f8b1f871f8f00011fbb1f8f1f8f1f8f1f8f1f8b08000c001f951fbf1fbf1fbf1fbb1f951f8b1f941fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f151f3d1f3d1f3d1f3d1f0d1f3d1f3d 56,
  .lost .black (.line 0) [(147, (.node 3 2 none (.line 1) (.line 0) []))]
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1f8f1fbf1f971fbf1fbf1fbf1f8f1fbf1f8f1fbf1f971f971fbf1fbf1f8f1fbf1f8f1fbf1fbf1f971f971fbf1f8f1fbf1f8f1fbf1fbf1fbf1f971f931f8f1fbb1f8b08001fbf1fbf1fbb1f931f831f861f831fbf1f0d1f0d1f0d1f0d0c000c010c010040 0,
  .win .white (.node 49 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0040057d100003ff03ff03ff03ff03ff03ff00300f810fff0fff0fff0fff0fff0eff002803ff0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 56,
  .win .white (.node 9 17 none (.line 2) (.line 7) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff00300eff0fff0fff0fff0fff0eff10000031057f0fff0fff0fff002803ff00310f8103ff0fff0fff0fff0fff0eff05ff002005ff0f7d0f7d0f7d0f7d057d0e7d037d0e7d 26,
  .lost .white (.line 0) []
    0x037d037d037d037d003010000f7d0f7d0fff0fff0eff0030003100310eff0fff0fff0fff0fff0eff00310eff05ff0fff0fff0fff0fff0fff00310fff0fff05ff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .lost .black (.line 0) []
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf01001f971f8f0016003a1fbf1fbf1fbf1f0d1f0d0c0000401f3d1f3d1f3d1f3d 4,
  .lost .black (.line 3) [(1017, (.node 7 15 none (.line 2) (.line 3) [])), (1017, (.node 7 15 none (.line 2) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf003a1f971f971fbf1fbf1fbf1fbf00401f931f931fbf1fbf1fbf1fbf1fbf0c011f871f8b1f8f1f8f1f8f1f8f1f8f08001f0501001f3d1f3d1f3d1f3d1f3d 23,
  .win .white (.node 26 58 none (.line 2) (.line 0) [])
    0x037d037d037d037d037d0f0110000f7d0fff0fff0fff0eff05ff000100290e800fff0fff0fff05ff0eff00010eff00280fff0fff05ff0fff0fff00010fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 57,
  .win .white (.node 14 6 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0eff00310eff05ff0fff0fff0fff0fff057f0030057f003100300fff0fff0fff037d0f0110000f7d0f7d0f7d0f7d0f7d 5,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0e800fff0fff0fff0fff0fff0fff10000fff00300fff0fff0fff0fff0fff003000310031003100300f7d0f7d0f7d 15,
  .win .black (.node 20 47 none (.line 4) (.line 3) [])
    0x00401f111f111f3d1f3d1f3d1f3d1f3d0c011f870a011f8f1f8f1f8f1f8f1f8f003f1f851f8b0a001fbf1fbf1fbf1fbf1f8f00011f931fbf1fbf1fbf1fbf1fbf1f8f1fbb00011f971fbf1fbf1fbf1fbf1f8f1fbf1fbf08001f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f0d1f3d1f3d1f3d1f3d1f151f151f3d 63,
  .lost .black (.line 3) [(982, (.node 7 15 none (.line 2) (.line 3) [])), (982, (.node 7 15 none (.line 2) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f151fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf003a1f971f971fbf1fbf1fbf1fbf00401fbb1f931fbf1fbf1fbf1fbf1fbf0c011f871f8b1f8f1f8f1f8f1f8f1f8f08001f0501001f3d1f3d1f3d1f3d1f3d 23,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d00300fff0fff0fff0fff0fff05ff0eff00310fff0fff0fff0fff0fff0eff057f00310fff0fff0fff0fff0fff0fff03fe00200fff0fff0fff0fff0fff0eff05ff10000fff0fff0fff0fff0fff05ff0e800fff0fff0fff0fff0fff05ff0fff0fff0fff0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d 24,
  .win .black (.node 61 58 none (.line 1) (.line 0) [])
    0x1f0d1f0d080000010001003d000100401fbf1fbf1fbf1fbb1f911f871f8500121fbf1fbf1fbf1f971f931f8b1f8b1f931fbf1fbf1f971f971fbf1f8f1f8f1fbf1fbf1f971f971fbf1fbf1f8f1f8f1fbf1f971f971fbf1fbf1fbf1f8f1f8f1fbf1f971fbf1fbf1fbf1fbf1f8f1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f0d1f3d 56,
  .lost .white (.line 0) []
    0x037d037d037d037d037d037d003010000fff0fff0fff0fff0eff05ff00310fff0fff0fff0fff0fff05ff0eff003100300fff0fff0fff05ff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00310fff0fff05ff0fff0fff0fff0fff00300fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d057d0e7d037d0fff0fff0fff0fff0fff0eff057f03ff0fff0fff0fff0fff0fff0fff03fe00300fff0fff0fff0fff0fff0eff002810000fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00310fff0f7d0f7d0f7d0f7d0f7d0f7d00300f7d 32,
  .lost .black (.line 3) [(1010, (.node 7 15 none (.line 2) (.line 3) [])), (1010, (.node 7 15 none (.line 2) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf003a1f971f971fbf1fbf1fbf1fbf00401f931f931fbf1fbf1fbf1fbf1fbf0c011f871f8b1f8f1f8f1f8f1f8f1f8f08001f0501001f3d1f3d1f3d1f3d1f3d 23,
  .lost .black (.line 3) [(1003, (.node 7 15 none (.line 2) (.line 3) [])), (1003, (.node 7 15 none (.line 2) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f151fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf003a1f971f971fbf1fbf1fbf1fbf00401f931f931fbf1fbf1fbf1fbf1fbf0c011f871f8b1f8f1f8f1f8f1f8f1f8f08001f0501001f3d1f3d1f3d1f3d1f3d 23,
  .win .white (.node 3 13 none .knight (.knight 13) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f800f800f810fff0fff0fff0fff0fff10000031003100310004003100300f7d 7,
  .win .white (.node 48 57 none (.line 4) (.line 1) [])
    0x0f7d0f7d0f7d00280f7d10000f01037d0fff0fff0fff0fff0eff05ff03ff00200fff0fff0fff0fff05ff000403ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 58,
  .win .white (.node 50 51 none (.line 0) (.line 7) [])
    0x0f7d0f7d0e001000037d057d0e7d0f7d03ff03ff03ff00310f81002003ff03ff0fff0fff0eff05ff003105ff0eff0fff0fff0fff05ff0eff00300eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .white (.knight 62) []
    0x037d000400280f7d0f7d0f7d0f7d0f7d05ff0fff05ff0eff0fff0fff0fff0fff100000290eff05ff0fff0fff0fff0fff0fff003100200fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .win .black (.node 35 53 none (.line 4) (.line 3) [])
    0x1f391f1500401f1501001f3d1f3d1f3d1f8f1f8f003f1f8e1fbf1fbf1fbf1fbf1fbb1f951f8f00011fbb1fbf1fbf1fbf1f971fbb1f8e1fbb08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .lost .black (.line 3) [(972, (.node 7 15 none (.line 2) (.line 3) [])), (972, (.node 7 15 none (.line 2) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f151fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf003a1f971f971fbf1fbf1fbf1fbf00401f931f931fbf1fbf1fbf1fbf1fbf0c011f871f8b1fbf1f8f1f8f1f8f1f8f08001f0501001f3d1f3d1f3d1f3d1f3d 23,
  .lost .black (.line 3) [(971, (.node 7 15 none (.line 2) (.line 3) [])), (971, (.node 7 15 none (.line 2) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f151fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf003a1f971f971fbf1fbf1fbf1fbf00401f931f931fbf1fbf1fbf1fbf1fbf0c011f871f8b1f8f1fbf1f8f1f8f1f8f08001f0501001f3d1f3d1f3d1f3d1f3d 23,
  .lost .black (.line 3) [(969, (.node 7 15 none (.line 2) (.line 3) [])), (969, (.node 7 15 none (.line 2) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f151fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf003a1f971f971fbf1fbf1fbf1fbf00401f931f931fbf1fbf1fbf1fbf1fbf0c011f871f8b1f8f1f8f1f8f1fbf1f8f08001f0501001f3d1f3d1f3d1f3d1f3d 23,
  .win .white (.node 23 15 none (.line 3) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff00310eff05ff0fff0fff0fff0fff0fff0020057f0eff0fff0fff0fff0fff0fff0f81003103ff00280fff0fff0fff0fff037d10000e7d0f7d0f7d0f7d0f7d0f7d 6,
  .win .white (.node 61 54 none (.line 5) (.line 7) [])
    0x10000031002800300f7d0f7d0f7d0f7d0f800f810fff0fff0fff0fff0fff0fff0fff0fff00020fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 0) [(267, (.node 5 4 none (.line 1) (.line 0) [])), (267, (.node 5 4 none (.line 1) (.line 0) [])), (20747, (.node 5 4 none (.line 1) (.line 0) [])), (16651, (.node 5 4 none (.line 1) (.line 0) [])), (12555, (.node 5 4 none (.line 1) (.line 0) [])), (8459, (.node 5 4 none (.line 1) (.line 0) []))]
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff0fff05ff04ff000402ff002805ff0fff0fff0eff047f017f017f0eff0eff0fff0fff037d037d0030003110000f7d0f7d0f7d 3,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff057f003003ff03ff03ff03ff03ff03ff03ff00200fff0fff0fff0fff0fff0eff05ff10000fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff05ff0fff0fff00020f7d0f7d0f7d057d0f7d0f7d0f7d0f7d 24,
  .lost .white (.line 2) [(2565, (.node 48 40 none (.line 3) (.line 2) [])), (2565, (.node 48 40 none (.line 3) (.line 2) []))]
    0x0f7d0f7d0f7d0f7d0f7d047d047d037d03ff03ff03ff03ff03ff02ff017f00200fff0fff0fff0fff0fff0eff003000310fff0fff0fff0fff0fff0eff04ff10000fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff00280fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 32,
  .win .black (.node 58 51 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f391f151f0d08001f391f3d1f8f1f8f1f8f1f8f003f1f8f1f8f1f8f1fbf1fbf1fbb0a0100401f951fbb1fbf1fbf1fbf08001fbb1fbf003a1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 43,
  .lost .black (.line 7) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f390c001fbf1fbf1fbf1fbf1fbf1fbb00400c011f8f1f8f1f8f1f8f1f8f1f8f080108001fbf1fbf1fbf1fbf1fbf1fbb1f950a001fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d 49,
  .win .white (.node 21 22 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0eff0fff0fff0fff0fff0fff057f03fe00400eff0fff0fff0fff0fff10000f81002003ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 23,
  .lost .white (.line 7) []
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff002000310031003100310031003005ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 63,
  .win .black (.node 36 54 none (.line 4) (.line 1) [])
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8e00011fbb1fbf1fbf1fbf1fbf1fbb1fbf010008001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .white (.node 13 4 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff05ff05ff0fff03ff0fff0fff0fff0fff0fff05ff04ff02ff0eff0eff00200fff0fff0eff0020017f017e047f0eff0fff037d037d037d0f01003110000f7d0f7d 2,
  .win .white (.node 22 6 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00300fff003005ff0fff0fff0fff0eff00200eff00310fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff037d0f0110000f7d0f7d0f7d0f7d0f7d 5,
  .win .white (.node 48 32 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0eff00200fff0fff0fff0fff0fff0eff0028000103ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff05ff10000fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff05ff0fff00300fff0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d 24,
  .win .black (.node 50 59 none (.line 4) (.line 1) [])
    0x1f3d1f3d1f3d0040003d0c001f3d1f3d1fbf1fbf1fbb1f951f8f08001fbb1fbf1fbf1fbf0c001fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .white (.node 49 54 none (.line 0) (.line 1) [])
    0x057d0030057d0e7d0f7d0f7d0f7d0f7d10000f810001000100010001002003ff05ff03ff05fe0eff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .white (.node 61 54 none (.line 5) (.line 7) [])
    0x10000031002800300f7d0f7d0f7d0f7d0f800f810fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d100000300fff0fff0030003100310031000203ff0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 57,
  .win .black (.node 58 2 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d0c001f3d1f3d1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf08001fbb00011fbb1f971fbf1fbf1fbf1fbb0a0100011f971fbb1f3d1f3d1f3d1f3d0040003d1f0d1f0d 3,
  .lost .black (.line 3) []
    0x1f3d00380a001f3d1f3d1f3d1f3d1f3d00400a011fbb1fbf1fbf1fbf1fbf1fbf0c001f8f1f8f1f8f1f8f1f8e1fbf1fbf1f8e1f951fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 55,
  .lost .black (.knight 22) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f01001f8f1f8f1f8f1f8f1f8f1f8f1f951f8f0c010c001fbf1fbf1fbf1fbf1f39000c00401f151f3d1f3d1f3d1f3d 5,
  .win .white (.node 42 58 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f01003110000fff0fff0fff0fff0fff000100290fff0fff0fff0fff0fff0fff003000280fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .black (.line 3) []
    0x1f3d1f3d1f151f3d1f3d0a001f3d1f3d1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb1f9700401f971fbb1f8f1f8f1f8f1f8f1f8f08001f8f1f8f1fbf1fbf1fbf1fbb1f951f8f0a001fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f3d1f151f3d1f3d1f3d1f0d1f3d1f3d 42,
  .win .white (.node 34 16 none (.line 7) (.line 2) [])
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d037d0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff00200eff03ff0fff0fff0fff0fff0fff0eff000103ff03ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff002910000f7d0f7d0f7d0f7d0f7d00280e000f7d 8,
  .win .white (.node 1 25 none (.line 2) (.line 0) [])
    0x0f7d0f7d057d0f7d0f7d0f7d037d0f7d0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff00040fff0fff0fff0fff0eff057f03ff057f0fff0fff0fff03fe03ff03ff0f8110000fff0fff0fff0fff0eff05ff000105ff0fff0fff0fff0fff05ff0eff00010eff0f7d0f7d0f7d057d0f7d0f7d00200f7d 24,
  .win .white (.node 46 40 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d00200e7d0f7d0fff0fff0fff0fff0fff0eff0029100003ff0030000100010001000100010f810fff0fff0fff0fff0fff0eff05ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0f7d0f7d057d0f7d0f7d0f7d0f7d037d 48,
  .win .black (.node 5 2 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f97003a0c000c01080000010001003d00401f3d 1,
  .win .black (.node 41 49 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f391f1500401f151f8f1f8f1f8f1f8f1f8f0a01003f1f8f1fbf1fbf1fbf1fbf1fbf0a0008001f951fbf1fbf1fbf0a001fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 57,
  .win .black (.node 14 6 none (.line 3) (.line 0) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1f931f8b1fbb1fbb1f971fbf1fbf1fbf1f930c0000061f930c010c010c001fbf1f0d003d0c0100401f3d1f3d1f3d1f3d 4,
  .lost .black (.line 0) []
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f01001f971fbf1fbf1fbf1fbb1f971f8f1f970c010c010c001fbf1f0d1f0d0c0000401f3d1f3d1f3d1f3d 4,
  .lost .black (.line 2) [(3126, (.node 56 48 none (.line 3) (.line 2) [])), (3126, (.node 56 48 none (.line 3) (.line 2) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f390a000c001f8f1fbf1f8f1f8f1f8f1f8b1f850c011fbf1fbf1fbf1fbf1fbf1f930c0100401fbf1fbf1fbf1fbf1f971f970c011fbf1fbf1fbf1fbf1f971f971fbf0c001fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f151f151f3d1f3d1f3d1f3d1f3d1f3d 40,
  .win .white (.node 58 61 none (.line 0) (.line 6) [])
    0x037d00310f01000100010020037d037d0e801000003105ff0eff0fff0fff0fff0fff0eff00300eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 54,
  .win .black (.node 19 16 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f970c001f8f1f8f1f8f1f8f080000010001003f1fbf1fbf1fbf1fbf1fbf1fbb1f9500401f3d1f3d1f3d1f3d1f3d1f1500381f3d 8,
  .win .black (.node 20 17 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f01001fbf1fbf1fbf1fbf1fbb1f961f8f1f971f8f1f8f1f8f080000010001003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951f3d1f3d1f3d1f3d1f151f391f0d1f39 16,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f970a001fbf1fbb1fbf1fbf1fbf1fbf1fbb1f971fbf1f971f8f1f8f1f8f1f8f1f8f1f8f080000401fbf1fbf1fbf1fbf1fbb1f950c011f951fbf1fbf1fbf1fbf1f971fbb0c001fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d 32,
  .lost .black (.line 3) [(3696, (.node 40 49 none (.line 4) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f391f151f391f151fbf1fbf1fbf1fbf1fbf1f8a001700401fbf1fbf1fbf1fbf1fbb08000c0108001fbf1fbf1fbf1fbf1fbf1fbb1f851f8b1fbf1fbf1fbf1fbf1fbf1f971f8b1f8f1fbf1fbf1fbf1fbf1f971fbf1f8f1f8f1fbf1fbf1fbf1f971fbf1fbf1f8f1f8f1f3d1f3d1f151f3d1f3d1f3d1f0d1f0d 48,
  .win .black (.node 25 1 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf0a000c001fbf1fbf1fbf1fbf1fbf0a001fbb00011fbb1fbf1fbf1fbf1fbf1fbb0a0100011f971f0d1f0d1f0d1f0d1f0d1f0d003d0040 0,
  .lost .white (.line 6) []
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00300fff0fff0fff0fff0fff05ff0eff00310fff0fff0fff0fff0fff0eff057f003103ff03ff03ff03ff03ff03ff003100200f7d0f7d0f7d0f7d0f7d0e001000037d 1,
  .lost .white (.line 0) []
    0x037d037d037d037d002010000f7d0f7d0fff0fff0eff05ff003105ff0e800fff0fff0fff05ff0eff00310eff05ff0fff0fff05ff0fff0fff00310fff0fff05ff05ff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .win .white (.node 7 49 none (.line 6) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d057d0fff0fff0fff0fff0fff03fe0f8110000fff0fff0fff0fff0eff0001003005ff0fff0fff0fff0fff00010eff0fff0eff0fff0fff0fff00010fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff00200f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .lost .white (.line 7) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0eff00310eff0fff0fff0fff0fff0fff1000003100040eff0fff0fff0fff0fff037d0028037d037c0f7d0f7d0f7d0f7d 15,
  .lost .white (.line 3) []
    0x057d0e7d0f7d0e00057d0f7d0f7d0f7d0eff00311000057f0eff0fff0fff0fff0fff0030002003ff03ff03ff03ff03ff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d057d 53,
  .win .black (.node 4 0 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f96003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f9700401f3d1f3d0c000800000100010001003d 8,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0a001fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f9700401f971fbb1fbf1fbf1fbf1fbf1f8f08001f8f1f8f1f8f1f8f1f8f1f8f1f151f0d1f1501001f3d1f3d1f3d1f3d 22,
  .win .white (.node 27 0 none (.line 7) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff00200fff0fff03ff0fff0fff0fff0fff0fff00010eff03ff0fff0fff0fff0fff00300eff000103ff0f7d0f7d0f7d0f7d0f7d0f7d10000f01 1,
  .win .white (.node 34 25 none (.line 7) (.line 2) [])
    0x0f7d0f7d057d0f7d0f7d0f7d037d0f7d0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff002003ff057f0fff0fff0fff0fff003000310f8103ff0fff0fff0fff0fff0eff05ff100005ff0fff0fff0fff0fff05ff0eff0fff0eff0f7d0f7d0f7d057d0f7d0f7d00280f7d 17,
  .win .white (.node 58 59 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d10000f010020037d037d0fff0fff0e8005ff003105ff0eff0fff0fff0fff05ff0eff00310eff05ff0fff0fff05ff0fff0fff00310fff0fff05ff05ff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff0031100003ff03ff03ff03ff03ff03ff003100300fff0fff0fff0fff0fff0eff002103ff0fff0fff0fff0fff0fff0029003003ff0f7d0f7d0f7d0f7d00280f7d0f7d037d 32,
  .lost .white (.line 1) []
    0x100000310020037d037d037d037d037d04ff01ff01fe04fe0eff0fff0fff0fff04ff00020eff0eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .black (.line 3) []
    0x00401f111f111f3d1f3d1f3d1f3d1f3d0c011f871f8b01001fbf1fbf1fbf1fbf08001f851f8b1f8f1f8f1f8f1f8f1f8f1f8f1f911f931fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f961f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f151f3d 63,
  .win .white (.node 5 7 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff003100300fff0fff0fff0fff1000057f0eff0fff0fff0fff0fff0fff0f0100010020003100300f7d0f7d0f7d 15,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f391f0d1f391fbf1fbf1fbf1fbf1fbb0c000c011f971f8f1f8f1f8f1f8f1f8f1f8f0c0000401fbf1fbf1fbf1fbf1fbb1f950c001f951fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 40,
  .win .white (.node 39 31 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff00300eff05ff0fff0fff0fff0fff0fff0030057f0eff0fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03ff03ff03ff100005800eff0fff0fff0fff0fff0fff0fff0e800fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 23,
  .lost .white (.line 7) []
    0x0f7d0f7d0f7d0f7d0f7d0e7d1000037d03ff03ff03ff03ff03ff003103ff00200fff0fff0fff0fff0fff0030002903ff0fff0fff0fff0fff0fff00280eff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 57,
  .win .black (.node 55 49 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d0040080000010001000100010001003f1f8f1fbf1fbf1fbf1fbf1fbb1f951f8f0a001fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .black (.node 41 40 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f391f0d1fbf1fbf1fbf1fbf1fbf01001f971f8f1fbf1fbf1fbf1fbf1f8e1f8f0c00003f1fbf1fbf1fbf1fbf1fbf1fbb1f9400401fbf1fbf1fbf1fbf1fbf1fbf003a1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 32,
  .win .black (.node 53 54 none (.line 0) (.line 6) [])
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d1f8f003f08001f8f1f8f1f8f1f8f1f8f00401f8f0a001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f0a001fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .win .white (.node 50 51 none (.line 0) (.line 7) [])
    0x0f7d0f7d0e7d1000037d057d0e7d0f7d03ff03ff03ff00210f81002000300fff0fff0fff0eff05ff002805ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .white (.node 56 57 none (.line 0) (.line 6) [])
    0x0f7d0f7d0f7d0f7d003000310f0100200fff0fff0fff0fff0eff1000003105ff0fff0fff0fff003000310eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 50,
  .win .black (.node 2 0 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a000a001fbf1fbf1fbf1fbf1fbf1fbf1fbf0a010a011fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a0100401f0d1f0d1f0d1f0d1f0d0c000001003d 8,
  .win .black (.node 13 14 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003e00400c011fbf1fbf1fbf1fbf1fbf1fbf003f0c001fbf1fbf1fbf1fbf1fbf1f3d1f3d08000a001f3d1f3d1f3d1f3d 22,
  .win .black (.node 54 30 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbb00011fbb1fbf1fbf1fbf1fbf1fbf1f9700011f9601001fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 31,
  .lost .black (.line 0) []
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf01001f971f8f1f970c010c010c001fbf1f0d1f0d0c0000401f3d1f3d1f3d1f3d 4,
  .lost .white (.line 0) [(316, (.node 5 4 none (.line 1) (.line 0) [])), (316, (.node 5 4 none (.line 1) (.line 0) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff0fff05ff04ff000402ff002805ff0fff0fff0eff047f017f017f047f0eff0fff0fff037d037d0030003110000f7d0f7d0f7d 3,
  .win .black (.node 13 14 none (.line 0) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d0a001fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1f8e1fbf1fbf1fbf0a011fbf1fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1fbf1fbb1f8f1fbb0a011fbf1fbf1fbf1fbf1f971f8f0a011fbb1fbf1fbf1fbf1fbf1f8f003f08001f8f1f8f1f8f1f8f1f8f00401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .lost .black (.line 1) [(1487, (.node 6 7 none (.line 0) (.line 3) []))]
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1fbf1fbf1fbb1f8b1f931fbf1fbf1fbf1fbf1fbf1f971f830a001fbb1fbf1fbf1fbf1fbf00400c001f8b1f8f1f8f1f8f1f8f1f8f00150c001f011f091f0d1f0d1f0d1f0d 15,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d004008001f0d1f0d1f0d1fbf1fbf1fbb1f951f8f1f9501001fbf1fbf1fbf1f970a001f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 60,
  .win .white (.node 63 62 none (.line 1) (.line 0) [])
    0x00300f01003110000f7d0f7d0f7d0f7d04ff01ff01ff0031003100300fff0fff04ff02fe02ff04ff05ff0fff0fff0fff0fff0fff03ff0fff05ff05ff0fff0fff0fff0fff03ff0fff0fff05ff05fe0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 60,
  .win .black (.node 14 15 none (.line 0) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf0a001fbf1fbf1fbf1f8f0a001fbb0a011fbf1fbf1fbf1fbf003f0c000a011f8e1fbf1fbf1fbf1fbf00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .lost .black (.knight 45) []
    0x1f150c001f0d1f391f151f3d1f3d1f3d00400c011f8f1f971fbb1fbf1fbf1fbf000e1f8f01001f8f1f8f1f8f1f8f1f8f1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f15 55,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf0a000a011fbf1fbf1fbf1fbf1fbf1fbf1fbf0a010a011fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1f3d1f3d1f3d1f3d1f3d0c000c010040 0,
  .win .white (.node 0 1 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff00300004057f03ff057f0f7d0f7d0f7d0f7d0f7d10000f010020 2,
  .win .black (.node 7 14 none (.line 6) (.line 7) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf00400c0101001fbb1fbf1fbf1fbf1fbf1f8f003f0c001fbf1fbf1fbf1fbf1fbf08001f0d1f151f391f3d1f3d1f3d1f3d 23,
  .win .black (.node 9 8 none (.line 1) (.line 3) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f9708001fbb1fbf1fbf1fbf1fbf1fbf1fbf1f931f9300401f8f1f8f1f8f1f8f1f8f1f8b1f870c011fbf1fbf1f8e1f8f1f8f1f8b0800003f1f3d1f3d1f3d1f3d1f3d1f111f111f0d 24,
  .win .black (.node 41 40 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f391f0d1fbf1fbf1fbf1fbf1fbf01001f971f8f1fbf1fbf1fbf1fbf1f8e1f8f0c00003f1fbf1fbf1fbf1fbf1fbf0a001f9500401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d 32,
  .win .black (.node 24 32 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d1fbf1fbf1fbf1fbf0c000c011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f9700401f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf01001f950c001fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1f3d1f3d1f3d1f151f3d1f3d1f3d1f0d 40,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a001fbf1fbf1fbf1fbf1f971f8f0a011fbb1fbf1fbf1fbf1fbf00400c0001001fbf1fbf1fbf1fbf1fbf1f151f0d1f151f391f3d1f3d1f3d1f3d 15,
  .lost .black (.line 2) []
    0x1f0d1f151f391f3d1f3d1f3d1f3d1f3d08001f8f1f8f1f8e1fbf1fbf1fbf1fbf00400a0000801fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .win .white (.node 36 9 none (.line 7) (.line 2) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff0fff00010eff0fff0eff0fff0fff0fff0fff0eff00010040057f03ff03ff03ff03ff03ff03ff0f8103ff0f7d0f7d0f7d0f7d0e7d057d1000057d 1,
  .lost .white (.line 3) []
    0x003000310f7d1000057d0e7d0f7d0f7d03ff03ff03ff002003ff03ff03ff03ff0fff0eff002803ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 60,
  .lost .black (.line 1) [(340, (.node 4 5 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f971fbf1f8f1fbf1fbf1fbf1f971fbf1f971f931f8b1fbf1fbb1f971fbf1fbf1fbb0c010c010c001f931fbb1fbf1fbf1f3d00400c010c000c010c001f3d1f3d 6,
  .lost .black (.line 5) [(73, (.node 11 9 none (.line 1) (.line 2) [])), (9, (.node 11 9 none (.line 1) (.line 4) []))]
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f97000e1f971fbf1fbf1fbf1f8e0800000100401f8f1f3d1f3d1f3d1f3d1f390a001f0d1f15 9,
  .win .white (.node 8 1 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00040fff0fff00300fff0fff0fff0fff0fff05ff0eff00310eff0fff0fff0fff0fff0eff057f003100200f7d0f7d0f7d0f7d0f7d10000f01037d 2,
  .win .white (.node 32 16 none (.line 3) (.line 2) [])
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d037d0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff00300fff0fff0fff0fff0fff0028057f00010fff0fff0fff0fff0fff0fff0fff0f810fff0fff0fff0fff0fff0eff002910000f7d0f7d0f7d0f7d0f7d00200e7d0f7d 8,
  .win .white (.node 8 16 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d00280f7d0f7d0f7d0f7d0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff002800290fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0eff0029100003ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff05ff00300f7d0f7d0f7d0f7d0f7d057d0e7d037d 24,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00310eff00200fff0fff0fff0fff0fff0eff057e00310f7d0f7d0f7d0f7d0f7d0f7d10000030 1,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe00300fff0fff0fff0fff0fff0fff0fff00310eff00200fff0fff0fff0fff0fff0eff057f00310f7d0f7d0f7d0f7d0f7d0f7d10000030 1,
  .win .black (.node 35 3 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1f8f1fbf1f971fbf1fbf1fbf1f8f1fbf1f8f1fbf1f971f971fbf1fbf0c001fbf1f8f1fbf1fbf1f971f971fbf00011fbf1f8f1fbf1fbf1fbf1f971f9300011fbb1f8b1f931fbf1fbf1fbb1f9300010c000c011f931f0d1f0d1f0d1f0d003d0c010c010040 0,
  .win .black (.node 1 4 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb0c001fbb1f971fbf1fbf0c000c011f970c011f971fbb1fbf1fbf1f3d1f3d0040003d000100010c001f0d 5,
  .lost .black (.line 0) [(513, (.node 2 0 none (.line 1) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f003a1fbf1fbf1fbf1fbf1fbb1f971f8b00801fbb1f0d1f0d1f0d1f0d1f0d08000040003d 1,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff00290eff03ff0fff0fff0fff0fff0fff0eff002903ff03ff03ff03ff03ff03ff03ff03ff00200fff0fff0fff0fff0fff0eff05ff10000f7d0f7d0f7d0f7d0f7d00300e7d0f7d 8,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf0c001fbf1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf1f971fbf1fbf1fbf1fbb0c011fbb1f971fbf1fbf1fbf1fbf1f970c011f970c010c001fbf1fbf1fbf1f0d0c0000401f3d1f3d1f3d1f3d1f3d 5,
  .win .black (.node 4 10 none .knight (.knight 10) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f0c001f971fbf1fbf1fbf1fbb1f971f8f0c011fbb1f8f1f8f1f8f1f8f1f8f003f0c01000e1f3d1f3d1f3d01001f151f0d1f150040 0,
  .win .black (.node 56 58 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d00400c01003d00010c001fbf0c000c010c011f841f851f911fbb1fbf1fbf1f971fbb1fbb1f8a1f931f971fbf1f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .lost .black (.line 7) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf00400a000a011fbb1fbf1fbf1fbf1fbf1f0d08000c0108001f3d1f3d1f3d1f3d 15,
  .win .white (.node 30 14 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff03fe0fff0fff05ff0fff0fff0fff0eff0020000405ff0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff10000f8103fe0fff0fff0fff0fff0fff057d037d057d0e7d0f7d0f7d0f7d0f7d 15,
  .lost .white (.line 0) [(75, (.node 2 1 none (.line 1) (.line 0) []))]
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff04fe02ff002004ff0fff0fff0fff0eff057e017f0031047f037d037d037d037d037d003000311000 0,
  .win .black (.node 25 9 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbb1fbf1fbf1fbf1fbf1fbb1f96000110001f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .lost .black (.line 0) [(3128, (.node 42 56 none (.line 6) (.line 2) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d0c0000401fbf1fbf1fbf1fbf1fbf0a0100011fbf1fbf1fbf1fbf1fbf0a0008001fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 18 2 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff000400200eff05ff0fff0fff0fff0e80057f0001057f0eff0f7d0f7d0f7d0f7d10000f01037d037d 3,
  .win .white (.node 23 14 none (.line 7) (.line 0) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff00300fff0fff0fff0fff002003ff057f00310fff0fff0fff0fff03ff0f81100000310fff0fff0fff0fff057d037d00280e7d0f7d0f7d0f7d0f7d 13,
  .win .white (.node 52 54 none (.line 0) (.line 2) [])
    0x0028037d057d0e7d0f7d0f7d0f7d0f7d03ff0f810001002003ff03ff03ff03ff05ff100005ff0eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff00280fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 46,
  .win .black (.node 36 53 none .knight (.knight 53) [])
    0x0040003c1f3d1f3d1f3d1f3d1f3d1f3d003e0a01003f1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 40 41 none (.line 0) (.line 6) [])
    0x0f7d0f7d0f7d0f7d057d0e7d037d0e7d0fff0fff0fff0fff0eff057f03ff057f0fff0fff0fff002803ff00310f8100200fff0fff0fff0fff0eff1000003105ff0fff0fff0fff0fff0fff0eff00300eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 34,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff00300fff03ff0fff0fff0fff0fff05ff00310fff03ff0fff0fff05ff0fff0fff00310eff03ff0eff05ff0fff0fff0fff0eff057f03ff057f0eff0fff0f7d0f7d0f7d1000002000300f7d0f7d 4,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d10000030037d037d0fff0fff00300eff058003ff00280eff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 59,
  .lost .black (.line 5) [(3184, (.node 41 49 none (.line 2) (.line 5) [])), (3184, (.node 41 49 none (.line 2) (.line 5) []))]
    0x1f3d1f3d1f3d1f151f391f051f0900401f8f1f8f1f8f1f8b1f871f8f08011fbb1f8f1f8f1f8f1f8f1f8b0a0008001f951fbf1fbf1fbf1fbb1f951f8b1f841fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f151f3d1f3d1f3d1f3d1f0d1f3d1f3d 56,
  .win .white (.node 58 56 none (.line 1) (.line 2) [])
    0x037d037d037d037d037d003000010f010fff0fff0fff0fff0fff0eff002910000fff0fff0fff0fff0fff00290eff0fff0fff0fff0fff0fff00290fff0fff00280fff0fff0fff00290fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .win .black (.node 29 30 none (.line 0) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f08001f8f1f8f1f8f1f8f1f8f00401f8f1f9501001fbf1fbf1fbf1fbf003a1f8f1fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 23,
  .win .black (.node 51 59 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d0040003d1f0d1f0d1f0d1fbf1fbf1fbf1f950c001f951fbb1fbf1fbf0a001f971fbb1f8e01001f971fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 21 39 none (.line 4) (.line 3) [])
    0x1f3d0c001f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf00400a001fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f00011fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f151f3d1f3d1f3d 47,
  .win .white (.node 23 30 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d0fff00280fff0fff05ff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff057f1000057f0eff0fff0fff0fff0fff00300f8103ff03ff03ff03ff03ff03ff002003ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0f7d037d0f7d0f7d057d0f7d0f7d0f7d 38,
  .lost .white (.knight 10) []
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff057f0eff0fff0fff003000310030000403ff03ff0f7d0f7d0f7d1000057d037d057d0e7d 4,
  .lost .white (.line 2) []
    0x0e7d037d0e7d057d0f7d0f7d0f7d0f7d057f03ff057f0eff0fff0fff0fff0fff03ff003000300fff0fff0fff0fff0fff05ff100000310eff0fff0fff0fff0fff00310fff0eff05fe0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 38,
  .win .white (.node 12 9 none (.line 1) (.line 4) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff0fff0eff057f0040057f03ff03ff03ff0020000100010f8103ff0f7d0f7d0f7d0f7d0e7d057d037d1000 0,
  .win .white (.node 23 5 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff05ff05ff0fff00200eff0eff02ff04ff05ff0fff0fff0eff00010030003100310eff0fff0fff0f7d037c0f01003110000f7d0f7d0f7d 3,
  .win .white (.node 62 63 none (.line 0) (.line 2) [])
    0x0f010020027d037d037d037d037d037d003101ff02ff03ff03ff03ff03ff03ff100004ff04ff0fff0fff0fff0fff0fff0fff0eff004005ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 47,
  .lost .white (.knight 41) []
    0x0f7d0f7d0f7d003000310031003110000fff0fff0fff00300031003100310fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 14 15 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003a1fbf1fbf1fbf1fbf1fbf1fbf0040001601001fbf1fbf1fbf1fbf1fbf003f0c001f8f1f8f1f8f1f8f1f8f1f8f1f0d1f151f391f3d1f3d1f3d1f3d1f3d 23,
  .lost .black (.line 5) []
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb0c001fbf1fbf1fbf1fbb1f970c0100401fbb1fbf1fbf1fbf1f0d1f0d08000c010c010c001f3d1f3d 12,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d057d0fff0fff0fff002003ff0eff05ff0fff0fff0fff0eff0fff03ff057f0eff0fff0fff0fff0fff1000003003ff03ff03ff0fff0fff0eff0031003005ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 36,
  .lost .black (.line 7) [(4031, (.node 23 63 none (.line 2) (.line 0) []))]
    0x00401f3d1f3d1f3d1f3d1f3d1f3d1f3d00010a011fbf1fbf1fbf1fbf1fbf1fbf00011fbb0a000a001fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 18 19 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff00280eff0fff0fff00280fff10000f81002003ff03ff0fff0fff0eff05ff03ff05ff0eff0fff0f7d0f7d057d0e7d037d0e7d057d0f7d 20,
  .win .black (.node 34 48 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401fbf1fbf1fbf0c000c010c010c01003f1fbf1fbf1fbf1fbf1fbf1fbb00011f8f1fbf1fbf1fbf1fbf1fbf08001fbb1f8e1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .black (.node 3 4 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb0a0100401fbf08001fbf1fbf1f0d1f0d1f0d003d0c001f0d1f0d1f0d 12,
  .win .black (.node 53 55 none (.line 0) (.line 2) [])
    0x1f0d1f151f391f3d1f3d1f3d1f3d1f3d003f000108000c001fbf1fbf1fbf1fbf00401f951fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011f971fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 47,
  .lost .white (.line 0) [(75, (.node 2 1 none (.line 1) (.line 0) []))]
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05fe04fe02ff002004ff0fff0fff0fff0eff057f017f0031047f037d037d037d037d037d003000311000 0,
  .lost .white (.line 7) []
    0x0f7d0f7d0f7d0f7d0e7d1000037d057d03ff03ff03ff03ff03ff03ff002003ff0fff0fff0fff00040eff002803ff05ff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 58]

theorem lib23_ok : lib23.all Entry.ok = true := by decide +kernel

end Chess.Box
