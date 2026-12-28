import ChessSolve.BoxLost

set_option maxRecDepth 100000

namespace Chess.Box

def lib13 : List Entry := [
  .win .black (.node 10 9 none (.line 1) (.line 4) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf0c000c010c010800003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d0040 0,
  .win .black (.node 1 8 none (.line 6) (.line 3) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f97003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f9700401fbf1fbf1fbf1fbf1fbf1fbf0c00003f1f3d1f3d1f3d1f3d1f3d1f3908001f0d 16,
  .lost .black (.line 1) []
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d004008001f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f01001f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 55,
  .win .white (.node 59 57 none (.line 1) (.line 0) [])
    0x037d037d037d037d002000010f0110000fff0fff0fff0fff0eff002903ff05ff0fff0fff0fff0fff00290eff03ff0eff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 42 49 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0e7d057d1000057d03ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff002003ff05ff0fff0fff0fff0fff00290eff03ff0eff0fff0fff0fff00290fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 57,
  .win .white (.node 13 14 none (.line 0) (.line 6) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0eff00310eff05ff0fff0fff0fff0fff057f0031057f0eff0fff0fff0fff0fff03ff0f81002003ff03ff03ff03ff03ff1000037d057d0e7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 17 1 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff00300eff0fff0fff0fff0fff0eff00200001057f0f7d0f7d0f7d0f7d0f7d037c0f011000 0,
  .win .black (.node 18 9 none (.line 7) (.line 2) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb08001f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1f3d1f3d1f3d1f3d01001f1500401f15 1,
  .win .black (.node 57 41 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f151f3908001f391fbf1fbf1fbf1fbf1fbb1f9700011f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f951f8f0a001fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 40,
  .win .black (.node 18 9 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a011fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a011fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb08001f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401f3d1f3d1f3d1f3d1f391f151f0d1f15 8,
  .win .white (.node 52 49 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d100003ff03ff03ff0020000100010f8103ff0fff0fff0fff0fff0eff05ff003005ff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .white (.node 28 49 none (.line 6) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d100003ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff0001003005ff0fff0fff0fff0fff00010eff0fff0eff0fff0fff0fff00200fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .white (.node 46 62 none (.line 2) (.line 1) [])
    0x10000f01037d037c0f7d0f7d0f7d0f7d05ff000100280eff0fff0fff0fff0fff0eff00200eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 29 5 none (.line 3) (.line 0) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff05ff0eff00010eff00200fff0fff0fff0eff057f000100290eff0fff0fff0fff037d037d0f0110000f7d0f7d0f7d0f7d 4,
  .lost .black (.line 1) [(399, (.node 5 6 none (.line 0) (.line 1) [])), (399, (.node 5 6 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbb1fbb1fbb1fbb1f971fbf1fbf1fbf1fbb0c001f861f931fbb1fbf1fbf1fbf00400c0108001f0d1f0d1f0d1f0d1f0d 7,
  .win .white (.node 25 49 none (.line 2) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d10000fff0fff0fff0fff0fff00300f8103ff0fff0fff0fff0fff0eff05ff000105ff0fff0fff0fff0fff05ff0eff00010eff0fff0fff0fff05ff0fff0fff00200fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 27 13 none (.line 5) (.line 2) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff00200fff0fff0fff0eff057f03ff00010eff0fff0fff0fff03ff03ff0f8103ff03ff03ff03ff03ff0e7d00281000057d0e7d0f7d0f7d0f7d 5,
  .lost .white (.line 3) []
    0x0f7d0e7d057d1000057d0e7d0f7d0f7d03ff03ff03ff002003ff03ff03ff03ff0fff0eff002803ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05fe0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 60,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff00200eff03ff0eff05ff0fff0fff0fff0eff002903ff057f0eff0fff0fff0f7d0f7d10000030037d037d037d037d 5,
  .win .black (.node 5 14 none (.line 4) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f01001f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f151f0d08001f391f3d1f3d1f3d1f3d 15,
  .win .white (.node 47 54 none (.line 6) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f8103fe0fff0fff0fff0fff0fff0020003105ff0eff0fff0fff0fff0fff0eff00300eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 63,
  .win .white (.node 42 33 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff0fff0eff002003fe057f0fff0fff0fff0fff0fff00300f8110000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 32,
  .win .white (.node 51 33 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d057d0f7d0f7d037d0f7d0fff0fff0fff0fff00200eff03ff0eff0fff0fff0fff0fff0eff000103ff002803ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 32,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d0fff0fff0fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0eff00310eff05ff0fff0fff0fff0fff057f0031057f0eff0fff0fff0fff0fff1000002003ff03ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 36 9 none (.line 7) (.line 4) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf08001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf00011fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb00011f8f1f971fbf1fbf1fbf1fbf1fbf0c00003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d0040 0,
  .win .white (.node 42 49 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0e7d057d1000002803ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff002003ff05ff0fff0fff0fff0fff05ff0eff03fe0eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .win .white (.node 23 14 none (.line 7) (.line 6) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff002003ff057e0eff0fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff1000037d00280e7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 27 54 none (.line 4) (.line 3) [])
    0x057d1000057d0e7d0f7d0f7d0f7d0f7d03ff0f8100300fff0fff0fff0fff0fff05ff03ff00010eff0fff0fff0fff0fff0eff03ff0eff00010fff0fff0fff0fff0fff03ff0fff0fff00200fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 62,
  .win .black (.node 32 24 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f970c001fbf1fbf1fbf1fbf1f8e1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb0a0100401fbf1fbf1fbf1fbf1fbf08001fbb1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 16,
  .win .black (.node 53 62 none (.line 4) (.line 1) [])
    0x0040003d1f0c1f3d1f3d1f3d1f3d1f3d1f951f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 43 41 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f0d1f391fbf1fbf1fbf1fbf1fbb0a001f8f1f971f8f1f8f1f8f1f8f08000001003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 40,
  .win .black (.node 12 15 none (.line 0) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f151f3d1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f9701001fbf1fbf1fbf1fbf1fbf003f000100010c001f8f1f8f1f8f1f8f00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 12 15 none (.line 0) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d057d0f7d03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff057f0eff0fff0fff0fff0fff0fff0f8100010001002000300fff0fff0fff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 6 15 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003a1fbf1fbf1fbf1fbf1fbf1fbf00400a001fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f1f0d08001f391f3d1f3d1f3d1f3d1f3d 23,
  .win .white (.node 11 14 none (.line 0) (.line 2) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff057f03ff00280eff0fff0fff0fff0fff03ff0f8100010001002003ff03ff03ff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .lost .white (.line 0) []
    0x002010000f7d0f7d0f7d0f7d0f7d0f7d003105ff0eff0fff0fff0fff0fff0fff0031002905ff0fff0fff0fff0fff0fff00200fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 62,
  .win .white (.node 11 25 none (.line 6) (.line 0) [])
    0x0f7d0f7d057d0f7d0f7d0f7d037d0f7d0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff000103ff05ff0fff0fff0fff0fff00200eff03ff0eff0f7d0f7d0f7d00280f7d0f7d037d0f7d 24,
  .win .black (.node 48 50 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f391f1500400a001f391f8f1f8f1f8f1f8f1f8f003f000108001fbf1fbf1fbf1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 58,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1fbf1fbf1f8e1f8f08000c001fbf1fbf1f3d1f3d1f391f1500401f151f391f3d 3,
  .lost .black (.line 0) [(3974, (.node 63 62 none (.line 1) (.line 0) [])), (3974, (.node 63 62 none (.line 1) (.line 0) []))]
    0x0c000c0100401f3d1f3d1f3d1f3d1f3d08000c010c011fbb1fbf1fbf1fbf1fbf1fbb1f8b1f931f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1f971f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 61,
  .win .black (.node 27 41 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f151f391f0d1f391fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb00011f8f0a001fbf1fbf1fbf1fbf08001fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 40,
  .lost .black (.line 0) [(3994, (.node 63 62 none (.line 1) (.line 0) [])), (3994, (.node 63 62 none (.line 1) (.line 0) []))]
    0x0c000c0100401f3d1f3d1f3d1f3d1f3d08000c010c011fbb1fbf1fbf1fbf1fbf1fbb1f8b1f931f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1f971f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f971f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 61,
  .lost .black (.line 2) [(965, (.node 23 15 none (.line 3) (.line 2) []))]
    0x1f0d1f3d1f3d1f3d1f3d1f151f3d1f3d1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f931fbb1fbf1fbf1fbf1fbf1fbf0c0008001fbb1fbf1fbf1fbf1fbf1fbf0c010c011f8b1f8f1f8f1f8f1f8f1f8f00401f111f151f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 55 62 none (.line 6) (.line 0) [])
    0x037d0f0110000f7d0f7d0f7d0f7d0f7d0020003005ff0e800fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 12 15 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf00400c011fbb1fbf1fbf1fbf1fbf1fbf003f000100010c001f8f1f8f1f8f1f8f1f0d08001f391f3d1f3d1f3d1f3d1f3d 23,
  .lost .black (.line 2) []
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f08001fbb1fbf1fbf1fbf1fbf1fbf0c000c011f8f1f8e1fbf1fbf1fbf1fbf00400c011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 23,
  .win .black (.node 52 60 none (.line 2) (.line 1) [])
    0x1f3d1f3d0040003d1f0d1f0d1f0d1f0d1fbf1fbb0a010c001f951fbb1fbf1fbf1fbf08001fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .lost .black (.line 0) []
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f971f8e1f971f8f1f8f1f8f1f8f1f8f1f8f080000401fbf1fbf1fbf1fbf1fbb1f950c001f951fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 24,
  .win .black (.node 45 54 none (.line 4) (.line 3) [])
    0x1f1500400a001f391f3d1f3d1f3d1f3d1f8f003f1f8f1f8e1fbf1fbf1fbf1fbf1f951f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .lost .black (.line 3) [(3582, (.node 47 55 none (.line 2) (.line 3) [])), (3582, (.node 47 55 none (.line 2) (.line 3) []))]
    0x00401f391f111f3d1f3d1f3d1f3d1f3d0c010c011f8b1f8f1f8f1f8f1f8f1f8f0c0008001fbb1fbf1fbf1fbf1fbf1fbf1f8f1f911fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f151f3d1f3d 63,
  .win .white (.node 50 59 none (.line 4) (.line 1) [])
    0x0f7d0f7d0f7d10000f01037d037d037d0fff0fff0eff002903ff00200eff0fff0fff0fff00200eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 60,
  .win .white (.node 21 14 none (.line 5) (.line 2) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d057d0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff00200eff0fff0fff0fff0fff03ff0f8103ff03fe0fff0fff0fff0fff057d100000280e7d0f7d0f7d0f7d0f7d 6,
  .win .black (.node 30 46 none (.line 2) (.line 1) [])
    0x1f391f3d1f391f151f3d1f3d1f3d1f3d1f970c001f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb08001fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d 47,
  .lost .white (.line 1) []
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d1000002003ff03fe0fff0fff0fff0fff05ff003005fe0eff0fff0fff0fff0fff0eff0fff0eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .black (.node 22 13 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1f971fbb1f8f1fbb0a011fbf1fbf1fbf1fbb08001f8f0a011fbb1fbf1fbf1fbf1f8f1f8f003f1f8f1f8f1f8f1f8f1f8f1f391f1500401f151f391f3d1f3d1f3d 5,
  .win .white (.node 18 11 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0eff05fe0fff0fff0fff0eff057f003000200eff0fff03ff03ff03ff03ff0f8103ff03ff03ff0f7d0f7d0e7d057d1000057d0e7d0f7d 3,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff00290eff03ff0eff0fff0fff0fff0fff0e80002903ff057f0f7d0f7d0f7d0f7d0f7d10000030037d 2,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbb08001fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf0c001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f1f941fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .win .white (.node 45 52 none (.line 6) (.line 3) [])
    0x0f7d0e7d057d1000057d0e7d0f7d0f7d03ff03ff03ff0f8103ff03ff03ff03ff0fff0eff0020003005ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .white (.node 27 6 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff00200fff0fff0fff0eff03ff0eff00010fff0fff0fff0fff057f03ff00010eff0fff0fff0fff0fff10000f01037d037d037d037d037d037d 7,
  .win .black (.node 49 57 none (.line 2) (.line 0) [])
    0x1f0d1f0d1f0d1f0d1f0d1f0d003d00401fbf1fbf1fbf1fbf1fbb0c000c001f951fbf1fbf1fbf1fbf1fbf1fbb0c001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .black (.node 23 14 none (.line 7) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf08001f8f1f9701001fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f00401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .win .white (.node 22 38 none (.line 2) (.line 1) [])
    0x0f7d037d0f7d0f7d057d0f7d0f7d0f7d0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff000105ff0eff0fff0fff0fff0fff0eff00200eff05ff0fff0fff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d 39,
  .win .white (.node 46 53 none (.line 6) (.line 3) [])
    0x0e7d057d1000057d00040f7d0f7d0f7d03ff03ff0f8103ff03ff03ff03ff03ff0eff002003ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 61,
  .win .white (.node 47 54 none (.line 6) (.line 3) [])
    0x057d1000057d0e7d0f7d0f7d0f7d0f7d03ff0f8103ff03ff03ff03ff03ff03ff002003ff05ff00040fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 62,
  .win .white (.node 45 54 none (.line 4) (.line 3) [])
    0x057d1000057d0e7d0f7d0f7d0f7d0f7d03ff0f81003100300fff0fff0fff0fff05ff03fe00200eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 62,
  .win .white (.node 49 33 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d057d0f7d0f7d037d0f7d0fff0fff0fff0fff05ff0eff00200eff0fff0fff0fff0fff0eff057f0001002803ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 32,
  .win .white (.node 29 22 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff00200eff0fff0fff0fff0fff10000f8103fe0fff0fff0fff0fff0fff05ff003005ff0eff0fff0fff0fff0fff0e7d0f7d0e7d057d0f7d0f7d0f7d0f7d 23,
  .win .white (.node 10 1 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00300fff0fff0fff0fff05ff0fff0fff00310fff0fff0fff0fff0fff05ff0eff00310eff0fff0fff0fff0fff0eff00200031057f037d037d037d037d037d037d0f011000 0,
  .win .black (.node 30 14 none (.line 3) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbb1fbf1fbf1fbf1fbf1fbf1f9700011f961fbb1fbf1fbf1fbf1fbf1f8f003f0c001fbf1fbf1fbf1fbf1fbf00401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .win .white (.node 52 54 none (.line 0) (.line 1) [])
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d10000f810001002003ff03ff03ff03ff05ff003005fe0eff0fff0fff0fff0fff0eff0fff0eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .lost .black (.line 2) [(3572, (.node 63 55 none (.line 3) (.line 2) [])), (3572, (.node 63 55 none (.line 3) (.line 2) []))]
    0x0c0008001f391f3d1f3d1f3d1f3d1f3d0c010c011f8b1fbf1f8f1f8f1f8f1f8f00400c011f931fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f15 47,
  .win .black (.node 29 15 none (.line 5) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f151f3d1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f00011fbb1fbf1fbf1fbf1fbf1fbf003f1f8e1fbf1fbf1fbf1fbf1fbf1fbf00400a001f391f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 25 11 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff00280fff0fff05ff0eff03ff0eff00200fff0fff0fff0eff057f03ff00010eff0fff03ff03ff03ff03ff0f8103ff03ff03ff0f7d0f7d0e7d057d1000057d0e7d0f7d 3,
  .lost .white (.line 3) []
    0x0f7d0f7d0e7d057d100000280e7d0f7d03ff03ff03ff03ff002003ff03ff03ff0fff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .win .white (.node 51 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d0028100003ff03ff03ff03ff0020000100010f810fff0fff0fff0fff0fff0eff05ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0f7d057d0f7d0f7d0f7d0f7d0f7d037d 56,
  .win .white (.node 43 50 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0e7d00281000057d0e7d0fff0fff0fff0fff03fe0f8103ff03ff0fff0fff0fff0eff002003ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 58,
  .lost .white (.line 1) [(3583, (.node 61 63 none (.line 0) (.line 2) []))]
    0x100000010030037d037d037d037d037d0fff00290eff0fff0fff0fff0fff0fff0fff0e8000290fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 53 54 none (.line 0) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f81002003ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff000405ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 63,
  .win .white (.node 2 9 none (.line 6) (.line 4) [])
    0x057d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff00040fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff03ff03ff03ff0f8103ff0f7d0f7d0f7d0f7d0e7d0020037d1000 0,
  .win .white (.node 45 46 none (.line 0) (.line 1) [])
    0x0e7d037d0e7d057d0f7d0f7d0f7d0f7d057f03ff057f0eff0fff0fff0fff0fff10000f81002000300fff0fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0eff03fe0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 47,
  .win .black (.node 58 49 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3908001f0d1f151f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f950c011f951fbf1fbf1fbf1fbf1f961fbb0c001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .black (.node 10 9 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbb0c001fbb1fbf1fbf1fbf1fbf1fbb1f970c011f971f8f1f8f1f8f1f8f1f8f0800003f00401f3d1f3d1f3d1f3d1f391f151f0d1f15 8,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf003a1fbf1fbf1fbf1fbf1fbb0c0100401f971f3d1f3d1f3d1f3d1f3d0c0008001f0d 9,
  .win .black (.node 6 30 none (.line 2) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f0c001fbf1fbf1fbf1fbf1fbf1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbf1f3d08001f3d1f3d1f151f3d1f3d1f3d 31,
  .win .white (.node 44 51 none (.line 6) (.line 3) [])
    0x0f7d0f7d0e7d057d1000057d00040f7d03ff03ff03ff03ff0f8103ff03ff03ff0fff0fff0eff002003ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 59,
  .win .white (.node 25 41 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d057d0e7d037d0e7d0fff0fff0fff0fff0eff057f03ff002803ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff000105ff0fff0fff0fff0fff05ff0eff00200eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0f7d057d0f7d0f7d0f7d0f7d037d0f7d 40,
  .lost .white (.line 1) []
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff0031003100200eff0fff0fff0fff0f7d10000030037c0f7d0f7d0f7d0f7d 6,
  .win .black (.node 20 38 none (.line 4) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf0a001f8f1f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f00011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d 39,
  .win .white (.node 5 14 none (.line 4) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d057d0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff000403ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff057d037d00200e7d0f7d0f7d0f7d0f7d 15,
  .win .white (.node 15 7 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0eff00280fff0fff0fff0fff0fff003000290e800fff0fff0fff0fff0fff0f0110000f7d0f7d0f7d0f7d0f7d0f7d 6,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d037d037d0f7d0f7d0f7d0fff0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff05ff0fff0fff0fff03ff03ff0fff05ff05ff0fff0fff002002ff02ff04ff05ff0fff0fff0eff0fff017f017f047f0eff0fff0f7d0f7d100000310030037d037d037d 5,
  .lost .black (.line 6) []
    0x1f3d1f3d1f3d1f3d08000c010c0108001fbf1fbf1fbf1fbf1fbf0a0100400c011fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 49,
  .lost .white (.line 3) []
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d002003ff03ff03ff03ff03ff03ff03ff003105fe0eff0fff0fff0fff0fff0fff00310eff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 48 49 none (.line 0) (.line 7) [])
    0x0f7d0f7d0f7d0f7d0e7d1000037d057d0fff0fff0fff0fff003000310f8100200fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05fe0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 58,
  .lost .black (.line 0) []
    0x1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f080000401fbf1fbf1fbf1fbf01001f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d 24,
  .win .black (.node 31 15 none (.line 3) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f151f3d1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf08001fbb1f971fbf1fbf1fbf1fbf1fbf00011f971fbb1fbf1fbf1fbf1fbf1fbf003f0c010c010c001fbf1fbf1fbf1fbf00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff1000002003ff03ff03ff03ff03ff03ff057d0030057d0e7d0f7d0f7d0f7d0f7d 15,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff00280fff0fff0fff0fff057f03ff00290eff0fff0fff0fff0fff1000002003ff03ff03ff03ff03ff03ff057d037d057d0e7d0f7d0f7d0f7d0f7d 15,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d10000030037d0fff0fff0fff0fff0e8005ff03ff05ff0fff0fff0fff0fff05ff0eff03ff00040fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 58,
  .win .black (.node 20 13 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f08001fbb1fbf1fbf1fbf1f8f1f8f003f1f8f1f8f1f8f1f8f1f8f01001f1500401f151f391f3d1f3d1f3d 5,
  .win .white (.node 24 10 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff00280eff03ff0eff00200fff0fff0fff0eff002903ff00010eff03ff03ff03ff03ff03ff0f8103ff03ff0f7d0f7d0f7d0e7d057d1000057d0e7d 2,
  .win .white (.node 19 12 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff00280fff0fff0fff0eff057f03ff00200eff0fff0fff03ff03ff03ff0f8103fe0fff0fff0fff0f7d0e7d057d1000057d0e7d0f7d0f7d 4,
  .lost .white (.line 1) []
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d1000002003fe0fff0fff0fff0fff0fff05ff003005ff0eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .lost .black (.line 3) []
    0x00401f151f391f3d1f3d1f3d1f3d1f3d08001f8f1f8f1f8f1f8f1f8f1f8f1f8f10001f951fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 63,
  .win .black (.node 43 50 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f390a0000401f151f391fbf1fbf1fbf1fbf1f8e003f1f8f1f8f1fbf1fbf1fbf1fbb08001f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 58,
  .win .black (.node 62 46 none (.line 3) (.line 6) [])
    0x1f3908001f391f151f3d1f3d1f3d1f3d1f9700011f971fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f00400c011f951fbb1fbf1fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 39,
  .lost .white (.line 1) []
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d1000002003ff03fe0fff0fff0fff0fff05ff003005ff0eff0fff0fff0fff0fff0eff0fff0eff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .white (.node 18 2 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff000100290f800f7d0f7d0f7d0f7d0f7d0f0100311000 0,
  .win .white (.node 40 32 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0eff002000300fff0fff0fff0fff0fff03fe00310f810fff0fff0fff0fff0fff0eff003110000fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff05ff0fff0fff0fff0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d 24,
  .win .white (.node 41 25 none (.line 3) (.line 0) [])
    0x0f7d0f7d057d0f7d0f7d0f7d037d0f7d0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff00200eff0fff0fff0fff0fff0eff057f0001057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff03ff00280fff0fff0fff0fff05ff0eff03ff0eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 24,
  .win .black (.node 17 8 none (.line 7) (.line 2) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001f8e1fbf1fbf1fbf1fbf1fbf1fbf1f8e003f1f3d1f3d1f3d1f3d1f3d1f390a000040 0,
  .win .black (.node 25 9 none (.line 3) (.line 2) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1fbf1fbb1f9700011f971f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .win .black (.node 50 49 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d00401f8f1f8f1f8f1f8f1f8f0800003f1f8f1fbf1fbf1fbf1fbf1fbb1f951f8f0a001fbf1fbf1fbf1fbf1f971fbb1f8e1fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .lost .black (.line 1) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a001fbf1fbf1fbf1fbf00161f8f0a011fbb1fbf1fbf1fbf1fbf00400c001f0d1f0d1f0d1f0d1f0d1f0d 7,
  .win .white (.node 11 2 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0eff0eff02ff04ff0fff0fff0fff0eff002000300031047f037d037d037d037d037d0f0100311000 0,
  .win .black (.node 45 54 none (.line 4) (.line 1) [])
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8f01001f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 55,
  .win .black (.node 26 33 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f0a001fbf1fbf1fbf1fbf1fbf1f8e003f00401fbf1fbf1fbf1fbf1fbb08001f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d 32,
  .win .white (.node 34 25 none (.line 7) (.line 0) [])
    0x0f7d0f7d057d0f7d0f7d0f7d037d0f7d0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff002003ff057f0fff0fff0fff0fff0fff03fe0f8110000fff0fff0fff0fff0eff05ff03ff00280fff0fff0fff0fff05ff0eff03ff0eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 24,
  .win .white (.node 19 33 none (.line 6) (.line 0) [])
    0x0f7d0f7d0f7d057d0f7d0f7d037d0f7d0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f0fff0fff0fff0fff003000310f8110000fff0fff0fff0fff0eff000103ff05ff0fff0fff0fff0fff00200eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 32,
  .win .black (.node 54 52 none (.line 1) (.line 3) [])
    0x1f3d1f391f1500401f151f391f3d1f3d0c0008000001003f1f8f1f8f1f8f1f8f1fbf1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 50 49 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d1f151f8f1f8f1f8f1f8f1f8f0800003f00401fbf1fbf1fbf1fbf1fbb1f951f8f0a001fbf1fbf1fbf1fbf1f971fbb1f8e1fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .black (.node 22 6 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbb08001fbb0a011fbf1fbf1fbf1fbf1f9700010a011fbb1fbf1fbf1fbf1fbf0040003d1f0d1f0d1f0d1f0d1f0d1f0d 7,
  .win .black (.node 44 53 none (.line 4) (.line 3) [])
    0x1f391f1500401f151f391f3d1f3d1f3d1f8f1f8f003f0c010c010c001fbf1fbf1fbb1f951f8f08001fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 61,
  .win .white (.node 53 54 none (.line 0) (.line 7) [])
    0x1000037d00280e7d0f7d0f7d0f7d0f7d03ff0f81002003ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 63,
  .lost .white (.line 2) [(2043, (.node 39 31 none (.line 3) (.line 2) [])), (2043, (.node 39 31 none (.line 3) (.line 2) []))]
    0x037d0f7d0f7d057d0f7d0f7d0f7d0f7d03ff0eff05ff05ff0fff0fff0fff0fff03ff047f04ff0fff0fff0fff0fff0fff0020017f02ff03ff03ff03ff03ff03ff003100300eff0fff0fff0fff0fff0fff100000310eff0fff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 32 48 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401fbf1fbf1fbf1fbf0c000c010c01003f1fbf1fbf1fbf1fbf1fbf1fbb1f9500011fbf1fbf1fbf1fbf1fbf1f971fbb08001fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1f3d1f151f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .black (.node 18 63 none (.line 4) (.line 0) [])
    0x003d00401f3d1f3d1f3d1f3d1f3d1f3d0c0000011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb00011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .win .white (.node 37 61 none (.line 2) (.line 0) [])
    0x037d037d0f0110000f7d0f7d0f7d0f7d0eff0020000100310eff0fff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d00400c001f0d1f0d1f0d1fbf1fbf1fbb0c010c0108001fbb1fbf1fbf1fbf1f961fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 60,
  .win .black (.node 47 54 none (.line 6) (.line 3) [])
    0x1f1500401f151f391f3d1f3d1f3d1f3d1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f08001f8f1f9501001fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .win .white (.node 29 53 none (.line 2) (.line 3) [])
    0x0e7d057d1000057d0e7d0f7d0f7d0f7d03ff03ff0f8103ff03ff03ff03ff03ff0eff05ff000100280eff0fff0fff0fff05ff0eff00010eff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 61,
  .win .white (.node 26 2 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0eff0020000100310eff037d037d037d037d037d0f0110000f7d 1,
  .lost .white (.line 3) []
    0x0f7d0e7d00300f7d0f7d0f7d0f7d0f7d1000057f0eff0fff0fff0fff0fff0fff003000300fff0fff0fff0fff0fff0fff03ff05ff0eff0fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff037d0f7d0f7d0f7d0f7d057d0f7d0f7d 55,
  .win .black (.node 28 55 none (.line 4) (.line 3) [])
    0x00401f151f391f3d1f3d1f3d1f3d1f3d003f0c010c001fbf1fbf1fbf1fbf1fbf1f8f00011fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb00011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf08001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f151f3d 63,
  .lost .black (.line 3) []
    0x00401f3d0c001f3d1f3d1f3d1f3d1f3d0c001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f0a001fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 46 53 none (.line 6) (.line 3) [])
    0x0e7d057d1000057d0e7d0f7d0f7d0f7d03ff03ff0f8103ff03ff03ff03ff03ff0004002003ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 42 50 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f390a0000401f151f391fbf1fbf1fbf1fbf1f8e003f1f8f1f8f1fbf1fbf1fbf1fbb1f9508001f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 58,
  .win .black (.node 45 46 none (.line 0) (.line 1) [])
    0x1f391f0d1f391f3d1f3d1f3d1f3d1f3d1f971f8f0a001fbb1fbf1fbf1fbf1fbf0040003f08001f8f1f8f1f8f1f8f1f8f1f951f8e1f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 47,
  .win .black (.node 37 46 none (.line 4) (.line 1) [])
    0x1f391f0d1f391f151f3d1f3d1f3d1f3d1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8e1fbf1fbf1fbf1fbf0a001f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d 47,
  .lost .white (.line 1) []
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05fe0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff1000002003ff03ff03ff03ff03ff03ff05ff03ff00280eff0fff0fff0fff0fff0e7d037d0e7d0f7d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 28 14 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1f8e1fbb08001fbf1fbf1fbf1fbf1f971f8f00011fbb1fbf1fbf1fbf1fbf0040003f0c001fbf1fbf1fbf1fbf1fbf1f151f0d1f151f391f3d1f3d1f3d1f3d 15,
  .win .black (.node 50 49 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d00401f8f1f8f1f8f1f8f1f8f0800003f1f8f1fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f01001fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .white (.node 63 54 none (.line 7) (.line 5) [])
    0x0020037d10000e7d0f7d0f7d0f7d0f7d03ff0f81002103ff03ff03ff03ff03ff05ff002005ff0eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 61,
  .win .white (.node 41 49 none (.line 2) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d10000fff0fff0fff0fff003000310f8103ff0fff0fff0fff0fff0eff05ff002005ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05fe0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .black (.node 47 54 none (.line 6) (.line 3) [])
    0x1f1500401f151f391f3d1f3d1f3d1f3d0c00003f1f8f1f8f1f8f1f8f1f8f1f8f08001f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8e1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .win .black (.node 19 16 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb08001f8f1f8f1f8f1f8f1f8f0c0000010001003f1fbf1fbf1fbf1fbf1fbf1fbb0c0100401f3d1f3d1f3d1f3d1f3d1f151f391f3d 8,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d037c037d003010000f7d0fff0fff0fff0eff0020003100310eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 57,
  .win .black (.node 53 46 none (.line 5) (.line 1) [])
    0x1f391f0d1f391f151f3d1f3d1f3d1f3d1f971f8f08001fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f950c011f951fbb1fbf1fbf1fbf1fbf1fbb0c011fbb1f971fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 47,
  .win .white (.node 49 48 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d037d03ff03ff03ff03ff03ff03ff00300f810fff0fff0fff0fff0fff0eff002910000fff0fff0fff0fff0fff00290e800fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .black (.node 41 49 none (.line 2) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d00401f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf01001f9508001f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .black (.node 57 56 none (.line 1) (.line 2) [])
    0x1f0d1f0d1f0d1f0d1f0d1f0d0c00003d1fbf1fbf1fbf1fbf1fbf1fbb0a0000401fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .lost .white (.line 2) []
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff00290fff0fff0fff0eff03ff0eff00290fff0fff0fff0fff057f03ff00290eff0fff0fff0fff0fff03ff002003ff03ff03ff03ff03ff03ff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .win .black (.node 4 18 none (.line 6) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003f1fbf1fbf1fbf1fbf1fbf1fbf00011fbf0a01003e1f3d1f3d0c000a000c010c010c010040 0,
  .win .white (.node 46 62 none (.line 2) (.line 1) [])
    0x10000f01037d037d037d037c0f7d0f7d05ff000100280eff0fff0fff0fff0fff0eff00200eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 49 25 none (.line 3) (.line 0) [])
    0x0f7d0f7d057d0f7d0f7d0f7d037d0f7d0fff0fff0fff05ff0fff0fff00200fff0fff0fff0fff0fff05ff0eff00010eff0fff0fff0fff0fff0eff057f0001057f0fff0fff0fff0fff0fff00300f8110000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 24,
  .lost .white (.line 2) []
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff03fe0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f0fff0fff0fff0fff00300031002003ff0f7d0f7d0f7d0f7d0e7d057d1000057d 1,
  .win .black (.node 10 9 none (.line 1) (.line 4) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1f8e1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf0c000c010800003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d0040 0,
  .win .black (.node 37 1 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb00010c001f971f0d1f0d1f0d1f0d1f0d1f0d003d0040 0,
  .win .black (.node 17 8 none (.line 7) (.line 2) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001f8e1fbf1fbf1fbf1fbf1fbf1f8e1f8f003f1f3d1f3d1f3d1f3d1f3d1f390a000040 0,
  .win .black (.node 6 14 none (.line 2) (.line 7) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf004008011f971fbb1fbf1fbf1fbf1fbf1f8f003f08001fbf1fbf1fbf1fbf1fbf1f1508001f151f391f3d1f3d1f3d1f3d 23,
  .lost .white (.line 1) [(3063, (.node 54 55 none (.line 0) (.line 2) []))]
    0x037d00300e7d0f7d0f7d0f7d0f7d0f7d1000003003ff03ff03ff03ff03ff03ff0fff00210eff0fff0fff0fff0fff0fff0fff0eff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .black (.node 37 46 none (.line 4) (.line 1) [])
    0x1f391f0d1f391f3d1f3d1f3d1f3d1f3d1f971f8f0a001fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f961fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .lost .black (.line 1) []
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf00801f8f1f971fbb1fbf1fbf1fbf1fbf004008001f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 31,
  .lost .white (.line 1) [(194, (.node 1 3 none (.line 0) (.line 1) [])), (194, (.node 1 3 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0fff05ff0eff0fff0eff05ff0fff0fff0fff0eff00310030057f0eff0fff0f7d0f7d0f7d100000300f7d0030037d 4,
  .win .black (.node 29 57 none (.line 6) (.line 0) [])
    0x1f0d1f0d1f0d1f0d1f0d1f0d003d00401fbf1fbf1fbf1fbf1fbb00010c001f951fbf1fbf1fbf1fbf00011fbb1fbf1fbb1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 26 8 none (.line 7) (.line 2) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff00200eff0fff0fff0fff0fff0fff0fff0eff000103fe0fff0fff0fff0fff0fff003000310f810f7d0f7d0f7d0f7d0f7d0e7d057d1000 0,
  .win .black (.node 53 46 none (.line 5) (.line 1) [])
    0x01001f0d1f391f151f3d1f3d1f3d1f3d1f971f8f08001fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d 47,
  .win .white (.node 13 15 none (.line 0) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff03ff057e00040fff0fff0fff0fff0fff0f810001003003ff03ff03ff03ff03ff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d00400c001fbf1fbf1fbf1fbf1fbf003a0a011f8f1fbf1fbf1fbf1fbf1fbf0a011fbb1f8f1fbf1fbf1fbf1fbf0a011fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 57,
  .lost .white (.line 1) []
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05fe0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff002803ff057f0eff0fff0fff0fff0fff1000002003ff03ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 22 6 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb0c0001001f971fbf1fbf1fbf1fbf1f9700011f971fbb1fbf1fbf1fbf1fbf0040003d1f0c1f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 17 9 none (.line 3) (.line 6) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff03fe0eff0fff0fff0fff0fff0eff057f0020057f0fff0fff0fff0fff003000310f8103ff0f7d0f7d0f7d0f7d0e7d1000037d057d 2,
  .lost .white (.line 1) []
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d1000002003ff03ff03ff03fe0fff0fff05ff003005fe0eff0fff0fff0fff0fff0eff0fff0eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .black (.node 20 13 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb1f971f8e08001fbb1fbf1fbf1fbf1f8f1f8f003f0c010c001fbf1fbf1fbf1f391f1500401f151f391f3d1f3d1f3d 5,
  .win .white (.node 37 46 none (.line 4) (.line 1) [])
    0x0e7d037d0e7d0f7d0f7d0f7d0f7d0f7d057f03ff00280eff0fff0fff0fff0fff10000f8103ff03ff03fe0fff0fff0fff05ff03ff00200eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0f7d037d0f7d0f7d0f7d0f7d057d0f7d 47,
  .win .white (.node 33 24 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d037d0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0eff002003ff03ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff002910000fff0fff0fff0fff0fff00200eff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 16,
  .win .black (.node 37 46 none (.line 4) (.line 1) [])
    0x1f391f0d1f391f3d1f3d1f3d1f3d1f3d1f971f8f1f961fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .win .white (.node 52 54 none (.line 0) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f810001002003ff03ff03ff03ff05ff003005ff0eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 27 13 none (.line 5) (.line 2) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff00200fff0fff0fff0eff057f03ff00010eff0fff0fff0fff03ff03ff0f81003100300fff0fff0fff0e7d057d1000057d0e7d0f7d0f7d0f7d 5,
  .win .white (.node 20 13 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff03fe0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff00200eff0fff0fff0fff03ff03ff0f8103ff03ff03ff03ff03ff0e7d00281000057d0e7d0f7d0f7d0f7d 5,
  .win .white (.node 54 55 none (.line 0) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f81003003ff03ff03ff03ff03ff03ff03ff05fe00040fff0fff0fff0fff0fff03fe0eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 25 9 none (.line 3) (.line 0) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00300fff0fff0fff0fff05ff0fff0fff00310fff0fff0fff0fff0fff05ff0eff00200eff0fff0fff0fff0fff0eff057f0001057f03ff03ff03ff03ff03ff03ff0f8110000f7d0f7d0f7d0f7d0e7d057d037d057d 8,
  .win .black (.node 35 32 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1f8f1f8f1f8f1f8f0c0000010001003f1fbf1fbf1fbf1fbf1fbf1fbb0a0100401fbf1fbf1fbf1fbf1fbf08001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 24,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d004008001fbf1fbf1fbf1fbf1fbf003a1f950c011fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .win .white (.node 43 51 none (.line 2) (.line 3) [])
    0x0f7d0f7d0e7d057d1000057d0e7d0f7d0fff0fff0fff00300f8103ff03fe0fff0fff0fff0eff05ff002005ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 59,
  .win .white (.node 34 25 none (.line 7) (.line 0) [])
    0x0f7d0f7d057d0f7d0f7d0f7d037d0f7d0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff002003ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff00040f7d0f7d0f7d057d0f7d0f7d037d0f7d 24,
  .win .white (.node 18 9 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff00290eff03fe0eff0fff0fff0fff0fff0eff002003ff057f03ff03ff03ff03ff03ff03ff0f8110000f7d0f7d0f7d0f7d0e7d057d037d057d 8,
  .win .black (.node 6 7 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003a0a001fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf003d0c001f0d1f0c1f3d1f3d1f3d1f3d 15,
  .win .black (.node 30 12 none (.line 7) (.line 4) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf08001fbb1f8f1fbb1f971fbf1fbf1fbf1fbb00011f8f1f971fbb1fbf1fbf1f8f1f8f1f8f003f0c010c001fbf1fbf1f3d1f391f151f0d00401f391f3d1f3d 3,
  .win .black (.node 29 22 none (.line 5) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f08001fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf01001f0d1f391f151f3d1f3d1f3d1f3d 23,
  .lost .black (.line 2) [(391, (.node 22 14 none (.line 3) (.line 2) []))]
    0x1f0d1f0d1f3d1f3d1f3d1f3d1f3d1f151f8f1f8f1fbf1fbf1fbf1fbf1f971fbf1f8f1f8f1fbf1fbf1fbf1f971fbf1fbf1f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1f8b1f8b1fbb1f971fbf1fbf1fbf1fbf1f8708001f931fbb1fbf1fbf1fbf1fbf0c00000f1f8f1f8f1f8f1f8f1f8f1f8f00401f151f111f391f3d1f3d1f3d1f3d 7,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff05ff0eff03ff0eff00280fff0fff0fff0eff057f03ff00290eff0fff0fff0fff03ff03ff002003ff03ff03ff03ff03ff0e7d057d1000057d0e7d0f7d0f7d0f7d 5,
  .win .black (.node 0 8 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a00003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a0100401fbf1fbf1fbf1fbf1fbf1f8e1f8f003f1f3d1f3d1f3d1f3d1f3d1f391f150c00 16,
  .win .white (.node 12 14 none (.line 0) (.line 6) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d057d0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff03ff0f8100010020003100300fff0fff1000037d057d0e7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 54 38 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb08001fbb1f971fbf1fbf1fbf1fbf1f9700011f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f0a011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 39,
  .win .white (.node 25 57 none (.line 2) (.line 0) [])
    0x037d037d037d037d037d037d0f0110000fff0fff0fff0fff0eff0028000105ff0fff0fff0fff0fff0fff0eff00010eff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .black (.node 41 50 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f391f1500400a001f391f8f1f8f1f8f1f8f1f8f003f1f8f1f8f1fbf1fbf1fbf1fbb1f951f8f08001fbb1fbf1fbf1fbf1f961fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 58,
  .win .black (.node 47 54 none (.line 6) (.line 3) [])
    0x0a0000401f151f391f3d1f3d1f3d1f3d1f8f003f1f8f1f8f1f8f1f8e1fbf1fbf08001f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .win .black (.node 57 33 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f151f3d1f3d08001f3d1fbf1fbf1fbf1fbf1f971fbb00011fbb1fbf1fbf1fbf1fbf1fbb1f9700011f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb0a001f8f1f951fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 32,
  .win .black (.node 6 30 none (.line 2) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1f971f8f0a001fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbf1f3d08001f3d1f3d1f151f3d1f3d1f3d 31,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1f970c011f971fbb1fbf1fbf1fbf1fbf004008001f8e1fbf1fbf1fbf1fbf1fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 31,
  .win .white (.node 1 25 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0eff002803ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff000105ff0fff0fff0fff0fff05ff0eff00010eff0f7d0f7d0f7d057d0f7d0f7d00200f7d 24,
  .win .white (.node 26 17 none (.line 7) (.line 0) [])
    0x0f7d057d0f7d0f7d0f7d0f7d037d0f7d0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff000403ff0eff0fff0fff0fff0fff0eff002003ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff03ff05ff0f7d0f7d0f7d0f7d057d0e7d037d0e7d 16,
  .win .white (.node 25 41 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d057d0e7d037d0e7d0fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff0029000105ff0fff0fff0fff0fff00280eff00200eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 40,
  .win .black (.node 59 57 none (.line 1) (.line 0) [])
    0x1f0d1f0d1f0d1f0d08000001003d00401fbf1fbf1fbf1fbf01001f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .black (.node 20 38 none (.line 4) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f00400c0100011fbb1fbf1fbf1fbf1fbf1fbb0c001fbb08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 31,
  .win .white (.node 10 8 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280eff0fff0fff0fff0fff0fff0fff0eff002903fe03ff03ff03ff03ff03ff002000010f810f7d0f7d0f7d0f7d0f7d0e7d057d1000 0,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f391f151f0d1f151f8f1f8f1f8f1f8f1f8f1f8f080000401fbf1fbf1fbf1fbf1fbb1f950c011f951fbf1fbf1fbf1fbf1f971fbb0c011fbb1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .white (.node 28 55 none (.line 4) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f8100300fff0fff0fff0fff0fff0fff03fe00010eff0fff0fff0fff0fff0fff0fff0eff00010fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .white (.node 54 51 none (.line 1) (.line 3) [])
    0x0f7d0f7d0e7d057d1000057d0e7d0f7d03ff0020000100010f8103ff03ff03ff0fff0fff0eff002803ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 59,
  .win .white (.node 44 51 none (.line 6) (.line 3) [])
    0x0f7d0f7d0e7d057d1000057d0e7d0f7d03ff03ff03ff03ff0f8103ff03ff03ff0fff0fff0eff002003ff00020eff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 59,
  .win .white (.node 25 57 none (.line 2) (.line 0) [])
    0x037d037d037d037d037d037d0f0110000fff0fff0fff0fff0eff0020000105ff0fff0fff0fff0fff0fff0eff00010eff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 28 46 none (.line 4) (.line 6) [])
    0x0e7d037d0e7d057d0f7d0f7d0f7d0f7d057f03ff057f0eff0fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff1000003100010eff0fff0fff0fff0fff0eff00300eff00200fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 39,
  .win .black (.node 55 53 none (.line 1) (.line 3) [])
    0x1f391f1500401f151f391f3d1f3d1f3d08000001003f1f8f1f8f1f8f1f8f1f8f1fbb1f951f8e0a001fbb1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .lost .white (.line 2) []
    0x037d0f7d0f7d0f7d057d0f7d0f7d0f7d03ff0fff0fff05ff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff057f0eff0fff0fff0fff0fff0fff003003ff03ff03ff03ff03ff03ff03ff100000290eff0fff0fff0fff0fff0fff0fff0e8000280fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 23,
  .win .white (.node 44 51 none (.line 6) (.line 3) [])
    0x0f7d0f7d0e7d057d1000057d0e7d0f7d03ff03ff03ff03ff0f8103ff03ff03ff0fff0fff0eff002003ff05ff0eff0fff0fff0fff00290eff03ff0eff05ff0fff0fff00290fff0fff03ff0fff0fff05ff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 59,
  .win .white (.node 53 46 none (.line 5) (.line 1) [])
    0x0e7d037d0e7d057d0f7d0f7d0f7d0f7d057f03ff00200eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff000405ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0f7d037d0f7d0f7d0f7d0f7d057d0f7d 47,
  .win .white (.node 26 25 none (.line 1) (.line 0) [])
    0x0f7d0f7d057d0f7d0f7d0f7d037d0f7d0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0004057f03ff057f03ff03ff03ff03ff03ff00200f8110000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 24,
  .win .white (.node 18 9 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05fe0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff002003ff002803ff03ff03ff03ff03ff03ff0f8110000f7d0f7d0f7d0f7d0e7d057d037d057d 8,
  .win .black (.node 25 57 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d0040003d1f0d1fbf1fbf1fbf1fbf1fbb0a0100011f951fbf1fbf1fbf1fbf08001fbb00011fbb1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 58,
  .lost .black (.line 2) []
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1fbf1fbf1fbf1fbf1f8e1f8f1f8f08001f3d1f3d1f3d1f3d1f3d01001f150040 0,
  .win .white (.node 30 54 none (.line 2) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f8103ff03ff03ff03ff03ff03ff05ff000105ff0eff0fff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff0fff00200fff0fff05ff0fff0fff0fff0fff00300fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 63,
  .win .white (.node 22 13 none (.line 7) (.line 2) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff000403ff0eff05ff0fff0fff0fff0eff002003ff057f0eff0fff0fff0fff03ff03ff0f8103ff03ff03ff03ff03ff0e7d057d1000057d0e7d0f7d0f7d0f7d 5,
  .win .black (.node 13 22 none (.line 4) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1f970c011f971fbb1fbf1fbf1fbf1fbf0040003f1f8e1fbf1fbf1fbf1fbf1fbf1f951f8f08001fbb1fbf1fbf1fbf1fbf1f391f0d1f391f151f3d1f3d1f3d1f3d 23,
  .win .black (.node 21 22 none (.line 0) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f08001f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf01001f0d1f391f151f3d1f3d1f3d1f3d 23,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbf1f971f8e00801fbb1fbf1fbf1fbf1fbf004008001f8f1f8f1f8f1f8f1f8f1f8f1f151f0d1f151f391f3d1f3d1f3d1f3d 15,
  .win .black (.node 34 48 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d01001f1500401f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb00011f8f1fbf1fbf1fbf1fbf1fbf08001fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1f3d1f151f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .black (.node 50 15 none (.line 5) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbb00011fbf1fbf1fbf1fbf1fbf004000011fbb1fbf1fbf1fbf1fbf1fbf003f0c001fbf1fbf1fbf1fbf1fbf1fbf1f0d1f151f391f3d1f3d1f3d1f3d1f3d 23,
  .win .white (.node 10 55 none (.line 4) (.line 2) [])
    0x037d057d0e7d0f7d0f7d0f7d0f7d0f7d0f8100300fff0fff0fff0fff0fff0fff100000010eff0fff0fff0fff0fff0fff0fff0eff00010fff0fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 47,
  .win .white (.node 46 62 none (.line 2) (.line 1) [])
    0x10000f01037d037d037d037d037c0f7d05ff000100280eff0fff0fff0fff0fff0eff00200eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 42 33 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d057d0f7d0f7d037d0f7d0fff0fff0fff0fff05ff000403ff0eff0fff0fff0fff0fff0eff002003ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 32,
  .win .white (.node 29 30 none (.line 0) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f81002003ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff000403ff0eff05ff0fff0fff0fff0fff0f7d037d0f7d0f7d057d0f7d0f7d0f7d 31,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff002800200fff0fff0fff0fff0fff0fff0fff00210fff0f7d0f7d0f7d0f7d0f7d0f7d00301000 0,
  .win .black (.node 10 9 none (.line 1) (.line 4) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf0c000c010800003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d0040 0,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d1000002000300f7d0f7d0fff0fff0e8005ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 60,
  .win .black (.node 11 25 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbb1fbf1fbf1fbf1fbf1fbb1f970c011f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb00011f8f1f951fbf1fbf1fbf1fbf08001fbb1f8f1fbb1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d 24,
  .win .black (.node 17 10 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f961f8f08001fbb1fbf1fbf1fbf0c000c01003f1f8f1f8f1f3d1f3d1f3d1f391f1500401f151f39 2,
  .win .white (.node 49 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d050010000fff0fff0fff0fff0fff003000300f810fff0fff0fff0fff0fff0eff05ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0f7d057d0f7d0f7d0f7d0f7d0f7d037d 56,
  .win .black (.node 41 57 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d0040003d1f0d1fbf1fbf1fbf1fbf003a0a0100011f951fbf1fbf1fbf1fbf0a001fbb0c001fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 58,
  .win .black (.node 9 25 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a001fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0a011f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f9500011f951fbf1fbf1fbf1fbf1f971fbb08001fbb1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d 24,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401fbf1fbf1fbf1f8e1f8f1f8f1f8f0c001fbf1fbf1fbf1fbf1fbf01001f941f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .lost .white (.line 1) []
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff0031003100200eff0fff0fff0fff0f7d10000030037d037d037c0f7d0f7d 6,
  .win .black (.node 26 33 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f961fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb08001f8f1f951fbf1fbf1fbf1fbf0a001fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 32,
  .win .white (.node 40 49 none (.line 4) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0e7d057d1000057d03ff03ff03ff03ff03ff03ff0f8100300fff0fff0fff0fff0eff05ff03ff00200fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03fe0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .win .black (.node 53 62 none (.line 4) (.line 1) [])
    0x0040003d1f0d1f0d1f0d1f0c1f3d1f3d1f951f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 19 33 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb00010c011f951fbf1fbf1fbf1fbf08001fbb0c001fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d 32,
  .win .black (.node 22 6 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb0c0001001f971fbf1fbf1fbf1fbf1f9700011f971fbb1fbf1fbf1fbf1fbf0040003d1f0d1f0c1f3d1f3d1f3d1f3d 7,
  .win .black (.node 34 52 none (.line 4) (.line 3) [])
    0x1f3d1f391f1500401f151f391f3d1f3d1f8f1f8f1f8f003f1f8f1f8f1f8f1f8f1fbf1fbb0a011f8f00011fbb1fbf1fbf1fbf0a001fbb1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 60,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401fbf1fbf1fbf1f8e1f8f1f8f1f8f0c001fbf1fbf1fbf1fbf1fbf01001f951f8f1fbf1fbf1fbf1fbf1fbf1f961fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff0031003100200eff0fff0f7d0f7d0f7d10000030037c0f7d0f7d 4,
  .win .black (.node 28 10 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a011fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf08001fbb1f8f1fbb1f971fbf1fbf1fbf1fbb00011f8f1f971fbb1f8f1f8f1f8f1f8f1f8f003f1f8f1f8f1f3d1f3d1f3d1f391f1500401f151f39 2,
  .lost .black (.line 3) [(2579, (.node 32 40 none (.line 2) (.line 3) [])), (2579, (.node 32 40 none (.line 2) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f151f391f3d1fbf1fbf1fbf1fbf1fbf1fbb0c0100401fbf1fbf1fbf1fbf1fbf1fbb0c000c011f8f1f8f1f8f1f8f1f8f1f8b1f8508001fbf1fbf1fbf1fbf1fbf1f931f911f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1f3d1f3d1f151f151f3d1f3d1f3d1f0d 48,
  .win .white (.node 36 50 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0e7d057d1000057d0e7d03ff03ff03ff03ff03ff0f8103ff03ff0fff0fff0fff0eff000103ff05ff0eff0fff0fff0fff00200eff03ff0eff05ff0fff0fff00290fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 58,
  .win .white (.node 51 53 none (.line 0) (.line 3) [])
    0x0e7d057d1000057d0e7d0f7d0f7d0f7d03ff03ff0f810001002003ff03ff03ff0eff05ff03ff00280eff0fff0fff0fff05ff0eff03fe0eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 38 47 none (.line 4) (.line 3) [])
    0x1f3d1f3908001f3d1f3d1f3d1f3d1f3d00400a011fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f08001fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f151f3d1f3d 55,
  .win .white (.node 17 9 none (.line 3) (.line 6) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f0020057f0fff0fff0fff0fff003000310f8103ff0f7d0f7d0f7d0f7d0e7d1000037d057d 2,
  .win .black (.node 60 51 none (.line 7) (.line 5) [])
    0x1f3d1f3d0c000a000c0100401f3d1f3d1fbf1fbf1fbf1fbf003f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .win .black (.node 6 15 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf00401f970a011fbf1fbf1fbf1fbf1fbf003f0c010c0108001fbf1fbf1fbf1fbf1f0d08001f391f3d1f3d1f3d1f3d1f3d 23,
  .win .white (.node 59 50 none (.line 7) (.line 5) [])
    0x0f7d0f7d0f7d0e7d0020037d10000e7d03ff03ff03ff03ff03ff0f81002103ff0fff0fff0fff0eff05ff002005ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .win .white (.node 35 33 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d057d0f7d0f7d037d0f7d0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff03ff002000010f8110000fff0fff0fff0fff0eff002903ff05ff0fff0fff0fff0fff00280eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 32,
  .win .black (.node 27 54 none (.line 4) (.line 3) [])
    0x1f1500401f151f391f3d1f3d1f3d1f3d1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f00011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb00011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf08001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .black (.node 21 22 none (.line 0) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f9701001fbf1fbf1fbf1fbf0040003f08001f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1f391f0d1f391f151f3d1f3d1f3d1f3d 23,
  .win .white (.node 18 16 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff003000010f810fff0fff0fff0fff0fff0fff002900310f7d0f7d0f7d0f7d0f7d0f7d0f001000 0,
  .win .white (.node 37 39 none (.line 0) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0eff0fff0fff0fff0fff0fff0fff03ff00200eff0fff0fff0fff0fff0fff0f810001003003fe0fff0fff0fff0fff100000310eff0fff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 31,
  .win .black (.node 12 14 none (.line 0) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f970c001f971fbb1fbf1fbf1fbf1fbf1f8f003f000108001f8f1f8f1f8f1f8f00401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d00200031003100200fff0fff0fff0fff0fff002905ff10000fff0fff0fff0fff0fff05fe0eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .win .black (.node 2 9 none (.line 6) (.line 0) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f00801f8f1f8f1f8f1f8f1f8f1f8f003f00401f3d1f3d1f3d1f3d1f3908001f0d1f15 8,
  .win .white (.node 18 9 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff03fe0fff0fff0fff0fff0fff00290eff03ff0eff0fff0fff0fff0fff0eff002003ff057f03ff03ff03ff03ff03ff03ff0f8110000f7d0f7d0f7d0f7d0e7d057d037d057d 8,
  .win .black (.node 41 48 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401fbf1fbf1fbf1fbf1fbf1f8e1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb08000c011fbf1fbf1fbf1fbf1fbf1f971fbb0c011fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .black (.node 38 14 none (.line 3) (.line 2) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf08001fbf1fbf1f971fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbf1f9700011f971fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f1500400a001f391f3d1f3d1f3d1f3d 6,
  .lost .black (.line 0) [(512, (.node 2 9 none (.line 6) (.line 0) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a011fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0a011f8f1f971f8f1f8f1f8f1f8f1f8f1f8f00011fbf1f3d1f3d1f3d1f3d1f3908000c010040 0,
  .win .white (.node 58 62 none (.line 0) (.line 6) [])
    0x037d0f010001000100010020037d037d1000003105ff0eff0fff0fff0fff0fff0eff00300eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .white (.node 51 54 none (.line 0) (.line 7) [])
    0x1000037d00280e7d0f7d0f7d0f7d0f7d03ff0f8100010001002003ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 63,
  .lost .black (.knight 22) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f01001f8f1f8f1f8f1f8f1f8f1f8f1f950c0108001fbb1fbf1fbf1fbf1fbf00401f0d1f391f3d1f3d1f3d1f3d1f3d 7,
  .lost .white (.line 1) []
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d1000002003fe0fff0fff0fff0fff0fff05ff003005ff0eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05fe0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .black (.node 13 11 none (.line 1) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1f8f1f8f08000001003f0c010c001fbf1f3d1f3d1f391f151f0d00401f391f3d 2,
  .win .white (.node 61 63 none (.line 0) (.line 2) [])
    0x0f0100010030037d037d037d037d037d100000290eff0fff0fff0fff0fff0fff0fff0e8000290fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .lost .white (.line 6) []
    0x0f7d0f7d0f7d0f7d0f7d0030003100200fff0fff0fff0fff0fff0eff100000310fff0fff0fff0fff0fff0fff0e8003ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 49,
  .win .black (.node 9 2 (some .queen) .cap (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb1f970c0000801fbb1f0d1f0d1f0d1f0d1f0d003c00401f3d 1,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f151f390c001f391fbf1fbf1fbf1fbf1fbb1f970c011f971fbf1fbf1fbf1fbf1fbf1f8e080000401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 40,
  .win .white (.node 41 50 none (.line 4) (.line 3) [])
    0x0f7d0f7d0f7d0e7d057d1000057d0e7d0fff0fff03fe03ff03ff0f8103ff03ff0fff0fff0fff0eff05ff03ff00200eff0fff0fff0fff05ff0eff03ff0eff00280fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 58,
  .win .white (.node 49 33 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff00280eff00200eff0fff0fff0fff0fff0eff00290001057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 32,
  .win .black (.node 14 30 none (.line 2) (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf00400c011f971fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb08001fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 39,
  .win .white (.node 52 49 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0e7d057d1000002803ff03ff03ff0020000100010f8103ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 57,
  .win .white (.node 44 62 none (.line 4) (.line 1) [])
    0x10000f0100310031003100300f7d0f7d05ff03ff00010eff0fff0fff0fff0fff0eff03ff0eff00200fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 1) []
    0x057d0030057d0e7d0f7d0f7d0f7d0f7d1000002003fe0fff0fff0fff0fff0fff05ff03ff05fe0eff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d037d0fff0fff0fff0fff002803ff03ff00300fff0fff0fff0fff0fff0029002910000fff0fff0fff0fff0fff00280eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a001fbf1fbf1fbf1fbf1fbf00400a010a001fbf1fbf1fbf1fbf1fbf0c001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f0d1f151f391f3d1f3d1f3d1f3d1f3d 23,
  .win .white (.node 2 5 none (.line 0) (.line 1) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff00200eff03ff0eff05ff0fff0fff0fff0eff002903ff057f0eff0fff0fff0fff0f7d10000f01000100010030037d037d 6,
  .win .black (.node 54 52 none (.line 1) (.line 3) [])
    0x1f3d1f391f1500401f151f391f3d1f3d1f8f08000001003f1f8f1f8f1f8f1f8f1fbf1fbb1f951f8e0a001fbb1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .white (.node 49 33 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d057d0f7d0f7d037d0f7d0fff0fff0fff0fff05ff0eff00200eff0fff0fff0fff0fff0eff057f0001057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff003105ff0fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff05ff0fff0fff0fff0fff0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d 32,
  .win .white (.node 4 22 none (.line 4) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff003100010eff0fff0fff0fff0fff0e7d00300e7d00200f7d0f7d0f7d0f7d 23,
  .win .white (.node 26 50 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0e7d057d1000057d0e7d03ff03ff03ff03ff03ff0f8103ff03ff0fff0fff0fff0eff05ff000105ff0eff0fff0fff0fff05ff0eff00010eff05ff0fff0fff05ff0fff0fff00200fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .win .white (.node 35 53 none (.line 4) (.line 3) [])
    0x0e7d057d1000057d0e7d0f7d0f7d0f7d03ff03ff0f8100300fff0fff0fff0fff0eff05ff03ff00010eff0fff0fff0fff05ff0eff03fe0eff00200fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .white (.node 2 9 none (.line 6) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff03fe0eff0fff0fff0fff0fff0eff002803ff057f0fff0fff0fff03fe03ff03ff0f8110000f7d0f7d0f7d0f7d0e7d0020037d057d 8,
  .win .black (.node 20 38 none (.line 4) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbb1f8f1fbb0a001fbf1fbf1fbf1fbf1f971f8f0a011fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f00011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d 39,
  .lost .white (.line 1) []
    0x0f7d10000020037d037d037d037d037d0e8005ff03ff00280eff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 62,
  .win .black (.node 54 62 none (.line 2) (.line 0) [])
    0x1f0d003d00401f3d1f3d1f3d1f3d1f3d1f950c000a01003a1fbf1fbf1fbf1fbf1fbb1f8e1fbb0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 54 38 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb08001fbb1f971fbf1fbf1fbf1fbf1f9700011f971fbb1fbf1fbf1fbf1fbf0040003f1f8e1fbf1fbf1fbf1fbf1fbf1f951f8f0a001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 39,
  .win .white (.node 41 57 none (.line 2) (.line 0) [])
    0x037d037d037d037d037d037d0f0110000fff0fff0fff0fff0eff05ff000105ff0fff0fff0fff0fff05ff000400300eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03fe0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .white (.node 32 50 none (.line 4) (.line 3) [])
    0x0f7d0f7d0f7d0e7d057d1000057d0e7d0fff0fff0fff0fff00300f8103ff03ff0fff0fff0fff0eff05ff03ff00010eff0fff0fff0fff05ff0eff03fe0eff00200fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .win .white (.node 7 15 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff1000057f00290fff0fff0fff0fff0fff0f810031003100200fff0fff0fff0fff0020057d0e7d0f7d0f7d0f7d0f7d0f7d 23,
  .lost .white (.line 7) []
    0x1000037d057d00040f7d0f7d0f7d0f7d03ff002003ff03ff03ff03ff03ff03ff05ff03fe05ff0eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 63,
  .win .black (.node 45 61 none (.line 2) (.line 1) [])
    0x00400c01003d1f0d1f0d1f0d1f0d1f0d1f910c0100010c001fbb1fbf1fbf1fbf1f931f8b0c001f931fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1f971fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1f971fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1f971f3d1f0d1f0d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb0a001fbf1fbf1fbf1fbb1f971f8e0a01003a1fbf1fbf1f0d1f0d1f0d0c0000401f3d1f3d1f3d 3,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d10000030037d0fff0fff0fff0fff0e80002903ff05ff0fff0fff0fff0fff00290eff03ff0eff0fff0fff0fff00290fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 58,
  .win .black (.node 40 49 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f391f1500401f151fbf1fbf1f8e1f8f1f8f1f8f003f0c001fbf1fbf1fbf1fbf1fbb1f951f8f08001fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 57,
  .win .white (.node 22 6 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff03fe0fff0fff05ff0fff0fff0fff0eff00200eff05ff0fff0fff0fff0fff00280001057f0eff0fff0fff0fff0fff10000f01037d037d037d037d037d037d 7,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0004057d1000057d0fff0fff0fff0fff0fff03fe002003ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 57,
  .win .black (.node 34 52 none (.line 4) (.line 3) [])
    0x1f3d1f391f1500401f151f391f3d1f3d1fbf0c000c01003f1f8f1f8f1f8f1f8f1fbf1fbb1f951f8f00011fbb1fbf1fbf1fbf1f971fbb1f8f1fbb08001fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 60,
  .win .white (.node 60 50 none .knight (.knight 50) [])
    0x0f7d0f7d0f7d0004057d037d057d100003ff03ff03ff03ff03ff0f81003103ff0fff0fff0fff0eff05ff03ff00200eff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 56,
  .win .white (.node 1 25 none (.line 2) (.line 0) [])
    0x0f7d0f7d057d0f7d0f7d0f7d037d0f7d0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff0028000105ff0fff0fff0fff0fff0fff0eff00010eff0f7d0f7d0f7d0f7d0f7d0f7d00200f7d 24,
  .win .white (.node 20 22 none (.line 0) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f810001002003ff03ff03ff03ff05ff03ff00290eff0fff0fff0fff0fff0e7d037d0e7d00280f7d0f7d0f7d0f7d 23,
  .win .black (.node 35 49 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f391f1500401f151fbf1fbf1fbf1fbf1f8e1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb00011f8f1f951fbf1fbf1fbf1fbf08001fbb1f8f1fbb1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 57,
  .win .black (.node 12 14 none (.line 0) (.line 2) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1f971f8f00801fbb1fbf1fbf1fbf1fbf1f8f003f000108001f8f1f8f1f8f1f8f1f1500401f151f391f3d1f3d1f3d1f3d 6,
  .win .white (.node 1 17 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0eff002803ff057f0fff0fff0fff03fe03ff03ff0f8110000fff0fff0fff0fff0eff05ff000105ff0f7d0f7d0f7d0f7d057d0e7d00200e7d 16,
  .lost .white (.line 3) []
    0x057d1000057d0e7d0f7d0f7d0f7d0f7d03ff00200031003100300fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05fe0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .black (.node 20 22 none (.line 0) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f000108000c010c001fbf1fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf1f391f0d1f391f151f3d1f3d1f3d1f3d 23,
  .win .black (.node 22 6 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbb0a001fbf1fbf1fbf1fbf1f9700010a011fbb1fbf1fbf1fbf1fbf0040003d1f0c1f3d1f3d1f3d1f3d1f3d 7,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf080008010c001f3d1f3d1f3d1f3d1f3d1f3d1f3d0040 0,
  .lost .black (.line 1) []
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d004008001f8e1fbf1fbf1fbf1fbf1fbf1f950c011f951fbb1fbf1fbf1fbf1fbf1fbb0c011fbb1f971fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 55,
  .win .black (.node 12 14 none (.line 0) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbb1f8f1fbb0a011fbf1fbf1fbf1fbf1f971f8f0a011fbb1fbf1fbf1fbf1fbf1f8f003f000108001f8f1f8f1f8f1f8f00401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .lost .black (.line 4) []
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f971f8e1f971f8f1f8f1f8f1f8f1f8f1f8f08001f8f1fbf1fbf1fbf1fbf1fbb1f950c0100401f3d1f3d1f3d1f3d1f151f390c001f39 8,
  .lost .white (.line 3) []
    0x0f7d0f7d0e7d057d1000057d0e7d0f7d0fff0fff00300031002003ff03ff03ff0fff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff1000057f0eff0fff0fff0fff0fff0fff003000300fff0fff0fff0fff0fff0fff03ff05ff0eff0fff0fff0fff0fff0fff037d0e7d057d0f7d0f7d0f7d0f7d0f7d 31,
  .win .black (.node 45 54 none (.line 4) (.line 7) [])
    0x00401f0d1f151f391f3d1f3d1f3d1f3d1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f950c0108001fbb1fbf1fbf1fbf1fbf1fbb0c011fbb1f971fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1f971fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 63,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a001fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf0c001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f0d1f151f391f3d1f3d1f3d1f3d1f3d 23,
  .win .white (.node 3 2 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0eff0020003100310eff037d037d037d037d00300f0110000f7d 1,
  .win .white (.node 28 4 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff00200eff00010eff05ff0fff0fff0fff0eff00290001057f0eff0fff0fff0f7d0f7d10000f01037d037d037d037d 5,
  .win .white (.node 29 15 none (.line 5) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d057d0f7d03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff000400200fff0fff0fff0fff0fff03ff00010eff0fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03ff03ff03ff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 17 1 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c001fbb1fbf1fbf1fbf1fbf1fbb0a00000100161f0d1f0d1f0d1f0d1f0d1f0d003d0040 0,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0eff0020003100310eff0fff0f7d037c037d037d003010000f7d0f7d 2,
  .win .white (.node 60 62 none (.line 0) (.line 1) [])
    0x10000f0100010020037c0f7d0f7d0f7d05ff03ff00290eff0fff0fff0fff0fff0eff03ff0eff00280fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 58 51 none (.line 5) (.line 7) [])
    0x1f3d1f3d1f3d00400c010a000c001f3d1fbf0c000c010c01003f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 12 11 none (.line 1) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb1f9708001f971fbb1fbf1f8f1f8f1f8f0800003f08011f8f1f8f1f3d1f3d1f391f151f0d00401f391f3d 2,
  .win .white (.node 52 51 none (.line 1) (.line 5) [])
    0x0f7d0f7d0e7d057d037d10000e7d0f7d03ff03ff03ff00200f81002103ff03ff0fff0fff0eff05ff002005ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .win .black (.node 29 15 none (.line 5) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f151f3d1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f00011fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8e1fbf1fbf00400a001f391f3d1f3d1f3d1f3d1f3d 7,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbb1f971fbf1fbf1fbf003a1f970c011f971fbb1f3d1f3d1f3d1f3d004008001f0d1f0d 3,
  .lost .black (.line 2) [(2528, (.node 47 39 none (.line 3) (.line 2) [])), (2528, (.node 47 39 none (.line 3) (.line 2) []))]
    0x1f0d1f391f151f3d1f3d1f3d1f3d1f3d1f8f1f931fbb1fbf1fbf1fbf1fbf1fbf0c0008001fbb1fbf1fbf1fbf1fbf1fbf0c010c011f8b1f8f1f8f1f8f1f8f1fbf00400c011f931fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f151f151f3d1f3d 31,
  .win .white (.node 43 57 none (.line 6) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d037c0f0110000fff0fff0fff0fff0eff000103ff00280fff0fff0fff0fff00200eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 37 39 none (.line 0) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0eff0fff0fff0fff0fff0fff0fff03ff00200eff0fff0fff0fff0fff0fff0f810001003003ff03fe0fff0fff0fff100000310eff0fff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 31,
  .win .black (.node 10 1 (some .queen) .cap (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb00800c001f971f0d1f0d1f0d1f0d1f0d1f0d003c0040 0,
  .lost .black (.line 6) []
    0x1f3d1f3d1f3d08000c010c0108001f0d1fbf1fbf1fbf1fbf0a0100400c011f951fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 50,
  .win .black (.node 14 6 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf00160c001f961fbb1fbf1fbf1fbf1fbf0040003d0c001f3d1f3d1f3d1f3d1f3d 7,
  .lost .black (.line 1) []
    0x1f3d1f3d00400c010c001f0d1f0d1f0d1fbf1fbb0c010c010c010c001fbb1fbf1fbf1f971f931f8b1f8b1f931fbf1fbf1f971f971fbf1f8f1f8f1fbf1f971fbf1f971fbf1fbf1f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f0d1f3d1f3d1f3d 61,
  .win .white (.node 51 54 none (.line 0) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f8100010001002003ff03ff03ff002803ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 63,
  .win .white (.node 21 12 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff05fe0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff002003ff057f0eff0fff0fff03ff03ff03ff0f8103ff03ff03ff03ff0f7d0e7d00281000057d0e7d0f7d0f7d 4,
  .win .black (.node 19 17 none (.line 1) (.line 4) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f08000001003f1f8f1fbf1fbf1fbf1fbf1fbb1f950c0100401f3d1f3d1f3d1f3d1f151f390c001f39 8,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1f970c011f971fbb1fbf1fbf1fbf1fbf004008001f8f1f8f1f8e1fbf1fbf1fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 31,
  .win .white (.node 43 41 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d057d0e7d00300e7d0fff0fff0fff0fff0eff057f0031100003ff03ff03ff03ff002000010f8103ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0f7d057d0f7d0f7d0f7d0f7d037d0f7d 48,
  .win .black (.node 45 54 none (.line 4) (.line 3) [])
    0x1f1500401f151f391f3d1f3d1f3d1f3d1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f950c0108001fbb1fbf1fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .lost .black (.line 6) []
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f08001f8f1f8f1f8f1f8f1f8f1f8f00400c011f941fbb1fbf1fbf1fbf1fbf1fbb0c001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 31,
  .win .white (.node 56 48 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d00300fff0fff0fff0fff002803ff03ff0f810fff0fff0fff0fff0fff0029002910000fff0fff0fff0fff0fff00280eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .white (.node 20 13 none (.line 5) (.line 2) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05fe0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff00200eff0fff0fff0fff03ff03ff0f8103ff03ff03ff03ff03ff0e7d00281000057d0e7d0f7d0f7d0f7d 5,
  .win .black (.node 20 6 none (.line 5) (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb0c001fbb08001fbf1fbf1fbf1fbf00400c0100011fbb1fbf1fbf1fbf1fbf1f0d003d1f0d1f0c1f3d1f3d1f3d1f3d 15,
  .win .black (.node 39 30 none (.line 7) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf08001f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f08001fbf1fbf1fbf1fbf1fbf004008011f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 23,
  .lost .black (.line 0) []
    0x1f0d1f0d1f0d1f0d1f0d1f0d080000401fbf1fbf1fbf1fbf1fbb0a011f8e1f951fbf1fbf1fbf1fbf0a011fbb1fbf1fbb1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff00040fff0fff0fff0fff0eff057f03ff057f0f7d0f7d0f7d0f7d0f7d037c00201000 0,
  .lost .black (.line 6) []
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f08001f8f1f8f1f8f1f8f1f8f1f8f00400c011f951fbb1fbf1fbf1fbf1fbf1fbb0c001fbb1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 31,
  .win .white (.node 54 62 none (.line 2) (.line 0) [])
    0x037d0f01003110000f7d0f7d0f7d0f7d04ff003001ff0031003100300fff0fff04ff02ff02ff04ff05ff0fff0fff0fff0fff03ff03ff0fff05ff05ff0fff0fff0fff03ff03ff0fff0fff05ff05ff0fff0fff03ff03ff0fff0fff0fff05ff05ff0fff03ff03ff0fff0fff0fff0fff05ff0f7d037d037d0f7d0f7d0f7d0f7d0f7d 60,
  .win .white (.node 23 14 none (.line 7) (.line 6) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d057d0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff002003ff057f0eff0fff0fff0fff0fff03ff0f8100310031003100300fff0fff1000037d057d0e7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 45 54 none (.line 4) (.line 1) [])
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d0040003f1f8e1fbf1fbf1fbf1fbf1fbf1f951f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a001fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .black (.node 43 16 none (.line 7) (.line 3) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb000100401fbf1fbf1fbf1fbf1fbf1fbf0c00003f1fbf1fbf1fbf1fbf1fbf1fbb1f941f8f1f3d1f3d1f3d1f3d1f3d1f3d1f391f0d 24,
  .win .white (.node 28 52 none (.line 2) (.line 3) [])
    0x0f7d0e7d057d100000280e7d0f7d0f7d03ff03ff03ff0f8103ff03ff03ff03ff0fff0eff05ff000105ff0eff0fff0fff0fff05ff0eff00010eff05ff0fff0fff05ff0fff0fff00200fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 60,
  .win .white (.node 38 22 none (.line 3) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff00200eff05fe0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff10000f8100300fff0fff0fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 55 53 none (.line 1) (.line 3) [])
    0x1f391f1500401f151f391f3d1f3d1f3d08000001003f1f8f1f8f1f8f1f8f1f8f1fbb1f951f8f0a001fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .white (.node 40 56 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d10000f010fff0fff0fff0fff0fff0e80002900010fff0fff0fff0fff0fff00290eff00300fff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 57,
  .win .white (.node 52 50 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0e7d057d1000057d0e7d0fff0fff0030002000010f8103ff03ff0fff0fff0fff0eff05ff03fe05ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .win .white (.node 47 54 none (.line 6) (.line 3) [])
    0x057d1000057d0e7d0f7d0f7d0f7d0f7d03ff0f8103fe0fff0fff0fff0fff0fff002003ff00020eff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .black (.node 46 62 none (.line 2) (.line 1) [])
    0x0040003d1f0d1f0d1f0d1f0d1f0d1f0d1f9500011f951fbb1fbf1fbf1fbf1fbf010008001fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 22 38 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0eff00300eff05ff0fff0fff0fff0fff057f0031057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff000105ff0eff0fff0fff0fff0fff0eff00200eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0f7d037d0f7d0f7d0f7d057d0f7d0f7d 39,
  .win .black (.node 38 54 none (.line 2) (.line 7) [])
    0x00401f0d1f151f391f3d1f3d1f3d1f3d1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f9500010a011fbb1fbf1fbf1fbf1fbf1fbb08001fbb0a011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 17 33 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f9500011f951fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1f971fbf1fbf0c011fbf1f3d1f3d1f151f3d1f3d1f3d0c001f3d 32,
  .lost .black (.line 3) []
    0x00401f111f391f3d1f3d1f3d1f3d1f3d00010c001fbb1fbf1fbf1fbf1fbf1fbf08001f861fbb1fbf1fbf1fbf1fbf1fbf1f8f1f911fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f151f3d1f3d 63,
  .win .white (.node 26 53 none (.line 4) (.line 3) [])
    0x0e7d057d1000057d0e7d0f7d0f7d0f7d03ff03ff0f8103ff03ff03ff03ff03ff0eff05ff03ff00010eff0fff0fff0fff05ff0eff03ff0eff00010fff0fff0fff0fff0fff03ff0fff0fff00200fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d0c000c010c0108001fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f97003a1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .white (.node 30 38 none (.line 2) (.line 7) [])
    0x0f7d037d0f7d0f7d057d0f7d0f7d0f7d0eff03ff0eff05ff0fff0fff0fff0fff10000021057f0eff0fff0fff0fff0fff03ff0f8100200fff0fff0fff0fff0fff05ff002005ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0f7d037d0f7d0f7d0f7d057d0f7d0f7d 47,
  .lost .black (.line 7) [(1487, (.node 6 14 none (.line 2) (.line 7) []))]
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf08011f971fbb1fbf1fbf1fbf1fbf0040000108001fbf1fbf1fbf1fbf1fbf1f1508001f151f391f3d1f3d1f3d1f3d 15,
  .win .black (.node 44 62 none (.line 4) (.line 6) [])
    0x1f0d003d08001f3d1f3d1f3d1f3d1f3d0040080100011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00200fff0fff05ff0fff0fff05ff002900310eff05ff0fff0fff0fff0eff057f0031057f0eff0fff0f7d0f7d0f7d10000020037d037d037d 4,
  .lost .white (.line 2) [(1563, (.node 32 24 none (.line 3) (.line 2) [])), (1563, (.node 32 24 none (.line 3) (.line 2) []))]
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d037d0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0eff047f03ff0fff0fff0fff0fff0fff0eff0020003003ff03ff03ff03ff0fff02ff003100310fff0fff0fff0fff0fff04ff003110000fff0fff0fff0fff05ff05ff0eff0fff0f7d0f7d0f7d057d057d0f7d0f7d0f7d 16,
  .win .black (.node 34 48 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f390a0000401f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb00011f8f1fbf1fbf1fbf1fbf1fbf08001fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f961fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .black (.node 38 54 none (.line 2) (.line 1) [])
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f9500010a011fbb1fbf1fbf1fbf1fbf1fbb08001fbb0a011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .lost .white (.line 5) []
    0x0f7d0f7d0f7d0f7d0004057d037d10000fff0fff0fff0fff03fe03ff002003ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .black (.node 18 2 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbb080000010c011fbb1f3d1f3d1f3d1f3d1f0c003d00401f3d 1,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0e7d057d1000057d0fff0fff0fff03fe03ff03ff002003ff0fff0fff0fff0fff0eff002903ff05ff0fff0fff0fff0fff00290eff03ff0eff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 57,
  .win .white (.node 30 6 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff00300fff0fff0fff0fff05ff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00200fff0fff05ff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff10000f01037d037d037d037d037d037d 7,
  .win .white (.node 22 6 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff00200eff05ff0fff0fff0fff0fff00280001057f0eff0fff0fff0fff0fff10000f01037d037d037d037d037d037d 7,
  .win .black (.node 22 23 none (.line 0) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8e08001fbb1fbf1fbf1fbf1fbf1fbf003f0c001f8f1f8e1fbf1fbf1fbf1fbf00400c011fbb1fbf1fbf1fbf1fbf1fbf1f3d1f391f151f3d1f3d1f3d1f3d1f3d 15,
  .win .white (.node 18 2 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff05ff0fff0fff05ff0eff0eff002004ff05ff0fff0fff0eff003100300001047f0eff0f7d0f7d0f7d100000310f01037d037d 4,
  .win .white (.node 22 14 none (.line 3) (.line 6) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0eff00310eff05ff0fff0fff0fff0fff057f0020057f0eff0fff0fff0fff0fff03ff0f8103ff03ff03ff03fe0fff0fff1000037d057d0e7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 30 23 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1f8e08001fbb1fbf1fbf1fbf1fbf1fbf003f0c001fbf1fbf1fbf1fbf1fbf1fbf00400c011fbb1fbf1fbf1fbf1fbf1fbf1f3d1f391f151f3d1f3d1f3d1f3d1f3d 15,
  .win .white (.node 16 8 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05fe0eff03ff0fff0fff0fff0fff0fff0eff057f002003ff03ff03ff03ff03ff03ff03ff0f810f7d0f7d0f7d0f7d0f7d0004057d1000 0,
  .win .white (.node 26 24 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0029057f10000fff0fff0fff0fff0020002000010f810fff0fff0fff0fff0fff0eff05ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0f7d0f7d0f7d0f7d057d0f7d0f7d037d 32,
  .win .white (.node 38 54 none (.line 2) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f8103fe0fff0fff0fff0fff0fff0028000105ff0eff0fff0fff0fff0fff0eff00200eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 63,
  .lost .white (.line 1) []
    0x0f7d0f7d10000020037d037d037d037d0fff0eff05ff003105ff0eff0fff0fff0fff05ff002900310eff05ff0fff0fff05ff0fff0fff00200fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .white (.line 1) []
    0x100000310030037d037d037d037d037d0fff01ff01ff04ff0eff0fff0fff0fff002002ff02ff04ff05ff0fff0fff0fff0fff03ff03ff0fff05ff05ff0fff0fff0fff03ff03ff0fff0fff05ff05ff0fff0fff03ff03ff0fff0fff0fff05ff05ff0fff03ff03ff0fff0fff0fff0fff05ff0f7d037d037d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf08001fbf1fbf1f971fbf1fbf1f970a010c011fbb1f971fbf1fbf1fbf1fbb1f970c011f971fbb1fbf1fbf1f3d1f3d004008001f0d1f0d1f0d1f0d 5,
  .win .white (.node 61 62 none (.line 0) (.line 6) [])
    0x037d0f010020037d037d037d037d037d100003ff00280eff0fff0fff0fff0fff0e8003ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .white (.node 36 15 none (.line 5) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff00280fff0fff03ff0fff0fff0fff00290fff0fff0fff03ff0fff0fff00200fff0fff0fff0fff03ff0eff00010fff0fff0fff0fff0fff03ff00010eff0fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03ff03ff03ff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff00290e800fff0fff0fff0fff0fff0fff0eff002910000f7d0f7d0f7d0f7d0f7d037c037d0030 8,
  .win .black (.node 6 4 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb1f970c001f971fbb1fbf1fbf1f0d0c000001003d00401f3d0a001f3d 3,
  .win .black (.node 27 6 none (.line 5) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf0a011fbf1fbf1fbf1f8f1fbf1fbf08001fbf1fbf1fbf1fbb1f8f1fbb00011fbf1fbf1fbf1fbf1f971f8f00011fbb1fbf1fbf1fbf1fbf0040003d1f0d1f0d1f0d1f0d1f0d1f0d 7,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d00200031003100200fff0fff0fff0fff0fff002905ff10000fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff00280fff0fff0fff0eff03ff0eff00290fff0fff0fff0fff057f03ff00290eff0fff0fff0fff0fff03ff002003ff03ff03ff03ff03ff03ff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .win .black (.node 26 53 none (.line 4) (.line 3) [])
    0x1f391f1500401f151f391f3d1f3d1f3d1f8f1f8f003f1f8f1f8f1f8f1f8f1f8f1fbb1f951f8f00011fbb1fbf1fbf1fbf1f971fbb1f8f1fbb00011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf08001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 9 8 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbb0a0000401f8f1f8f1f8f1f8f1f8f1f8f0c00003f1f3d1f3d1f3d1f3d1f3d1f391f151f0d 16,
  .lost .black (.line 7) []
    0x00401f0d1f1501001f3d1f3d1f3d1f3d1f8f08001f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f941fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .black (.line 2) []
    0x1f0d1f0d1f0d1f0d1f0d1f0d1f0d0c001fbf1fbf1fbf1fbf1fbf0a000a0100401fbf1fbf1fbf1fbf1fbf0a011fbb1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .white (.node 60 61 none (.line 0) (.line 1) [])
    0x0f7d10000f010020037d037d037d037d0e8005ff03ff00280eff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 62,
  .win .white (.node 13 15 none (.line 0) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff05fe0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff057f00040fff0fff0fff0fff0fff0f810001003003ff03ff03ff03ff03ff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0eff05fe0fff0fff0fff0fff057f03fe057f0eff0fff0fff0fff0fff1000002003ff03ff03ff03ff03ff03ff057d0030057d0e7d0f7d0f7d0f7d0f7d 15,
  .win .white (.node 9 1 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0eff00310eff0fff0fff0fff0fff0eff00300030057f037d037d037d037d037d037d0f011000 0,
  .win .white (.node 10 2 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff00200fff0fff0fff0fff0fff003000290fff0f7d0f7d0f7d0f7d0f7d0f0110000f7d 1,
  .win .white (.node 16 8 none (.line 3) (.line 6) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d037d0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0eff057f00200fff0fff0fff0fff0020003100310f810f7d0f7d0f7d0f7d0f7d0e7d1000037d 1,
  .lost .black (.line 0) []
    0x1f0d1f0d1f0d1f0d1f0d1f0d080000401fbf1fbf1fbf1fbf1fbb0a011f8f1f951fbf1fbf1fbf1fbf0a011fbb1f8e1fbb1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 42 58 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0f7d10000f01037d037d0fff0fff0fff0eff0031000100200eff0fff0fff0fff05ff0eff00300eff0fff0fff0fff05fe0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 59,
  .win .white (.node 46 55 none (.line 4) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f8103ff03ff03ff03ff03ff03ff03ff03ff002000040fff0fff0fff0fff0fff03fe0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .lost .white (.line 1) []
    0x057d0030057d0e7d0f7d0f7d0f7d0f7d1000002003fe0fff0fff0fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05fe0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .black (.node 30 51 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f391f1500400a001f391f3d1f8f1f8f1f8f1f8f003f1f8f1f8f1f8f1fbf1fbf1fbb00011f8f1f951fbb1fbf1fbf1fbf00011fbb1f8f1fbb1f971fbf1fbf08001fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 59,
  .win .white (.node 54 55 none (.line 0) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f81003000280fff0fff0fff0fff0fff003105ff0eff0fff0fff0fff0fff0fff00300eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .white (.node 28 55 none (.line 4) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f8100300fff0fff0fff0fff0fff0fff03ff00010eff0fff0fff0fff0fff0fff03ff0eff00010fff0fff0fff0fff0fff03ff0fff0fff00200fff0fff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .black (.node 20 6 none (.line 5) (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb0c001fbb08001fbf1fbf1fbf1fbf00400c0100011fbb1fbf1fbf1fbf1fbf1f0d003d1f0d1f0d1f0c1f3d1f3d1f3d 15,
  .win .black (.node 50 57 none (.line 6) (.line 0) [])
    0x1f0d1f0d1f0d1f0d1f0d1f0d003d00401fbf1fbf1fbf1fbf1fbb08000c011f951fbf1fbf1fbf1fbf1f971fbb0c011fbb1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf1f971fbf1fbf1fbf1fbf0c001fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .black (.node 54 52 none (.line 1) (.line 3) [])
    0x1f3d1f391f1500401f151f391f3d1f3d1f8f08000001003f1f8f1f8f1f8f1f8f1fbf1fbb1f951f8f0a001fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 29 47 none (.line 4) (.line 2) [])
    0x1f0d1f391f3d1f3d1f3d1f3d1f3d1f3d1f8f08001fbb1fbf1fbf1fbf1fbf1fbf003f0c011f8f1f8f1f8f1f8f1f8f1f8f004000011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 39,
  .win .white (.node 49 57 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d10000f01037d0fff0fff0fff0fff0eff05ff003005ff0fff0fff0fff0fff00300eff00200eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .win .white (.node 38 52 none (.line 6) (.line 3) [])
    0x0f7d0e7d057d1000057d0e7d0f7d0f7d03ff03ff03ff0f8103ff03ff03ff03ff0fff0eff0001003105ff0eff0fff0fff0fff00200eff00310eff05ff0fff0fff05ff0fff0fff00300fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .white (.node 59 42 none .knight (.knight 42) [])
    0x0f7d0f7d0f7d00300004003110000f7d0fff0fff0fff0fff003000310fff0fff0fff0fff0fff0fff0fff0f810fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .win .white (.node 9 8 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0eff0028100003ff03ff03ff03ff03ff03ff00300f810f7d0f7d0f7d0f7d0f7d0e7d057d037d 16,
  .win .black (.node 38 6 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf00011fbf1fbf1f971fbf1fbf1fbf1fbb000101001f971fbf1fbf1fbf1fbf1f9700011f971fbb1fbf1fbf1fbf1fbf0040003d1f0d1f0d1f0d1f0d1f0d1f0d 7,
  .win .white (.node 25 9 none (.line 3) (.line 2) [])
    0x057d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff00200eff0fff0fff0fff0fff0eff057f0001057f0fff0fff0fff0030003100310f8103ff0f7d0f7d0f7d0f7d0e7d057d1000057d 1,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0e00057d037d0fff0fff0fff0fff0fff0fff100000200fff0fff0fff0fff0fff0eff003100300fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 49,
  .win .black (.node 49 52 none (.line 0) (.line 3) [])
    0x1f3d1f390a0000401f151f391f3d1f3d1f8f1f8f1f8f003f0001000108001f8f1fbf1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 45 46 none (.line 0) (.line 1) [])
    0x1f391f0d1f390a001f3d1f3d1f3d1f3d1f971f8f0a011fbb1fbf1fbf1fbf1fbf0040003f08001f8f1f8f1f8f1f8f1f8f1f951f8e1f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 47,
  .win .black (.node 45 54 none (.line 4) (.line 3) [])
    0x1f1500400a001f391f3d1f3d1f3d1f3d1f8f003f1f8e1fbf1fbf1fbf1fbf1fbf1f951f8e08001fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f961fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf0c000c0108001fbf1fbf1fbf1fbf1fbf00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 13 9 none (.line 1) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0eff002803ff057f03ff03ff00200001000100010f8103ff0f7d0f7d0f7d0f7d0e7d057d037d1000 0,
  .win .white (.node 34 48 none (.line 6) (.line 7) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d1000037d0fff0fff0fff0fff0fff003000310f810fff0fff0fff0fff0fff0eff000103ff0fff0fff0fff0fff0fff00200eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05fe0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 57,
  .win .black (.node 17 41 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f0d1f391fbf1fbf1fbf1fbf1fbb0a001f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f9500011f951fbf1fbf1fbf1fbf1f971fbb00011fbb1fbf1fbf1fbf1f971fbf1fbf08001fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 40,
  .win .white (.node 26 10 none (.line 3) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff00200eff05ff0fff0fff0fff0eff057f0001057f0eff03ff03ff03ff03ff03ff0f81003100300f7d0f7d0f7d0e7d057d037d10000e7d 1,
  .win .black (.node 13 31 none (.line 4) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f08001fbb1fbf1fbf1fbf1fbf1fbf003f0c011f8f1f8f1f8f1f8f1f8f1f8f004000011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 23,
  .win .white (.node 57 58 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d10000f010020037d0fff0fff0fff0e8005ff003105ff0eff0fff0fff0fff05ff0eff00300eff05ff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .win .white (.node 50 58 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d100000310f01037d037d0fff0fff0eff0fff01ff003004ff0eff0fff0fff0fff002002ff02ff04ff05ff0fff0fff0fff0fff03ff03fe0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 60,
  .win .black (.node 15 7 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8b1f8a08001fbf1fbf1fbf1fbf1fbf0c001f871fbf1fbb1fbf1fbf1fbf1fbf003d0c0100401f3d1f3d1f3d1f3d1f3d 5,
  .win .black (.node 13 22 none (.line 4) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1f970c011f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8e1fbf1fbf1f951f8f08001fbb1fbf1fbf1fbf1fbf1f391f0d1f391f151f3d1f3d1f3d1f3d 23,
  .win .white (.node 19 3 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00200fff0fff05ff0fff0fff05ff0eff0020002905ff0fff0fff0fff0eff057f0001057f0eff0fff037d037d037d037d0f0110000f7d0f7d 2,
  .win .black (.node 43 46 none (.line 0) (.line 1) [])
    0x1f391f3d1f391f151f3d1f3d1f3d1f3d1f970c001f971fbb1fbf1fbf1fbf1fbf0040003f0001000108001f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d 47,
  .lost .black (.line 0) []
    0x1f0d1f3d1f3d1f3d1f3d1f151f3d1f3d1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf080000400c011fbf1fbf1fbf1fbf1fbf1f8f0a010c011fbf1fbf1fbf1fbf1fbf1f0d1f3908001f3d1f3d1f3d1f3d1f3d 22,
  .win .white (.node 60 61 none (.line 0) (.line 1) [])
    0x0f7d10000f01002000300f7d0f7d0f7d0e8005ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 62,
  .win .black (.node 54 62 none (.line 2) (.line 0) [])
    0x1f0d003d00401f3d1f3d1f3d1f3d1f3d1f950c000a011fbb0c001fbf1fbf1fbf1fbb1f8f1fbb0a001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 14 56 none (.line 6) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d0c00003d1fbf1fbf1fbf1fbf1fbf1fbb000100401fbf1fbf1fbf1fbf1fbf00011fbb1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .white (.node 26 17 none (.line 7) (.line 0) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff0fff0eff002003fe057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff003105ff0f7d0f7d0f7d0f7d057d0e7d00300e7d 16,
  .win .white (.node 2 0 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff00200fff10000f7d0f7d0f7d0f7d0030003000010f01 8,
  .win .black (.node 18 2 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbb080000010c011fbb1f3d1f3d1f3d1f0c1f0d003d00401f3d 1,
  .win .black (.node 11 3 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1f971fbf1fbf0a011fbb1f8f1fbb1f971fbf1fbf1fbf003a0a010c001f971fbb1fbf1f3d1f3d1f3d0040003d1f0d1f0d1f0d 4,
  .win .black (.node 22 15 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f01001f971fbf1fbf1fbf1fbf1fbf1f8f08001fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 14 38 none (.line 2) (.line 1) [])
    0x0f7d037d0f7d0f7d057d0f7d0f7d0f7d0eff03ff0eff05ff0fff0fff0fff0fff002803ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff000105ff0eff0fff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff0fff00200fff0fff05ff0fff0fff0fff0f7d037d0f7d0f7d0f7d057d0f7d0f7d 39,
  .win .black (.node 36 54 none (.line 4) (.line 3) [])
    0x1f1500401f151f391f3d1f3d1f3d1f3d1f8f003f1f8f1f8f1f8f1f8e1fbf1fbf1f951f8f00011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .lost .black (.line 3) [(4031, (.node 55 63 none (.line 2) (.line 0) []))]
    0x00401f3d1f3d1f3d1f3d1f3d1f3d1f3d0c0008010c010c001fbf1fbf1fbf1fbf1f8f1fbb0a001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .white (.line 3) []
    0x0f7d0e00057d0f7d0f7d0f7d0f7d0f7d1000057f0eff0fff0fff0fff0fff0fff003000300fff0fff0fff0fff0fff0fff03ff05ff0eff0fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03fe0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d 55,
  .win .black (.node 22 23 none (.line 0) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f08001fbb1fbf1fbf1fbf1fbf1fbf003f0c001f8f1f8e1fbf1fbf1fbf1fbf00400c011fbb1fbf1fbf1fbf1fbf1fbf1f3d1f391f151f3d1f3d1f3d1f3d1f3d 15,
  .win .white (.node 14 30 none (.line 2) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff000100020eff0fff0fff0fff0fff0eff00200eff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 31,
  .win .white (.node 4 21 none .knight (.knight 21) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f810fff0fff0fff0fff0fff0fff0fff003100300fff0fff0fff0fff0f7d10000031000400300f7d0f7d0f7d 6,
  .lost .black (.line 2) [(64, (.node 8 0 none (.line 3) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a001fbb1f8f1fbf1fbf1fbf1fbf0c000c0108010c001f3d1f3d1f3d1f3d1f3d1f3d1f3d0040 0,
  .win .black (.node 37 39 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbb08001fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf003f00010c001f8e1fbf1fbf1fbf1fbf1f8f1f951fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f151f3d1f3d1f3d 47,
  .win .white (.node 26 41 none .knight (.knight 41) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d037d10000fff0fff0fff0fff0eff00200031057f03ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff000403ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0f7d057d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 10 13 none (.line 0) (.line 2) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff057f0eff0fff0fff0fff0fff00300f8100010001002003ff03ff0e7d057d1000057d0e7d0f7d0f7d0f7d 5,
  .win .black (.node 38 14 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbb00011fbb1fbf1fbf1fbf1fbf1fbf1f9700010a001fbb1fbf1fbf1fbf1fbf0040003f1f8e1fbf1fbf1fbf1fbf1fbf1f151f0d1f151f391f3d1f3d1f3d1f3d 15,
  .win .white (.node 25 1 none (.line 3) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff00200fff0fff0fff0fff0fff05ff0eff00010eff0fff0fff0fff0fff0eff057f000110000f7d0f7d0f7d0f7d0f7d00200f01037d 8,
  .lost .black (.line 1) []
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d004008001f8e1fbf1fbf1fbf1fbf1fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf01001f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 55,
  .lost .black (.line 4) []
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f08001f8f1fbf1fbf1fbf1fbf1fbb1f950c0100401f3d1f3d1f3d1f3d1f151f390c001f39 8,
  .win .white (.node 51 54 none (.line 0) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f8100010001002003ff03ff03ff05ff003005fe0eff0fff0fff0fff0fff0eff0fff0eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 33 49 none (.line 2) (.line 5) [])
    0x1f3d1f3d1f3d1f3d01001f151f0d00401f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb1f9500011f951fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .black (.node 12 30 none (.line 4) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8e1fbf1fbf1fbf1fbf1f950c0000011fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb08001fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 31,
  .win .black (.node 59 32 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d08001f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf00011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb00011f8e1fbf1fbf1fbf1fbf1fbf1fbf0c00003f1fbf1fbf1fbf1fbf1fbf1fbb0c0100401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 24,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1f971fbb1f8f1fbb0a011fbf1fbf1fbf1fbb1f971f8f0a01003a1fbf1f0d1f0d1f0d1f0d0c0000401f3d1f3d 2,
  .win .white (.node 61 54 none (.line 5) (.line 7) [])
    0x1000037d00200e7d0f7d0f7d0f7d0f7d03ff0f810031003100300fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03fe0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 63,
  .win .black (.node 29 38 none (.line 4) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbb1f8f1fbb0a001fbf1fbf1fbf1fbf1f971f8f0a011fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8e08001fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 39,
  .win .white (.node 52 50 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0e7d057d1000057d0e7d03ff03ff03ff002000010f8103ff03ff0fff0fff0fff0eff000203ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 58,
  .win .white (.node 10 24 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00200eff0fff0fff0fff0fff0fff0fff0eff0029100003ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff000103ff0fff0fff0fff0fff0fff00200eff03ff0f7d0f7d0f7d0f7d057d0f7d0f7d037d 32,
  .win .black (.node 52 25 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf08001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf00011fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb00011f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f951f8f0a001fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d 24,
  .win .white (.node 38 11 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff00200fff0fff03ff0fff0fff05ff0fff0fff00010eff03ff0eff05ff0fff0fff0fff0eff000103ff057f0eff0fff03ff03ff03ff03ff0f8103ff03ff03ff0f7d0f7d0e7d057d1000057d0e7d0f7d 3,
  .lost .white (.line 3) []
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d002003ff03ff03ff03ff03ff03ff03ff003105fe0eff0fff0fff0fff0fff0fff00310eff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 22 31 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f151f151f3d1f3d1f3d1fbf1fbb1f971f971fbf1fbf1fbf1fbf00400c011f931fbf1fbf1fbf1fbf1fbf0c010c011f8b1f8f1f8f1f8f1f8f1f8f003f0c001fbb1fbf1fbf1fbf1fbf1fbf1f8f08001fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f151f3d1f3d1f3d1f3d 47,
  .win .white (.node 14 38 none (.line 2) (.line 1) [])
    0x0f7d037d0f7d0f7d057d0f7d0f7d0f7d0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff000105ff0eff0fff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff0fff00200fff0fff05ff0fff0fff0fff0f7d00300f7d0f7d0f7d057d0f7d0f7d 39,
  .win .black (.node 52 55 none (.line 0) (.line 3) [])
    0x00401f151f391f3d1f3d1f3d1f3d1f3d003f0001000108000c001fbf1fbf1fbf1f8e1f951fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 63,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1f961fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1fbf1fbf1fbf1f8e1f8f1f8f1f8f08001f3d1f3d1f3d1f3d1f3d1f390a000040 0,
  .win .white (.node 60 62 none (.line 0) (.line 1) [])
    0x10000f0100010020037d037d037c0f7d05ff03ff00290eff0fff0fff0fff0fff0eff03ff0eff00280fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 19 55 none (.line 4) (.line 3) [])
    0x100000280e7d0f7d0f7d0f7d0f7d0f7d0f8103ff03ff03ff03ff03ff03ff03ff03ff00010eff0fff0fff0fff0fff0fff03ff0eff00010fff0fff0fff0fff0fff03ff0fff0fff00010fff0fff0fff0fff03ff0fff0fff0fff00200fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff037d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .black (.node 47 15 none (.line 3) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f151f3d1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf00011fbf1fbf1f971fbf1fbf1fbf1fbf00011fbb1f971fbf1fbf1fbf1fbf1fbf00011f9701001fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .win .black (.node 12 15 none (.line 0) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f9601001fbf1fbf1fbf1fbf1fbf003f000100010c001f8f1f8f1f8f1f8f00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .lost .black (.line 7) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf08001fbf1fbf1f971fbf1fbf1fbf1fbb0c011fbb1f971fbf1fbf1fbf1fbf00400c011f971fbb1fbf1fbf1fbf1fbf1f8f08001f8f1f8f1f8f1f8f1f8f1f8f1f151f0d1f151f391f3d1f3d1f3d1f3d 23,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1f971fbf1fbf1fbf1fbf0c011fbb1f971fbf1fbf1fbf1fbf1fbf0c011f97003a1fbf1fbf1fbf1fbf1fbf080000401f3d1f3d1f3d1f3d1f3d1f3d 6,
  .win .white (.node 27 54 none (.line 4) (.line 1) [])
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d10000f8103fe0fff0fff0fff0fff0fff05ff003000010eff0fff0fff0fff0fff0eff0fff0eff00010fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 55,
  .win .white (.node 41 57 none (.line 2) (.line 0) [])
    0x037d037d037d037d037d037d0f0110000fff0fff0fff0fff0eff0029000105ff0fff0fff0fff0fff00290eff00200eff0fff0fff0fff00290fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 32 40 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d047d047d10000fff0fff0fff0fff0fff0020017f003103ff03ff03ff03ff03ff02ff01ff0f810fff0fff0fff0fff0fff04ff04ff00300fff0fff0fff0fff05ff05ff0eff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0f7d057d057d0f7d0f7d0f7d0f7d037d 56,
  .win .white (.node 57 58 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d10000f010030037d0fff0fff0fff0e8005ff003105ff0eff0fff0fff0fff05ff0eff00200eff05ff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .win .white (.node 29 22 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff00280fff0fff0fff0eff03ff0eff00290fff0fff0fff0fff057f03ff00200eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 23]

theorem lib13_ok : lib13.all Entry.ok = true := by decide +kernel

end Chess.Box
