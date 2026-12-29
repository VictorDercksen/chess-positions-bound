import ChessSolve.BoxLost

set_option maxRecDepth 100000

namespace Chess.Box

def lib14 : List Entry := [
  .win .black (.node 21 22 none (.line 0) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f971f8e1f971fbb1fbf1fbf1fbf1fbf1f8f003f08001f8f1f8f1f8f1f8f1f8f00400c011f951fbb1fbf1fbf1fbf1fbf1f390c001f391f151f3d1f3d1f3d1f3d 15,
  .win .black (.node 31 46 none .knight (.knight 46) [])
    0x00401f0d1f391f3d1f3d1f3d1f3d1f3d1f970c0108001fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf01001f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d 63,
  .win .white (.node 51 49 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d100003ff03ff03ff03ff002000010f8103ff0fff0fff0fff0fff0eff002903ff05ff0fff0fff0fff0fff00280eff03fe0eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .white (.node 51 49 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d100003ff03ff03ff03ff002000010f8103ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff000403ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .black (.node 32 16 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbf1fbf1fbf1fbf1fbf1fbb1f9300011fbf1fbf1fbf1fbf1fbf1fbb0c00003f1fbf1fbf1fbf1fbf1fbf1f8a0c010c011f3d1f3d1f3d1f3d1f3d1f111f110040 0,
  .win .black (.node 12 14 none (.line 0) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf01001f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f000108001f8f1f8f1f8f1f8f00401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .win .black (.node 6 15 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003a1fbf1fbf1fbf1fbf1fbf1fbf00400a001fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8e1fbf1fbf1fbf1fbf1fbf1f0d08001f391f3d1f3d1f3d1f3d1f3d 23,
  .lost .black (.line 3) []
    0x00401f3d0c001f3d1f3d1f3d1f3d1f3d0c001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f0a011fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb0a001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .white (.line 0) [(512, (.node 1 0 none (.line 1) (.line 3) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280eff0fff0fff0fff0fff0fff00040eff00290fff037d037d037d037d037d037d00301000 0,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d10000030037d0fff0fff0fff0fff0eff0fff03ff00280fff0fff0fff0fff0fff002003ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 58,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f151f391f0d01001fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf1fbf1fbf1f8e080000401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 40,
  .win .white (.node 10 2 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff002000300eff05ff0fff0fff0fff0eff0fff0030057f0eff0f7d0f7d0f7d0f7d10000f01037d037d 3,
  .lost .white (.line 0) []
    0x037d037d037d037d037d037d003010000fff0fff0fff0fff0eff002903ff05800fff0fff0fff0fff00290eff03ff0eff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .black (.node 53 62 none (.line 4) (.line 1) [])
    0x0040003d1f0c1f3d1f3d1f3d1f3d1f3d1f951f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8f01001f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f961fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf0c000c0108001fbf1fbf1fbf1fbf1fbf00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 41 17 none (.line 3) (.line 0) [])
    0x0f7d057d0f7d0f7d0f7d0f7d037d0f7d0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff00200fff0fff0fff0fff0fff05ff0eff00010eff0fff0fff0fff0fff0eff057f0001057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff03ff00280f7d0f7d0f7d0f7d057d0e7d037d0e7d 16,
  .win .white (.node 49 51 none (.line 0) (.line 3) [])
    0x0f7d0f7d0004057d1000057d0e7d0f7d03ff03ff03ff03ff0f810001002003ff0fff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 59,
  .win .white (.node 41 40 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d00280e000f7d0fff0fff0fff0fff0fff0eff0029100003ff03ff03ff03ff03ff03ff00300f810fff0fff0fff0fff0fff0eff05ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0f7d0f7d057d0f7d0f7d0f7d0f7d037d 48,
  .win .black (.node 6 7 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf00400a0008001fbf1fbf1fbf1fbf1fbf003d0c001f0d1f0d1f0d1f0d1f0d1f0d 15,
  .win .black (.node 34 6 none (.line 5) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf08001fbf1fbf1fbf1f8f1fbf1fbf00011fbf1fbf1fbf1fbb1f8f1fbb00011fbf1fbf1fbf1fbf1f971f8f00011fbb1fbf1fbf1fbf1fbf0040003d1f0d1f0d1f0d1f0d1f0d1f0d 7,
  .win .black (.node 61 54 none (.line 5) (.line 1) [])
    0x1f151f0d08001f391f3d1f3d1f3d1f3d0040003f1f8e1fbf1fbf1fbf1fbf1fbf0a001f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f961fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb0a001fbf1fbf1fbf1fbb1f971f8f0a011fbb1fbf1fbf1f0d1f0d1f0d0c0000401f3d0a001f3d 3,
  .lost .black (.line 2) [(3566, (.node 63 55 none (.line 3) (.line 2) [])), (3566, (.node 63 55 none (.line 3) (.line 2) [])), (3566, (.node 63 55 none (.line 3) (.line 2) []))]
    0x08001f051f091f0d1f0d1f0d1f0d1f0d0c011f851f8b1f8f1f8f1f8f1f8f1f8f00401fbb1f931fbf1fbf1fbf1fbf1fbf1fbf1fbb08001f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 47,
  .lost .white (.line 5) []
    0x0f7d0f7d0f7d0f7d0004057d037d10000fff0fff03fe03ff03ff03ff002003ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .black (.node 28 14 none (.line 5) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1f8e1fbb08001fbf1fbf1fbf1fbf1f971f8f00011fbb1fbf1fbf1fbf1fbf1f8f003f0c010c001fbf1fbf1fbf1fbf1f151f0d00401f391f3d1f3d1f3d1f3d 5,
  .win .black (.node 43 15 none (.line 5) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f151f3d1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf08001fbf1fbf1fbf1f8f1fbf1fbf00011fbf1fbf1fbf1fbf1f8f1fbb00011fbf1fbf1fbf1fbf1fbf1f8f00011fbb1fbf1fbf1fbf1fbf1fbf003f0c010c001fbf1fbf1fbf1fbf1fbf00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .lost .white (.line 1) []
    0x1000003100300f7d0f7d0f7d0f7d0f7d0fff00290fff0fff0fff0fff0fff0fff0fff002900290fff0fff0fff0fff0fff0fff0fff002800280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 57 41 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f15010008001f391fbf1fbf1fbf1fbf1fbb1f9700011f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 40,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d00400c010c001f3d1f3d1fbf0c000c011fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .lost .black (.line 1) []
    0x004008001f0c1f3d1f3d1f3d1f3d1f3d1f951f8f0a011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff00040fff0fff03ff0fff0fff0fff0fff0fff00280eff03ff0fff0fff0fff0fff0fff0eff002903ff0f7d0f7d0f7d0f7d0f7d0f7d10000030 1,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf0c010c001fbf1fbf1f3d0c000c0100401f3d1f3d1f3d1f3d 4,
  .lost .white (.line 1) []
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff1000002003fe0fff0fff0fff0fff0fff05ff03ff00290eff0fff0fff0fff0fff0eff03ff0eff00290fff0fff0fff0fff0f7d037d0f7d0f7d00280f7d0f7d0f7d 31,
  .win .black (.node 1 7 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf003d000100010001000100010c001f0d 15,
  .win .black (.node 50 58 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d0040003d1f0d1f0d1fbf1fbf1fbf003a1f950c001f951fbb1fbf1fbf1fbf1f971fbb1f8f01001f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 59,
  .lost .black (.line 1) [(404, (.node 5 6 none (.line 0) (.line 1) [])), (404, (.node 5 6 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1f8e1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1f971f971fbf1fbf1fbb1fbb1f8b1fbb1f971fbf1fbf1fbf1f930c001f871f931fbb1fbf1fbf1fbf00400c0108001f0d1f0d1f0d1f0d1f0d 7,
  .win .black (.node 58 59 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d0040003d08001f0d1f0d1fbf1fbf003a1f951f8f0a001fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 60,
  .win .white (.node 54 30 none (.line 3) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff00200fff0fff05ff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff002803ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0f7d037d0f7d0f7d057d0f7d0f7d0f7d 31,
  .lost .white (.line 5) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff05ff0eff003100290fff0fff0fff0fff0eff057f003110000eff0fff0fff0fff037d037d00200031037d037d037d037d 12,
  .win .black (.node 35 53 none (.line 4) (.line 3) [])
    0x1f391f1500401f1501001f3d1f3d1f3d1f8f1f8f003f1f8f1f8f1f8f1f8f1f8f1fbb1f951f8f00011fbb1fbf1fbf1fbf1f971fbb1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 43 16 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb00011f8e1fbf1fbf1fbf1fbf1fbf1fbf0c00003f1fbf1fbf1fbf1fbf1fbf1fbb0c0100401f3d1f3d1f3d1f3d1f3d1f151f391f3d 8,
  .win .black (.node 13 5 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1f8f1fbf1fbf1fbf1fbf1f971fbf1f8f1f8f1fbf1fbf1fbf1f971f971fbf1f8f1f8f1fbf1fbf1f971f971fbf1fbf1f8f1f8f1fbf1f971f971fbf1fbf1f931f8b1f8b1f931f971fbf1fbf1fbf1f930c010c000c010c001fbf1fbf1fbf00400c01003d1f0d1f0d1f0d1f0d1f0d 7,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf01001f971f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f0c001fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f97003a1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 16,
  .win .black (.node 58 49 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f3d010008001f0d1f151f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8e1fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .black (.node 20 2 none (.line 7) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbb1fbf003a1f971fbf1fbf1fbf1fbb000100401f971fbb1f3d1f3d1f3d1f3d0c00003d1f0d1f0d 10,
  .win .white (.node 37 51 none (.line 6) (.line 3) [])
    0x0f7d0f7d0e7d057d1000057d0e7d0f7d03ff03ff03ff03ff0f8103ff03ff03ff0fff0fff0eff000103ff05ff0eff0fff0fff0fff0020000403ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 59,
  .win .white (.node 46 54 none (.line 2) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f8103fe0fff0fff0fff0fff0fff05ff002005ff0eff0fff0fff0fff0fff0eff03ff000405ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 63,
  .lost .white (.line 2) []
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff03fe0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f0fff0fff0fff003000310031002003ff0f7d0f7d0f7d0f7d0e7d057d1000057d 1,
  .lost .black (.line 1) [(340, (.node 4 5 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1f971fbb1fbb1f8e1f931f971fbf1fbf1fbb0c010c001f871f931fbb1fbf1fbf1f3d00400c0108001f0d1f0d1f0d1f0d 6,
  .win .black (.node 38 14 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbb00011fbb1f961fbf1fbf1fbf1fbf1f9700011f971fbb1fbf1fbf1fbf1fbf0040003f0c001fbf1fbf1fbf1fbf1fbf1f151f0d1f151f391f3d1f3d1f3d1f3d 15,
  .win .black (.node 35 49 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d1f151f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb00011f8f1f951fbf1fbf1fbf1fbf080001001f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 48,
  .win .black (.node 1 6 none (.line 0) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f01001f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003d00010001000100010c001f0d 7,
  .lost .black (.line 4) []
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f08001f8f1fbf1fbf1fbf1fbf1fbb1f950c0100401f3d1f3d1f3d1f3d1f151f390c001f39 8,
  .lost .white (.line 1) []
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f00040fff0fff0fff0fff1000002003fe0fff0fff0fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0f7d037d0f7d0f7d057d0f7d0f7d0f7d 31,
  .win .black (.node 35 49 none (.line 6) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d00401f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf010000011f8f1f951fbf1fbf1fbf1fbf08001fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .black (.node 14 5 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf0a001fbb1f8f1fbb1f971fbf1fbf1fbf1fbb08001f8f1f97003a1fbf1fbf1fbf1f0d1f0d003d00401f3d1f3d1f3d1f3d 4,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a011fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a011fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a011f8f1fbf1fbf1fbf1f8e1f8f1f8f1f8f08001f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb08001fbb1f971fbf1fbf1fbf1fbb1f970c011f97003a1fbf1f0d1f0d1f0d1f0d0c0000401f3d1f3d 2,
  .win .black (.node 44 53 none (.line 4) (.line 3) [])
    0x1f391f1500401f151f391f3d1f3d1f3d1f8f1f8f003f1f8f1f8f1f8f1f8f1f8f1fbb1f951f8f08001fbb1fbf1fbf1fbf1f971fbb1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a011fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a001f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 61,
  .win .white (.node 47 55 none (.line 2) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f8103ff03ff03ff03ff03ff03ff03ff002000400eff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 3) [(1477, (.node 15 23 none (.line 2) (.line 3) [])), (1477, (.node 15 23 none (.line 2) (.line 3) []))]
    0x0f7d0f7d0f7d0f7d057d057d0f7d0f7d0fff0fff0fff05ff05ff0fff0fff0fff0fff0eff05ff05ff0fff0fff0fff0fff1000003104ff0fff0fff0fff0fff0fff0031003102ff03ff03ff03ff03ff03ff003100300eff0fff0fff0fff0fff0fff003000ff02ff03ff03ff03ff03ff03ff037d047d0e7d0f7d0f7d0f7d0f7d0f7d 39,
  .win .black (.node 58 57 none (.line 1) (.line 4) [])
    0x1f0d1f0d1f0d1f0d1f0d0800003d1f0d1fbf1fbf1fbf1fbf1fbb0a000a0000401fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1f961fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1fbf1fbf1f8e1f8f1f8f1f8f1f8f08001f3d1f3d1f3d1f3d1f3d1f390a000040 0,
  .lost .white (.line 3) []
    0x057d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff00300fff0fff0fff0fff05ff05ff0fff00310fff0fff0fff0fff0fff05ff05ff00310fff0fff0fff0fff0fff0fff04ff0031100003ff03ff03ff03ff03ff02ff017f0031037d037d037d037d037d027d017d0030 16,
  .win .white (.node 50 22 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff00200fff0fff0fff03ff0fff0fff00010fff0fff0fff0eff03ff0eff00010fff0fff0fff0fff057f03ff00010eff0fff0fff0fff0fff10000f8100300fff0fff0fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 23,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d10000020003100300f7d0fff0fff0e8005ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 60,
  .win .black (.node 18 16 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1fbf1fbf1fbf1fbf080008000001003f1fbf1fbf1fbf1fbf1fbf0a011f9500401f3d1f3d1f3d1f3d1f3d1f151f391f3d 8,
  .win .white (.node 46 55 none (.line 4) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f8100310031003100300fff0fff0fff03ff00200eff0fff0fff0fff0fff0fff03fe0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .black (.node 57 42 none .knight (.line 0) [])
    0x1f0d1f0d1f0d1f0d1f0d0800010000401fbf1fbf1fbf1fbb1f911f871f851f931fbf1fbf1fbf1f971f93003f1f8b1f931fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1f971f971fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .white (.node 60 46 none (.line 5) (.line 1) [])
    0x0e7d037d0e7d00200f7d0f7d0f7d0f7d057f03ff00010eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff000405ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0f7d037d0f7d0f7d0f7d0f7d057d0f7d 47,
  .win .white (.node 19 23 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff100000310eff0fff0fff0fff0fff0fff0f81000100010001003003ff03ff03ff03ff00200eff0fff0fff0fff0fff0fff037d0e7d0f7d0f7d0f7d0f7d0f7d0f7d 31,
  .win .white (.node 9 13 none (.line 0) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff05ff0eff0fff0eff05ff0fff0fff0fff0eff057f0030057f0eff0fff0fff0fff03ff03ff0f81000100010001002003ff0e7d057d1000057d0e7d0f7d0f7d0f7d 5,
  .win .white (.node 12 15 none (.line 0) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff00280fff0fff0fff0fff03ff0eff00290fff0fff0fff0fff0fff03ff00290eff0fff0fff0fff0fff0fff0f8100010001002003ff03ff03ff03ff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 60 46 none (.line 5) (.line 1) [])
    0x1f391f0d1f3908001f3d1f3d1f3d1f3d1f971f8f00011fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f9501001fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d 47,
  .win .white (.node 34 52 none (.line 4) (.line 3) [])
    0x0f7d0e7d057d1000057d0e7d0f7d0f7d0fff0fff03fe0f8103ff03ff03ff03ff0fff0eff002803ff00010eff0fff0fff0fff0fff0eff03ff0eff00200fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 60,
  .win .black (.node 28 60 none (.line 2) (.line 0) [])
    0x1f0d1f0d1f0d003d00401f3d1f3d1f3d1fbf1fbb080000010c011fbb1fbf1fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbf1fbf00011fbf1fbf1f971fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 59,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf0c010c001f3d1f3d1f3d0c000c0100401f3d1f3d 2,
  .win .white (.node 51 49 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d100003ff03ff03ff03ff002000010f8103ff0fff0fff0fff0fff0eff05ff003105ff0fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 0) [(432, (.node 7 6 none (.line 1) (.line 0) [])), (432, (.node 7 6 none (.line 1) (.line 0) []))]
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff02ff04fe05ff0fff0fff0fff0fff0020003100310eff0fff0fff0fff0fff0030003110000f7d0f7d0f7d0f7d0f7d 5,
  .win .black (.node 38 54 none (.line 2) (.line 7) [])
    0x00401f0d1f151f391f3d1f3d1f3d1f3d1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb080001001f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 63,
  .win .black (.node 43 46 none (.line 0) (.line 1) [])
    0x1f391f0d1f391f151f3d1f3d1f3d1f3d1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f0001000108001f8f1f8f1f8f1f951f8f0a011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d00400c001f0d1f0d1f0d1fbf1fbf1fbb0a011f8f1f951fbb1fbf1fbf1fbf0a000a001f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 60,
  .win .white (.node 43 57 none (.line 6) (.line 0) [])
    0x0f7d0f7d037c037d037d037d0f0110000fff0fff0fff0fff0eff000103ff00280fff0fff0fff0fff00200eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .black (.node 57 41 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f151f3908001f391fbf1fbf1fbf1fbf1fbb1f9700011f971fbf1fbf1fbf1fbf1fbf1f8e003f00401fbf1fbf1fbf1fbf1fbb0a011f8f1f951fbf1fbf1fbf1fbf0a001fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 40,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d004008001fbf1fbf1fbf1fbf1fbf003a1f950c011fbf1fbf1fbf1fbf1fbf1f971fbb0c011fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .win .white (.node 30 14 none (.line 3) (.line 6) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff00200eff0fff0fff0fff0fff0fff057f0001057e0eff0fff0fff0fff0fff03ff0f81003100300fff0fff0fff0fff1000037d057d0e7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 38 54 none (.line 2) (.line 1) [])
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f9500011f951fbb1fbf1fbf1fbf1fbf010008001fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 55,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f961f8f1f971fbf1fbf1f8e1f8f1f8f1f8f08000c001f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .lost .black (.line 5) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f96080100401fbf1fbf1fbf1fbf1fbf080008001f8f1f3d1f3d1f3d1f3d1f391f151f0d1f15 16,
  .win .white (.node 11 8 none (.line 1) (.line 6) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff057f002003ff03ff03ff03ff0020000100010f810f7d0f7d0f7d0f7d0f7d0e7d1000037d 1,
  .lost .white (.line 7) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff00300eff0fff0fff0fff0fff0e8010000031057f037d037d037d037d037d00310020037d 10,
  .win .black (.node 6 7 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1f971fbf1fbf1fbf1fbf0c011fbf1f971fbf1fbf1fbf1fbf1fbf0c011f971fbf1fbf1fbf1fbf1fbf00401f971fbb1fbf1fbf1fbf1fbf1fbf003d0c000c001f3d1f3d1f3d1f3d1f3d 15,
  .lost .white (.line 1) [(3947, (.node 60 61 none (.line 0) (.line 1) [])), (3947, (.node 60 61 none (.line 0) (.line 1) []))]
    0x0f7d100000310020037d037d037d037d0eff0031003001ff04ff0eff0fff0fff05ff0eff0eff02ff0eff05ff0fff0fff0fff0fff0fff03fe0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff05ff0e800fff0fff0fff0fff0fff0fff0eff057f10000f7d0f7d0f7d0f7d0f7d003000310020 8,
  .win .black (.node 23 14 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f961fbf1fbf1fbf1fbf08001f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f1500400a001f391f3d1f3d1f3d1f3d 6,
  .win .white (.node 49 51 none (.line 0) (.line 3) [])
    0x0f7d0f7d0e7d057d1000057d0e7d0f7d03ff03ff03ff03ff0f810001002003ff0fff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff000405ff0fff0fff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 59,
  .win .white (.node 46 62 none (.line 2) (.line 0) [])
    0x037d0f0110000f7d0f7d0f7d0f7d0f7d05ff000105ff0e800fff0fff0fff0fff0eff00200eff05ff0fff0fff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .white (.line 1) [(3938, (.node 60 61 none (.line 0) (.line 1) [])), (3938, (.node 60 61 none (.line 0) (.line 1) []))]
    0x0f7d100000310020037d037d037d037d0eff0031003001ff04ff0eff0fff0fff05ff0eff0eff02ff04ff05ff0fff0fff0fff0fff0fff03fe0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .black (.node 33 49 none (.line 2) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d00401f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf01001f9500011f951fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .black (.node 38 6 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbb00011fbb0a001fbf1fbf1fbf1fbf1f9700010a011fbb1fbf1fbf1fbf1fbf0040003d1f0d1f0d1f0d1f0d1f0d1f0d 7,
  .lost .black (.line 1) [(346, (.node 4 5 none (.line 0) (.line 1) [])), (346, (.node 4 5 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1f971fbb1fbb1f8b1f931f971fbf1fbf1fbb0c010c001f871f931fbb1fbf1fbf1f3d00400c0108001f0d1f0d1f0d1f0d 6,
  .lost .black (.line 1) [(360, (.node 4 5 none (.line 0) (.line 1) [])), (360, (.node 4 5 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1f8e1fbf1f971f971fbf1f971fbb1fbb1f8b1f931f971fbf1fbf1fbb0c010c001f871f931fbb1fbf1fbf1f3d00400c0108001f0d1f0d1f0d1f0d 6,
  .win .white (.node 47 54 none (.line 6) (.line 3) [])
    0x057d1000057d0e7d0f7d0f7d0f7d0f7d03ff0f8103ff03ff03ff03fe0fff0fff002003ff00020eff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .white (.node 8 10 none (.line 0) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0eff002803ff057e0eff03ff03ff03ff03ff03ff0f81000100200f7d0f7d0f7d0e7d057d1000057d0e7d 2,
  .win .white (.node 53 46 none (.line 5) (.line 1) [])
    0x0e7d037d0e7d057d0f7d0f7d0f7d0f7d057f03ff00200eff0fff0fff0fff0fff10000f8103fe0fff0fff0fff0fff0fff05ff03ff00290eff0fff0fff0fff0fff0eff03ff0eff00290fff0fff0fff0fff0fff03ff0fff0fff00280fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .win .white (.node 4 22 none (.line 4) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff000405ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff03ff00010eff0fff0fff0fff0fff0e7d037d0e7d00200f7d0f7d0f7d0f7d 23,
  .lost .white (.line 2) []
    0x037d037d037d037d037d037d037d00200fff0fff0fff0fff0fff0eff000210000fff0fff0fff0fff0fff0fff0e800fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff00280028100003ff03ff03ff03ff03ff03ff03ff00200f7d0f7d0f7d0f7d0f7d0e7d057d037d 16,
  .win .black (.node 37 55 none (.line 4) (.line 3) [])
    0x00401f151f391f3d1f3d1f3d1f3d1f3d003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f00011fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a011fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a011fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d0a001f3d 63,
  .win .black (.node 33 49 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d1f151fbf1fbf1fbf1fbf0c000c01003f00401fbf1fbf1fbf1fbf1fbb1f9400011f951fbf1fbf1fbf1fbf1fbf1fbb08001fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 48,
  .win .black (.node 18 9 none (.line 7) (.line 0) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f01001fbf1fbf1fbf1fbf1fbb08001f8f1f971fbf1fbf1fbf1fbf1fbf1f8e003f00401f3d1f3d1f3d1f3d1f391f151f0d1f15 8,
  .win .white (.node 3 0 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0e800fff0fff0fff0fff0fff0fff0eff00281000037d037d037d037d0020000100010f01 8,
  .win .white (.node 30 14 none (.line 3) (.line 6) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff00200eff05fe0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff03ff0f81003100300fff0fff0fff0fff1000037d057d0e7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 30 12 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf08001fbb1f8f1fbb1f971fbf1fbf1fbf1fbb00011f8f1f971fbb1fbf1fbf1f8f1f8f1f8f003f0c010c010c001fbf1f3d1f391f1500401f151f391f3d1f3d 4,
  .win .white (.node 21 12 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0eff05fe0fff0fff0fff0eff00200030057f0eff0fff0fff03ff03ff03ff0f8103fe0fff0fff0fff0f7d0e7d057d1000057d0e7d0f7d0f7d 4,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff03fe0fff0fff0fff0fff0fff00290eff03ff0eff0fff0fff0fff0fff0e80002903ff057f0f7d0f7d0f7d0f7d0f7d10000030037d 2,
  .win .black (.node 35 39 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf00400c011fbb1fbf1fbf1fbf1fbf1fbf003f0001000100010c001f8f1f8f1f8f1f8f08001fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .win .black (.node 4 32 none (.line 6) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971f8e1fbf1fbf1fbf1fbf1fbf1fbf0c00003f1fbf1fbf1fbf1fbf1fbf1fbb000100401fbf1fbf1fbf1fbf1fbf00011fbb1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1f3d1f3d1f3d08001f3d1f3d1f3d1f3d 24,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d00400c001f0d1fbf1fbf1fbf1fbf1fbb1f950c011f951fbf1fbf1fbf1fbf0c001fbb08001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .lost .white (.line 0) [(512, (.node 2 0 none (.line 1) (.line 3) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff00290eff0fff0fff0fff0fff0fff0fff002900290fff0f7d0f7d0f7d0f7d0028003000011000 0,
  .lost .white (.line 1) []
    0x057d0030057d0e7d0f7d0f7d0f7d0f7d1000002003fe0fff0fff0fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05fe0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .black (.node 37 53 none (.line 2) (.line 3) [])
    0x1f391f1500401f151f391f3d1f3d1f3d1f8f1f8f003f0c010c010c001fbf1fbf1fbb1f9500011f951fbb1fbf1fbf1fbf1f971fbb08001fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 33 49 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d1f151fbf1fbf1fbf1fbf0c000c01003f00401fbf1fbf1fbf1fbf1fbb1f9500011f951fbf1fbf1fbf1fbf1f961fbb08001fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 48,
  .lost .black (.line 1) []
    0x004008001f0d1f0c1f3d1f3d1f3d1f3d1f951f8f0a011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 45 47 none (.line 0) (.line 3) [])
    0x1f3d1f3908001f3d1f3d1f3d1f3d1f3d00400a011fbb1fbf1fbf1fbf1fbf1fbf003f00010c001f8f1f8f1f8f1f8f1f8f1f8f1f951fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f961fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .black (.node 30 12 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf08001fbb1f8f1fbb1f971fbf1fbf1fbf1fbb00011f8f1f9701001fbf1fbf1f8f1f8f1f8f003f1f8f1f8f1f8f1f8f1f3d1f391f1500401f151f391f3d1f3d 4,
  .win .black (.node 57 15 none (.line 5) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d08001f3d1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbb00011fbf1fbf1fbf1fbf1fbf004000011fbb1fbf1fbf1fbf1fbf1fbf003f0c001fbf1fbf1fbf1fbf1fbf1fbf1f0d1f151f391f3d1f3d1f3d1f3d1f3d 23,
  .win .white (.node 1 55 none (.line 4) (.line 2) [])
    0x037d057d0e7d0f7d0f7d0f7d0f7d0f7d0f8100300fff0fff0fff0fff0fff0fff100000010eff0fff0fff0fff0fff0fff0fff0eff00010fff0fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff0fff00010fff0fff0f7d0f7d0f7d0f7d0f7d0f7d00200f7d 47,
  .win .black (.node 8 0 (some .queen) .push (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf0a010c011fbf1fbf1fbf1fbf1fbf1fbb004000801f0d1f0d1f0d1f0d1f0d1f0d0c010001 9,
  .win .white (.node 53 61 none (.line 2) (.line 0) [])
    0x037d037d0f01003110000f7d0f7d0f7d0eff04ff003001ff0fff0eff0fff0fff05ff04ff02ff02ff00200fff0fff0fff05ff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03fe0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 59,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d003003ff03ff03ff03ff03ff03ff03ff00200fff0fff0fff0fff0fff0eff05ff10000fff0fff0fff0fff0fff00300eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .lost .white (.line 1) []
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff05fe0fff0fff0fff0fff002803ff057f0eff0fff0fff0fff0fff10000020037d037d037d037d037c0f7d 7,
  .win .black (.node 14 12 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1f8e1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1fbf0c0008000001003f1f8f1f8f1f8f1f8f1f3d1f391f1500401f151f391f3d1f3d 4,
  .win .black (.node 6 14 none (.line 2) (.line 7) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf003a1f8f1fbb1fbf1fbf1fbf1fbf1fbf00401f8f0a001fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f1508001f151f391f3d1f3d1f3d1f3d 23,
  .win .black (.node 26 53 none (.line 4) (.line 3) [])
    0x1f391f1500401f151f391f3d1f3d1f3d1f8f1f8f003f0c010c001fbf1fbf1fbf1fbb1f951f8f00011fbb1fbf1fbf1fbf1f971fbb1f8f1fbb00011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf08001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 38 54 none (.line 2) (.line 7) [])
    0x00401f0d1f151f391f3d1f3d1f3d1f3d1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f9500010a011fbb1fbf1fbf1fbf1fbf1fbb08001fbb0a001fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 42 60 none (.line 4) (.line 1) [])
    0x0f7d0f7d10000f01037d037d037d037d0fff0eff002903ff00010eff0fff0fff0fff00200eff03ff0eff00200fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 61,
  .win .white (.node 53 54 none (.line 0) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f81002003ff03ff03ff03ff03ff05ff03ff05ff00040fff0fff0fff0fff0eff03fe0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 63,
  .win .black (.node 31 39 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d1fbf003a1f971fbf1fbf1fbf1fbf1fbf00401f971fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f08000a001fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .win .black (.node 54 38 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d0a001f3d1f3d1f3d1fbb08001fbb0a011fbf1fbf1fbf1fbf1f9700010a011fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d 39,
  .lost .white (.knight 43) []
    0x0f7d0f7d0f7d10000031003100300f7d0fff0fff0fff0fff003100300fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .black (.node 33 9 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbb00011fbb1fbf1fbf1fbf1fbf1fbb0a0000011f971fbf1fbf1fbf1f8e1f8f1f8f003f1f8f1f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .lost .black (.line 5) []
    0x1f0d00401f391f3d1f3d1f3d1f3d1f3d08001f8f1f8f0a001fbf1fbf1fbf1fbf1f8f0a001fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .black (.node 23 55 none (.line 2) (.line 3) [])
    0x00401f151f391f3d1f3d1f3d1f3d1f3d003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f00010a011fbb1fbf1fbf1fbf1fbf1fbf00011fbb0a001fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 58 56 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f0c1f0d08000001003d1fbf1fbf1fbf1fbf1fbf1fbb0c000c011fbf1fbf1fbf1fbf1fbf1fbb0c0100401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 40,
  .win .white (.node 37 46 none (.line 4) (.line 1) [])
    0x0e7d037d0e7d057d0f7d0f7d0f7d0f7d057f03ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff03ff00200eff0fff0fff0fff0fff0eff03ff0eff00290fff0fff0fff0fff0fff03ff0fff0fff00280fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05fe0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0004057f03ff057f03ff03ff03ff03ff03ff03ff002010000f7d0f7d0f7d0f7d0e7d057d037d057d 8,
  .win .black (.node 24 48 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401fbf1fbf1fbf1fbf1fbf1f8e1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb1f9500011fbf1fbf1fbf1fbf1fbf1f971fbb00011fbf1fbf1fbf1fbf1f971fbf1fbf08001fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 49 51 none (.line 0) (.line 3) [])
    0x0f7d0f7d0e7d057d1000057d0e7d0f7d03ff03ff03ff03ff0f810001002003ff0fff0fff0eff05ff03ff00290eff0fff0fff0fff05ff0eff03ff0eff00290fff0fff05ff0fff0fff03ff0fff0fff002805ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 59,
  .win .black (.node 21 14 none (.line 5) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f961fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf0a001f8f08001fbb1fbf1fbf1fbf1fbf0040003f1f8e1fbf1fbf1fbf1fbf1fbf1f151f0d1f151f391f3d1f3d1f3d1f3d 15,
  .win .black (.node 58 49 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f3d010008001f0d1f151f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .black (.node 43 41 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f0d1f391fbf1fbf1fbf1fbf1fbb0a001f8f1f971f8f1f8f1f8f1f8f08000001003f00401fbf1fbf1fbf1fbf1fbb1f941f8f1f951fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 40,
  .win .black (.node 13 6 none (.line 5) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f080001001fbf1fbf1fbf1fbf0040003d1f0d1f0d1f0c1f3d1f3d1f3d 7,
  .win .black (.node 57 56 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d0c000c00003d1fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f970c011fbf1fbf1fbf1fbf1fbf1f971fbf0c011fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .black (.node 11 3 (some .queen) .push (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003e1fbf1fbf1fbf1fbf1fbf1fbf1fbf0040008008001fbf1fbf1f3d1f3d1f3d0c0100011f3d1f3d1f3d 12,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f9701001f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8e08001f8f1f8f1f8f1f3d1f3d1f391f1500401f151f391f3d 3,
  .win .white (.node 17 57 none (.line 2) (.line 0) [])
    0x037d037d037d037d037d037d0f0110000fff0fff0fff0fff0eff0028000105ff0fff0fff0fff0fff0fff0eff00010eff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 52 49 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0e7d057d1000057d0fff003000310020000100010f8103ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 57,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d057d0e7d037d0fff0fff0fff0fff0fff0eff057f03ff0fff0fff0fff0fff0fff0fff03fe00200fff0fff0fff0fff0fff0eff002810000fff0fff0fff0fff0fff0fff0e800fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 32,
  .win .black (.node 38 14 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1f961fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbf1f9700011f971fbb1fbf1fbf1fbf1fbf0040003f0c001fbf1fbf1fbf1fbf1fbf1f151f0d1f151f391f3d1f3d1f3d1f3d 15,
  .win .white (.node 45 52 none (.line 6) (.line 3) [])
    0x0f7d0e7d057d1000057d0e7d0f7d0f7d03ff03ff03ff0f8103ff03ff03ff03ff0fff0eff002003fe00290eff0fff0fff0fff05ff0eff0fff0eff00290fff0fff05ff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .white (.node 11 13 none (.line 0) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0eff00280fff0fff0fff0eff057f03fe00290eff0fff0fff0fff03ff03ff0f810001002003ff03ff03ff0e7d057d1000057d0e7d0f7d0f7d0f7d 5,
  .win .black (.node 34 52 none (.line 4) (.line 3) [])
    0x1f3d1f390a0000401f151f391f3d1f3d1f8f1f8f1f8f003f1f8e1fbf1fbf1fbf1fbf1fbb1f951f8f00011fbb1fbf1fbf1fbf1f971fbb1f8f1fbb08001fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 60,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbb1f8e1fbb1fbf1fbf1fbf1fbf1fbb0a011f8f1f971f8f1f8f1f8f1f8f1f8f1f8f080000401fbf1fbf1fbf1fbf1fbb1f951f8f1f951f3d1f3d1f3d1f3d1f151f391f0d1f39 16,
  .win .white (.node 3 17 none (.line 6) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05fe0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff000103ff00280f7d0f7d0f7d0f7d00200e7d037d0e7d 16,
  .lost .white (.line 2) []
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f0fff0fff0fff003000310031002003ff0f7d0f7d0f7d0f7d0e7d057d1000057d 1,
  .win .black (.node 40 56 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d00400c01003d1fbf1fbf1fbf0c000c010c011f8500011fbf1fbf1fbf1fbf1f971f931f8b0c001fbf1fbf1fbf1f971f971fbf1f8f1f8f1fbf1fbf1f971f971fbf1fbf1f8f1f8f1fbf1f971f971fbf1fbf1fbf1f8f1f8f1f971f971fbf1fbf1fbf1fbf1f8f1f8f1f151f3d1f3d1f3d1f3d1f3d1f0d1f0d 58,
  .win .white (.node 63 54 none (.line 7) (.line 6) [])
    0x0020037d057d0e7d0f7d0f7d0f7d0f7d03ff0f8100200fff0fff0fff0fff0fff1000002105fe0eff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .win .white (.node 17 16 none (.line 1) (.line 3) [])
    0x0f7d0f7d057d057d0f7d0f7d0f7d0f7d0fff0fff0fff05ff05ff0fff00300fff0fff0fff0fff0fff05ff05ff00310fff0fff0fff0fff0fff0fff04ff0031100003ff03ff03ff03ff03ff02ff017f003103ff03ff03ff03ff03ff02ff00300f810fff0fff0fff0fff0fff04ff04ff03ff0f7d0f7d0f7d0f7d057d057d0e7d037d 32,
  .win .white (.node 43 25 none (.line 7) (.line 0) [])
    0x0f7d0f7d057d0f7d0f7d0f7d037d0f7d0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff00200eff03ff00040fff0fff0fff0fff0eff000103ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 24,
  .win .white (.node 10 2 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d037d037d0f7d0f7d0fff0fff0fff0fff03ff03ff0fff0fff05ff0fff0fff0fff03ff03ff0fff0fff05ff05ff0fff0fff03ff03ff0fff0fff0fff05ff05ff0fff03ff03ff0fff05ff0fff0fff05ff04ff02ff02ff04ff05ff0fff0fff0eff003100310030003100300f7d0f7d0f7d100000310f01037d037d 4,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff10000fff00200fff0fff0fff0fff0fff003003ff03ff03ff03ff03ff03ff03ff03ff00280eff0fff0fff0fff0fff0fff037d0e7d0f7d0f7d0f7d0f7d0f7d0f7d 31,
  .win .white (.node 54 30 none (.line 3) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff00200fff0fff0fff0fff0fff0fff0eff00010eff00280fff0fff0fff0fff057f000100290eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0f7d037d0f7d0f7d057d0f7d0f7d0f7d 31,
  .win .black (.node 37 23 none (.line 5) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbb08001fbf1fbf1fbf1fbf1fbf0c0000011fbb1fbf1fbf1fbf1fbf1fbf003f00401fbf1fbf1fbf1fbf1fbf1fbf1f8f1f95003a1fbf1fbf1fbf1fbf1fbf1f0d1f391f151f3d1f3d1f3d1f3d1f3d 22,
  .win .white (.node 35 53 none (.line 4) (.line 3) [])
    0x0e7d057d1000057d0e7d0f7d0f7d0f7d03ff03ff0f8103ff03ff03ff03ff03ff0eff002803ff00010eff0fff0fff0fff0fff0eff03ff0eff00200fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .white (.node 53 55 none (.line 0) (.line 2) [])
    0x037d057d0e7d0f7d0f7d0f7d0f7d0f7d0f810001002000300fff0fff0fff0fff100005ff0eff0fff0fff0fff0fff0fff0fff0e8005ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 47,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d01000c0000401fbf1fbf1fbf1fbf1fbb0a011f8f1f951fbf1fbf1fbf1fbf0a001fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .white (.node 11 4 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff00200eff03fe0eff05ff0fff0fff0fff0eff002903ff00200eff0fff0fff0f7d0f7d10000f01037d037d037d037d 5,
  .win .white (.node 20 22 none (.line 0) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f00040fff0fff0fff0fff10000f810001002003ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 39 15 none (.line 3) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbb0a001fbf1fbf1fbf1fbf1fbf00010a011fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8e1fbf1fbf1fbf1fbf1fbf00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 45 52 none (.line 6) (.line 3) [])
    0x0f7d0e7d057d1000057d0e7d0f7d0f7d03ff03ff03ff0f8103ff03ff03ff03ff0fff0004002003fe05ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .white (.node 45 63 none (.line 4) (.line 2) [])
    0x0f01003100300f7d0f7d0f7d0f7d0f7d100000010eff0fff0fff0fff0fff0fff0fff0e8000200fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 55,
  .win .black (.node 53 62 none (.line 4) (.line 1) [])
    0x0040003d1f0c1f3d1f3d1f3d1f3d1f3d1f951f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f961fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1f8e1f8f1f8f1f8f08000c001f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .lost .black (.line 5) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f961fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f97080100401fbf1fbf1fbf1fbf1fbf080008001f8f1f3d1f3d1f3d1f3d1f391f151f0d1f15 16,
  .win .white (.node 37 46 none (.line 4) (.line 1) [])
    0x0e7d037d0e7d00280f7d0f7d0f7d0f7d057f03ff00290eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff03ff00200eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03fe0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 47,
  .win .white (.node 13 15 none (.line 0) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff03ff00280eff0fff0fff0fff0fff0fff0f810001003003ff03ff03ff03ff03ff100005000e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 42 40 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d003c00401fbf1fbf1fbf1fbf1fbf1fbf0a010c011fbf1fbf1fbf1fbf1fbf0c000001003f1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f01001f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8e08001f8f1f8f1f8f1f3d1f3d1f391f1500401f151f391f3d 3,
  .win .black (.node 36 33 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f080000010001003f00401fbf1fbf1fbf1fbf1fbb0a011f8f1f951fbf1fbf1fbf1fbf0a001fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 32,
  .win .white (.node 33 49 none (.line 2) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d100003ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff05ff000105ff0fff0fff0fff0fff05fe0eff00200eff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff100000310eff0fff0fff0fff0fff0fff0030003103ff03fe0fff0fff0fff0fff037d00200e7d0f7d0f7d0f7d0f7d0f7d 23,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf003a0a011fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf0c001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f1f951fbb1fbf1fbf1fbf1fbf1fbf1f0d1f391f151f3d1f3d1f3d1f3d1f3d 31,
  .win .white (.node 55 63 none (.line 2) (.line 0) [])
    0x0f0110000f7d0f7d0f7d0f7d0f7d0f7d003000290eff00300fff0fff0fff0fff03ff0eff00290fff0fff0fff0fff0fff03ff0fff0fff00280fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .black (.node 1 8 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a0000401fbf1fbf1fbf1f8e1f8f1f8f1f8f003f1f3d1f3d1f3d1f3d1f3d1f3908001f0d 16,
  .lost .white (.knight 45) []
    0x00300031003110000f7d0f7d0f7d0f7d0fff003000310fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .black (.node 57 25 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d08001f3d1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbb00011fbb1fbf1fbf1fbf1fbf1fbb0a0000011f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d 24,
  .win .black (.node 23 14 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1f961fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf08001f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f1500400a001f391f3d1f3d1f3d1f3d 6,
  .win .white (.node 29 15 none (.line 5) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d057d0f7d03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0eff00200fff0fff0fff0fff0fff03ff00010eff0fff0fff0fff0fff0fff0f8103fe0fff0fff0fff0fff0fff0fff1000057d00040f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 9 0 (some .queen) .cap (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb008000401f0d1f0d1f0d1f0d1f0d1f0d1f0d003c 8,
  .win .white (.node 39 15 none (.line 3) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00010eff05fe0fff0fff0fff0fff0fff0001057f00040fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03ff03ff03ff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 32 26 none .knight (.knight 26) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf0c0001001fbf1fbf1fbf1fbf1fbf003f0c010c011fbf1fbf1fbf1fbf1fbf1fbf1fbf00401fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 16,
  .win .white (.node 27 13 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff05ff0eff0fff0eff00200fff0fff0fff0eff057f03fe00010eff0fff0fff0fff03ff03ff0f81003100300fff0fff0fff0e7d057d1000057d0e7d0f7d0f7d0f7d 5,
  .lost .black (.line 0) []
    0x1f0d1f0d0c0000401f3d1f3d1f3d1f3d1fbb0a001f8f1f950c010c001fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 11 13 none (.line 0) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1fbf1fbf1fbf0c00003f000108001f8f1f8f1f8f1f391f1500401f151f391f3d1f3d1f3d 5,
  .win .black (.node 38 31 none (.line 5) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbb0a001fbf1fbf1fbf1fbf1fbf1f8f08001fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f00401f951fbb1fbf1fbf1fbf1fbf1fbf1fbf003a1f971fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 23,
  .win .white (.node 18 16 none (.line 1) (.line 3) [])
    0x0f7d0f7d057d057d0f7d0f7d0f7d0f7d0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0eff0fff0fff0fff0fff0fff0fff04ff0031100003ff03ff03ff03ff03ff02ff0031003103ff03ff03ff03ff03ff003000010f810fff0fff0fff0fff0fff04ff003003ff0f7d0f7d0f7d0f7d057d0f7d0e7d037d 32,
  .lost .white (.line 3) []
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00280fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff057f10000f7d0f7d0f7d0f7d0f7d003000310020 8,
  .win .black (.node 45 54 none (.line 4) (.line 1) [])
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f080001001fbf1fbf1fbf1fbf1fbb1f8f1fbb1f961fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .lost .black (.line 1) []
    0x1f391f3d1f391f151f3d1f3d1f3d1f3d1f970c001f971fbb1fbf1fbf1fbf1fbf00400c001f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb0a001fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 47,
  .win .white (.node 46 54 none (.line 2) (.line 7) [])
    0x1000037d057d00040f7d0f7d0f7d0f7d03ff0f8103ff03ff03ff03fe0fff0fff05ff002005ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 63,
  .win .white (.node 15 11 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0eff002803ff057f0eff0fff00200001000100010f8103ff03ff03ff0f7d0f7d0e7d057d1000057d0e7d0f7d 3,
  .win .black (.node 30 39 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf003a1fbf1fbf1fbf1fbf1fbf1fbf00400a001fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f08001fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f151f3d1f3d1f3d 47,
  .win .black (.node 54 38 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb08001fbb1f971fbf1fbf1fbf1fbf1f9700011f9701001fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d 39,
  .win .black (.node 25 17 none (.line 3) (.line 0) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f970c0000161f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f950c001f951f3d1f3d1f3d1f3d1f151f391f3d1f39 16,
  .win .black (.node 17 9 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c00003e1fbf1fbf1fbf1fbf1fbf1fbf003f00401f3d1f3d1f3d1f3d1f3d1f3d0c001f3d 8,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0a001fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb1f9700401f971fbb1fbf1f3d1f3d1f3d0c0008001f0d1f0d1f0d 11,
  .win .white (.node 27 30 none (.line 0) (.line 7) [])
    0x0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0eff00300eff05ff0fff0fff0fff0fff10000031057f0eff0fff0fff0fff0fff03ff0f8100010001002003ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0f7d037d0f7d0f7d057d0f7d0f7d0f7d 39,
  .win .white (.node 28 12 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff0fff0fff05ff000400200eff05ff0fff0fff0fff0eff057f0001057f0eff0fff0fff03ff03ff03ff0f8103ff03ff03ff03ff0f7d0e7d057d1000057d0e7d0f7d0f7d 4,
  .lost .white (.line 0) []
    0x037d037d037d037d037d037d003010000fff0fff0fff0fff0eff05ff03ff05800fff0fff0fff0fff05ff0eff03ff00040fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 38 22 none (.line 3) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff0020000405ff0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 46 47 none (.line 0) (.line 2) [])
    0x1f0d1f391f151f3d1f3d1f3d1f3d1f3d1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf003f0c0008001fbf1fbf1fbf1fbf1fbf00401f951fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 39,
  .win .white (.node 38 62 none (.line 2) (.line 1) [])
    0x10000f01037d037d037d037d037d037d05ff000100020eff0fff0fff0fff0fff0eff00010eff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 25 9 none (.line 3) (.line 0) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00300fff0fff0fff0fff05ff0fff0fff00310fff0fff0fff0fff0fff05ff0eff00200eff0fff0fff0fff0fff0eff057f0001057f0fff0fff0fff0fff0fff03fe0f8110000f7d0f7d0f7d0f7d0e7d057d037d057d 8,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f970c000c011fbb1fbf1fbf1fbf1fbf1f8f080000401fbf1fbf1fbf1fbf1fbf1f151f0d1f1500381f3d1f3d1f3d1f3d 13,
  .win .black (.node 38 47 none (.line 4) (.line 3) [])
    0x00401f3d0c001f3d1f3d1f3d1f3d1f3d00011f871f8b1f8f1f8f1f8f1f8f1f8f003f1f871f8b1f8f1f8f1f8f1f8f1f8f1f8f08001f931fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f0d1f3d1f3d1f3d1f3d1f151f151f3d 63,
  .win .black (.node 44 30 none (.line 5) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf01001f8f1fbb08001fbf1fbf1fbf1fbf1f971f8f00011fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 31,
  .win .black (.node 28 14 none (.line 5) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb08001fbf1fbf1fbf1fbf1f971f8f00011fbb1fbf1fbf1fbf1fbf1f8f003f0c010c001fbf1fbf1fbf1fbf1f151f0d00401f391f3d1f3d1f3d1f3d 5,
  .win .black (.node 20 6 none (.line 5) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb08001fbf1fbf1fbf1fbf00801f8f00011fbb1fbf1fbf1fbf1fbf0040003d1f0d1f0d1f0d1f0d1f0d1f0d 7,
  .win .black (.node 2 6 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1f8e01001f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003d0001000100010c001f0d1f0d 7,
  .win .white (.node 42 58 none (.line 2) (.line 0) [])
    0x037d037d037d037d037d0f01003110000fff0fff0fff0eff04ff000101ff04ff0fff0fff0fff05ff04ff0030002004ff0fff0fff05ff05ff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 56,
  .win .white (.node 47 54 none (.line 6) (.line 3) [])
    0x057d1000057d0e7d0f7d0f7d0f7d0f7d03ff0f8103ff03ff03ff03ff03fe0fff002003ff00020eff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .white (.node 37 55 none (.line 4) (.line 2) [])
    0x037d057d0e7d0f7d0f7d0f7d0f7d0f7d0f8103ff03ff03ff03ff03ff03ff03ff100000010eff0fff0fff0fff0fff0fff0fff0e8000200fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .win .black (.node 12 15 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf00400c011fbb1fbf1fbf1fbf1fbf1fbf0c010c001fbb1fbf1fbf1fbf1fbf1fbf003f0001000108001f8f1f8f1f8f1f8f1f0d1f111f111f3d1f3d1f3d1f3d1f3d 31,
  .lost .white (.line 0) []
    0x037d037d037d037d037d002010000f7d0fff0fff0fff0eff002903ff05ff0e800fff0fff0fff00280eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 57,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0030003110000f7d0f7d0fff0fff0fff0fff00290f800f800fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .lost .white (.line 3) []
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d003003ff00280fff0fff0fff0fff0fff003105ff0eff0fff0fff0fff0fff0fff00310eff05ff0fff0fff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .black (.node 33 5 none (.line 5) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbb1fbf1fbb00011fbf1fbf1fbf1fbb1f960c0000011fbb1fbf1fbf1fbf1f0d1f0d003d00401f3d1f3d1f3d1f3d 4,
  .win .black (.node 6 15 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf00400a001fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f1f0d08001f391f3d1f3d1f3d1f3d1f3d 23,
  .win .white (.node 30 51 none (.line 6) (.line 3) [])
    0x0f7d0f7d0e7d057d1000057d0e7d0f7d03ff03ff03ff03ff0f8103ff03ff03ff0fff0fff0eff000103ff00290eff0fff0fff0fff00010eff03ff0eff00280fff0fff00200fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 59,
  .win .black (.node 14 12 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1fbf0c0008000001003f1f8f1f8f1f8f1f8f1f3d1f391f1500401f151f391f3d1f3d 4,
  .win .white (.node 6 21 none .knight (.knight 21) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f810fff0fff0fff0fff0fff0fff0fff0f800f800fff0fff0fff0fff00300004003110000f7d0f7d0f7d0f7d 4,
  .win .black (.node 17 33 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f9500011f951fbf1fbf1fbf1fbf1f97010008001fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d 32,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1f971fbb1f8f1fbb0a011fbf1fbf1fbf1fbb1f971f8f0a011fbb1fbf1fbf1f8f1f8f1f8f08001f8f1f8e1fbf1fbf1f3d1f391f1500401f151f391f3d1f3d 4,
  .win .white (.node 41 57 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d003000310f0110000fff0fff0fff0fff0eff0030000105ff0fff0fff0fff0fff0fff0eff00300eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 2 1 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0e800fff0fff0fff0fff0eff00200fff1000037d037d037d037d037d00200f01037d 8,
  .lost .white (.line 3) []
    0x0f7d0f7d0e7d057d1000057d0e7d0f7d03ff03ff03ff03ff002003ff03ff03ff0fff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff000403ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .win .black (.node 58 49 none (.line 7) (.line 5) [])
    0x1f3d1f3d1f3d1f3d010008001f0d00401f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 46 54 none (.line 2) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f8100400fff0fff0fff0fff0fff05ff002005ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 63,
  .win .black (.node 47 39 none (.line 3) (.line 2) [])
    0x1f0d1f3d1f3d1f151f3d1f3d1f3d1f3d1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf08001f971fbb1fbf1fbf1fbf1fbf1fbf003f0c010c001fbf1fbf1fbf1fbf1fbf00401f951fbb1fbf1fbf1fbf1fbf1fbf1fbf003a1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 31,
  .win .white (.node 5 20 none .knight (.knight 20) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f810fff0fff0fff0fff0fff0fff0fff0f800f800fff0fff0fff0f7d00300004003110000f7d0f7d0f7d 3,
  .win .black (.node 48 56 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d0040003d1fbf1fbf1fbf1fbf0c000c010a000c001fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .win .black (.node 46 54 none (.line 2) (.line 3) [])
    0x1f1500401f151f391f3d1f3d1f3d1f3d1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f9508001f951fbb1fbf1fbf1fbf1fbf1fbb1f8f01001f961fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .white (.node 11 2 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff00280eff03ff0eff05ff0fff0fff0fff0eff002003ff057f0e80037d037d037d037d037d0f0110000f7d 1,
  .win .white (.node 17 49 none (.line 2) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d0028037d100003ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff05ff000105ff0fff0fff0fff0fff05ff0eff00010eff0fff0fff0fff05ff0fff0fff00010fff0fff0fff05ff0fff0fff0fff00200fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 16 26 none .knight (.knight 26) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff10000fff0fff0fff0fff0fff0f81003100310fff0fff0fff0fff0fff0fff003000040fff0fff0fff0fff0fff0fff0fff00300f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 32,
  .win .white (.node 30 31 none (.line 0) (.line 2) [])
    0x037d0f7d0f7d0f7d057d0f7d0f7d0f7d03ff0fff0fff05ff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff057f0eff0fff0fff0fff0fff0fff0f81003000300fff0fff0fff0fff0fff100005ff0eff0fff0fff0fff0fff0fff0fff003105ff0fff0fff0fff0fff0fff0f7d00300f7d057d0f7d0f7d0f7d0f7d 23,
  .win .white (.node 11 2 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00200fff0fff0fff0fff0fff05ff0eff0031002905ff0fff0fff0fff0eff00200031057f0eff037d037d037d037d037d0f0110000f7d 1,
  .win .black (.node 43 51 none (.line 2) (.line 5) [])
    0x1f3d1f3d1f391f151f0d00401f391f3d1fbf1f8e1f8f1f8f003f0c010c001fbf1fbf1fbf1fbb1f9508001f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 58,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf003a1fbf1fbf1fbf1fbf1fbb0c0100401f971f3d1f3d1f3d1f3d1f3d0c0008001f0d 9,
  .win .white (.node 37 55 none (.line 4) (.line 3) [])
    0x1000057d00040f7d0f7d0f7d0f7d0f7d0f8103ff03fe0fff0fff0fff0fff0fff03ff00010eff0fff0fff0fff0fff0fff03ff0eff00200fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff037d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .white (.node 11 13 none (.line 0) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff03fe0eff00280fff0fff0fff0eff057f03ff00290eff0fff0fff0fff03ff03ff0f810001002003ff03ff03ff0e7d057d1000057d0e7d0f7d0f7d0f7d 5,
  .win .black (.node 51 52 none (.line 0) (.line 7) [])
    0x1f3d1f3900401f0d1f151f391f3d1f3d1fbf0c000c01003f08001f8f1f8f1f8f1fbf1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f961fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 61,
  .win .white (.node 58 51 none (.line 5) (.line 7) [])
    0x0f7d0f7d0f7d10000031002800300f7d00300031003100310f810fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1f971fbf1fbf1f971fbb0c011fbb1f971fbf1fbf1fbf1fbb1f970c011f97003a1fbf1fbf1fbf1f0d1f0d080000401f3d1f3d1f3d1f3d 4,
  .win .white (.node 63 54 none (.line 7) (.line 6) [])
    0x0020037d057d0e7d0f7d0f7d0f7d0f7d03ff0f8100200fff0fff0fff0fff0fff1000002105ff0eff0fff0fff0fff0fff0eff03ff0eff05fe0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .win .white (.node 27 6 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff00200fff0fff0fff0eff03ff0eff00010fff0fff0fff0fff057f03ff00010eff0fff0fff0fff0fff10000f01037d037c0f7d0f7d0f7d0f7d 7,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf080008010c001f3d1f3d1f3d1f3d1f3d1f3d1f3d0040 0,
  .win .white (.node 8 11 none (.line 0) (.line 2) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff00280fff0fff0fff0eff057f03ff00290eff0fff03ff03ff03ff03ff0f810001000100200f7d0f7d0e7d057d1000057d0e7d0f7d 3,
  .win .white (.node 13 22 none (.line 4) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f00040fff0fff0fff0fff10000f8103fe0fff0fff0fff0fff0fff05ff03ff00200eff0fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 50 49 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d1f151f8f1f8f1f8f1f8f1f8f0800003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8e01001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .lost .black (.line 1) []
    0x00400c010c001f0d1f0d1f0d1f0d1f0d1f910c010c010c010c001fbf1fbf1fbf1f931f8b1f8b1f931f971fbf1fbf1fbf1fbf1f8f1f8f1fbf1f971f971fbf1fbf1fbf1f8f1f8f1fbf1fbf1f971f971fbf1fbf1f8f1f8f1fbf1fbf1fbf1f971f971fbf1f8f1f8f1fbf1fbf1fbf1fbf1f971f3d1f0d1f0d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f01001fbf1fbf1fbf1fbf1fbb1f971f8f1f971f3d1f3d1f3d0a001f3d00400c001f0d 2,
  .win .black (.node 17 8 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbb1f8e1fbf1fbf1fbf1fbf1fbf1fbb08001f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8e003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .lost .white (.line 1) []
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05fe0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff050003ff057f0eff0fff0fff0fff0fff1000003000300f7d0f7d0f7d0f7d0f7d 7,
  .lost .black (.line 0) [(1552, (.node 17 16 none (.line 1) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb08011fbf1f8f1f8f1f8f1f8f1f8f1f8f0c0000401fbf1fbf1fbf1fbf1fbf1fbb0c001f8f1f3d1f3d1f3d1f3d1f3d1f3d1f391f0d 16,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0e7d00310030057d0fff0fff0fff0fff0fff1000002003ff0fff0fff0fff0fff0e8005ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 50,
  .lost .white (.line 0) []
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff00290fff0fff0fff0fff03ff0eff00290fff0fff0fff0fff0fff03ff00290eff0fff0fff0fff0fff0fff003010000f7d00280f7d0f7d0f7d0f7d 6,
  .win .white (.node 21 30 none (.line 4) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff05fe0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f8103fe0fff0fff0fff0fff0fff05ff003000200eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 31,
  .lost .white (.line 3) []
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d002003ff03ff03ff03fe0fff0fff0fff003105fe0eff0fff0fff0fff0fff0fff00310eff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f0c001fbf1fbf1fbf1fbf1fbf08001fbf00401fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 24,
  .win .white (.node 47 11 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff00200fff0fff0fff03ff0fff0fff0fff0fff00010fff0fff03ff0fff0fff0fff0fff0fff00010eff03ff0eff0fff0fff0fff0fff0eff000103ff00280eff0fff03ff03ff03ff03ff0f8103ff03ff03ff0f7d0f7d0e7d057d1000057d0e7d0f7d 3,
  .win .black (.node 36 57 none (.line 6) (.line 0) [])
    0x1f3d1f3d0c000c010c010c01003d00401fbf1fbf1fbf1fbf1fbb00011f8f1f951fbf1fbf1fbf1fbf00011fbb1f8f1fbb1fbf1fbf1fbf08001fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .black (.node 42 50 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f391f1500401f151f391fbf1fbf1fbf1fbf1f8e003f1f8f1f8f1fbf1fbf1fbf1fbb1f9508001f951fbb1fbf1fbf1fbf1f971fbb0c011fbb1f971fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .win .white (.node 11 25 none (.line 6) (.line 0) [])
    0x0f7d0f7d057d0f7d0f7d0f7d037d0f7d0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f0fff0fff03fe03ff03ff03ff0f8110000fff0fff0fff0fff0eff000103ff05ff0fff0fff0fff0fff00200eff03ff0eff0f7d0f7d0f7d00280f7d0f7d037d0f7d 24,
  .win .black (.node 22 6 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c0001001fbf1fbf1fbf1fbf1fbf1f9700011f961fbb1fbf1fbf1fbf1fbf0040003d1f0d1f0c1f3d1f3d1f3d1f3d 7,
  .win .white (.node 21 14 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff00300fff0fff0fff0fff05ff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00310fff0fff05ff0fff0fff0fff0eff00310eff05ff0fff0fff0fff0fff057f003100200eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff057d037d057d0e7d0f7d0f7d0f7d0f7d 15,
  .win .white (.node 55 54 none (.line 1) (.line 5) [])
    0x057d037d10000e7d0f7d0f7d0f7d0f7d00200f81003100300fff0fff0fff0fff05ff03fe05ff0eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .white (.node 13 22 none (.line 4) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff000405ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f8103fe0fff0fff0fff0fff0fff05ff03ff00200eff0fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 23,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d10000030037d0fff0fff0fff0fff0e8005ff03ff05ff0fff0fff0fff0fff05ff0eff03ff00040fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03fe0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .win .black (.node 46 53 none (.line 6) (.line 3) [])
    0x1f391f1500401f151f391f3d1f3d1f3d1f8f1f8f003f1f8f1f8f1f8f1f8f1f8f1fbb08001f8e1f951fbb1fbf1fbf1fbf0a001fbb1fbf1fbb1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 50 41 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f151f391f0d01001fbf1fbf1fbf1fbf1fbb08001f8f1f971fbf1fbf1fbf1fbf1f8e1f8f003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 40,
  .win .white (.node 33 9 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0eff00010eff0fff0fff0fff0fff0eff00280001057f0fff0fff03fe03ff03ff03ff0f8110000f7d0f7d0f7d0f7d0e7d057d037d057d 8,
  .win .black (.node 37 55 none (.line 4) (.line 2) [])
    0x1f0d1f151f391f3d1f3d1f3d1f3d1f3d003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f004000011fbb1fbf1fbf1fbf1fbf1fbf1fbf003a08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .win .white (.node 27 13 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff05ff0eff03fe0eff00200fff0fff0fff0eff057f03ff00010eff0fff0fff0fff03ff03ff0f81003100300fff0fff0fff0e7d057d1000057d0e7d0f7d0f7d0f7d 5,
  .win .white (.node 29 15 none (.line 5) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0e8000200fff0fff0fff0fff0fff100000010eff0fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03ff03ff03ff037d057d0e7d0f7d0f7d0f7d0f7d0f7d 23,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f0a000c010c001f0d1f0d1f0d1f0d0c0000401f3d1f3d 2,
  .lost .white (.line 3) [(3062, (.node 61 47 none (.line 5) (.line 3) [])), (3062, (.node 61 47 none (.line 5) (.line 3) [])), (3062, (.node 61 47 none (.line 5) (.line 3) []))]
    0x0f7d0e7d00200f7d0f7d0f7d0f7d0f7d10000fff0eff0fff0fff0fff0fff0fff003000300fff0fff0fff0fff0fff0fff03ff05ff0eff0fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff037d0f7d0f7d0f7d0f7d057d0f7d0f7d 55,
  .win .black (.node 61 57 none (.line 1) (.line 0) [])
    0x1f0d1f0d0800000100010001003d00401fbf1fbf1fbf1fbf1fbb0a011f8f1f951fbf1fbf1fbf1fbf0a011fbb1f8f1fbb1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .black (.node 10 14 none (.line 0) (.line 2) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f00010001000108000c001fbf1f1500401f151f391f3d1f3d1f3d1f3d 6,
  .win .white (.node 40 48 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d10000fff0fff0fff0fff000403ff03ff0f810fff0fff0fff0fff0fff0eff05ff00300fff0fff0fff0fff0fff05ff0eff00300fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff002800300fff03ff0fff0fff0fff0fff0fff00210eff03ff0eff0fff0fff0fff0fff0eff002903ff057f0f7d0f7d0f7d0f7d0f7d10000030037d 2,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c001fbf1fbf1fbf1fbf1fbf00401f971fbb1fbf1fbf1fbf1fbf1fbf0c001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f1f9501001fbf1fbf1fbf1fbf1fbf1f0d1f391f151f3d1f3d1f3d1f3d1f3d 31,
  .win .white (.node 58 62 none (.line 0) (.line 6) [])
    0x037d0f010001000100010020037d037d1000003105fe0eff0fff0fff0fff0fff0eff00300eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .lost .white (.line 5) []
    0x0f7d0f7d0f7d057d0e7d017d027d100003ff03ff03ff02ff017f03ff002102ff03ff03ff03ff03ff02ff0028002005ff0fff0fff0fff0eff05ff02ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff057d0f7d0f7d0f7d0f7d037d0f7d0f7d 56,
  .win .black (.node 60 46 none (.line 5) (.line 7) [])
    0x1f391f0d1f3908001f3d1f3d1f3d1f3d0040080100011fbb1fbf1fbf1fbf1fbf1f8f003f08001fbf1fbf1fbf1fbf1fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d 55,
  .win .black (.node 53 62 none (.line 4) (.line 1) [])
    0x0040003d1f0d1f0d1f0d1f0c1f3d1f3d1f951f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8f01001f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .black (.line 3) []
    0x00400a001f391f3d1f3d1f3d1f3d1f3d0c001f8f1f8f1f8f1f8f1f8f1f8f1f8f01001f951fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 63,
  .win .white (.node 54 62 none (.line 2) (.line 1) [])
    0x10000f01037d037d037d037d037d037d0fff003000280eff0fff0fff0fff0fff003103ff0eff0fff0fff0fff0fff0fff003003ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 6) []
    0x0e7d037d0e7d057d0f7d0f7d0f7d0f7d057f03ff057f0eff0fff0fff0fff0fff03ff002003ff03ff03ff03ff03ff03ff1000003105ff0eff0fff0fff0fff0fff0eff00310eff05ff0fff0fff0fff0fff0fff00200fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 39,
  .win .black (.node 44 62 none (.line 4) (.line 1) [])
    0x0040003d1f0d1f0d1f0d1f0d1f0d1f0d1f951f8e00011fbb1fbf1fbf1fbf1fbf1fbb1fbf010008001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 6 15 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf003a1f971fbf1fbf1fbf1fbf1fbf00401f971fbb1fbf1fbf1fbf1fbf1fbf003f0c010c010c001fbf1fbf1fbf1fbf1f0d08001f391f3d1f3d1f3d1f3d1f3d 23,
  .win .black (.node 36 15 none (.line 5) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbb00011fbf1fbf1fbf1fbf1fbf004000011fbb1fbf1fbf1fbf1fbf1fbf003f0c011f8f1f8f1f8f1f8f1f8f1f8f1f0d08001f391f3d1f3d1f3d1f3d1f3d 23,
  .win .white (.node 17 49 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0e7d057d0030057d03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff000105ff0fff0fff0fff0fff05ff0eff00010eff0fff0fff0fff05ff0fff0fff00010fff0fff0fff05ff0fff0fff0fff00200fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 48,
  .win .white (.node 9 12 none (.line 0) (.line 6) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff057f0eff0fff0fff0fff003000310f8100010001002003ff0f7d0e7d1000037d057d0e7d0f7d0f7d 5,
  .lost .white (.line 2) []
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0eff0fff05fe0fff0fff0fff0fff03ff003004ff0fff0fff0fff0fff0fff0030003102ff03ff03ff03ff03ff03ff0031003102ff03ff03ff03ff03ff03ff1000047d047d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 25 9 none (.line 3) (.line 0) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1fbf1fbb1f9700011f971fbf1fbf1fbf1f8e1f8f1f8f003f00401f3d1f3d1f3d1f3d1f391f151f0d1f15 8,
  .win .white (.node 4 2 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0020003100310eff05ff0fff0fff0fff0eff00291000057f0eff037d037d037d002000010f01037d037d 10,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0f800f8000290fff0fff0fff0f7d0f7d0f7d1000003100300f7d0f7d 4,
  .lost .white (.line 0) []
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d057d03ff0fff0fff0fff0fff0fff05ff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff000405ff0fff0fff0fff0fff0fff03ff057f0e800fff0fff0fff0fff0fff002010000f7d0f7d0f7d0f7d0f7d0f7d 6,
  .win .black (.node 50 57 none (.line 6) (.line 0) [])
    0x1f3d0c000c010c010c010c01003d00401fbf1fbf1fbf1fbf1fbb08001f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .lost .white (.line 2) []
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff03ff003004fe0fff0fff0fff0fff0fff0030003102ff03ff03ff03ff03ff03ff0031003102ff03ff03ff03ff03ff03ff1000047d047d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 27 6 none (.line 5) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf08001fbf1fbf1fbf1fbb1f8f010000011fbf1fbf1fbf1fbf1f971f8f00011fbb1fbf1fbf1fbf1fbf0040003d1f0d1f0d1f0d1f0d1f0d1f0d 7,
  .win .white (.node 46 54 none (.line 2) (.line 7) [])
    0x1000037d057d00040f7d0f7d0f7d0f7d03ff0f8103ff03ff03ff03ff03fe0fff05ff002005ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 63,
  .win .white (.node 11 9 none (.line 1) (.line 0) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff03fe0eff0fff0fff0fff0fff0eff057f03ff057f0fff0fff00300031002000010f8110000f7d0f7d0f7d0f7d0e7d057d037d057d 8,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff00290fff0fff03ff0fff0fff0fff0fff0fff0029002803ff0fff0fff0fff0fff0fff0eff002903ff0f7d0f7d0f7d0f7d0f7d0f7d10000030 1,
  .win .black (.node 48 56 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d0040003d1fbf1fbf1fbf1fbf0c000c010a000c001fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .win .black (.node 2 11 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf08000c010c011fbb1f971fbf1fbf1fbf1fbb0a0100401f971fbb1fbf1f8f1f8f1f8f1f8f003f1f8f1f8f1f8f1f3d1f3d1f391f151f0d08001f391f3d 19,
  .win .black (.node 6 30 none (.line 2) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f08001fbf1fbf1fbf1fbf1fbf004000011f951fbb1fbf1fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbf1f3d08001f3d1f3d1f151f3d1f3d1f3d 23,
  .win .black (.node 25 11 none (.line 5) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb08001fbf1fbf1fbf1fbb1f97080000011fbb1fbf1f8f1f8f1f8f1f8f003f08011f8f1f8f1f3d1f3d1f391f151f0d00401f391f3d 2,
  .win .black (.node 26 2 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf08001fbb00011fbb1f971fbf1fbf1fbf1fbb0a0100011f971fbb1f3d1f3d1f3d1f3d0040003d1f0d1f0d 3,
  .win .black (.node 12 14 none (.line 0) (.line 2) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf00801f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f000108001f8f1f8f1f8f1f8f1f1500401f151f391f3d1f3d1f3d1f3d 6,
  .win .black (.node 58 49 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3908001f0d1f151fbf1fbf1fbf1f8e1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f951f8f0a001fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .white (.node 59 42 none .knight (.knight 42) [])
    0x0f7d0f7d0f7d00300004003110000f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f8100200fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbb1fbf1fbf1fbf1fbf1fbf1fbf0a000a0100401fbf1fbf1fbf1fbf1fbf1f8e1f8f0c001f3d1f3d1f3d1f3d1f3d1f391f151f0d 16,
  .win .black (.node 4 22 none (.line 4) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8e1fbf1fbf1fbf1fbf00400c0100011fbb1fbf1fbf1fbf1fbf1f390c001f3908001f3d1f3d1f3d1f3d 15,
  .win .black (.node 30 14 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb08001fbb1f971fbf1fbf1fbf1fbf008000011f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f151f0d1f151f391f3d1f3d1f3d1f3d 15,
  .win .black (.node 19 33 none (.line 6) (.line 4) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf1fbf1fbf0800003f1f8f1fbf1fbf1fbf1fbf1fbb0001080100401fbf1fbf1fbf1fbf08001fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d 24,
  .lost .black (.line 3) []
    0x00401f151f391f3d1f3d1f3d1f3d1f3d0c000c010c001fbf1fbf1fbf1fbf1fbf01001f951fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 63,
  .win .white (.node 54 30 none (.line 3) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff00200fff0fff05ff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff003105ff0eff0fff0fff0fff0fff0eff00300eff05ff0fff0fff0fff0fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 31,
  .lost .black (.line 0) []
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1f8e1f8f1fbf1f971f971fbf1fbf1f931f8b1f8b1f931f971fbf1fbf1fbf1f931f871f870c010c010c001fbf1fbf1f0d0c000c0100401f3d1f3d1f3d1f3d 4,
  .win .white (.node 46 54 none (.line 2) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f8103ff03ff03ff03fe0fff0fff05ff002005ff0eff0fff0fff0fff0fff000403ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 63,
  .win .black (.node 33 9 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbb00011fbb1fbf1fbf1fbf1fbf1fbb0a0000011f971fbf1f8e1f8f1f8f1f8f1f8f003f1f8f1f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .win .white (.node 58 59 none (.line 0) (.line 6) [])
    0x0f7d0020003100310f010020037d037d0fff0fff00291000003105ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 52,
  .win .white (.node 54 55 none (.line 0) (.line 2) [])
    0x037d057d0e7d0f7d0f7d0f7d0f7d0f7d0f81003000300fff0fff0fff0fff0fff100005800eff0fff0fff0fff0fff0fff0fff0e800fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .win .white (.node 11 13 none (.line 0) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff05ff0eff03ff0eff00280fff0fff0fff0eff057f03ff00290eff0fff0fff0fff03ff03ff0f810001002003ff03ff03ff0e7d057d1000057d0e7d0f7d0f7d0f7d 5,
  .win .white (.node 36 57 none (.line 6) (.line 0) [])
    0x037d037d037d037d037d037d0f0110000fff0fff0fff0fff0eff000103ff05ff0fff0fff0fff0fff00010eff03ff0eff0fff0fff0fff00200fff0fff03ff0fff0fff0fff00290fff0fff0fff03ff0fff0fff00290fff0fff0fff0fff03ff0fff00280fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 37 55 none (.line 4) (.line 3) [])
    0x1000057d00040f7d0f7d0f7d0f7d0f7d0f8103ff03ff03fe0fff0fff0fff0fff03ff00010eff0fff0fff0fff0fff0fff03ff0eff00200fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff037d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .white (.node 63 54 none (.line 7) (.line 0) [])
    0x0020003000310e7d0f7d0f7d0f7d0f7d03ff0f8110000fff0fff0fff0fff0fff05ff03ff05ff0e800fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 53,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0eff004003ff057f03ff03ff03ff03ff03ff03ff002010000f7d0f7d0f7d0f7d0e7d057d037d057d 8,
  .win .black (.node 52 60 none (.line 2) (.line 1) [])
    0x1f3d00400c01003d1f0d1f0d1f0d1f0d1fbb0c010c010c000c010c001fbf1fbf1f971f931f8b1f8b1f931f971fbf1fbf1f971fbf1f8f1f8f1fbf1f971f971fbf1fbf1fbf1f8f1f8f1fbf1fbf1f971f971fbf1fbf1f8f1f8f1fbf1fbf1fbf1f971fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f0d1f3d1f3d1f3d1f3d 62,
  .win .black (.node 4 3 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf08001fbf1fbf1fbf1fbf1fbf1f971fbb0c010a011fbf1fbf1fbf1fbf1fbb1f970c0100401fbb1fbf1f0d1f0d1f0d0800003d0c011f0d1f0d 10,
  .lost .white (.line 1) []
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05fe0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff1000002003ff03ff03ff03ff03ff03ff05ff03ff05ff00040fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 9 8 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0c001f8f1fbf1fbf1fbf0c000c010c010c00003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .black (.node 49 33 none (.line 3) (.line 4) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1fbf1fbb1f9700011f971fbf1fbf1fbf1fbf1fbf0800003f1f8f1fbf1fbf1fbf1fbf1fbb1f95080100401fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d 24,
  .win .white (.node 51 59 (some .queen) .push (.line 4) [])
    0x0f7d0f7d0f7d0f7d000100310f7d0f7d0fff0fff0fff0030000210000fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 50,
  .win .white (.node 13 22 none (.line 4) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f00040fff0fff0fff0fff10000f8103ff03fe0fff0fff0fff0fff05ff03ff00200eff0fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 23,
  .win .white (.node 27 6 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff00200fff0fff0fff0eff03ff0eff00010fff0fff0fff0fff057f03ff00010eff0fff0fff0fff0fff10000f01037d037d037c0f7d0f7d0f7d 7,
  .win .black (.node 45 31 none (.line 5) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f151f151f3d1f3d1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbb08001f971fbf1fbf1fbf1fbf1f8f00011f931fbf1fbf1fbf1fbf1fbf003f1f871f8b1f8f1f8f1f8f1f8f1f8f0c010c001fbb1fbf1fbf1fbf1fbf1fbf00400c011fbb1fbf1fbf1fbf1fbf1fbf1f3d1f391f151f3d1f3d1f3d1f3d1f3d 15,
  .win .white (.node 52 49 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d10000fff0fff00300020000100010f8103ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03fe0eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 8 12 none (.line 0) (.line 2) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1fbf1f8f1f8f1f8f003f00010001000108001f3d1f391f1500400a001f391f3d1f3d 4,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d00400c001f0d1fbf1fbf1fbf1fbf003a1f941f8f1f951fbf1fbf1fbf1fbf1fbf1fbb1f8f01001fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 58,
  .win .white (.node 48 52 none (.line 0) (.line 3) [])
    0x0f7d0e7d057d100000280e7d0f7d0f7d03ff03ff03ff0f8100010001000100200fff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 60,
  .win .white (.node 55 62 none (.line 6) (.line 0) [])
    0x037d0f0110000f7d0f7d0f7d0f7d0f7d002003ff00280eff0fff0fff0fff0fff0eff03ff0eff00300fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .white (.line 1) []
    0x057d037d057d00040f7d0f7d0f7d0f7d1000002003fe0fff0fff0fff0fff0fff05ff03ff05fe0eff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f970c001f8f1f8f1f8f1f8f1f8f1f8f1f8f0c001fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f970c011fbf1fbf1fbf1fbf1fbf1f971fbf0c001fbf1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 24,
  .win .white (.node 42 49 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0e7d057d1000057d0fff03fe03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff002003ff05ff0fff0fff0fff0fff00290eff03ff0eff0fff0fff0fff00290fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 57,
  .win .white (.node 26 50 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0e7d057d1000057d0e7d03ff03ff03ff03ff03ff0f81003100300fff0fff0fff0eff05ff000105ff0eff0fff0fff0fff05ff0eff00010eff05ff0fff0fff05ff0fff0fff00200fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 58,
  .win .white (.node 5 20 none .knight (.knight 20) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f810fff0fff0fff0fff0fff0fff0fff0fff003100300fff0fff003000310004003110000f7d0f7d0f7d 3,
  .win .black (.node 40 48 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f39001400401f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb1f950c001fbf1fbf1fbf1fbf1fbf1f971fbb0c011fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 56,
  .lost .black (.line 0) []
    0x1f0d1f0d0c0000401f3d1f3d1f3d1f3d1fbb1f951f8f0a011fbb1fbf1fbf1fbf1f971fbb1f8f0a010a011fbf1fbf1fbf1fbf1fbf0a001fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .white (.node 8 11 none (.line 0) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0fff05ff0eff0fff0eff05ff0fff0fff0fff0eff057f03fe057f0eff0fff0fff0fff0fff00300f810001000100200f7d0f7d0e7d057d1000057d0e7d0f7d 3,
  .win .white (.node 41 25 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff00200eff0fff0fff0fff0fff0eff057e0001057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff03ff00280fff0fff0fff0fff05ff0eff03ff0eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 24,
  .win .white (.node 60 61 none (.line 0) (.line 1) [])
    0x0f7d10000f010020037d037d037d037d0e8005ff03ff00290eff0fff0fff0fff05ff0eff03ff0eff00280fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 62,
  .win .white (.node 58 40 none (.line 7) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d00200e7d037d0fff0fff0fff0fff0fff0eff000103ff0fff0fff0fff0fff0fff003110000f810fff0fff0fff0fff0fff0031002903ff0fff0fff0fff0fff0fff00200eff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 41,
  .win .black (.node 51 54 none (.line 0) (.line 3) [])
    0x1f1500401f151f391f3d1f3d1f3d1f3d1f8f003f0001000108000c001fbf1fbf1f951f8e1f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf0a001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a011fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a011fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a011fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a011f8f1fbf1fbf1fbf1fbf1fbf1f8e1f8f08001f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .white (.node 13 22 none (.line 4) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff000405ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f8103ff03fe0fff0fff0fff0fff05ff03ff00200eff0fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 23,
  .lost .black (.line 5) []
    0x1f3d1f3d0c000c010c010c010c0100401fbf1fbf1fbf1fbf1fbf0c0008011fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 26 8 none (.line 7) (.line 6) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d037d0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff00200eff03ff0fff0fff0fff0fff0fff0eff000103ff0fff0fff0fff0fff0020003100310f810f7d0f7d0f7d0f7d0f7d0e7d1000037d 1,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff057f10000f7d0f7d0f7d0f7d0f7d003000310020 8,
  .win .black (.node 50 54 none (.line 0) (.line 3) [])
    0x1f1500401f151f391f3d1f3d1f3d1f3d1f8f003f00010001000108000c001fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .win .white (.node 49 57 none (.line 2) (.line 0) [])
    0x037d037d037d037d037d037d0f0110000fff0fff0fff0fff0eff0028003005ff0fff0fff0fff0fff0fff0eff00020eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .white (.node 9 1 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0eff00310eff0fff0fff0fff0fff0eff00300030057f037d037d037d037d037d037d0f011000 0,
  .win .white (.node 60 46 none (.line 5) (.line 1) [])
    0x0e7d037d0e7d00200f7d0f7d0f7d0f7d057f03ff00010eff0fff0fff0fff0fff10000f8100310031003100300fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0f7d037d0f7d0f7d0f7d0f7d057d0f7d 47,
  .win .white (.node 45 9 none (.line 7) (.line 0) [])
    0x057d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff00200fff0fff0fff03ff0fff0fff0fff0fff00010fff0fff03ff0fff0fff0fff0fff0fff00010eff03ff0eff0fff0fff0fff0fff0eff000103ff057f03ff03ff03ff03ff03ff03ff0f8110000f7d0f7d0f7d0f7d0e7d057d037d0028 8,
  .win .black (.node 9 1 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbb1fbf1fbf0c000c010c011f970c001f971f3d1f3d1f3d1f3d1f3d0040003d1f0d 2,
  .win .black (.node 51 54 none (.line 0) (.line 1) [])
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d0040003f0001000108001f8f1f8f1f8f1f951f8f0a011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .black (.node 27 48 none (.line 6) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3908001f0d1f8f1f8f1f8f1f8f1f8f1f8f0c01003f1fbf1fbf1fbf1fbf1fbf1fbb000100401fbf1fbf1fbf1fbf1fbf00011fbb1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 40,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d00400c001fbf1fbf0c000c010c011fbb0a011f8f1fbf1fbf1fbf1fbf1fbf0a001fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 57,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf00800a001fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a011f8f1f3d1f3d1f3d1f3d1f3d1f3d00400c00 1,
  .win .white (.node 38 54 none (.line 2) (.line 3) [])
    0x057d1000057d0e7d0f7d0f7d0f7d0f7d03ff0f8103fe0fff0fff0fff0fff0fff05ff000100290eff0fff0fff0fff0fff0eff00200eff00290fff0fff0fff0fff0fff03ff0fff0fff00280fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .black (.node 41 57 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f0c1f0d003d00401fbf1fbf1fbf1fbf1fbb0a0100011f951fbf1fbf1fbf1fbf0a011fbb08001fbb1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .white (.node 61 54 none (.line 5) (.line 1) [])
    0x057d037d00200e7d0f7d0f7d0f7d0f7d10000f8103ff03ff03ff03ff03ff03ff000203ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05fe0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .black (.node 36 9 none (.line 7) (.line 0) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb00011f8e1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401f3d1f3d1f3d1f3d1f391f150c001f15 8,
  .win .white (.node 54 62 none (.line 2) (.line 0) [])
    0x037d0f01003110000f7d0f7d0f7d0f7d04ff002001ff04ff003100300fff0fff04ff02ff02ff04ff05ff0fff0fff0fff0fff03ff03ff0fff05ff05ff0fff0fff0fff03ff03ff0fff0fff05ff05ff0fff0fff03ff03ff0fff0fff0fff05ff05ff0fff03ff03ff0fff0fff0fff0fff05ff0f7d037d037d0f7d0f7d0f7d0f7d0f7d 60,
  .win .white (.node 11 14 none (.line 0) (.line 2) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff057f03ff00280eff0fff0fff0fff0fff03ff0f8100010001002003ff03fe0fff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .lost .white (.line 1) []
    0x0f7d037d0f7d0f7d057d0f7d0f7d0f7d000403ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff1000002003ff03ff03ff03fe0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0f7d037d0f7d0f7d0f7d057d0f7d0f7d 39,
  .win .black (.node 43 15 none (.line 5) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d0a001f3d1f8f1fbf1fbf1fbf1fbf0a011fbf1fbf1f8f1fbf1fbf1fbf08001fbf1fbf1fbf1f8f1fbf1fbf00011fbf1fbf1fbf1fbf1f8f1fbb00011fbf1fbf1fbf1fbf1fbf1f8f00011fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .win .black (.node 59 57 none (.line 1) (.line 4) [])
    0x1f0d1f0d1f0d1f0d08000001003d1f0d1fbf1fbf1fbf1fbf1fbb0a001f8f00401fbf1fbf1fbf1fbf1fbf1fbb1f8f003a1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 48,
  .win .black (.node 29 38 none (.line 4) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf00801f8f1f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8e08001fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 39,
  .win .white (.node 11 13 none (.line 0) (.line 6) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff05ff0eff0fff0eff05ff0fff0fff0fff0eff057f0020057f0eff0fff0fff0fff03ff00210f810001002003ff03ff03ff0e7d1000037d057d0e7d0f7d0f7d0f7d 6,
  .win .white (.node 50 59 none (.line 4) (.line 1) [])
    0x0f7d0f7d0f7d10000f01037d037d037d0fff0fff0eff002903ff00200eff0fff0fff0fff00200eff03ff0eff05fe0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 60,
  .win .black (.node 38 14 none (.line 3) (.line 2) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf08001fbf1fbf1f971fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbf1f9700011f971fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f1500401f1501001f3d1f3d1f3d1f3d 6,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f391f0d1fbf1fbf1fbf1fbf1fbf1fbb0a001f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8e08001fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f97003a1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d 32,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbb0a001f8f1f971fbb1fbf1f3d0a001f3d004008001f0d1f0d1f0d 4,
  .win .white (.node 16 8 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0eff00310fff0fff0fff0fff0fff0eff057e002003ff03ff03ff03ff03ff03ff03ff0f810f7d0f7d0f7d0f7d0f7d0e7d057d1000 0,
  .lost .white (.line 0) [(82, (.node 4 1 none (.line 1) (.line 0) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0eff0fff0fff0fff0fff0eff057f0030057f037d037d037d00300001000100301000 0,
  .win .black (.node 22 14 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1f970c001f971fbb1fbf1fbf1fbf1fbf0040003f01001fbf1fbf1fbf1fbf1fbf1f151f0d1f151f391f3d1f3d1f3d1f3d 15,
  .win .black (.node 42 49 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f391f1500401f151f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf010008001f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .lost .white (.line 0) [(3128, (.node 58 56 none (.line 1) (.line 2) []))]
    0x037d037d037d037d037d0030000110000fff0fff0fff0fff0fff0eff00290fff0fff0fff0fff0fff0fff00290e800fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 2 9 none (.line 6) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf0a011fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0a011f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1f3d1f3d1f3d1f3d1f3908001f0d0040 0,
  .win .black (.node 42 58 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d0040003d1f0d1f0d1fbf1fbf1fbf003a1f9500011f951fbb1fbf1fbf1fbf1f971fbb08001fbb1f971fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d037d0fff0fff0fff0fff0fff0fff03fe00300fff0fff0fff0fff0fff0eff002910000fff0fff0fff0fff0fff00290e800fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .white (.node 54 62 none (.line 2) (.line 1) [])
    0x10000f010f7d0f7d0f7d0f7d0f7d0f7d0fff00300fff0fff0fff0fff0fff0fff0fff002000290fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 33 17 none (.line 3) (.line 4) [])
    0x0f7d057d0f7d0f7d0f7d0f7d037d0f7d0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff00200eff0fff0fff0fff0fff0eff057f0001057f0fff0fff0fff0fff0fff00200f8103ff0fff0fff0fff0fff0eff05ff002110000f7d0f7d0f7d0f7d057d0e7d037d0e7d 8,
  .lost .white (.line 1) []
    0x057d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0e80057f03ff057f0fff0fff0fff0fff0fff1000002003ff0f7d0f7d0f7d0f7d0e7d00310030057d 10,
  .win .black (.node 49 48 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f110c001f0d1f8f1f8f1f8f1f8f1f8f1f8b0c00003f1fbf1fbf1fbf1f8e1f8f1f8b0c010c011fbf1fbf1fbf1fbf1fbf1f930c0100401fbf1fbf1fbf1fbf1f971f971fbb1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1f3d1f151f151f3d1f3d1f3d1f3d1f3d 32,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a011fbb1f8f1fbb1f971fbf1fbf0c001fbb0a011f8f1f971fbb1f3d1f3d1f3d1f3d00400c001f0d1f0d 3,
  .win .white (.node 36 9 none (.line 7) (.line 4) [])
    0x057d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff00200fff0fff03ff0fff0fff0fff0fff0fff00010eff03ff0eff0fff0fff0fff0fff0eff000103ff057f0fff0fff0fff0030003100310f8103ff0f7d0f7d0f7d0f7d0e7d057d037d1000 0,
  .win .white (.node 12 30 none (.line 4) (.line 6) [])
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff03ff0f8100200fff0fff0fff0fff0fff1000002100010eff0fff0fff0fff0fff0eff03ff0eff00200fff0fff0fff0fff0f7d037d0f7d0f7d057d0f7d0f7d0f7d 23,
  .win .black (.node 41 57 none (.line 2) (.line 0) [])
    0x1f0d1f0d1f0d1f0d1f0d1f0d003d00401fbf1fbf1fbf1fbf1fbb1f95000100141fbf1fbf1fbf1fbf1f971fbb0c001fbb1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .black (.node 21 49 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f391f1500401f151f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb00011f8f0a001fbf1fbf1fbf1fbf00011fbb1f8f1fbb1fbf1fbf1fbf00011fbf1fbf1f8f1fbf1fbf1fbf08001fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 57,
  .win .white (.node 13 9 none (.line 1) (.line 2) [])
    0x057d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff002803ff03ff00200001000100010f8103ff0f7d0f7d0f7d0f7d0e7d057d1000057d 1,
  .win .black (.node 24 8 none (.line 3) (.line 2) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1f971fbb08001fbf1fbf1fbf1fbf1fbf1fbb1f9700011fbf1fbf1fbf1fbf1fbf1f8e1f8f003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .black (.node 58 59 none (.line 0) (.line 6) [])
    0x1f3d08000c010c01003d08001f0d1f0d1fbf1fbf0a0100400c011f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 52,
  .win .white (.node 54 55 none (.line 0) (.line 3) [])
    0x10000f7d0f7d0f7d0f7d0f7d0f7d0f7d0f8100300fff0fff0fff0fff0fff0fff0fff002000290fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 57 25 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f151f3d1f3d1f3d08001f3d1fbf1fbf1fbf1f971fbf1fbf00011fbf1fbf1fbf1fbf1fbf1f971fbb00011fbb1fbf1fbf1fbf1fbf1fbb1f9700011f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f951f8f0a001fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d 24,
  .win .white (.node 24 56 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d10000f010fff0fff0fff0fff0fff0e80002900010fff0fff0fff0fff0fff00280eff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 57,
  .win .white (.node 1 17 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff00290fff0fff03ff0fff0fff0fff0fff0fff00290eff03ff0eff0fff0fff0fff0fff0eff002903ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff000105ff0f7d0f7d0f7d0f7d057d0e7d00200e7d 16,
  .lost .white (.line 2) [(64, (.node 8 0 none (.line 3) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff00280eff03ff0fff0fff0fff003000310031002100300f7d0f7d0f7d0f7d0f7d0f7d0f7d1000 0,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d057d0e7d037d0fff0fff0fff0fff0fff0eff057f03ff0fff0fff0fff03fe03ff03ff03ff00200fff0fff0fff0fff0fff0eff002810000fff0fff0fff0fff0fff0fff0e800fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 32,
  .win .black (.node 41 50 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f391f1500401f151f391f8f1f8f1f8f1f8f1f8f003f1f8f1f8f1fbf1fbf1fbf1fbb1f951f8f08001fbb1fbf1fbf1fbf1f961fbb1f8f01001f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 58,
  .win .black (.node 40 34 none .knight (.knight 34) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf003f003e0c011fbf1fbf1fbf1fbf1fbf1fbf003e00401fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 24,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf004000160a011fbf1fbf1fbf1fbf1fbf0c000c010c0108001fbf1fbf1fbf1fbf1f0d1f151f391f3d1f3d1f3d1f3d1f3d 23,
  .lost .black (.line 2) []
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbb0a001fbf1fbf1fbf1fbf1fbf1f8f0a011fbb1fbf1fbf1fbf1fbf1fbf0c001f8f1f8f01001fbf1fbf1fbf1fbf00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 18 23 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff00200fff0fff0fff0fff0fff100000290eff0fff0fff0fff0fff0fff0f810001000100010001003003ff03ff03ff05ff0eff0fff0fff0fff0fff0fff037d0e7d057d0f7d0f7d0f7d0f7d0f7d 31,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0eff002803ff0fff0fff0fff0fff00280fff100000200fff0fff0fff0fff0fff0eff05ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0f7d0f7d0f7d057d0f7d0f7d0f7d037d 33,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d00400c010c001f0d1fbf0c000c010c010c011f841f851f911fbf1fbf1fbf1f971fbb1fbb1f8b1f931fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 59,
  .lost .black (.line 0) []
    0x1f391f0d1f3908001f3d1f3d1f3d1f3d1f971f8f0a010c011fbf1fbf1fbf1fbf1f8f080000400c011fbf1fbf1fbf1fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d 45,
  .win .white (.node 61 46 none .knight (.knight 46) [])
    0x10000031000400300f7d0f7d0f7d0f7d0fff0031003100300fff0fff0fff0fff0fff0f810fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 33 32 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d037d0fff0fff0fff0fff05ff0fff0eff03ff0fff0fff0fff0fff0fff04ff003003ff0fff0fff0fff0fff0fff02fe00300f8103ff03ff03ff03ff03ff02ff003100310fff0fff0fff0fff0fff04ff003110000fff0fff0fff0fff05ff05ff0eff0fff0f7d0f7d0f7d057d057d0f7d0f7d0f7d 16,
  .lost .black (.line 0) []
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1f8e1f8f1fbf1f971f971fbf1fbf1f931f8b1f8b1f931f971fbf1fbf1fbf0c000c010c010c011fbb1fbf1fbf1fbf1f0d0c000c0100401f3d1f3d1f3d1f3d 4,
  .lost .black (.line 2) [(391, (.node 15 7 none (.line 3) (.line 0) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1f8e0a000a011fbf1fbf1fbf1fbf1fbf0c000a011fbb1fbf1fbf1fbf1fbf1fbf00401f3d1f3d1f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 33 32 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d00280fff0fff0fff0fff0fff00280eff0fff0fff0fff0fff0fff0fff0eff0029100003ff03ff03ff03ff03ff03ff00300f810fff0fff0fff0fff0fff0eff05ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0f7d0f7d0f7d057d0f7d0f7d0f7d037d 40,
  .win .white (.node 17 24 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280e800fff0fff0fff0fff0fff0fff0eff0029100003ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff002003ff0fff0fff0fff0fff0fff05ff0eff03ff0f7d0f7d0f7d0f7d057d0f7d0f7d037d 32,
  .lost .white (.line 2) []
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d037d0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0eff057f03ff0fff0fff0fff0fff0fff0020003100300fff0fff0fff0fff0fff0eff05ff10000f7d0f7d0f7d0f7d0f7d057d0e000f7d 8,
  .win .black (.node 46 53 none (.line 6) (.line 3) [])
    0x1f391f1500401f151f391f3d1f3d1f3d1f8f1f8f003f0c010c001fbf1fbf1fbf1fbb08001f8e1f951fbb1fbf1fbf1fbf1f971fbb1fbf1fbb1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 58 62 none (.line 0) (.line 6) [])
    0x1f0d003d00010001000108001f0d1f0d00400c011f951fbb1fbf1fbf1fbf1fbf1fbb0c001fbb1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .white (.node 51 54 none (.line 0) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f8100010001002003ff03ff03ff05ff003105fe0eff0fff0fff0fff0fff0eff00300eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 30 62 none (.line 2) (.line 1) [])
    0x10000f01037d037c0f7d0f7d0f7d0f7d05ff000100280eff0fff0fff0fff0fff0eff00010eff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 46 53 none (.line 6) (.line 3) [])
    0x0e7d057d1000057d0e7d0f7d0f7d0f7d03ff03ff0f81003100310031003100300eff002003ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff00290eff03ff0eff05ff0fff0fff00300eff002903ff057f0eff0f7d0f7d0f7d0f7d10000030037d037d 3,
  .win .black (.node 26 25 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f970c001f971f8f1f8f1f8f1f8f1f8f0800003f00401fbf1fbf1fbf1fbf1fbb1f951f8e1f951fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 24,
  .win .white (.node 31 7 none (.line 3) (.line 0) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff00300fff0fff00280fff0fff0fff0fff00010eff00290fff0fff0fff0fff0fff000100290e800fff0fff0fff0fff0fff0f0110000f7d0f7d0f7d0f7d0f7d0f7d 6,
  .lost .white (.line 0) [(3947, (.node 62 61 none (.line 1) (.line 0) [])), (3947, (.node 62 61 none (.line 1) (.line 0) []))]
    0x037d00300031003110000f7d0f7d0f7d04ff00ff0030003100310eff0fff0fff04ff02ff0eff02ff0eff05ff0fff0fff0fff03ff0fff03fe0fff05ff05ff0fff0fff03ff0fff0fff0fff0fff05ff05ff0fff03ff0fff0fff0fff0fff0fff05ff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .win .black (.node 44 62 none (.line 4) (.line 1) [])
    0x0040003d1f0d1f0d1f0d1f0d1f0d1f0d1f951f8f000101001fbf1fbf1fbf1fbf1fbb1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .black (.knight 45) []
    0x1f3d00400c010c010c001f3d1f3d1f3d1fbf003e003e1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .white (.node 9 8 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0e800fff0fff0fff0fff0fff0fff0eff057e100003ff03ff03ff03ff03ff03ff00300f810f7d0f7d0f7d0f7d0f7d0004057d037d 16,
  .win .white (.node 14 6 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0eff00310eff05ff0fff0fff0fff0fff057f0030057f0eff0fff0fff0fff0fff10000f0100040f7d0f7d0f7d0f7d0f7d 7,
  .lost .white (.line 3) []
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0040047f100003ff03ff03ff03ff03ff02ff017f0031037d037d037d037d037d027d017d0030 16,
  .win .black (.node 58 56 none (.line 1) (.line 2) [])
    0x1f0d1f0d1f0d1f0d1f0d0c000001003d1fbf1fbf1fbf1fbf1fbf08000a0000401fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .white (.node 43 57 none (.line 6) (.line 0) [])
    0x037d037d037d037d037d037d0f0110000fff0fff0fff0fff0eff0001003105ff0fff0fff0fff0fff00200eff00310eff0fff0fff0fff05ff0fff0fff00300fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .white (.node 50 48 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d037d03ff03ff03ff03ff03ff003000010f810fff0fff0fff0fff0fff0eff002910000fff0fff0fff0fff0fff00280eff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .white (.node 13 14 none (.line 0) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff00300f8100300fff0fff0fff0fff0fff0f7d10000f000f7d0f7d0f7d0f7d0f7d 6,
  .lost .white (.knight 19) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0f800f800fff0fff0f7d0f7d00300031003110000f7d0f7d 2,
  .win .black (.node 51 54 none (.line 0) (.line 3) [])
    0x1f1500401f151f391f3d1f3d1f3d1f3d1f8f003f0001000108000c001fbf1fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8e1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .win .black (.node 58 49 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3908001f0d1f151fbf1fbf0c000c010c010c01003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f961fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 48,
  .win .black (.node 20 2 none (.line 7) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf08001fbf1fbf1fbf1fbf1fbf08000a010c011fbb1f971fbf1fbf1fbf1fbb00010c011f971fbb1f3d1f3d1f3d1f3d0040003d1f0d1f0d 3,
  .win .white (.node 53 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d100003ff03ff003000010001000100010f810fff0fff0fff0fff0fff000405ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0f7d057d0f7d0f7d0f7d0f7d0f7d037d 56,
  .win .white (.node 44 47 none (.line 0) (.line 2) [])
    0x037d0e7d057d0f7d0f7d0f7d0f7d0f7d03ff057f0eff0fff0fff0fff0fff0fff0f8100010001003003ff03ff03ff03ff100000290eff0fff0fff0fff0fff0fff0fff0e8000280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00280fff0fff05ff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0eff00281000057f0eff0fff0fff0fff037d037d0020037d037d037d037d037d 13,
  .win .white (.node 19 40 none (.line 6) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0e7d037d0fff0fff0fff0fff0fff0eff002003ff03ff03ff03ff03ff03ff03ff00310f810fff0fff0fff0fff0fff0eff000110000fff0fff0fff0fff0fff00010eff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d 32,
  .win .white (.node 9 8 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0e800fff0fff0fff0fff0fff0fff0eff057f100003ff03ff03ff03ff03ff03ff00300f810f7d0f7d0f7d0f7d0f7d0004057d037d 16,
  .win .black (.node 11 8 none (.line 1) (.line 2) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1f8e1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1fbf1fbf0c000c01080000010001003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .black (.node 60 53 none (.line 5) (.line 7) [])
    0x1f3900401f0d08001f391f3d1f3d1f3d1f8f0801003f1f8e1fbf1fbf1fbf1fbf1fbb1f9508001f951fbb1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .black (.node 12 15 none (.line 0) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f961fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf003f0001000108000c010c001fbf1fbf00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf1f971fbf1fbf1fbf1fbf0c011fbb1f971fbf1fbf1fbf1fbf1fbf0c011f97003a1fbf1fbf1fbf1fbf1fbf080000401f3d1f3d1f3d1f3d1f3d1f3d 6,
  .win .black (.node 0 8 none (.line 2) (.line 3) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f9700401f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1f3d1f3d1f3d1f3d1f3d01001f150c00 16,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d00400c001fbf1fbf1fbf1fbf1fbf1fbb0a011f8f1fbf1fbf1fbf1fbf1fbf08011fbb1f8f1fbf1fbf1fbf1fbf0a010c001fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 57,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d0a001f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf0a01003e1fbf1fbf1fbf1fbf1fbf1fbf0c0000401fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 40,
  .win .white (.node 43 52 none (.line 4) (.line 3) [])
    0x0f7d0004057d1000057d0e7d0f7d0f7d03ff03ff03ff0f8103ff03ff03fe0fff0fff0eff05ff03ff00200eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 60,
  .win .white (.node 20 2 none (.line 7) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00200fff0fff0fff0fff0fff0020002900310eff05ff0fff0fff0fff0eff00010031057f0eff0f7d0f7d0f7d0f7d10000f01037d037d 3,
  .win .black (.node 50 58 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d0040003d1f0d1f0d1fbf1fbf1fbf003a0a010c001f951fbb1fbf1fbf1fbf0a011fbb1f8e1fbb1f971fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .win .white (.node 51 54 none (.line 0) (.line 3) [])
    0x057d1000057d0e7d0f7d0f7d0f7d0f7d00300f8100010001002003ff03ff03ff05ff03ff05fe0eff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .white (.node 19 10 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff03fe0fff0fff0fff0fff00290fff0fff03ff0fff0fff0fff0fff0fff00290eff03ff0eff05ff0fff0fff0fff0eff002003ff057f0eff03ff03ff03ff03ff03ff0f8103ff03ff0f7d0f7d0f7d0e7d057d1000057d0e7d 2,
  .win .white (.node 9 13 none (.line 0) (.line 2) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff057f0eff0fff0fff0fff0fff00300f81000100010001002003ff0e7d057d1000057d0e7d0f7d0f7d0f7d 5,
  .win .black (.node 53 46 none (.line 5) (.line 1) [])
    0x01001f0d1f391f151f3d1f3d1f3d1f3d1f971f8f08001fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 47,
  .lost .black (.line 2) []
    0x08001f0d1f0d1f0d1f0d1f0d1f0d1f0d00400a001fbb01001fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .lost .white (.line 4) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff002800310031003100300f7d00300031003110000f7d0f7d0f7d 3,
  .win .white (.node 34 10 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0eff00280001057f0eff03ff03ff03ff03ff03ff0f8103ff03ff0f7d0f7d0f7d0e7d057d1000057d0e7d 2,
  .win .black (.node 28 14 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb08001fbf1fbf1fbf1fbf1f971f8e00011fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f1500401f1501001f3d1f3d1f3d1f3d 6,
  .win .black (.node 58 56 none (.line 1) (.line 2) [])
    0x1f0d1f0d1f0d1f0d1f0d08000001003d1fbf1fbf1fbf1fbf1fbf1fbb0a0000401fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0a001fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf0a0000401f971fbb1fbf1fbf1fbf1fbf1f0d08001f0d1f0d1f0d1f0d1f0d1f0d 14,
  .win .white (.node 41 59 none (.line 4) (.line 2) [])
    0x0f7d0f7d0f7d00300f01037d037d037d0fff0fff0eff0031100000010eff0fff0fff0fff05ff0eff0fff0e8000200fff0fff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 51,
  .win .white (.node 55 47 none (.line 3) (.line 0) [])
    0x037d0e7d057d0f7d0f7d0f7d0f7d0f7d0030057f003100300fff0fff0fff0fff0f8110000fff0fff0fff0fff0fff0fff003000310eff0fff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d 46,
  .win .white (.node 58 62 none (.line 0) (.line 6) [])
    0x037d0f010001000100010020037d037d1000003105ff0eff0fff0fff0fff0fff0eff00300eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .white (.node 27 13 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff00200fff0fff0fff0eff057f03ff00010eff0fff0fff0fff03ff03ff0f81003100300fff0fff0fff0e7d057d1000057d0e7d0f7d0f7d0f7d 5,
  .win .white (.node 38 14 none (.line 3) (.line 2) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0eff00010eff00280fff0fff0fff0fff057f000100290eff0fff0fff0fff0fff03ff0f8103fe0fff0fff0fff0fff0fff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .win .black (.node 7 14 none (.line 6) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c001fbb1fbf1fbf1fbf1fbf1fbf1f970c010040003a1fbf1fbf1fbf1fbf1f8f003f0c011f8f1f8f1f8f1f8f1f8f08001f0d1f151f391f3d1f3d1f3d1f3d 21]

theorem lib14_ok : lib14.all Entry.ok = true := by decide +kernel

end Chess.Box
