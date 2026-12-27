import ChessSolve.BoxLost

set_option maxRecDepth 100000

namespace Chess.Box

def lib4 : List Entry := [
  .win .black (.node 14 6 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0a001fbf1fbf1f971fbf1fbf1fbf1fbb08000a011f971fbf1fbf1fbf1fbf1f970c001f971fbb1fbf1fbf1fbf1fbf1f0d003d00401f3d1f3d1f3d1f3d1f3d 5,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf00401f970a011fbf1fbf1fbf1fbf1fbf08001f8f1f8f0a001fbf1fbf1fbf1fbf0c001f951fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 39,
  .lost .black (.line 0) []
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbb1fbf1fbf1fbf1fbf1fbb1f970c011f971fbf1fbf1fbf1f8e1f8f1f8f080000401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8e1fbb1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 24,
  .win .white (.node 43 25 none (.line 7) (.line 0) [])
    0x0f7d0f7d057d0f7d0f7d0f7d037d0f7d0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff00200eff03ff0eff0fff0fff0fff0fff0eff000103ff057f0fff0fff0fff0fff0fff03fe0f8110000fff0fff0fff0fff000405ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 24,
  .win .white (.node 7 5 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff0fff0eff057f003110000e800fff0fff0fff002000010f010031037d037d037d037d 12,
  .win .black (.node 58 56 none (.line 1) (.line 2) [])
    0x1f0d1f0d1f0d1f0d1f0d08000001003d1f8f1f8f1f8f1f8f1f8f1f8b1f8500011fbf1fbf1fbf1fbf1fbf1f931f9300401fbf1fbf1fbf1fbf1f9708001fbb1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 40,
  .win .black (.node 6 15 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf003a1f971fbf1fbf1fbf1fbf1fbf00401f971fbb1fbf1fbf1fbf1fbf1fbf003f0c010c001fbf1fbf1fbf1fbf1fbf1f0d08001f391f3d1f3d1f3d1f3d1f3d 23,
  .win .white (.node 47 63 none (.line 2) (.line 0) [])
    0x0f0110000f7d0f7d0f7d0f7d0f7d0f7d000100290eff0fff0fff0fff0fff0fff00300eff00210fff0fff0fff0fff0fff03ff0fff003000280fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .white (.node 49 57 none (.line 2) (.line 0) [])
    0x037d037d037d037d037d037d0f0110000fff0fff0fff0fff0eff002900300fff0fff0fff0fff0fff00280eff03ff00310fff0fff0fff0fff0fff0fff03ff00300fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .black (.node 33 49 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f390a001f0d1f151fbf1fbf1fbf1fbf1f8e1f8f003f00401fbf1fbf1fbf1fbf1fbb1f9500011f951fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .black (.node 42 33 none (.line 7) (.line 4) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb08001f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb0a011f8f00401fbf1fbf1fbf1fbf08000c010c011fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 24,
  .lost .black (.line 0) []
    0x1f0d1f0d1f0d0c0000401f3d1f3d1f3d1fbf1fbb1f951f8f0a011fbb1fbf1fbf1fbf1f971fbb1f8f1fbb0a001fbf1fbf1f971fbf1fbf1f8f01001fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 59,
  .win .white (.node 29 61 none (.line 2) (.line 0) [])
    0x037d037d0f01003110000f7d0f7d0f7d0eff04ff000101ff0fff0eff0fff0fff05ff04ff000102ff00200fff0fff0fff05ff0fff000103ff0fff0fff0fff0fff0fff0fff003003ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff0fff0f7d0f7d037d037d0f7d0f7d0f7d0f7d 59,
  .win .white (.node 9 8 none (.line 1) (.line 2) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d037d0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff003003ff0fff0fff0fff0fff0fff0eff003103ff0fff0fff0fff0fff0030003100300f810f7d0f7d0f7d0f7d0f7d0e7d057d1000 0,
  .win .black (.node 14 22 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0040003f1fbf1fbf1fbf1fbf1fbf1fbf003e0c001fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d0a001f3d1f3d1f3d1f3d1f3d 23,
  .lost .black (.line 1) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f0a001fbf1f971fbf1fbf1fbf1f930a011f8b1f931fbf1fbf1fbf1fbf1f931f871f871f921fbb1fbf1fbf1fbf00400c0108001f0d1f0d1f0d1f0d1f0d 7,
  .win .black (.node 37 38 none (.line 0) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f08001f8f1f8f1f8f1f8f1f8f00401f8f0a011fbb1fbf1fbf1fbf1fbf1fbb0c010c0108001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 31,
  .lost .white (.line 2) [(2012, (.node 39 31 none (.line 3) (.line 2) [])), (2012, (.node 39 31 none (.line 3) (.line 2) []))]
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0eff05fe0fff0fff0fff0fff0fff03ff047f0eff0fff0fff0fff0fff0fff003000200eff0fff0fff0fff0fff0fff0031003102ff0fff03ff03ff03ff03ff1000003104ff0fff0fff0fff0fff0fff0fff0eff05ff05ff0fff0fff0fff0fff0f7d0f7d0f7d057d057d0f7d0f7d0f7d 23,
  .win .black (.node 54 55 none (.line 0) (.line 3) [])
    0x00401f151f391f3d1f3d1f3d1f3d1f3d003f0c001f8f1f8f1f8f1f8f1f8f1f8f0c010c011fbb1fbf1fbf1fbf1fbf1fbf0c000c001f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 63,
  .win .white (.node 33 17 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05fe0eff00200eff0fff0fff0fff0fff0eff057f0001057f0fff0fff0fff0fff0fff00300f8110000fff0fff0fff0fff0eff05ff03ff05ff0f7d0f7d0f7d0f7d057d0e7d037d0e7d 16,
  .lost .black (.line 7) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1f971fbf1f8f1fbf1fbf1f971fbf1f971fbf1fbb0c0108001f971fbf1f971fbf1fbf00400a011f871fbb1f971fbf1fbf1fbf1f8b0a011f8f1f871f8b1f8f1f8f1f8f1f051f0d0a001f091f0d1f0d1f0d1f0d 23,
  .win .white (.node 34 32 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0fff0fff0fff0fff0fff05ff0eff03fe0fff0fff0fff0fff0fff0eff057f03ff0fff0fff0fff0fff0020002000010f810fff0fff0fff0fff0fff002905ff10000fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff05ff0fff0fff0fff0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d 24,
  .lost .black (.line 7) []
    0x1f3d1f3d1f3d1f3d1f3d1f3900401f0d1fbf1fbf1fbf1fbf0a001f8f1f8f08001fbf1fbf1fbf1fbf1fbf1fbb0a001f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .win .white (.node 27 54 none (.line 4) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f8103ff03ff03ff03ff03ff03ff05ff003100010eff0fff0fff0fff0fff0eff00310eff00010fff0fff0fff0fff0fff00310fff0fff00200fff0fff0fff0fff00300fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 63,
  .lost .white (.line 1) [(3583, (.node 62 63 none (.line 0) (.line 2) []))]
    0x10000030037d037d037d037c0f7d0f7d0fff002900280fff0fff0fff0fff0fff0fff0eff00290fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 1) [(105, (.node 0 1 none (.line 0) (.line 1) [])), (105, (.node 0 1 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d05ff0fff0fff0fff0fff0fff03ff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff0fff0fff05ff04ff00fe02ff04ff0fff0fff0fff0eff00310031003100300f7d0f7d0f7d0f7d1000003100310030 3,
  .lost .white (.line 1) [(113, (.node 0 1 none (.line 0) (.line 1) [])), (113, (.node 0 1 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff0fff0fff05ff04ff00fe02ff04ff0fff0fff0fff0eff00310031003100300f7d0f7d0f7d0f7d1000003100310030 3,
  .win .white (.node 20 13 none (.line 5) (.line 2) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05fe0fff0fff00280eff03ff0eff05ff0fff0fff0fff0eff002903ff00200eff0fff0fff0fff03ff03ff0f8103fe0fff0fff0fff0fff0e7d057d1000057d0e7d0f7d0f7d0f7d 5,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff00280eff03ff0fff0fff0fff0fff0fff0eff002903ff03ff03ff03ff03ff03ff03ff03ff00300f7d0f7d0f7d0030003100310f7d1000 0,
  .win .black (.node 58 57 none (.line 1) (.line 4) [])
    0x1f3d1f3d1f3d0c000c010800003d1f0d1fbf1fbf1fbf1fbf1fbb1f950c0100401fbf1fbf1fbf1fbf1f971fbb1f8f003a1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 48,
  .lost .black (.line 0) [(83, (.node 2 1 none (.line 1) (.line 0) [])), (83, (.node 2 1 none (.line 1) (.line 0) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1f971f961fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8b1fbb1fbb1fbf1fbf1fbf1fbb1f931f870c001f931f0d1f0d1f0d1f0d1f0d08000c010040 0,
  .win .white (.node 54 51 none (.line 1) (.line 3) [])
    0x0f7d0f7d0e7d057d1000057d0e7d0f7d03ff0020000100010f8103ff03ff03ff0fff0fff0eff05ff03fe00290eff0fff0fff0fff05ff0eff0fff0eff00280fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .win .white (.node 48 57 none (.line 4) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d10000f01037d0fff0fff0fff0fff0e8005ff003100200fff0fff0fff0fff05ff0eff00310eff0fff0fff0fff05ff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .win .black (.node 46 47 none (.line 0) (.line 3) [])
    0x00401f111f111f3d1f3d1f3d1f3d1f3d0c010c011f8b1f8e1fbf1fbf1fbf1fbf003f0c001f8b1f8f1f8f1f8f1f8f1f8f1f8f0c001f931fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1f961fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 24 51 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f391f1500401f151f391f3d1f8f1f8f1f8f1f8f003f0c010c010c001fbf1fbf1fbb1f951f8f00011fbb1fbf1fbf1fbf1f971fbb1f8f1fbb00011fbf1fbf1f971fbf1fbf1f8f1fbf1fbf08001f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 59,
  .win .black (.node 1 3 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf003a1f971f8e0a001fbb1fbf1f3d1f3d1f3d0040003d000108001f0d 4,
  .win .black (.node 9 10 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb1f970c001f971fbb1fbf1fbf0a001fbf0040003f08001f8f1f3d1f3d1f3d1f391f151f0d1f151f39 11,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f01001f971fbf1fbf1fbf1fbb1f971f8f1f97003a1f0d1f0d1f0d1f0d1f0d080000401f3d 1,
  .win .black (.node 22 6 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf0c001f8f1fbf1fbf1fbf1fbf1fbf1fbf0c010c001fbb1fbf1fbf1fbf1fbf1fbf1fbf00010a001fbb1fbf1fbf1fbf1fbf0040003d1f0d1f0d1f0d1f0d1f0d1f0d 7,
  .win .white (.node 25 41 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d037d0e7d0fff0fff0fff0fff0eff002803ff057f0fff0fff0fff03fe03ff03ff0f8110000fff0fff0fff0fff0eff05fe000105ff0fff0fff0fff0fff0fff0eff00200eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 40,
  .win .white (.node 30 12 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff0fff0fff00200eff03fe0eff05ff0fff0fff0fff0eff000103ff057f0eff0fff0fff03ff03ff03ff0f8103fe0fff0fff0fff0f7d0e7d057d100000280e7d0f7d0f7d 4,
  .win .black (.node 50 57 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0c003d00401fbf1fbf1fbf1fbf1fbb08001f8f1f951fbf1fbf1fbf1fbf0a011fbb1f8f1fbb1fbf1fbf1fbf0a011fbf1fbf1f8f1fbf1fbf1fbf0a011fbf1fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1fbf1fbf1f8f1fbf0a001fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .white (.node 53 51 none (.line 1) (.line 3) [])
    0x0f7d0f7d0e7d05001000057d0e7d0f7d03ff03ff003000010f8100300fff0fff0fff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 59,
  .win .white (.node 49 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d10000fff0fff003000310031003100300f810fff0fff0fff0fff0fff0eff003003ff0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 56,
  .win .black (.node 61 60 none (.line 1) (.line 0) [])
    0x1f0d1f0d0800003d00401f3d1f3d1f3d1fbf1fbb0a001f8f1f951fbb0c001fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 59,
  .win .black (.node 10 3 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf003a1f971f8e08001fbb1fbf1f3d1f3d1f3d0040003d0c010c001f3d 4,
  .win .black (.node 2 3 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f01001f971fbf1fbf0c001fbb1f971f8f1f971fbb1fbf1f3d1f3d1f3d0040003d0c001f0d1f0d 4,
  .win .black (.node 57 41 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f151f3908001f391fbf1fbf1fbf1fbf1fbb1f9700011f971fbf1fbf1fbf1fbf1f8e1f8f003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f01001fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 40,
  .win .white (.node 40 56 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d10000f010fff0fff0fff0fff0fff0e80000200010fff0fff0fff0fff0fff0fff0eff00200fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 57,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d10000030037d037d037d0fff0fff0eff0fff003105ff0eff0fff0fff0fff0fff002000310eff05ff0fff0fff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .black (.node 55 63 none (.line 2) (.line 0) [])
    0x003d00401f3d1f3d1f3d1f3d1f3d1f3d0c000a011fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8f01001fbf0a001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .black (.node 26 25 none (.line 1) (.line 4) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf1fbf0c000800003f1f8f1fbf1fbf1fbf1fbf1fbb1f950c0100401fbf1fbf1fbf1fbf1f971fbb1f8f003a1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d 16,
  .win .black (.node 5 22 none .knight (.knight 22) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003f1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c010c010c001fbf1fbf1fbf1fbf00400c0101000c010c001f3d1f3d1f3d 7,
  .win .black (.node 37 61 none (.line 2) (.line 1) [])
    0x00400c01003d1f0d1f0d1f0d1f0d1f0d1f911f8500011f911fbb1fbf1fbf1fbf1f930a0000011f931f971fbf1fbf1fbf1fbf1fbf08001fbf1f971f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 40 56 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d00400c01003d1fbf1fbf1fbf0c000c010c011f8500011fbf1fbf1fbf1fbf1f971f931f8b0c001fbf1fbf1fbf1f971f961fbf1f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1f8f1f8f1fbf1f971fbf1fbf1fbf1fbf1f8f1f8f1f971fbf1fbf1fbf1fbf1fbf1f8f1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f0d 58,
  .lost .white (.line 1) []
    0x100000300f7d0f7d0f7d0f7d0f7d0f7d0f80002900280fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 22 6 none (.line 3) (.line 0) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1f971f971fbf1f8f1f8e1fbf1fbf1f971f971fbf1fbf1f8f1f8f1fbf1f971f971fbf1fbf1f930c001f8b1f931f971fbf1fbf1fbf0c0000010c010c011fbb1fbf1fbf1fbf1f0d003d0c0100401f3d1f3d1f3d1f3d 4,
  .lost .black (.knight 34) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d0c001f3d1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c0100401fbf1fbf1fbf1fbf1fbf01001fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 40,
  .win .white (.node 45 41 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d00280e7d037d0e7d0fff0fff0fff0fff0eff002903ff057f03ff03ff00200001000100010f8110000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0f7d057d0f7d0f7d0f7d0f7d037d0f7d 40,
  .lost .white (.line 5) []
    0x0f7d0f7d0f7d0f7d0f7d00400f7d10000fff0fff0fff0fff0fff0fff002800310fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05fe0fff002803ff0fff0fff0fff0fff0fff05ff0eff00290eff0fff0fff0fff0fff0eff057f03ff057f0f7d0f7d0f7d0f7d0f7d003000301000 0,
  .win .black (.node 8 16 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf0a001f9700401f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb0a0008001f3d1f3d1f3d1f3d1f3d1f3d1f391f0d 24,
  .win .white (.node 27 48 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d100003ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff000103fe0fff0fff0fff0fff0fff000100040fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .white (.node 29 57 none (.line 6) (.line 0) [])
    0x037d037d037d037d037d037d0f0110000fff0fff0fff0fff0eff000103ff05ff0fff0fff0fff0fff0001000403ff0eff0fff0fff0fff00010fff0fff03ff0fff0fff0fff00200fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 31 13 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0020000403fe0eff05ff0fff0fff0fff0eff000103ff057f0eff0fff0fff0fff03ff03ff0f8103ff03ff03ff03ff03ff0e7d057d1000057d0e7d0f7d0f7d0f7d 5,
  .win .white (.node 50 59 none (.line 4) (.line 1) [])
    0x0f7d0f7d0f7d10000f01037d037d037d0fff0fff0e80002903ff00200eff0fff0fff0fff00290eff03ff0eff05ff0fff0fff00280fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 60,
  .win .white (.node 4 22 none (.line 4) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0eff05fe0fff0fff0fff0fff057f03fe057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff002803ff00010eff0fff0fff0fff0fff0e7d037d0e7d00200f7d0f7d0f7d0f7d 23,
  .win .black (.node 14 6 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb08001fbb1f971fbf1fbf1fbf1fbf1f970c001f971fbb0c010c001fbf1fbf1f0d003d00401f3d1f3d1f3d1f3d1f3d 5,
  .lost .white (.line 1) []
    0x0f7d0f7d10000030037d037d037d037d0fff0e80058003ff00280eff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 61,
  .lost .white (.line 3) [(1026, (.node 8 16 none (.line 2) (.line 3) [])), (1026, (.node 8 16 none (.line 2) (.line 3) []))]
    0x0f7d0f7d057d057d0f7d0f7d0f7d0f7d0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0eff0fff0fff0fff0fff0fff0fff04ff003110000fff0fff0fff03fe03ff02ff003100310fff0fff0fff0fff0fff0eff0030003103ff03ff03ff03ff03ff02ff00ff00300f7d0f7d0f7d0f7d0f7d0e7d047d037d 32,
  .win .black (.node 50 48 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401fbf0c000c010c010c0108000001003f1fbf1fbf1fbf1fbf1fbf1fbb1f941f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .black (.node 22 6 none (.line 3) (.line 0) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbb0c001fbb0a000a011fbf1fbf1fbf1f9700010a011fbf1fbf1fbf1fbf1fbf1f0d003d00401f3d1f3d1f3d1f3d1f3d 5,
  .win .black (.node 12 10 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f01001f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1f8f1f8f1f8f08000001003f1f8f1f8f1f3d1f3d1f3d1f391f1500401f151f39 2,
  .lost .black (.line 2) []
    0x1f0d1f3d1f3d1f3d1f3d1f151f151f3d1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbb1f971f971fbf1fbf1fbf1fbf1f8f1f931f931fbf1fbf1fbf1fbf1fbf08001f871f8b1f8f1f8f1f8f1f8f1f8f0c011f8500801fbf1fbf1fbf1fbf1fbf00401f111f111f3d1f3d1f3d1f3d1f3d 7,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1fbf1fbf1fbf1fbf1fbf0c000c0108001fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0a001f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 24,
  .win .white (.node 13 31 none (.line 4) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff00200fff0fff0fff0fff0fff100000290eff0fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03fe0fff0fff03ff00010eff0fff0fff0fff0fff0fff03ff0eff00200fff0fff0fff0fff0fff037d0f7d0f7d057d0f7d0f7d0f7d0f7d 39,
  .win .black (.node 21 22 none (.line 0) (.line 7) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c010c0108001fbf1fbf1fbf1fbf00401f8f0a011fbb1fbf1fbf1fbf1fbf1f8f003f08001f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1f391f0d1f391f151f3d1f3d1f3d1f3d 31,
  .win .white (.node 27 54 none (.line 4) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f8103ff03ff03ff03ff03ff03ff000203ff00010eff0fff0fff0fff0fff0eff03ff0eff00010fff0fff0fff0fff0fff03ff0fff0fff00200fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 63,
  .win .white (.node 52 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d100003ff03ff03ff00200001000100010f810fff0fff0fff0fff0fff0eff002903ff0fff0fff0fff0fff0fff00280eff03ff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0e7d057d037d057d03ff03ff03ff03ff03ff03ff002003ff0fff0fff0fff0fff0eff05ff100000280fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff05ff0fff0fff00280fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 41,
  .win .black (.node 54 55 none (.line 0) (.line 3) [])
    0x00401f151f391f3d1f3d1f3d1f3d1f3d003f0c000c010c010c010c001fbf1fbf1f8f0c001fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .black (.line 7) [(2007, (.node 14 30 none (.line 2) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f151f3d1f151fbf1fbf1fbf1fbf1f971fbf1f971fbf1fbb1fbf1fbb1f971fbf1f971fbf1fbf1f970c001f971fbb1f971fbf1fbf1fbf1fbb00011f8b1f871f8f1f8f1f8f1f8f004000011f951fbb1fbf1fbf1fbf1fbf1f8b08001f8b1f871f8f1f8f1f8f1f8f1f151f0d1f151f391f151f3d1f3d1f3d 23,
  .win .white (.node 49 14 none (.line 5) (.line 2) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d057d0fff03ff0fff0fff0fff0fff00200fff0fff03ff0fff0fff0fff00010fff0fff0fff03ff0fff0fff00010fff0fff0fff0eff03ff0eff00010fff0fff0fff0fff057f03ff00010eff0fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff057d100000280e7d0f7d0f7d0f7d0f7d 6,
  .win .white (.node 30 12 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff0fff0fff00200eff03ff0eff05ff0fff0fff0fff0eff000103ff057f0eff0fff0fff03ff03ff03ff0f8103fe0fff0fff0fff0f7d0e7d057d1000057d00040f7d0f7d 4,
  .win .white (.node 44 41 none (.line 1) (.line 4) [])
    0x0f7d0f7d0f7d0f7d057d0e7d037d0e7d0fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff0020000100010f8103ff0fff0fff0fff0fff0eff05fe003110000fff0fff0fff0fff0fff0eff00300eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 32,
  .win .black (.node 12 15 none (.line 0) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f961fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf003f0001000108001f8f1f8f1f8f1f8f00401f1501001f3d1f3d1f3d1f3d1f3d 7,
  .win .black (.node 44 50 none .knight (.knight 50) [])
    0x1f3d1f3d1f3d1f391f151f0d1f1500401fbf1fbf1f8e1f8f1f8f003f0c011f8f1fbf1fbf1fbf01001f951f8f08001fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 56,
  .win .black (.node 22 6 none (.line 3) (.line 0) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c001fbb1fbf1fbf1fbf1fbf1fbf1f9700010a000c010c010c001fbf1fbf1f0d003d00401f3d1f3d1f3d1f3d1f3d 5,
  .win .white (.node 59 63 none (.line 0) (.line 2) [])
    0x0f01000100010001002000300f7d0f7d100005ff0eff0fff0fff0fff0fff0fff0fff0e8005ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 55,
  .win .black (.node 12 10 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f9701001f8f1f8f1f8f08000001003f1f8f1f8f1f3d1f3d1f3d1f391f1500401f151f39 2,
  .win .black (.node 35 8 none (.line 7) (.line 3) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbb1fbf1fbf1fbf1fbf1fbf1fbf0a01000100401fbf1fbf1fbf1fbf08000c010c01003f1f3d1f3d1f3d1f3d1f3d1f391f151f0d 16,
  .win .black (.node 18 2 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1f961fbb0c001fbb08001fbf1fbf1fbf1fbb1f9700010a011fbb1f0d1f0d1f0d1f0d1f0d003d00401f3d 1,
  .win .white (.node 25 10 none .knight (.knight 10) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff00040fff0fff0fff0fff0eff057f03ff00200eff0fff0fff03fe03ff03ff0f81003103ff0f7d0f7d0f7d0e7d057d037d057d1000 0,
  .lost .black (.line 2) [(391, (.node 21 7 none (.line 5) (.line 0) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf0a001f971fbf1fbf1fbf1fbf1fbf0a0108001fbf1fbf1fbf1fbf1fbf0c0000011fbb1fbf1fbf1fbf1fbf1fbf00401f3d1f3d1f3d1f3d1f3d1f3d1f3d 7,
  .lost .black (.line 4) []
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbb0a001fbf1fbf1fbf1fbf1fbf1f8f0a011fbb1fbf1fbf1fbf1fbf1fbf08000c011f8f1f8f1f8f1f8f1f8f1f8f1f0d004000381f3d1f3d1f3d1f3d1f3d 6,
  .lost .black (.line 2) [(64, (.node 18 0 none (.line 7) (.line 1) []))]
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f970a001fbf1fbf1fbf1fbf1fbf1fbf1fbf08000a011fbf1fbf1fbf1fbf1fbf1fbf1fbb00010c001f3d1f3d1f3d1f3d1f3d1f3d1f3d0040 0,
  .lost .white (.line 3) [(3964, (.node 42 60 none (.line 4) (.line 1) [])), (3836, (.node 52 60 none (.line 2) (.line 0) []))]
    0x0f7d0f7d0f7d1000037d037d037d037d0fff0eff05ff003000010eff0fff0fff0fff05ff00280fff0eff00200fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .black (.node 51 55 none (.line 0) (.line 3) [])
    0x00401f151f391f3d1f3d1f3d1f3d1f3d003f0001000100010c001f8f1f8f1f8f1f8f1f9501001fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f961fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 18 11 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0eff004003ff00200eff0fff03ff03ff03ff03ff0f8103ff03ff03ff0f7d0f7d0e7d057d1000057d0e7d0f7d 3,
  .win .black (.node 61 46 none .knight (.knight 46) [])
    0x00401f0d01001f3d1f3d1f3d1f3d1f3d1f970c0108001fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 63,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d1fbb1f8e1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf004008001f8f1f8f1f8f1f8f1f8f1f8f1f950c011f951fbb1fbf1fbf1fbf1fbf1fbb0c011fbb1f971fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1f971fbf1fbf1fbf1f3d0c001f3d1f3d1f3d1f151f3d1f3d 39,
  .win .white (.node 52 54 none (.line 0) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f810001002003ff03ff03ff03ff05ff004005ff0eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 63,
  .lost .black (.line 1) []
    0x1f3d1f3d00400c001f0d1f0d1f0d1f0d1fbf1fbb1f950c011f951fbb1fbf1fbf1fbf1f970a0008001fbb1f971fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .white (.node 9 2 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff000405ff0fff0fff0fff0e80057f03ff00200eff0f7d0f7d0f7d0f7d10000f01037d037d 3,
  .win .black (.node 22 23 none (.line 0) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f151f151f3d1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbb1f971f971fbf1fbf1fbf1fbf1f8f1f931f931fbf1fbf1fbf1fbf1fbf003f0c001f8b1f8f1f8f1f8f1f8e1fbf0c011f8508001fbf1fbf1fbf1fbf1fbf00401f111f111f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 48 42 none .knight (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d047d047d10000fff0fff0fff0fff0fff02fe017f00040fff0fff0fff0fff0fff0f8101ff00200fff0fff0fff0fff0fff04ff04ff03ff0fff0fff0fff0fff05ff05ff0eff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0f7d057d057d0f7d0f7d0f7d0f7d037d 56,
  .win .white (.node 9 1 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff00290eff03ff0eff0fff0fff0fff0fff0eff00290030057f0f7d0f7d0f7d0f7d0f7d00040f011000 0,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d10000020037d0fff0fff0fff0fff0eff05ff03ff00280fff0fff0fff0fff00300eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .win .black (.node 49 40 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f391f0d1fbf1fbf1fbf1fbf1fbf1fbb08001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf01001f9500401fbf1fbf1fbf1fbf1fbf1f97003a1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d 32,
  .lost .white (.line 0) []
    0x037d003010000f7d0f7d0f7d0f7d0f7d05ff00310fff0eff0fff0fff0fff0fff0eff003100200fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .white (.node 37 10 none (.line 7) (.line 6) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff0fff00010eff0fff0eff05ff0fff0fff0fff0eff00010020057f0eff03ff03ff03ff03ff00210f8103ff03ff0f7d0f7d0f7d0e7d1000037d057d0e7d 3,
  .win .white (.node 26 17 none (.line 7) (.line 0) [])
    0x0f7d057d0f7d0f7d0f7d0f7d037d0f7d0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff002003ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff004003ff05ff0f7d0f7d0f7d0f7d0f7d0e7d037d0e7d 16,
  .lost .white (.line 1) [(202, (.node 2 3 none (.line 0) (.line 1) [])), (20682, (.node 2 3 none (.line 0) (.line 1) [])), (16586, (.node 2 3 none (.line 0) (.line 1) [])), (12490, (.node 2 3 none (.line 0) (.line 1) [])), (8394, (.node 2 3 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d037d037d0f7d0f7d0fff0fff0fff0fff03ff03ff0fff0fff05ff0fff0fff0fff03ff03ff0fff0fff0fff05ff0fff0fff03ff03ff0fff0fff0fff0fff05ff0fff03ff03ff0fff05ff0fff0fff002004ff02ff02ff04ff05ff0fff0fff0eff0029017f03ff047f0eff0f7d0f7d0f7d100000310020037d037d 4,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a011fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb08010c010c001fbb1fbf1fbf1f3d1f3d00400c001f0d1f0d1f0d1f0d 5,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f9601001fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971f8e1fbf1fbf1fbf1fbf1fbf1f8e1f8f08001f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .white (.node 36 33 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d057d0f7d0f7d037d0f7d0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f0030003100310020000100010f8110000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 32,
  .win .white (.node 29 2 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d05ff0fff0fff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff0fff0fff002005ff0fff03ff0fff0fff0fff0fff0fff000104ff02ff002804ff0fff0fff0fff0eff0001017f017f047f037d037d037d037d037d0f0100311000 0,
  .lost .white (.line 1) [(216, (.node 2 3 none (.line 0) (.line 1) [])), (216, (.node 2 3 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d037d037d0f7d0f7d0fff0fff0fff0fff03ff03ff0fff0fff05ff0fff0fff0fff03ff03ff0fff0fff0fff05ff0fff0fff03ff03ff0fff0fff0fff0fff05ff0fff03ff03ff0fff0fff0fff0fff002004ff02ff02ff04ff05ff0fff0fff0eff0029017f017f047f0eff0f7d0f7d0f7d100000310020037d037d 4,
  .lost .white (.line 1) [(235, (.node 2 3 none (.line 0) (.line 1) [])), (235, (.node 2 3 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d037d037d0f7d0f7d0fff0fff0fff0fff03ff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff03ff03ff0fff0fff0fff0fff05ff0fff03ff03ff0fff05ff0fff0fff002004ff02ff02ff04ff05ff0fff0fff0eff0029017f017f047f0eff0f7d0f7d0f7d100000310020037d037d 4,
  .win .black (.node 57 62 none (.line 0) (.line 1) [])
    0x0040003d00010001000100010c001f0d1f950c0108001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 57 22 none (.line 5) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d08001f3d1fbf1f8f1fbf1fbf1fbf00011fbf1fbf1fbf1f8f1fbf1fbf00011fbf1fbf1fbf1fbb1f8f1fbb00011fbf1fbf1fbf1fbf1f971f8f00011fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f0a001fbb1fbf1fbf1fbf1fbf1f391f0d1f391f3d1f3d1f3d1f3d1f3d 23,
  .win .black (.node 10 17 none (.line 6) (.line 0) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1f971fbb0c011fbb1fbf1fbf1fbf1fbf1fbb1f970c011f971fbf1fbf1f8e1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb08001f8f1f951f3d1f3d1f3d1f3d1f151f391f0d1f39 16,
  .lost .black (.line 5) []
    0x1f3d1f3d1f3d1f3d1f391f151f0d00401f8f1f8f1f8f1f8f1f8f1f8f08001f8f1fbf1fbf1fbf1fbf1fbb1f9410001f951fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .lost .white (.line 1) [(227, (.node 2 3 none (.line 0) (.line 1) [])), (227, (.node 2 3 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d037d037d0f7d0f7d0fff0fff0fff0fff03ff03ff0fff0fff05ff0fff0fff0fff03ff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff03ff03ff0fff05ff0fff0fff002004ff02ff02ff04ff05ff0fff0fff0eff0029017f017f047f0eff0f7d0f7d0f7d100000310020037d037d 4,
  .win .black (.node 13 5 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1f8f1fbf1fbf1fbf1fbf1f971fbf1f8f1f8f1fbf1fbf1fbf1f971f971fbf1f8f1f8f1fbf1fbf1f971f971fbf1fbf1f8f1f8f1fbf1f971f971fbf1fbf10001f8b1f8b1f931f971fbf1fbf1fbf1f931f870c001f931fbb1fbf1fbf1fbf00400c01003d1f0d1f0d1f0d1f0d1f0d 7,
  .win .black (.node 10 2 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f0d1f3d1f971fbf1fbf1fbf1fbf1f8f1f8f1fbf1f971f971fbf1fbf1fbf1f8f1f8f1fbf1fbf1f971f971fbf1fbf1f8f1f8f1fbf1fbf1fbf1f971f971fbf1f8f1f8f1fbf1fbf1fbf1fbf1f971f931f8b1f8b10001fbf1fbf1fbf1fbb1f930c001f871f931f0d1f0d1f0d1f0d1f0d003d0c010040 0,
  .lost .black (.line 2) [(391, (.node 21 7 none (.line 5) (.line 0) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbb08001fbf1fbf1fbf1fbf1fbf0c0000010c010c001fbf1fbf1fbf1fbf00401f3d1f3d1f3d1f3d1f3d1f3d1f3d 7,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003a1fbf1fbf1fbf1fbf1fbf1fbf004000161fbb1fbf1fbf1fbf1fbf1fbf0c000c010c001fbf1fbf1fbf1fbf1fbf1f8f1f951fbb1fbf1fbf1fbf1fbf1fbf1f0d1f391f151f3d1f3d1f3d1f3d1f3d 31,
  .win .white (.node 42 49 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0e7d057d1000057d0fff0fff0fff0fff03fe03ff0f8103ff0fff0fff0fff0fff0eff002003ff05ff0fff0fff0fff0fff05ff0eff03fe00040fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .win .black (.node 33 49 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f390a001f0d1f151fbf1fbf1fbf1fbf1fbf1f8e003f00401fbf1fbf1fbf1fbf1fbb1f9500011f951fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8e1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .white (.node 4 22 none (.line 4) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff000403ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03fe0fff0fff0fff05ff03ff00010eff0fff0fff0fff0fff0e7d037d0e7d00200f7d0f7d0f7d0f7d 23,
  .lost .white (.line 0) []
    0x037d037d037d037d003010000f7d00280fff0fff0eff05ff03ff00290eff0fff0fff0fff05ff0eff03ff0eff00280fff0fff05ff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d00400c010c001f0d1f0d0c000c010c010c011f851f841f911fbb1fbf1fbf1f971f931f8b1fbb1fbb1f971fbf1f971f971fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 60,
  .win .black (.node 36 52 none (.line 2) (.line 3) [])
    0x1f3d1f391f1500401f1501001f3d1f3d1f8f1f8f1f8f003f1f8e1fbf1fbf1fbf1fbf1fbb1f9500011f951fbb1fbf1fbf1fbf1f971fbb08001fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 39 46 none (.line 6) (.line 3) [])
    0x00381f3d1f391f151f3d1f3d1f3d1f3d1f9700400c011fbb1fbf1fbf1fbf1fbf1f8f003f0c001fbf1fbf1fbf1fbf1fbf08001f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d 54,
  .win .black (.node 34 41 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f0d1f391fbf1fbf1fbf1fbf1fbb00801f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb08001f8e1f951fbf1fbf1fbf1fbf1f961fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 40,
  .lost .white (.line 2) []
    0x037d057d0e7d0f7d0f7d0f7d0f7d0f7d002003ff03ff03ff03ff03ff03ff03ff100005ff00040fff0fff0fff0fff0fff0fff0eff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .win .black (.node 27 9 none (.line 7) (.line 2) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf08001fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb00011f8f10001f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .lost .black (.line 1) [(4020, (.node 61 62 none (.line 0) (.line 1) []))]
    0x00400c010c001f0d1f0d1f0d1f0d1f0d1f910c011f841f941fbb1fbf1fbf1fbf1f9308001fbb1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 10 50 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0e7d057d1000057d0e7d03ff03ff03ff03ff03ff0f8103ff03ff0fff0fff0fff0eff05ff000100280eff0fff0fff0fff05ff0eff00010eff0fff0fff0fff05ff0fff0fff00010fff0fff0fff05ff0fff0fff0fff00010fff0fff05ff0fff0fff0fff0fff00200fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 58,
  .win .black (.node 50 48 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401f8f1f8f1f8f1f8f1f8f08000001003f1fbf1fbf1fbf1fbf1fbf1fbb1f9410001fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 41 57 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d10000f01037d0fff0fff0fff0fff0fff05ff000105ff0fff0fff0fff002805ff0eff00200eff0fff0fff0fff05ff0fff0fff00300fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .win .white (.node 51 59 none (.line 2) (.line 0) [])
    0x037d037d037d037d0f0110000f7d0f7d0fff0fff0eff0029003005ff003100300fff0fff00280eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 58,
  .win .white (.node 30 12 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff03fe0fff0fff05ff0fff0fff00200eff03ff0eff05ff0fff0fff0fff0eff000103ff057f0eff0fff0fff03ff03ff03ff0f8103fe0fff0fff0fff0f7d0e7d057d100000280e7d0f7d0f7d 4,
  .lost .white (.knight 34) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff10000fff0fff0fff0fff0fff0004003100310fff0fff0fff0fff0fff0fff003000310fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff00300fff00290fff0fff0fff0fff0fff0eff00290fff0fff0fff0fff0fff100000290eff0fff0fff0fff0fff0fff0030037d037d037d037d037d037d037d 15,
  .win .black (.node 12 15 none (.line 0) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f151f3d1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf003f000100010c000c001fbf1fbf1fbf004000141f391f3d1f3d1f3d1f3d1f3d 7,
  .lost .black (.line 3) []
    0x1f3d0c001f3d1f3d1f3d1f3d1f3d1f3d1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf00400a001fbb1fbf1fbf1fbf1fbf1fbf0c001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f1f951fbb1fbf1fbf1fbf1fbf1fbf1f0d1f391f151f3d1f3d1f3d1f3d1f3d 31,
  .win .white (.node 44 60 none (.line 2) (.line 1) [])
    0x0f7d0f7d10000f0100300f7d0f7d0f7d0030003105ff000105ff0eff0fff0fff0fff05ff0eff00300eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 61,
  .win .white (.node 40 49 none (.line 4) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0e7d057d1000057d03ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff05ff03ff00200fff0fff0fff0fff05ff000403fe0eff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .win .white (.node 52 49 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0e7d057d1000057d03ff03ff03ff0020000100010f8103ff0fff0fff0fff0fff0eff05fe003105ff0fff0fff0fff0fff0fff0eff00310eff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .lost .black (.line 3) [(3704, (.node 48 56 none (.line 2) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d00401fbf1fbf1fbf0c000c010c0108010c001fbf1fbf1fbf1fbf1fbf0a011fbb1f8f1fbf1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .black (.node 63 62 none (.line 1) (.line 0) [])
    0x0c00003d00401f3d1f3d1f3d1f3d1f3d1f950c0100141fbb1fbf1fbf1fbf1fbf1fbb0c010a011fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 53 61 none (.line 2) (.line 0) [])
    0x1f0d1f0d003d00401f3d1f3d1f3d1f3d1fbb1f950c001f95003a1fbf1fbf1fbf1f9701001f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011f961fbf1fbf1fbf1fbf1fbf00400c011f921fbf1fbf1fbf1fbf1fbf0c011f871f8b1f8f1f8f1f8f1f8f1f8f0c001f051f091f0d1f0d1f0d1f0d1f0d 23,
  .win .white (.node 59 58 none (.line 1) (.line 0) [])
    0x037d037d037d037d00200f0110000f7d0fff0fff0fff0eff05fe003105ff0e800fff0fff0fff0fff0eff00300eff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .win .white (.node 39 30 none (.line 7) (.line 0) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff002003ff00280eff0fff0fff0fff0fff03ff0f8110000fff00280fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0f7d037d0f7d0f7d057d0f7d0f7d0f7d 29,
  .win .black (.node 50 48 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401f8f1f8f1f8f1f8f1f8f08000001003f1fbf1fbf1fbf1fbf1fbf1fbb1f9510001fbf1fbf1fbf1fbf1fbf1f961fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 0 8 none (.line 2) (.line 7) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0e8003fe0fff0fff0fff0fff0fff0eff100000310fff0fff0fff0fff0fff003000310f810f7d0f7d0f7d0f7d0f7d0e7d057d0020 17,
  .win .black (.node 14 38 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf0a001f8e1f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbf1fbf08001fbf1fbf1f971fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d 39,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0e800fff0fff0fff0fff0fff0fff0eff050010000f7d0f7d0f7d0f7d0030003100310030 8,
  .win .black (.node 50 53 none (.line 0) (.line 7) [])
    0x1f3900401f0d1f151f391f3d1f3d1f3d1f8f0801003f0001000108001f8f1f8f1fbb1f9508001f951fbb1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .black (.node 51 49 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f391f1500401f151f8f1f8f1f8f1f8f08000001003f1f8f1fbf1fbf1fbf1fbf1fbb0a011f8e1f951fbf1fbf1fbf1fbf0a011fbb1fbf1fbb1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .win .black (.node 17 8 none (.line 7) (.line 2) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1f971fbb0c011fbf1fbf1fbf1fbf1fbf1fbb08000c011fbf1fbf1f8e1f8f1f8f1f8f1f8f003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .white (.node 18 54 none (.line 4) (.line 3) [])
    0x057d1000057d0e7d0f7d0f7d0f7d0f7d03ff0f8103ff03fe0fff0fff0fff0fff05ff03ff00010eff0fff0fff0fff0fff0eff03ff0eff00010fff0fff0fff0fff0fff03ff0fff0fff00010fff0fff0fff0fff03ff0fff0fff0fff00200fff0fff0fff03ff0fff0fff0fff0fff00280fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .white (.node 56 14 none (.line 5) (.line 2) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d00200fff03ff0fff0fff0fff0fff00010fff0fff03ff0fff0fff0fff00010fff0fff0fff03ff0fff0fff00010fff0fff0fff0eff03ff0eff00010fff0fff0fff0fff057f03ff00010eff0fff0fff0fff0fff03ff0f8100300fff0fff0fff0fff0fff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .win .black (.node 49 58 none (.line 4) (.line 1) [])
    0x1f3d1f3d0a001f3d0040003d1f0d1f0d1fbf1fbf1fbf1fbb0a011f8f08001fbb1fbf1fbf1fbf0a001fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 59,
  .lost .black (.line 1) [(4020, (.node 61 62 none (.line 0) (.line 1) []))]
    0x00400c010c001f0d1f0d1f0d1f0d1f0d1f910c011f841f951fbb1fbf1fbf1fbf1f9308001fbb1fbb1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 37 5 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff05ff0fff0fff00300fff0fff0fff05ff0fff0fff0fff00010fff0fff05ff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0eff0020000100310eff0fff0fff0fff037d037d0f0110000f7d0f7d0f7d0f7d 4,
  .win .white (.node 49 14 none (.line 5) (.line 7) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff00010fff0fff0fff0eff00300eff00010fff0fff0fff0fff1000003100010eff0fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff057d037d057d0e7d0f7d0f7d0f7d0f7d 23,
  .win .white (.node 1 3 none (.line 0) (.line 7) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0eff00300eff05ff0fff0fff0fff0e8010000031057f0eff0fff037d037d037d00310f0100010020037d 12,
  .win .black (.node 32 40 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f1500381f3d1fbf1fbf1fbf1fbf1fbf1fbb1f9700401f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb1f9508001fbf1fbf1fbf1fbf1fbf1f971fbb0c011fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d 48,
  .win .black (.node 17 26 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08000c010c011fbb1f971fbf1fbf1fbf1fbb0a0100401f971fbb1f8f1f8f1f8f1f8f1f8f003f1f8f1f8f1fbf1fbf1fbf1fbb1f951f8f08001fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971f3d1f3d1f151f3d1f3d1f0d1f3d1f3d 34,
  .win .white (.node 18 54 none (.line 4) (.line 3) [])
    0x057d1000057d00040f7d0f7d0f7d0f7d03ff0f8103ff03ff03ff03ff03ff03ff05ff03ff00010eff0fff0fff0fff0fff0eff03ff0eff00010fff0fff0fff0fff0fff03ff0fff0fff00010fff0fff0fff0fff03ff0fff0fff0fff00200fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 62,
  .win .white (.node 29 57 none (.line 6) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d10000f01037d0fff0fff0fff0fff0eff0001003100200fff0fff0fff0fff00010eff03ff0eff0fff0fff0fff00010fff0fff03ff0fff0fff0fff00200fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 58,
  .win .white (.node 14 38 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0eff03fe0eff05ff0fff0fff0fff0fff002803ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff000105ff0eff0fff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff0fff00200fff0fff05ff0fff0fff0fff0f7d037d0f7d0f7d0f7d057d0f7d0f7d 39,
  .win .white (.node 4 3 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff00300fff0fff0fff0eff057f03ff00280eff0fff037d037d037d00200f0110000f7d0f7d 2,
  .win .black (.node 60 33 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d08001f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf00011fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb00011f8f1f971fbf1fbf0c000c010c010c01003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d 32,
  .win .white (.node 57 58 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d100000310f010020037d0fff0fff0eff04ff01fe01ff04ff0eff0fff0fff00200eff0eff02ff04ff05ff0fff0fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 60,
  .lost .white (.line 3) [(3836, (.node 52 60 none (.line 2) (.line 0) []))]
    0x0f7d0f7d037c10000f7d0f7d0f7d0f7d0fff0eff0030003000210eff0fff0fff0fff0fff0eff03ff0eff00280fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 60,
  .lost .black (.line 4) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a01003e003e1fbf0c000c010c010c010c0100401f3d1f3d 2,
  .lost .white (.line 3) []
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0031003100200fff0fff0fff0eff057f100000290eff03ff03ff03ff03ff03ff002003ff03ff0fff0fff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0f7d0f7d057d0f7d0f7d037d0f7d0f7d 34,
  .win .black (.node 12 10 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f9701001f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1f8f1f8f1f8f08000001003f1f8f1f8f1f3d1f3d1f3d1f391f1500401f151f39 2,
  .win .black (.node 54 38 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb08001fbb1f971fbf1fbf1fbf1fbf1f9700011f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8e1fbf1fbf1fbf1f951f8f1f9501001fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d 39,
  .win .black (.node 17 1 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d0a001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a011fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a011fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a011fbb08001fbb1fbf1fbf1fbf1fbf1fbb0a0100011f971f0d1f0d1f0d1f0d1f0d1f0d003d0040 0,
  .win .white (.node 4 22 none (.line 4) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff03fe0eff05fe0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff002803ff00010eff0fff0fff0fff0fff0e7d037d0e7d00200f7d0f7d0f7d0f7d 23,
  .lost .white (.line 1) []
    0x0f7d037d0f7d0f7d00280f7d0f7d0f7d0eff03ff0eff00290fff0fff0fff0fff057f03ff00290eff0fff0fff0fff0fff1000002003ff03ff03fe0fff0fff0fff05ff03ff05fe0eff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff00280fff00300fff03ff0fff0fff0fff0fff002900310fff03ff0fff0fff0fff0fff0fff00210eff03ff0fff0fff0fff0fff0fff0eff002903ff0f7d0f7d0f7d0f7d0f7d0f7d10000030 1,
  .win .black (.node 36 46 none .knight (.knight 46) [])
    0x00401f0d1f391f3d1f3d1f3d1f3d1f3d1f970c0108001fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f9501001fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 63,
  .win .black (.node 13 4 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf0a001fbb1f8f1fbb1f971fbf1fbf1fbf1fbb08001f8f1f97003a1fbf1fbf1f0d1f0d1f0d003d00401f3d1f3d1f3d 3,
  .win .white (.node 50 48 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d037d0fff0fff0fff0fff0030002000010f810fff0fff0fff0fff0fff0eff05ff10000fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff00280fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .white (.node 1 17 none (.line 2) (.line 1) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff0fff0eff00310030057f0fff0fff0fff0fff0fff10000f8103ff0fff0fff0fff0fff0e8005ff000105ff0f7d0f7d0f7d0f7d057d0e7d00200e7d 18,
  .win .white (.node 10 8 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0eff002803ff03ff03ff03ff03ff03ff003000010f810f7d0f7d0f7d0f7d0f7d0e7d05001000 0,
  .win .black (.node 20 17 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbb0c001fbb1fbf1fbf1fbf1fbf1fbb1f970c011f971f8f1f8f1f8f080000010001003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951f3d1f3d1f3d1f3d1f151f391f0d1f39 16,
  .win .black (.node 52 59 none (.line 6) (.line 0) [])
    0x1f0d1f0d1f0d1f0d003d00401f3d1f3d1fbf1fbf1fbb08001f8f1f951fbb1fbf1fbf1fbf0a001fbb1f8f0a011f971fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .win .white (.node 18 54 none (.line 4) (.line 3) [])
    0x00281000057d0e7d0f7d0f7d0f7d0f7d03ff0f8103ff03fe0fff0fff0fff0fff05ff03ff00010eff0fff0fff0fff0fff0eff03ff0eff00010fff0fff0fff0fff0fff03ff0fff0fff00010fff0fff0fff0fff03ff0fff0fff0fff00200fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 62,
  .win .white (.node 52 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d100003ff03ff03ff00200001000100010f810fff0fff0fff0fff0fff0eff002903ff0fff0fff0fff0fff0fff00280eff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .white (.node 28 30 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff057f03fe057f0eff0fff0fff0fff0fff10000f810001002003ff03ff03ff03ff05ff03ff00290eff0fff0fff0fff0fff0eff03ff0eff00290fff0fff0fff0fff0f7d037d0f7d0f7d00280f7d0f7d0f7d 31,
  .win .black (.node 12 15 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f151f3d1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf0c001fbf1f971f971fbf1fbf1fbf1fbf0c011f971f971fbf1fbf1fbf1fbf00400c011f931fbf1fbf1fbf1fbf1fbf0c011f871f8b1f8f1f8f1f8f1f8f1f8f003f000100010c001f8f1f8f1f8f1f8f1f0d1f111f111f3d1f3d1f3d1f3d1f3d 31,
  .win .black (.node 14 30 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbb0c011fbb1fbf1fbf1fbf1fbf1fbf1f970c011f961fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb08001fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 31,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf01001f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f0d0c0000401f3d0a001f3d1f3d1f3d 5,
  .win .white (.node 61 59 none (.line 1) (.line 4) [])
    0x037d037d002000010f010031037d037d0fff0fff0eff05ff003110000e800fff0fff0fff05ff0eff00300eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 50,
  .win .black (.node 35 51 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f391f1500401f151f391f3d1f8f1f8f1f8f1f8f003f1f8f1f8f1f8f1fbf1fbf1fbb1f9500011f9501001fbf1fbf1fbf1f971fbb08001fbb1f971fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .win .black (.node 42 58 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d003d0c0100401fbf1fbf1fbf1fbf1fbf00010a011fbf1fbf1fbf1fbf1fbf1fbf0c000a011fbf1fbf1fbf1fbf1fbf0a000a011fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .lost .white (.line 1) [(967, (.node 21 7 none (.line 5) (.line 3) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff00200fff0fff0fff0fff0fff0fff00010eff00040fff0fff0fff0fff100000300f7d0f7d0f7d0f7d0f7d0f7d 7,
  .lost .white (.line 3) []
    0x0f7d0f7d0e7d057d1000057d0e7d0f7d0fff0fff002803ff003003ff03ff03ff0fff0fff0eff05ff03ff05ff00040fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 59,
  .win .black (.node 22 38 none (.line 2) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf0a001f8f1f971fbb1fbf1fbf1fbf1fbf0040003f1f8e1fbf1fbf1fbf1fbf1fbf1f9500011f941fbb1fbf1fbf1fbf1fbf1fbb08001fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 39,
  .win .black (.node 54 38 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb08001fbb1f971fbf1fbf1fbf1fbf1f9700011f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8e1fbf1fbf1fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf01001f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d 39,
  .win .white (.node 59 58 none (.line 1) (.line 0) [])
    0x037d037d037d037d00200f0110000f7d0fff0fff0fff0eff002903ff05ff0e800fff0fff0fff00280eff03fe0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .win .white (.node 25 33 none (.line 2) (.line 7) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff002910000031057f0fff0fff0fff0020003100310f8103ff0fff0fff0fff0fff0eff05ff002005ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 42,
  .win .black (.node 0 56 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d0040003d1fbf1fbf1fbf1fbf1fbf1fbb0a0100011fbf1fbf1fbf1fbf1fbf08001fbb00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011f3d1f3d1f3d1f3d1f3d1f3d1f3d0c00 57,
  .win .black (.node 29 38 none (.line 4) (.line 3) [])
    0x1f3d0a001f3d1f3d1f151f3d1f3d1f3d1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f9700401f971fbb1fbf1fbf1fbf1fbf1f8f003f0c001fbf1fbf1fbf1fbf1fbf1f951f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d 46,
  .win .black (.node 18 17 none (.line 1) (.line 4) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f0800003f1f8f1fbf1fbf1fbf1fbf1fbb0a001f8f00401f3d1f3d1f3d1f3d1f3d1f391f0d0038 8,
  .win .black (.node 43 59 none (.line 2) (.line 0) [])
    0x1f0d1f0d1f0d1f0d003d00401f3d1f3d1fbf1fbf1fbb0a0000011f950c010c001fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 58,
  .win .white (.node 42 14 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff00200fff0fff0fff00300fff0fff00010fff0fff0fff0eff00310eff00010fff0fff0fff0fff057f003100010eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff057d037d057d0e7d0f7d0f7d0f7d0f7d 15,
  .win .white (.node 11 9 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff03fe0eff0fff0fff0fff0fff0eff057e03ff057f0fff0fff00300031002000010f8103ff0f7d0f7d0f7d0f7d0e7d057d1000057d 1,
  .win .white (.node 12 8 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff05fe0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0eff057f03ff0fff0fff003000200001000100010f810f7d0f7d0f7d0f7d0f7d0e7d057d1000 0,
  .win .black (.node 13 15 none (.line 0) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf10001f971fbb1fbf1fbf1fbf1fbf1fbf003f000108001f8f1f8e1fbf1fbf1fbf00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 41 59 none (.line 4) (.line 1) [])
    0x0f7d0f7d0f7d10000f01037c0f7d0f7d0fff0fff0eff002903ff00010eff0fff0fff0fff00200eff03ff0eff00200fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 60,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff000405ff0fff0fff0fff0fff0fff1000057f00290fff0fff0fff0fff0fff0020037d037d00280f7d0f7d0f7d0f7d 15,
  .win .white (.node 27 25 none (.line 1) (.line 0) [])
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff0fff0004057f03fe057f03ff03ff03ff03ff002000010f8110000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 24,
  .win .black (.node 32 41 none (.line 4) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f391f0d1fbf1fbf1fbf1fbf1fbf1fbb1f931f8f1fbf1fbf1fbf1fbf1fbf1fbb003f08001fbf1fbf1fbf1fbf1fbf1fbb0c000a001fbf1fbf1fbf1fbf1fbf1fbb0c0100401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 24,
  .win .white (.node 31 52 none (.line 6) (.line 3) [])
    0x0f7d0e7d057d1000057d0e7d0f7d0f7d03ff03ff03ff0f8103ff03fe0fff0fff0fff0eff000103ff00290eff0fff0fff0fff00010eff03ff0eff00280fff0fff00200fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 60,
  .win .white (.node 44 50 none .knight (.knight 50) [])
    0x0f7d0f7d0f7d0e7d057d037d057d100003ff03ff03ff03ff03ff0f8103800fff0fff0fff0fff000405ff000405ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 36 52 none (.line 2) (.line 3) [])
    0x1f3d1f391f1500401f151f391f3d1f3d1f8f1f8f1f8f003f1f8e1fbf1fbf1fbf1fbf01001f9500011f951fbb1fbf1fbf1fbf1f971fbb08001fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 32 8 none (.line 3) (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf003a00011fbf1fbf1fbf1fbf1fbf1fbb004000011fbf1fbf1fbf1fbf1fbf0c000c01003f1f3d1f3d1f3d1f3d1f3d1f391f151f0d 17,
  .win .black (.node 44 8 none (.line 7) (.line 2) [])
    0x1f3d0a001f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb00011f8e1f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f390a001f0d1f151f391f8f1f8f1f8f1f8f1f8f08001f8f1f8f1fbf1fbf1fbf1fbb1f9500401f951fbb1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1f971fbf1fbf0a001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 42,
  .win .white (.node 14 6 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff04ff00280eff0eff05ff0fff0fff0fff047f00300fff047f0031003100300fff037d0f01003110000f7d0f7d0f7d0f7d 4,
  .lost .white (.line 1) [(4013, (.node 61 62 none (.line 0) (.line 1) []))]
    0x100000310030037d037d037d037d037d00280031003004ff0eff0fff0fff0fff04ff02ff0fff0eff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 6) []
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff057f0eff0fff0fff0fff03ff0031002000300fff0fff0fff0fff0e001000037d057d0e7d0f7d0f7d0f7d 6,
  .win .black (.node 54 49 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f391f1500401f151f8f08000001000100010001003f1f8f1fbf1fbf1fbf1fbf1fbb1f950c011f951fbf1fbf1fbf1fbf1f971fbb0c001fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .win .white (.node 53 54 none (.line 0) (.line 3) [])
    0x057d1000057d0e7d0f7d0f7d0f7d0f7d00300f81003003ff00040fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 62,
  .win .white (.node 25 32 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff00300eff0fff0fff0fff0fff0fff0fff0eff0028100003ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff002003ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0f7d0f7d0f7d057d0f7d0f7d0f7d037d 40,
  .win .white (.node 46 30 none (.line 3) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff03ff0fff0fff05ff0fff0fff0fff0eff00200eff05ff0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff10000f81003100310031003100300fff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0f7d037d0f7d0f7d057d0f7d0f7d0f7d 31,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d00280fff0fff0fff0fff0fff03ff0fff0fff00290fff0fff0fff0fff03ff0fff0fff0fff00290fff0fff0fff03ff0fff0fff0fff0fff00290fff0fff03ff0fff0fff0fff0fff0fff00290eff03ff0eff0fff0fff0fff0fff0eff002903ff057f0f7d0f7d0f7d0f7d0f7d037c00201000 0,
  .lost .black (.line 2) [(513, (.node 16 8 none (.line 3) (.line 2) [])), (513, (.node 16 8 none (.line 3) (.line 2) []))]
    0x1f3d1f151f151f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1f931f931f8e1fbf1fbf1fbf1fbf1fbf01001f8708001f8f1f8f1f8f1f8f1f8f1f8b1f850c011f3d1f3d1f3d1f3d1f3d1f111f390040 0,
  .lost .black (.line 0) []
    0x1f0d0c0000401f3d1f3d1f3d1f3d1f3d1f950c011f951fbb1fbf1fbf1fbf1fbf1fbb08001fbb0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .lost .black (.line 2) [(574, (.node 16 8 none (.line 3) (.line 2) [])), (574, (.node 16 8 none (.line 3) (.line 2) []))]
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1f931f931f8e1fbf1fbf1fbf1fbf1fbf01001f8708001f8f1f8f1f8f1f8f1f8f1f8b1f850c011f3d1f3d1f3d1f3d1f3d1f111f110040 0,
  .win .white (.node 30 38 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0eff0fff0eff05ff0fff0fff0fff0fff057f003000310eff0fff0fff0fff0fff03ff0f8110000fff0fff0fff0fff0fff05ff003005ff003100300fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0f7d037d0f7d0f7d0f7d057d0f7d0f7d 37,
  .win .black (.node 33 49 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f390a001f0d1f151fbf1fbf1fbf1fbf1f8e1f8f003f00401fbf1fbf1fbf1fbf1fbb1f9500011f951fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8e1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .lost .black (.line 0) []
    0x1f0d080000401f3d1f3d1f3d1f3d1f3d1f950c011f951fbb1fbf1fbf1fbf1fbf1fbb0c001fbb0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .lost .white (.line 2) [(129, (.node 17 10 none (.line 5) (.line 2) [])), (1, (.node 9 1 none (.line 3) (.line 0) []))]
    0x057d0f7d0f7d0f7d0f7d037d0f7d0f7d05ff05ff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff0fff0fff05ff05ff0fff03ff0fff0fff0fff0fff0fff05ff04ff02ff0eff04ff0fff0fff0fff0eff047f007f0020047f03ff03ff03ff03ff02ff01010030017f037d037d037d027d007d017d1000047d 1,
  .win .black (.node 18 9 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a001fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb08001f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1f3d1f3d1f3d1f3d0c001f3d00401f15 1,
  .win .black (.node 44 8 none (.line 7) (.line 2) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf08001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf00011fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf00011fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb00011f8f1fbf1fbf1fbf0c000c010c010c01003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f0a001fbb1fbf1fbf0a001fbf004008001f8f1f8f1f8f1f8f1f3d1f391f151f0d1f151f391f3d1f3d 13,
  .win .white (.node 46 60 none (.line 6) (.line 0) [])
    0x037d037d037d0f01003110000f7d0f7d0fff0eff000101ff01ff0fff0eff0fff0fff002004ff02ff02ff00200fff0fff05ff05ff0fff03ff03ff0fff0fff0fff05ff0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff0f7d0f7d0f7d037d037d0f7d0f7d0f7d 58,
  .win .white (.node 22 13 none (.line 7) (.line 4) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff002003ff00280eff0fff0fff0fff03ff03ff0f8103ff03ff00280fff0fff0e7d057d037d10000e7d0f7d0f7d0f7d 4,
  .win .black (.node 45 61 none (.line 2) (.line 0) [])
    0x1f0d1f0d003d00401f3d1f3d1f3d1f3d1fbb1f95000100141fbb1fbf1fbf1fbf1f971fbb0c000a011fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 1 3 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf003a1f971f8f0a001fbb1fbf1f3d1f3d1f3d0040003d000108001f0d 4,
  .win .black (.node 14 30 none (.line 2) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f01001fbf1fbf1fbf1fbf1fbf1f971f8f1f961fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb08001fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 31,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1f8e1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f0a001fbb1fbf1fbf1f0d1f0d1f0d080000401f3d0a001f3d 3,
  .lost .black (.line 5) []
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f0c001fbf1fbf1fbf1fbf1fbf1fbf1f8f0c011fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c0100401fbb1fbf1fbf1fbf1fbf1fbf08000c010c001f3d1f3d1f3d1f3d1f3d 14,
  .win .black (.node 60 45 none .knight (.knight 45) [])
    0x1f3d00400c0101000c010c010c001f3d1fbf003e003e1fbf1fbf1fbf1fbf1fbf1fbf1fbf003f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .black (.node 53 60 none (.line 6) (.line 0) [])
    0x1f0d1f0d1f0d003d00401f3d1f3d1f3d1fbf1fbb08000c001fbf1fbb1fbf1fbf1fbf1f971fbb1fbf08001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .win .white (.node 42 49 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0e7d057d1000057d0fff0fff0fff0fff0fff03fe0f8103ff0fff0fff0fff0fff0eff002003ff00400fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 57,
  .win .black (.node 33 40 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d0c001f3d00401f8f1f8f1f8f1f8f1f8f1f8b1f8700011fbf1fbf1fbf1f8e1f8f1f8b1f87003f1fbf1fbf1fbf1fbf1fbf1f9308001f8f1fbf1fbf1fbf1fbf1f971f971fbb1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1f3d1f151f151f3d1f3d1f3d1f3d1f0d 56,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf08001fbf1fbf0a011fbf1fbf1fbf1fbf1fbf0a010a011fbf1fbf1fbf1fbf1fbf1f3d00400c001f3d1f3d1f3d1f3d1f3d 6,
  .win .white (.node 49 57 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d00280f7d10000f01037d0fff0fff0fff0fff0eff0580003005ff0fff0fff0fff0fff0fff0eff00300eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff003003fe057f0eff0fff0fff0fff0fff0031003000300fff0fff0fff0fff0fff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .lost .white (.line 0) []
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff00040fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff00280eff0fff0fff0fff037d037d002010000f7d0f7d0f7d0f7d 4,
  .win .black (.node 1 9 none (.line 2) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f003a1fbf1fbf1fbf1fbf1fbb0a001f8f00401fbf1fbf1f8e1f8f1f8f1f8f003f1f8f1f3d1f3d1f3d1f3d1f391f1508001f15 16,
  .win .white (.node 34 25 none (.line 7) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0020003100310eff0fff0fff0fff0fff0eff002003ff10000fff0fff0fff0fff0fff03fe0f8103ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 32,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c000c010c011fbb1fbf1fbf1fbf1fbf1fbb1f9700400a001fbb1f0d1f0d1f0d1f0d1f0d08001f0d1f0d 10,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a011fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf0a011f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a011fbb1fbf1fbf1fbf1fbf1fbb0a001f8f1f971f0d1f0d1f0d1f0d1f0d1f0d0c000040 0,
  .win .white (.node 4 6 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0eff03ff0eff00280fff0fff0fff0fff057f03ff00290eff0fff0fff0fff0fff10000f0100010030037d037d037d037d 7,
  .win .white (.node 18 2 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d037d037d0f7d0f7d0fff0fff0fff0fff03ff03ff0fff0fff05ff0fff0fff0fff03ff03ff0fff0fff05ff05ff0fff0fff03ff03ff0fff0fff0fff05ff05ff0fff03ff03ff0fff05ff0fff0fff05ff04ff02ff003004ff05ff0030003100310031017f0001047f0eff0f7d0f7d0f7d100000310f01037d037d 4,
  .lost .white (.line 1) [(73, (.node 0 1 none (.line 0) (.line 1) []))]
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d037d05ff05ff0fff0fff0fff0fff0fff03ff0fff05ff05ff0fff0fff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff0fff0fff05ff04ff002002ff0fff0fff0fff0fff0e80047f057f017f0f7d0f7d0f7d0f7d0f7d100000310030 2,
  .lost .white (.line 0) []
    0x003010000f7d0f7d0f7d0f7d0f7d0f7d003105ff0eff0fff0fff0fff0fff0fff00200eff05ff0fff00040fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 62,
  .lost .white (.line 2) [(1034, (.node 24 16 none (.line 3) (.line 2) []))]
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d037d0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff05fe0eff03ff0fff0fff0fff0fff0fff04ff047f03ff03ff03ff03ff03ff03ff02ff007f00300fff0fff0fff0fff0fff0eff0030003103ff03ff03ff03ff03ff03ff003100310f7d0f7d0f7d0f7d0f7d047d047d1000 0,
  .win .black (.node 54 52 none (.line 1) (.line 3) [])
    0x1f3d1f391f1500401f151f391f3d1f3d1f8f08000001003f1f8f1f8f1f8f1f8f1fbf1fbb1f951f8f1f941fbb1fbf1fbf1fbf1f971fbb1f8f01001fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 60,
  .lost .black (.line 3) []
    0x1f3d00381f151f3d1f3d1f3d1f3d1f3d00401f971fbb1fbf1fbf1fbf1fbf1fbf08001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f0a011fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .lost .black (.line 4) []
    0x1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f0a001f8f1fbf1fbf1fbf1fbf1fbb08000a0000401fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 16,
  .win .white (.node 59 32 none (.line 7) (.line 3) [])
    0x0f7d0f7d0f7d0f7d00200f7d0f7d0f7d0fff0fff0fff0fff0fff00010e800fff0fff0fff0fff0fff0fff0eff0001100003ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff002803ff0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 40,
  .win .white (.node 26 10 none (.line 3) (.line 6) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff00200eff05ff0fff0fff0fff0eff057f0001057f0eff0fff0fff0020003100310f8103ff03ff0f7d0f7d0f7d0e7d1000037d057d0e7d 3,
  .win .white (.node 14 15 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0eff0021003100300fff0fff0fff100000290eff0fff0fff0fff0fff0fff0f81003003ff03ff03ff03ff03ff03ff037d057d0e7d0f7d0f7d0f7d0f7d0f7d 23,
  .win .white (.node 6 14 none (.line 2) (.line 7) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d057d0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0e8003ff0eff05ff0fff0fff0fff0fff10000031057f0eff0fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff00280020057d0e7d0f7d0f7d0f7d0f7d 23,
  .lost .white (.knight 43) []
    0x0f7d003000310031003110000f7d0f7d0fff0fff0030003100310fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .win .black (.node 9 8 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c00003f1f3d1f3d1f3d1f3d1f3d0100003c0040 0,
  .lost .black (.line 7) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c010c0108001fbf1fbf1fbf1fbf00401f8e0a011fbb1fbf1fbf1fbf1fbf1f8f08001f8f1f8f1f8f1f8f1f8f1f8f1f151f0d1f151f391f3d1f3d1f3d1f3d 23,
  .lost .white (.line 3) [(1552, (.node 0 24 none (.line 2) (.line 3) [])), (1552, (.node 0 24 none (.line 2) (.line 3) []))]
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff003110000fff0fff0fff0fff0fff0fff003000300fff0fff0fff0fff0fff0eff05fe0fff0fff0fff0fff0fff0fff0fff0eff00010f7d0f7d0f7d0f7d0f7d0f7d0f7d0030 32,
  .win .black (.node 3 5 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1f971f971fbf1fbf1fbb1fbb1f8b1f931f971fbf1fbf1fbf00121f861f871f931fbb1fbf1fbf1fbf00400c01003d000108001f0d1f0d1f0d 7,
  .win .black (.node 31 15 none (.line 3) (.line 4) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbb1fbf1fbf1fbf1fbf1fbf1fbf000108001fbb1fbf1fbf1fbf1fbf1fbf003f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d004000381f3d1f3d1f3d1f3d1f3d 6,
  .win .black (.node 57 56 none (.line 1) (.line 2) [])
    0x1f0d1f0d1f0d1f0d1f0d1f090800003d1fbf1fbf1fbf1fbf1f8e1f8b1f850c011fbf1fbf1fbf1fbf1fbf1f931f9100401fbf1fbf1fbf1fbf1f9708001fbb1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 40,
  .win .black (.node 25 1 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a011fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a011fbf1fbf08001fbf1fbf1fbf1fbf1fbf0a011fbb00011fbb1fbf1fbf1fbf1fbf1fbb0a0100011f971f0d1f0d1f0d1f0d1f0d1f0d003d0040 0,
  .win .black (.node 17 1 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbb1fbf1fbf1fbf1fbf1fbb1f9700011f971f3d1f3d1f3d1f3d1f3d0100003d0040 0,
  .win .white (.node 40 58 none (.line 4) (.line 1) [])
    0x0f7d0f7d0f7d0f7d10000f01037d037d0fff0fff0fff0eff002803ff00010eff0fff0fff0fff0fff002803ff0eff00200fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 59,
  .win .white (.node 54 14 none (.line 3) (.line 4) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d057d0fff00200fff0fff0fff0fff05ff0fff0fff00010fff0fff0fff05ff0fff0fff0fff00010fff0fff05ff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff03ff0f81003100300fff0fff0fff0fff057d037d10000e7d0f7d0f7d0f7d0f7d 5,
  .lost .white (.line 0) []
    0x037d0e7d00300f7d0f7d0f7d0f7d0f7d03ff057f00310fff0fff0fff0fff0fff0020100000310fff0fff0fff0fff0fff03ff00280eff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 46,
  .win .black (.node 51 53 none (.line 0) (.line 3) [])
    0x1f391f15004000141f391f3d1f3d1f3d1fbf0c00003f00010c001f8f1f8f1f8f1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 61,
  .win .white (.node 34 6 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff00300fff0fff0fff00200fff0fff0fff00310fff0fff00010fff0fff0fff0eff00310eff00010fff0fff0fff0fff057f003100010eff0fff0fff0fff0fff10000f01037d037d037d037d037d037d 7,
  .lost .white (.line 0) []
    0x037d0020003110000f7d0f7d0f7d0f7d04ff01ff01ff04800e800fff0fff0fff04ff02ff02ff04ff0fff0fff0fff0fff0fff03ff03ff0fff05ff0fff0fff0fff0fff03ff03ff0fff0fff05ff0fff0fff0fff03ff03ff0fff0fff0fff05ff0fff0fff03ff03ff0fff0fff0fff0fff05ff0f7d037d037d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf01001fbf1fbf1f971fbf1fbf1fbf01001f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf00400c001f0d1f0d1f0d1f0d1f0d1f0d 7,
  .lost .black (.line 3) [(3194, (.node 41 49 none (.line 2) (.line 3) [])), (3194, (.node 41 49 none (.line 2) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f111f3900401f111f8f1f8f1f8f1f8f1f8b0c0108011f871fbf1fbf1fbf1fbf1fbb080008001f851fbf1fbf1fbf1fbf1fbb1f911f8f1f911fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 57,
  .win .white (.node 48 50 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0e7d00310030057d0e7d0fff0fff0fff0fff10000f81000100300fff0fff0fff0eff0031003005ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 51,
  .win .black (.node 48 57 none (.line 4) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d0040003d0c001fbf1fbf1fbf1fbf1fbb1f951f8f08001fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf01001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 58,
  .win .black (.node 51 59 none (.line 2) (.line 0) [])
    0x1f0d1f0d1f0d1f0d003d0c0100401f3d1fbf1fbf0c000c010c000c010c011fbb1fbf1fbf1f971f931f8b1f8b1f931f971fbf1f971f971fbf1f8f1f8e1fbf1f971f971f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 57,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff00040fff0fff0fff0fff00310eff05ff0fff0fff0fff0fff0fff0031057f0eff0fff0fff0fff0fff0fff002010000f7d0f7d0f7d0f7d0f7d0f7d 6,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d037d0fff0fff0fff0fff00280fff100000200fff0fff0fff0fff0fff0eff002903ff0fff0fff0fff0fff0fff00290eff03ff0fff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 49,
  .win .black (.node 49 33 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1fbf1fbb1f9700011f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf01001f951f8f1f951fbf1fbf1fbf1fbf1f961fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 32,
  .lost .black (.line 1) [(3322, (.node 57 59 none (.line 0) (.line 2) []))]
    0x1f0d1f0d1f0d1f0d003d004008001f0d1fbf1fbf1fbb1f951fbb0a010c011f951fbf1fbf1f971fbb0c010c0108001fbb1fbf1f971fbf1f971fbf1fbf1fbf1fbf1f971fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .win .white (.node 37 58 none (.line 6) (.line 1) [])
    0x0f7d0f7d0f7d0f7d10000f01037d037d0fff0fff0fff0e80000103ff05ff0eff0fff0fff0fff00010eff03ff0eff05ff0fff0fff00200fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 59,
  .win .black (.node 61 54 none (.line 5) (.line 1) [])
    0x1f151f0d080001001f3d1f3d1f3d1f3d0040003f1f8f1f8f1f8f1f8e1fbf1fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 55,
  .win .black (.node 12 10 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f9701001f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1f8f1f8f1f8f08000001003f1f8f1f8f1f3d1f3d1f3d1f391f1500401f151f39 2,
  .win .black (.node 16 8 none (.line 3) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a001fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a0108001f8f1f8f1f8f1f8f1f8f1f8f0c01003f1f3d1f3d1f3d1f3d1f3d003800401f0d 1,
  .lost .black (.line 1) []
    0x1f3d004008001f0d1f0d1f0d1f0d1f0d003a1f951f8f1f9501001fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 62,
  .win .white (.node 38 6 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff00300fff0fff0fff0fff05ff0fff0fff00200fff0fff0fff05ff0fff0fff0fff00010fff0fff05ff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff10000f01037d037d037d037c0f7d0f7d 7,
  .win .white (.node 57 58 none (.line 0) (.line 6) [])
    0x037d037d037d037d00310f010020037d0fff0fff0fff0eff100003ff00280eff0fff0fff0fff0fff002903ff0eff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 51,
  .win .white (.node 51 49 none (.line 1) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d057d03ff03ff03ff03ff002000010f8103ff0fff0fff0fff0fff0eff0028002810000fff0fff0fff0fff0fff0eff0fff0eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .lost .black (.knight 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08000c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0a0100401fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1f3d1f3d1f3d1f3d1f3d0a0001001f3d 16,
  .win .white (.node 52 61 none (.line 4) (.line 1) [])
    0x0f7d10000f01037d037d037d037d037d0e8005ff03ff00200eff0fff0fff0fff05ff0eff03ff0eff00290fff0fff0fff0fff0fff03ff0fff0fff00290fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 62,
  .win .white (.node 38 59 none (.line 6) (.line 1) [])
    0x0f7d0f7d0f7d10000f01037d037d037d0fff0fff0e80000103ff00280eff0fff0fff0fff00010eff03ff0eff0fff0fff0fff00200fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 60,
  .win .white (.node 45 47 none (.line 0) (.line 2) [])
    0x037d0e7d057d057d0f7d0f7d0f7d0f7d03ff047f04ff0fff0fff0fff0fff0fff0f810001003003ff03ff03ff03ff03ff003101ff02ff03ff03ff03ff03ff03ff1000003104ff0fff0fff0fff0fff0fff0fff003105ff05ff0fff0fff0fff0fff0fff00310fff05ff05ff0fff0fff0fff0f7d00300f7d0f7d057d057d0f7d0f7d 31,
  .win .black (.node 37 61 none (.line 2) (.line 0) [])
    0x1f0d1f0d003d0c0100401f3d1f3d1f3d1fbb1f9100011f850c010c010c001fbf1f971f9300011f8b1f931f971fbf1fbf1f971fbf0c001f8f1fbf1f971f971fbf1fbf1fbf1f8f1f8f1fbf1fbf1f971f971fbf1fbf1f8f1f8f1fbf1fbf1fbf1f971fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f0d1f3d1f3d1f3d1f3d 59,
  .win .black (.node 11 9 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf08000c010c011fbb1fbf1fbf1fbf1fbf1fbb0a011f8f00401f8f1f8f1f8f1f8f08000001003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d1f15 16,
  .lost .black (.line 4) [(261, (.node 14 12 none (.line 1) (.line 2) []))]
    0x1f3d1f0d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f8f1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f8f1fbb1fbf1fbf1fbf1f971f8b0a001f8b1f961fbb1fbf1fbf1f8f08000001000f1f8f1f8f1f8f1f8f1f151f0900401f391f151f391f3d1f3d 5,
  .win .white (.node 61 46 none .knight (.knight 46) [])
    0x10000f7d0004057d0f7d0f7d0f7d0f7d057f0380057f0eff0fff0fff0fff0fff03ff0f8100040fff0fff0fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0f7d037d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .white (.node 26 24 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d037d0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0eff057f03ff0fff0fff0fff0fff03fe003000010f810fff0fff0fff0fff0fff0eff002910000fff0fff0fff0fff0fff00280e800fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 16,
  .win .white (.node 31 13 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0020000403ff0eff05ff0fff0fff0fff0eff000103ff057f0eff0fff0fff0fff03ff03ff0f8103ff03ff03ff03ff03ff0e7d057d1000057d0e7d0f7d0f7d0f7d 5,
  .win .white (.node 6 7 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff0eff00280fff0fff0fff0fff0fff100000290eff0fff0fff0fff0fff0fff0f010030037d037d037c0f7d0f7d0f7d 15,
  .lost .black (.line 0) []
    0x1f0d08000c0100401f3d1f3d1f3d1f3d1f911f851f841f910c010c010c001fbf1f931f8b1fbb1fbb1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d00400c000c001fbf1fbf1fbf1fbf003a1fbf1f8f1f951fbf1fbf1fbf1fbf1fbf0c001f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 58,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d10000020037d037d0fff0fff0fff0eff05ff03ff05ff0eff0fff0fff0fff0030000403ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 59,
  .lost .black (.knight 43) []
    0x1f3d1f3d1f3d00400c010c010c010c001fbf0c000c010c011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .white (.node 58 56 none (.line 1) (.line 2) [])
    0x037d037d037d037d037d003000010f010fff0fff0fff0fff0fff0eff002910000fff0fff0fff0fff0fff00290eff0fff0fff0fff0fff0fff00280fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .win .white (.node 62 63 none (.line 0) (.line 2) [])
    0x0f010030027d037d037d037d037d037d003100300eff0fff0fff0fff0fff0fff100004ff00280fff0fff0fff0fff0fff0fff0eff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .lost .white (.line 2) []
    0x0020037d037d037d037d037d037d037d100005ff00280fff0fff0fff0fff0fff0fff000405ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 55,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1f970a011f8f1fbb0a001fbf1fbf1fbf1fbb1f971f8f0a011fbb1fbf1fbf1fbf1f3d004008001f0d1f0d1f0d1f0d1f0d 6,
  .lost .white (.line 4) []
    0x037d0f7d0f7d0f7d0f7d057d0f7d0f7d03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff057f0eff0fff0fff0fff0fff0fff0020003103ff03ff03ff03ff03ff03ff003110000e800fff0fff0fff0fff0fff00300e7d0f7d0f7d0f7d0f7d0f7d0f7d 14,
  .win .black (.node 36 50 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f391f1500401f151f391f8f1f8f1f8f1f8f1f8f003f1f8f1f8f1fbf1fbf1fbf1fbb00011f8f1f9501001fbf1fbf1fbf08001fbb1f8f1fbb1f971fbf1fbf1f961fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 58,
  .win .black (.node 24 25 none (.line 0) (.line 6) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf1fbf0c000c01003f08001fbf1fbf1fbf1fbf1fbb00400c011f951fbf1fbf1fbf1fbf1fbf003a1f8f1fbb1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 18,
  .lost .black (.line 0) []
    0x0c0000401f3d1f3d1f3d1f3d1f3d1f3d0c011f940c010c001fbf1fbf1fbf1fbf0c011fbb1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .lost .white (.line 0) []
    0x037d003010000f7d0f7d0f7d0f7d0f7d05ff03ff00290fff0fff0fff0fff0fff0eff03ff0eff002900290fff0fff0fff0fff03ff0fff0fff002900280fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 39 53 none (.line 6) (.line 1) [])
    0x00381f151f0d1f151f391f3d1f3d1f3d1fbf0040003f1f8f1f8f1f8f1f8f1f8f1fbb00010c001f951fbb1fbf1fbf1fbf08001fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 54,
  .win .white (.node 34 58 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0f7d10000f01037d037d0fff0fff0fff0eff0031000100300eff0fff0fff0fff05ff0eff00010eff0fff0fff0fff05ff0fff0fff00300fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .win .white (.node 59 58 none (.line 1) (.line 0) [])
    0x037d037d037d037d00200f0110000f7d0fff0fff0fff0eff05ff03ff00280e800fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05fe0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 57,
  .win .black (.node 14 30 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbb0c011fbb1f961fbf1fbf1fbf1fbf1f970c011f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb08001fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 31,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf00800a011fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf00400c010c001f3d1f3d1f3d1f3d1f3d 7,
  .lost .black (.knight 15) []
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f08001fbb1fbf1fbf1fbf1fbf1fbf01000c010a01000e1fbf1fbf1fbf1fbf1f0d1f1500401f3d1f3d1f3d1f3d1f3d 5,
  .win .white (.node 45 41 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d057d0e7d037d0e7d0fff0fff0fff0fff0eff057f03ff057f0030003100200001000100010f8110000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0f7d057d0f7d0f7d0f7d0f7d037d0f7d 40,
  .win .black (.node 58 56 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d0c000c0108000001003d1fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0a001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .black (.node 46 10 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf08001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf00011fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf00011fbb1f8f1fbb1f971fbf1fbf1fbf1fbb00011f8f1f971fbb1fbf1fbf1fbf1fbf1f8e003f1f8f1f8f1f3d1f3d1f3d1f391f1500400a001f39 2,
  .win .white (.node 34 48 none (.line 6) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d037d03ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff000110000fff0fff0fff0fff003000200eff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d057d057d0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff00300fff05ff05ff0fff0fff0fff0fff003105ff05ff0fff0fff0fff0fff1000003104ff0fff0fff0fff0fff0fff0031017f02fe0fff0fff0fff0fff0fff0030017c0e7d0f7d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 59 41 none (.line 7) (.line 5) [])
    0x1f3d1f3d1f3d1f3d08001f391f0d1f391fbf1fbf1fbf1fbf1fbb0001080100401fbf1fbf1fbf1fbf1fbf0800003f1f8f1fbf1fbf1fbf1fbf1fbb1f941f8f1f951fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 48,
  .lost .black (.line 0) [(4014, (.node 63 62 none (.line 1) (.line 0) [])), (4014, (.node 63 62 none (.line 1) (.line 0) []))]
    0x0c000c0100401f3d1f3d1f3d1f3d1f3d1f851f850a001fbb1fbf1fbf1fbf1fbf1f8b1fbb08001fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .white (.node 5 4 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0eff00200fff0fff0fff0eff002803fe057f0eff0fff0fff037d037d00300f0110000f7d0f7d0f7d 3,
  .win .white (.node 11 2 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00280fff0fff0fff0fff0fff05ff0eff03ff00290fff0fff0fff0fff0eff002003ff00280eff037d037d037d037d037d0f0110000f7d 1,
  .win .black (.node 41 57 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d0040003d1f0d1fbf1fbf1fbf0c001fbb1f9500011f951fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .win .black (.node 61 63 none (.line 0) (.line 2) [])
    0x003d00010c001f0d1f0d1f0d1f0d1f0d00401fbf08001fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .white (.node 1 0 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff00280fff0fff0fff0fff0fff00290eff0fff0fff0fff0fff0fff0fff0eff00291000037d037d037d037d037d037d00300f01 8,
  .win .white (.node 21 5 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff05ff0eff002000290fff0fff0fff0fff0eff057f000100280eff0fff0fff0fff037d037d0f0110000f7d0f7d0f7d0f7d 4,
  .win .white (.node 49 40 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d057d0e7d037d0fff0fff0fff0fff0fff0eff002003ff03ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff002910000fff0fff0fff0fff0fff00280eff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 32,
  .win .white (.node 51 11 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d0f7d00300f7d0f7d0f7d0fff0fff0fff0fff00200fff0fff0fff05ff0fff0fff0fff00010fff0fff0fff0fff05ff0fff0fff00010fff0fff05ff0fff0fff05ff0eff00010eff05ff0fff0fff0fff0eff057f0001057f0eff0fff03ff03ff03ff03ff0f8103ff03ff03ff0f7d0f7d0e7d057d1000057d0e7d0f7d 3,
  .win .white (.node 14 15 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0e8005fe0fff0fff0fff0fff0fff1000057f0eff0fff0fff0fff0fff0fff0f81003003fe0fff0fff0fff0fff0fff037d057d00040f7d0f7d0f7d0f7d0f7d 23,
  .lost .white (.line 1) [(89, (.node 0 1 none (.line 0) (.line 1) [])), (89, (.node 0 1 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d037d0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff002002ff02ff0fff0fff0fff0fff0eff0028017f017f0f7d0f7d0f7d0f7d0f7d100000310030 2,
  .win .black (.node 27 24 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c0100401fbf1fbf1fbf0c000c0000010001003f1fbf1fbf1fbf1fbf1fbf1fbb0c001f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 32,
  .win .black (.node 45 47 none (.line 0) (.line 2) [])
    0x1f3d1f3d1f3d1f3d0a001f3d1f3d1f3d1fbf0c001fbf0a011fbf1fbf1fbf1fbf003f00010c001fbf1fbf1fbf1fbf1fbf0c0108011fbf1fbf1fbf1fbf1fbf1fbf00400c011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 31,
  .lost .black (.line 0) []
    0x1f0d080000401f3d1f3d1f3d1f3d1f3d1f950c011f951fbb1fbf1fbf1fbf1fbf1fbb0c011fbb0c001fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .white (.node 11 9 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0eff057e03ff057f0fff0fff00300031002000010f8103ff0f7d0f7d0f7d0f7d0e7d057d1000057d 1,
  .win .black (.node 36 52 none (.line 2) (.line 3) [])
    0x1f3d1f391f1500401f151f391f3d1f3d1f8f1f8f1f8f003f1f8f1f8e1fbf1fbf1fbf01001f9500011f951fbb1fbf1fbf1fbf1f971fbb08001fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 60,
  .lost .black (.line 7) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0c000c011fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb00400c011f3d1f3d1f3d1f3d1f3d0c000c010800 9,
  .lost .black (.line 2) []
    0x1f0d1f0d1f0d1f0d1f0d1f0d1f0d0c001fbf1fbf1fbf1fbf01001fbb0a0100401fbf1fbf1fbf1fbf1fbf0a011fbb1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .white (.node 13 4 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0eff00300fff0fff0fff0eff002003fe057f0eff0fff0fff0f7d0f7d00300f0110000f7d0f7d0f7d 3,
  .lost .black (.line 3) []
    0x00401f111f111f3d1f3d1f3d1f3d1f3d0c010c011f8a1fbf1fbf1fbf1fbf1fbf0c000c011f8b1f8f1f8f1f8f1f8f1f8f1f8f0c011f931fbf1fbf1fbf1fbf1fbf1f8f0c001f971f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f0d1f3d1f3d1f3d1f3d1f151f151f3d 63,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f151f391f0d1f391fbf1fbf1fbf1fbf1fbb1f971f8f0a001fbf1fbf1fbf0a001fbf004008001f8f1fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 42,
  .win .white (.node 59 62 none (.line 0) (.line 6) [])
    0x037d0f01000100010020037d037d037d100003ff00290eff0fff0fff0fff0fff0eff0031003100200fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .lost .white (.line 7) [(4029, (.node 52 54 none (.line 0) (.line 3) []))]
    0x057d0e7d1000027d057d0e7d0f7d0f7d03ff038100010020003100300fff0fff05ff02ff05ff02ff05ff0eff0fff0fff0eff01ff0eff01ff0eff05ff0fff0fff05ff03ff0fff03ff05ff0fff05ff0fff0fff03ff0fff03ff0fff05ff0fff05ff0fff03ff0fff03ff0fff0fff05ff0fff0f7d037d0f7d037d0f7d0f7d0f7d057d 61,
  .win .black (.node 59 41 none (.line 7) (.line 5) [])
    0x1f3d1f3d1f3d1f3d08001f391f0d1f391fbf1fbf1fbf1fbf1fbb0001080100401fbf1fbf1fbf1fbf1fbf0800003f1f8f1fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f961fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 48,
  .win .white (.node 4 13 none (.line 4) (.line 6) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff057f0eff0fff0fff0fff03ff00310f8100300fff0fff0fff0fff0e001000037d00200e7d0f7d0f7d0f7d 6,
  .win .white (.node 11 9 none (.line 1) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0eff004003ff057f03ff03ff03ff03ff002000010f8103ff0f7d0f7d0f7d0f7d0e7d057d037d1000 0,
  .lost .white (.line 0) []
    0x037d003010000f7d0f7d0f7d0f7d0f7d05ff03ff00290eff0fff0fff0fff0fff0eff03ff002800290fff0fff0fff0fff0fff03ff0fff0fff00290fff0fff0fff0fff03ff0fff0fff0fff00290fff0fff0fff03ff0fff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .white (.node 26 24 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d037d0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0eff057f03ff0fff0fff0fff0fff0020003000010f810fff0fff0fff0fff0fff0029058010000fff0fff0fff0fff0fff0fff0eff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 16,
  .win .black (.node 10 9 none (.line 1) (.line 0) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f9701001f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f0c00003f00401f3d1f3d1f3d1f3d1f391f151f0d0014 8,
  .win .black (.node 51 59 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d0040003d1f0d1f0d1f0d1fbf1fbf1fbb00140c001f951fbb1fbf1fbf1fbf1fbf0a010c011fbb1f971fbf1fbf1fbf1fbf1fbf08001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 13 15 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf003a0a011fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf003f00010c001f8f1f8f1f8f1f8e1fbf1f0d1f151f391f3d1f3d1f3d1f3d1f3d 23,
  .win .black (.node 47 23 none (.line 3) (.line 0) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbb08001fbf1fbf1fbf1fbf1fbf00010a010c011fbf1fbf1fbf1fbf1fbf003f00400c011fbf1fbf1fbf1fbf1fbf1f8f1f951fbb1fbf1fbf1fbf1fbf1fbf1f0d1f391f151f3d1f3d1f3d1f3d1f3d 22,
  .lost .white (.line 7) []
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff03ff0fff0fff05ff0fff0fff0fff0e8003ff0eff05ff0fff0fff0fff0fff10000031057f0eff0fff0fff0fff0fff03ff0020003100300fff0fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0f7d037d0f7d0f7d057d0f7d0f7d0f7d 39,
  .lost .white (.line 6) []
    0x0e7d0f7d0e7d057d0f7d0f7d0f7d0f7d057f0030057f0eff0fff0fff0fff0fff03ff002003ff03ff03ff03ff03ff03ff1000003105ff0eff0fff0fff0fff0fff0e8003ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0f7d037d0f7d0f7d0f7d0f7d057d0f7d 39,
  .lost .white (.line 1) []
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff00300fff0fff0fff05ff0fff0fff0fff00310fff0fff0fff0fff05ff0fff0fff00310fff0fff0fff0fff0fff05ff0eff00310fff0fff0fff0fff0fff0e80057f00310f7d0f7d0f7d0f7d0f7d0f7d10000020 1,
  .win .black (.node 40 12 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf08001f971fbf1fbf1f8f1fbf1fbf00011fbf1fbf1f971fbb1f8f1fbb00011fbf1fbf1fbf1fbb1f971f8f00011fbb1fbf1fbf1f8f1f8f1f8f003f1f8f1f8f1f8f1f8f1f3d1f391f1500401f1501001f3d1f3d 4,
  .win .black (.node 39 30 none (.line 7) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf08001f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f1f8e1fbf1fbf1fbf1fbf1fbf00400c011f951fbb1fbf1fbf1fbf1fbf1fbb0c011fbb1f971fbf1fbf1fbf1fbf1f3d08001f3d1f3d1f151f3d1f3d1f3d 23,
  .win .white (.node 41 25 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff000400200eff0fff0fff0fff0fff0eff057e0001057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 24,
  .win .black (.node 8 1 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0c0001001f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f08001f3d1f3d1f3d1f3d1f3d0040003d1f0d 2,
  .win .white (.node 23 14 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0eff0fff0fff0fff0fff0fff002003fe057e0eff0fff0fff0fff0fff03ff0f8100310031003100300fff0fff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .win .white (.node 51 49 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d100003ff03ff03ff03ff002000010f8103ff0fff0fff0fff0fff0eff05ff03ff00020fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05fe0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 60 24 none (.line 7) (.line 3) [])
    0x0f7d0f7d0f7d0020057d0f7d0f7d0f7d0fff0fff0fff0fff000105ff0eff0fff0fff0fff0fff0fff0fff00010031100003ff03ff03ff03ff03ff02ff000100310fff0fff0fff0fff0fff0eff00300f810fff0fff0fff0fff0fff0eff04ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0f7d0f7d0f7d0f7d057d0f7d0f7d037d 40,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d00300031003110000f7d0fff0fff0fff0fff0fff00290f800f800fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .win .black (.node 35 51 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f391f1500401f151f391f3d1f8f1f8f1f8f1f8f003f0c010c010c001fbf1fbf1fbb1f9500011f951fbb1fbf1fbf1fbf1f971fbb08001fbb1f971fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .win .black (.node 53 49 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d00401f8f1f8f0800000100010001003f1f8f1fbf1fbf1fbf1fbf1fbb1f951f8f0a001fbf1fbf1fbf1fbf1f961fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .black (.node 40 34 none .knight (.knight 34) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d0c001fbf1fbf1fbf1fbf1fbf1fbf0c000c011fbf1fbf1fbf1fbf1fbf1fbf0c0101001fbf1fbf1fbf1fbf1fbf003f0c010c011fbf1fbf1fbf1fbf1fbf1fbf1fbf00401fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 24,
  .lost .black (.line 7) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0c000c010c011f8f1fbf1fbf1fbf1fbf1fbf1fbb00401f8f1f3d1f3d1f3d1f3d1f3d0c000c010800 9,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf0c001f971fbf1fbf1f971fbb08001fbb0c011fbf1fbf1fbf1fbb1f970c011f971fbb1fbf1fbf1fbf1f0d1f0d0c0000401f3d1f3d1f3d1f3d 4,
  .win .white (.node 47 37 none .knight (.knight 37) [])
    0x0f7d00300f7d0f7d0f7d0f7d0f7d0f7d003000310fff0fff0fff0fff0fff0fff000400310fff0fff0fff0fff0fff0fff003100310f810fff0fff0fff0fff0fff10000fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 31,
  .win .black (.node 14 6 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8e1fbb0a001fbf1fbf1fbf1fbf1f970c000a011fbb1fbf1fbf1fbf1fbf1f0d003d00401f3d1f3d01001f3d1f3d 5,
  .lost .black (.line 1) [(967, (.node 5 14 none (.line 4) (.line 1) []))]
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f961fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f931f8f1f931f921fbf1fbf1fbf1fbf1f97000f1f871f8b1f8f1f8f1f8f1f8f00400c0008001f391f3d1f3d1f3d1f3d 7,
  .win .white (.node 51 54 none (.line 0) (.line 7) [])
    0x1000037d057d00040f7d0f7d0f7d0f7d03ff0f8100010001002003ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03fe0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 63,
  .win .white (.node 24 3 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00200fff0fff00200fff0fff05ff002900310eff00010fff0fff0fff0eff057f003100010eff0fff0f7d0f7d0f7d10000f01037d037d037d 4,
  .win .black (.node 20 13 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f08001fbb1fbf1fbf1fbf1f8f1f8f003f0c001fbf1fbf1fbf1fbf0c001f3d00401f151f391f3d1f3d1f3d 5,
  .win .black (.node 14 30 none (.line 2) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f01001f961fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb08001fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 31,
  .win .white (.node 31 45 none (.line 6) (.line 7) [])
    0x10000f000f7d0f7d0f7d0f7d0f7d0f7d003100290fff0fff0fff0fff0fff0fff00310fff0f810fff0fff0fff0fff0fff003100010fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 42 58 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0f7d10000f01037d037d0fff0fff0fff0eff05ff000105ff0eff0fff0fff0fff05ff002800200eff05ff0fff0fff05ff0fff0fff00300fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d037d0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0eff057f03ff03ff03ff03ff03ff03ff03ff03ff00300fff0fff0fff0fff00040eff002910000fff0fff0fff0fff0fff00280eff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 16,
  .win .black (.node 49 57 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d0040003d1f0d1fbf1fbf1fbf0c000c011f940c001f951fbf1fbf1fbf1fbf1fbf1fbb0c011fbb1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .win .white (.node 0 6 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0eff00310eff05ff0fff0fff0fff0fff057f0031057f0eff0fff0fff0fff0fff10000f01000100010001000100010020 7,
  .win .white (.node 59 58 none (.line 1) (.line 0) [])
    0x037d037d037d037d00200f0110000f7d0fff0fff0fff0eff05ff003105ff0e800fff0fff0fff05ff0eff00300eff05ff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .win .white (.node 52 38 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0eff0fff0eff00200fff0fff0fff0fff057f03fe00010eff0fff0fff0fff0fff10000f8103fe0fff0fff0fff0fff0fff05ff03ff00290eff0fff0fff0fff0fff0eff03ff0eff00280fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .lost .white (.line 2) []
    0x0020037d037d037d037d037d037d037d100005ff0eff0fff0fff0fff0fff0fff0fff000405ff0fff0fff0fff0fff0fff00280fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 55,
  .win .black (.node 57 50 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f390a001f0d08001f391f8f1f8f1f8f1f8f1f8f003f1f8f1f8f1fbf1fbf1fbf1fbb1f9500401f951fbb1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1f971fbf1fbf0a001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 42,
  .lost .black (.line 6) []
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f08000a001fbf1fbf1fbf1fbf1fbf00400a010a001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 23,
  .win .white (.node 11 14 none (.line 0) (.line 6) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff057f03fe057f0eff0fff0fff0fff0fff03ff0f8100010001002003ff03ff03ff1000037d057d00040f7d0f7d0f7d0f7d 7,
  .win .white (.node 34 32 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0eff002803ff03ff03ff03ff03ff03ff002000010f810fff0fff0fff0fff0fff0eff05ff10000fff0fff0fff0fff0fff00300eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 24,
  .win .white (.node 22 54 none (.line 2) (.line 7) [])
    0x1000037d00280e7d0f7d0f7d0f7d0f7d03ff0f8103ff03ff03ff03ff03ff03ff05ff000105ff0eff0fff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff0fff00010fff0fff05ff0fff0fff0fff0fff00200fff0fff0fff05fe0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 2 50 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0e7d057d1000057d0e7d0fff0fff0fff0fff00300f8103ff03ff0fff0fff0fff0eff05ff000105ff0eff0fff0fff0fff05ff0eff00010eff05ff0fff0fff05ff0fff0fff00010fff0fff0fff05ff0fff0fff0fff00010fff0fff05ff0fff0fff0fff0fff00010fff0fff0f7d0f7d0f7d0f7d0f7d00200f7d0f7d 58,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff057f0031003100300f7d00300031003010000f7d0f7d0f7d 3,
  .lost .white (.knight 6) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03800fff0fff0fff0fff0fff0fff100000290eff0fff0fff0fff0fff0fff057f003100200eff0fff0fff0fff0fff037d0004037d037d037d037d037d037d 23,
  .win .black (.node 33 24 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf010008001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f97003a1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 16,
  .win .white (.node 49 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d050010000fff0fff003000310031003100300f810fff0fff0fff0fff0fff0eff05ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0f7d057d0f7d0f7d0f7d0f7d0f7d037d 56,
  .win .black (.node 63 60 none (.line 1) (.line 6) [])
    0x080000010001003d1f0d1f0d1f0d1f0d1fbf003a00400c011f951fbb1fbf1fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 53,
  .win .black (.node 17 33 none (.line 2) (.line 5) [])
    0x1f3d1f3d1f3d1f151f3d1f3d08001f3d1fbf1fbf1fbf1fbf1f971fbb0c011fbb1fbf1fbf1fbf1fbf1fbb1f970c0100401f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb1f9500011f951fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d 40,
  .win .black (.node 17 1 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbb1fbf1fbf1fbf1fbf1fbb1f97000100161f3d1f3d1f3d1f3d1f3d1f0c003d0040 0,
  .lost .black (.line 1) []
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf0c0001001f971f8f1f3d1f3d1f3d1f3d1f3d1f3d00400800 1,
  .win .black (.node 47 63 none (.line 2) (.line 0) [])
    0x003d00401f3d1f3d1f3d1f3d1f3d1f3d00011f95003a1fbf1fbf1fbf1fbf1fbf08001fbb1f971fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1f971fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .win .black (.node 50 57 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f0c1f0d1f0d1f0d003d00401fbf1fbf1fbf1fbf1fbb08001f8f1f951fbf1fbf1fbf1fbf0a011fbb1f8f1fbb1fbf1fbf1fbf0a011fbf1fbf1f8f1fbf1fbf1fbf0a011fbf1fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1fbf1fbf1f8f1fbf0a001fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .black (.node 49 57 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f0c1f0d1f0d003d00401fbf1fbf1fbf1fbf1fbb0a010c0000141fbf1fbf1fbf1fbf0a001fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .lost .black (.line 6) []
    0x1f391f0d1f391f151f3d1f3d1f3d1f3d1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f08001f8f1f8f1f8f1f8f1f8f1f8f00400c010a011fbb1fbf1fbf1fbf1fbf003a1f8f1fbb0a001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 39,
  .lost .white (.line 0) [(349, (.node 6 5 none (.line 1) (.line 0) [])), (349, (.node 6 5 none (.line 1) (.line 0) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0eff0eff02ff04fe05ff0fff0fff0fff047f0020003100310eff0fff0fff0fff037d0030003110000f7d0f7d0f7d0f7d 4,
  .win .black (.node 39 12 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f9708001fbf1fbf1fbf1fbf1fbf1f971fbf1fbf00011fbb1fbf1fbb1f971fbf1fbf1fbf1fbb00011f8e1f971fbb1fbf1fbf1f8f1f8f1f8f003f1f8f1f8f1f8f1f8f1f3d1f391f1500401f1501001f3d1f3d 4,
  .win .black (.node 21 23 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003a1fbf1fbf1fbf1fbf1fbf1fbf00401f961fbb1fbf1fbf1fbf1fbf1fbf003f000108000c001fbf1fbf1fbf1fbf1f8f1f951fbb1fbf1fbf1fbf1fbf1fbf1f0d1f391f151f3d1f3d1f3d1f3d1f3d 31,
  .win .black (.node 28 25 none (.line 1) (.line 0) [])
    0x1f3d1f3d0a001f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf0a011fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a011fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0a011f8f1f971f8f1f8f1f8f080000010001003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d 24,
  .win .black (.node 33 25 none (.line 3) (.line 6) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f9708001f971f8f1f8f1f8f1f8f1f8f0c01003f1f8f1fbf1fbf1fbf1fbf1fbb00400c011f951fbf1fbf1fbf1fbf1fbf0a010c011fbb1f3d1f3d1f3d1f3d1f3d1f3d08001f3d 18,
  .win .black (.node 21 14 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbb1f8e1fbb0a011fbf1fbf1fbf1fbf1f971f8f08001fbb1fbf1fbf1fbf1fbf1f8f003f1f8e1fbf1fbf1fbf1fbf1fbf1f1500401f151f391f3d1f3d1f3d1f3d 6,
  .win .black (.node 63 47 none (.line 3) (.line 4) [])
    0x08001f391f151f3d1f3d1f3d1f3d1f3d00011f971fbb1fbf1fbf1fbf1fbf1fbf003f0c011f8f1f8f1f8f1f8f1f8f1f8f0c010040003a1fbf1fbf1fbf1fbf1fbf0c001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 38,
  .win .black (.node 18 9 none (.line 7) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf010008001f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d0040 0,
  .lost .black (.line 1) [(222, (.node 2 3 none (.line 0) (.line 1) [])), (222, (.node 2 3 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1f971f931f8b1fbb1fbb1fbb1f971fbf1fbb0c010c010c001f821f931fbb1f3d1f3d00400c010c010c001f0d1f0d 5,
  .lost .black (.line 1) [(231, (.node 2 3 none (.line 0) (.line 1) [])), (231, (.node 2 3 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1f8e1fbf1fbf1fbf1fbf1fbf1f971f931f8b1fbb1fbb1fbb1f971fbf1fbb0c010c010c001f821f931fbb1f3d1f3d00400c010c010c001f0d1f0d 5,
  .win .white (.node 56 49 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0e7d0031003000200fff0fff0fff0fff0fff10000f8103ff0fff0fff0fff0fff0e8005ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 50,
  .lost .white (.line 4) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0030002800310f7d0f7d0f7d0f7d0f7d0f7d0f001000 0,
  .win .black (.node 59 56 none (.line 1) (.line 2) [])
    0x1f0d1f0d1f0d1f0d080000010001003d1f8f1f8f1f8f1f8f1f8f1f8b1f850c011fbf1fbf1fbf1fbf1fbf1f931f9100401fbf1fbf1fbf1fbf1f971f970c011fbf1fbf1fbf1fbf1f971f971fbf0c001fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f151f151f3d1f3d1f3d1f3d1f3d1f3d 40,
  .win .black (.node 20 38 none (.line 4) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d1fbb1f8e1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f000101001fbf1fbf1fbf1fbf1fbb1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d 39,
  .win .white (.node 23 14 none (.line 7) (.line 6) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff00310f8100400fff0fff0fff0fff0fff10000f7d0f7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 20 23 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f961fbf1fbf1fbf1fbf1fbf00400c011fbb1fbf1fbf1fbf1fbf1fbf003f000100010c001f8e1fbf1fbf1fbf1f8f08001fbb1fbf1fbf1fbf1fbf1fbf1f0d1f391f3d1f3d1f3d1f3d1f3d1f3d 31,
  .win .black (.node 31 23 none (.line 3) (.line 4) [])
    0x1f0d1f3d1f3d1f3d1f3d1f151f3d1f3d1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf08001f971fbb1fbf1fbf1fbf1fbf1fbf003f0c011f8f1f8f1f8f1f8f1f8f1f8f0c010040003a1fbf1fbf1fbf1fbf1fbf0c001f391f3d1f3d1f3d1f3d1f3d1f3d 14,
  .lost .white (.line 1) []
    0x0f7d10000020037d037d037d037d037d0e80000203ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 62,
  .win .black (.node 51 48 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401f8f1f8f1f8f1f8f080000010001003f1fbf1fbf1fbf1fbf1fbf1fbb0a011f8e1fbf1fbf1fbf1fbf1fbf0a011fbb1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 56 49 none (.line 5) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d00200fff0fff0fff0fff0fff00200f8103ff0fff0fff0fff0fff0eff05ff002110000fff0fff0fff0fff05fe0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .white (.node 18 17 none (.line 1) (.line 5) [])
    0x0f7d057d0f7d0f7d0f7d0f7d037d0f7d0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0e800fff0fff0fff0fff0eff057f0031100003ff03ff03ff03ff03ff00200f8103ff0fff0fff0fff0fff0eff002803ff05ff0f7d0f7d0f7d0f7d0f7d0e7d037d0e7d 24,
  .win .black (.node 49 57 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d00400c01003d1f0d1fbf0c000c010c010c011f850c001f911fbf1fbf1fbf1f971f921f8b1f8b1f931fbf1fbf1f971fbf1fbf1f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1f8f1f8f1fbf1f971fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f0d1f3d 59,
  .win .black (.node 39 45 none .knight (.knight 45) [])
    0x1f3d0c001f3d1f3d1f3d1f3d1f3d1f3d00400c011fbf1fbf1fbf1fbf1fbf1fbf0c011fbf003f1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .black (.node 30 14 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1fbf1fbb08001fbb0a011fbf1fbf1fbf1fbf1f9700010a011fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8e1fbf1fbf1f151f0d1f151f391f3d1f3d1f3d1f3d 15,
  .win .black (.node 2 17 none .knight (.knight 17) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003f0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf003e1f3d1f3d1f3d1f3d0c0001000c010040 0,
  .win .white (.node 19 28 none (.line 4) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d05ff0fff0fff0fff0fff0fff05ff0fff0fff05ff0e800fff0eff05ff0fff0fff0fff0eff057f100000310eff0fff0fff03ff03ff03ff0f8100300fff0fff0fff0fff0eff05ff03ff00200eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff057d0f7d0f7d037d0f7d0f7d057d0f7d 36,
  .win .black (.node 42 24 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf08001fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb00011f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb0a0100401fbf1fbf1fbf1fbf1fbf0a00003a1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 16,
  .lost .white (.line 0) []
    0x057d003000310e7d0f7d0f7d0f7d0f7d03ff002010000fff0fff0fff0fff0fff05ff03ff05ff0e800fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05fe0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 53,
  .win .white (.node 45 31 none (.line 5) (.line 0) [])
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff00200fff0fff0fff0fff0fff003000010eff0fff0fff0fff0fff0fff0f8110000fff0fff0fff0fff0fff0fff03ff05ff0eff00300fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff037d0f7d0f7d057d0f7d0f7d0f7d0f7d 30,
  .win .white (.node 12 11 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff0fff0eff057f003110000e800fff03ff03ff03ff00200f81003103ff03ff0f7d0f7d0e7d057d037d057d0e7d0f7d 18,
  .lost .white (.knight 42) []
    0x0f7d0030003100310031003110000f7d0fff0fff0fff0fff0fff0f800f800fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .win .black (.node 53 55 none (.line 0) (.line 3) [])
    0x004000141f391f3d1f3d1f3d1f3d1f3d003f00010c001f8f1f8f1f8f1f8f1f8f1f8f0a011fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 61 54 none (.line 5) (.line 2) [])
    0x1f151f0d08001f391f3d1f3d1f3d1f3d1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f9500400a011fbb1fbf1fbf1fbf1fbf003a1fbf1fbb08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 46,
  .lost .black (.line 1) [(4014, (.node 61 62 none (.line 0) (.line 1) [])), (4014, (.node 61 62 none (.line 0) (.line 1) []))]
    0x00400c0108001f0d1f0d1f0d1f0d1f0d1f911f851f851f901fbb1fbf1fbf1fbf1f931fbb01001f931fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0c001f8f1f971fbf1fbf1fbf1f8e1f8f0c010c000c001f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .win .white (.node 45 31 none (.line 5) (.line 0) [])
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff00200fff0fff0fff0fff0fff003000010eff0fff0fff0fff0fff0fff0f8110000fff00280fff0fff0fff0fff03ff05ff0eff0fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff037d0f7d0f7d057d0f7d0f7d0f7d0f7d 30,
  .lost .black (.line 1) [(3994, (.node 61 62 none (.line 0) (.line 1) [])), (3994, (.node 61 62 none (.line 0) (.line 1) []))]
    0x00400c0108001f0d1f0d1f0d1f0d1f0d1f911f851f851f901fbb1fbf1fbf1fbf1f931f8b01001f931fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 45 54 none (.line 4) (.line 1) [])
    0x057d037d00400e7d0f7d0f7d0f7d0f7d10000f8103ff03ff03ff03ff03ff03ff05ff03ff00200eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03fe0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 55,
  .lost .black (.line 1) [(4006, (.node 61 62 none (.line 0) (.line 1) [])), (4006, (.node 61 62 none (.line 0) (.line 1) []))]
    0x00400c0108001f0d1f0d1f0d1f0d1f0d1f911f851f851f901fbb1fbf1fbf1fbf1f931f8b01001f931fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .black (.line 6) []
    0x1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f0c0108001f8f1fbf1fbf1fbf1fbf003a00400c011f951fbf1fbf1fbf1fbf1fbf1fbb0c001fbb1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 18,
  .lost .white (.line 0) [(137, (.node 3 2 none (.line 1) (.line 0) []))]
    0x0f7d0f7d0f7d0f7d037d037d0f7d0f7d05ff0fff0fff0fff03ff03ff0fff0fff05ff05ff0fff0fff03ff03ff0fff0fff05ff05ff05ff0fff03ff03ff0fff0fff0fff05ff05ff05ff03ff03ff0fff0fff0fff0fff05ff04ff00ff02ff002004ff0fff0fff0eff047f007f017f027f047f037d037d037d037d0030003100311000 0,
  .win .black (.node 12 13 none (.line 0) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f970a000a001fbb1fbf1fbf1fbf1f8f0801003f08001f8f1f8f1f8f1f8f1f3900401f0d1f151f391f3d1f3d1f3d 6,
  .win .black (.node 10 2 (some .queen) .push (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf004000800c001fbf1f3d1f3d1f3d1f3d0c01000108001f3d 11,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0c000c0100801f0d1f0d1f0d1f0d1f0d1f0d0c000040 0,
  .lost .black (.knight 10) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf01000a01003e1f3d1f3d1f3d1f3d1f3d1f3d003c0040 0,
  .win .white (.node 58 59 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d10000f010030037d037d0fff0fff0fff002903ff05ff0eff0fff0fff002800290eff03ff0eff05ff0fff0fff00290fff0fff03ff0fff0fff05ff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 60,
  .lost .white (.line 1) [(83, (.node 0 1 none (.line 0) (.line 1) [])), (83, (.node 0 1 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d0f7d037d037d0f7d05ff0fff0fff0fff0fff03ff03ff0fff05ff05ff0fff0fff0fff03ff03ff0fff0fff05ff05ff0fff0fff03ff03ff0fff0fff0fff05ff05ff05fe03ff03ff0fff0fff0fff0fff05ff0eff00ff02ff04ff0fff0fff0fff0eff00310031003100300f7d0f7d0f7d0f7d1000003100310030 3,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0eff002803ff03ff03ff03ff03ff03ff03ff03ff00200fff0fff0fff0fff0fff0eff05ff10000fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff00040fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 24,
  .win .black (.node 50 54 none (.line 0) (.line 3) [])
    0x1f1500401f151f391f3d1f3d1f3d1f3d1f8f003f00010001000108001f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf01001f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf01001fbf1fbb1f971f8f0a001fbb1fbf1fbf1f0d1f0d1f0d080000401f3d1f3d1f3d 3,
  .win .white (.node 42 24 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d037d0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff00200eff03ff0fff0fff0fff0fff0fff0eff000103ff0fff0fff0fff0fff0fff0fff00300f810fff0fff0fff0fff0fff0eff05ff10000fff0fff0fff0fff0fff05ff0eff0fff0f7d0f7d0f7d0f7d057d0f7d00300f7d 16,
  .win .white (.node 39 55 none (.line 2) (.line 5) [])
    0x037d10000e7d0f7d0f7d0f7d0f7d0f7d0f810031003100200fff0fff0fff0fff000105ff0eff0fff0fff0fff0fff0fff00200eff05ff0fff0fff0fff0fff0fff03fe0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 62,
  .win .white (.node 35 32 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d00280f7d0f7d0f7d0fff0fff0fff0fff0fff00290e800fff0fff0fff0fff0fff0fff0eff0029100003ff03ff03ff03ff0030000100010f810fff0fff0fff0fff0fff0eff05ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0f7d0f7d0f7d057d0f7d0f7d0f7d037d 40,
  .lost .white (.line 1) [(101, (.node 0 1 none (.line 0) (.line 1) [])), (101, (.node 0 1 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d0f7d037d037d0f7d05ff0fff0fff0fff0fff03ff03ff0fff05ff05ff0fff0fff0fff03ff03ff0fff0fff05ff0fff0fff0fff03ff03ff0fff0fff0fff05ff05ff05fe03ff03ff0fff0fff0fff0fff05ff04ff00ff02ff04ff0fff0fff0fff0eff00310031003100300f7d0f7d0f7d0f7d1000003100310030 3,
  .win .white (.node 41 48 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d10000fff0fff0fff0fff0fff0fff0fff0f810fff0fff0fff0fff0fff0029002003ff0fff0fff0fff0fff002900280eff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 56,
  .win .white (.node 41 9 none (.line 3) (.line 4) [])
    0x057d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff00200fff0fff0fff0fff05ff0fff0fff00010fff0fff0fff0fff0fff05ff0eff00010eff0fff0fff0fff0fff0004057f0001057f03ff03ff03ff03ff03ff03ff0f8103ff0f7d0f7d0f7d0f7d0e7d057d037d1000 0,
  .lost .white (.line 0) [(3956, (.node 62 61 none (.line 1) (.line 0) [])), (3956, (.node 62 61 none (.line 1) (.line 0) []))]
    0x037d0020003110000f7d0f7d0f7d0f7d04ff01ff01ff0eff0e800fff0fff0fff04ff02ff02ff04ff00280fff0fff0fff0fff03ff03ff0fff05ff0fff0fff0fff0fff03ff03ff0fff0fff05ff0fff0fff0fff03ff03ff0fff0fff0fff05ff0fff0fff03ff03ff0fff0fff0fff0fff05ff0f7d037d037d0f7d0f7d0f7d0f7d0f7d 60,
  .win .black (.node 50 55 none (.line 0) (.line 5) [])
    0x1f0d00401f391f3d1f3d1f3d1f3d1f3d003f000100010001000108001f8f1f8f08001f951fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 62,
  .win .black (.node 53 60 none (.line 6) (.line 0) [])
    0x1f0d1f0d1f0d003d00401f3d0a001f3d1fbf1fbb08001f8f0a011fbb1fbf1fbf1fbf1f971fbb1f8f1fbb0a001fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 59,
  .win .black (.node 5 23 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf003a0a011fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f00011fbb1fbf1fbf1fbf1fbf1fbf1f0d1f3908001f3d1f3d1f3d1f3d1f3d 31,
  .lost .black (.line 1) [(201, (.node 2 3 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1f8e1fbf1fbf1fbf1fbf1fbf1f971f931f8b1fbb1fbb1fbb1f971fbf1fbb0c010c010c001f821f971fbb1f3d1f3d00400c010c010c001f0d1f0d 5,
  .win .white (.node 32 42 none .knight (.knight 42) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff10000fff0fff0fff0fff0fff0f81003100310fff0fff0fff0fff0fff0fff003100040fff0fff0fff0fff0fff0fff003000310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .win .white (.node 42 14 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d057d0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff00200fff0fff0fff03ff0fff0fff00010fff0fff0fff000403ff0eff00010fff0fff0fff0fff057f03ff00010eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff057d037d057d0e7d0f7d0f7d0f7d0f7d 15,
  .win .white (.node 24 0 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff00280fff0fff00300fff0fff0fff0fff002800290eff00010fff0fff0fff0fff0fff0fff002900010f7d0f7d0f7d0f7d0f7d0f7d10000f01 1,
  .lost .white (.line 0) [(512, (.node 3 0 none (.line 1) (.line 3) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff002900280fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0eff00290fff037d037d037d037d0030000100011000 0,
  .win .black (.node 13 5 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1f971f971fbf1fbf1fbb1fbb1f8b1f931f971fbf1fbf1fbf001200060c001f931fbb1fbf1fbf1fbf00400c01003d1f0d1f0d1f0d1f0d1f0d 7,
  .win .black (.node 5 14 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf003a1fbf1fbf1fbf1fbf1fbf0c0100401f961fbb1fbf1fbf1fbf1fbf0c00003f1f8f1f8f1f8f1f8f1f8f1f8f1f151f0d08001f391f3d1f3d1f3d1f3d 22,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f9700401f971f3d1f3d1f3d1f3d1f3d1f0c08000c00 9,
  .lost .black (.line 0) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f01001f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f0d080000401f3d0a001f3d1f3d1f3d 5,
  .lost .black (.line 1) [(212, (.node 2 3 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1f8e1fbf1fbf1fbf1fbf1fbf1f971f931f8f1fbb1fbb1fbb1f971fbf1fbb0c010c010c001f821f931fbb1f3d1f3d00400c010c010c001f0d1f0d 5,
  .lost .black (.line 2) [(1596, (.node 32 24 none (.line 3) (.line 2) [])), (1596, (.node 32 24 none (.line 3) (.line 2) []))]
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f0d1fbf1fbf1fbf1fbf1f971f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1f931f931f8f1f8f1f8f1f8f1f8f1f8f1f8b1f8708001f8f1f8f1f8f1f8f1f8f1f8b1f850c011fbf1fbf1fbf1fbf1fbf1f930a0100401fbf1fbf1fbf1fbf1f9708001fbb1fbf1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 16,
  .win .white (.node 58 59 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d10000f010020003100300fff0fff0fff05ff03ff05ff0eff0fff0fff002805ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 60,
  .win .white (.node 10 58 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0f7d10000f01037d037d0fff0fff0fff0eff0031000100200eff0fff0fff0fff05ff0eff00010eff0fff0fff0fff05ff0fff0fff00010fff0fff0fff05ff0fff0fff0fff00010fff0fff05ff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00300fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 59,
  .win .white (.node 14 38 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0eff0fff0eff05ff0fff0fff0fff0fff057f0030057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff0580000105ff0eff0fff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0f7d037d0f7d0f7d0f7d057d0f7d0f7d 39]

theorem lib4_ok : lib4.all Entry.ok = true := by decide +kernel

end Chess.Box
