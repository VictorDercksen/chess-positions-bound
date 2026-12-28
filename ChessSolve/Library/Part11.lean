import ChessSolve.BoxLost

set_option maxRecDepth 100000

namespace Chess.Box

def lib11 : List Entry := [
  .win .white (.node 53 17 none (.line 7) (.line 0) [])
    0x0f7d00280f7d0f7d0f7d0f7d0f7d0f7d0fff0fff00200fff0fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff0fff00010eff03fe0eff0fff0fff0fff0fff0eff000103ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff03ff05ff0f7d0f7d0f7d0f7d057d0e7d037d0e7d 16,
  .win .white (.node 31 52 none (.line 6) (.line 3) [])
    0x0f7d0e7d057d1000057d00040f7d0f7d03ff03ff03ff0f8103ff03ff03ff03ff0fff0eff000103ff05ff0eff0fff0fff0fff00010eff03fe0eff05ff0fff0fff00200fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .white (.line 1) []
    0x0f7d0f7d10000030037d037d037d037d0030003105ff03ff05ff00040fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 43 22 none (.line 5) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf08001fbf1fbf1fbf1fbb1f8f1fbb00011fbf1fbf1fbf1fbf1f971f8f00011fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8e1fbf1fbf00400c011f951fbb1fbf1fbf1fbf1fbf1f390c001f391f151f3d1f3d1f3d1f3d 15,
  .win .black (.node 59 44 none .knight (.knight 44) [])
    0x1f3d1f3d00400c0101000c001f3d1f3d1fbf1fbf1fbf003e1fbf1fbf1fbf1fbf1fbf0a001fbf003f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .white (.node 15 39 none (.line 2) (.line 0) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0eff00200fff0fff0fff0fff0fff03ff002900310fff0fff0fff0fff0fff0f81100000310fff0fff0fff0fff0fff000105ff0eff0fff0fff0fff0fff0fff00010eff05ff0fff0fff0fff0fff0fff00200fff0fff05ff0fff0fff0fff0fff037d0f7d0f7d0f7d057d0f7d0f7d0f7d 38,
  .lost .white (.line 2) []
    0x037d037d037d0020037d037d037d037d0fff000405ff100005ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff00280fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 52,
  .win .black (.node 9 12 none (.line 0) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf01001f971f8e1f971fbb1fbf1fbf1f8f1f8f1f8f003f0001000108001f8f1f3d1f391f1500401f151f391f3d1f3d 4,
  .lost .black (.line 0) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f08001fbf1fbf1fbf1fbf1fbf1f971f8f00801fbb1fbf1fbf1fbf1fbf1f0d0c0000401f3d1f3d1f3d1f3d1f3d 5,
  .win .white (.node 55 54 none (.line 1) (.line 5) [])
    0x0028037d10000e000f7d0f7d0f7d0f7d00200f81003103ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 61,
  .lost .white (.line 3) [(2065, (.node 24 32 none (.line 2) (.line 3) []))]
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0fff0fff0fff05ff00200eff0fff0fff0fff0fff0fff0fff04ff0029100003ff03ff03ff03ff03ff02ff017f003103ff03ff03ff03ff03ff02ff01ff00200fff0fff0fff0fff0fff04ff05ff03ff0fff0fff0fff0fff05ff05ff0eff03ff0f7d0f7d0f7d057d057d0f7d0f7d037d 40,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c000c010c011fbb1fbf1fbf1fbf1fbf1fbb1f9700401f971f8f1f8f1f8f1f8f1f8f1f8f08001f8f1f3d1f3d1f3d1f3d1f390a001f0d1f15 17,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf01000c0100401f8f1f8f1f8f1f8f1f8f1f8f0c010c001fbf1fbf1fbf1fbf1fbf1fbb0c001f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 32,
  .win .white (.node 3 20 none .knight (.knight 20) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f810fff0fff0fff0fff0fff00300fff0f800fff0fff0fff0fff0f7d0f7d10000031000400300f7d0f7d 5,
  .win .white (.node 47 38 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0eff0fff0eff05ff0fff0fff0fff0fff00200030057f0eff0fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff05ff100005ff0eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff00280fff0fff05ff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d 30,
  .lost .white (.line 3) [(2097, (.node 24 32 none (.line 2) (.line 3) []))]
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0fff0fff0fff05ff00200fff0fff0fff0fff0fff0fff0fff04ff0029100003ff03ff03ff03ff03ff02ff017f003103ff03ff03ff03ff03ff02ff01ff00200fff0fff0fff0fff0fff04ff04ff03ff0fff0fff0fff0fff05ff05ff0eff03ff0f7d0f7d0f7d057d057d0f7d0f7d037d 40,
  .win .black (.node 2 1 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f961fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f00161f3d0c000c010c010c010c00003d0040 0,
  .win .black (.node 0 7 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf00401fbf08001fbf1fbf1fbf1fbf1fbf0c011f871f8b1f8f1f8f1f8f1f8f1f8f003d0001000100010001000100010c00 23,
  .win .white (.node 14 23 none (.line 4) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0e8000290fff0fff0fff0fff0fff100000290eff0fff0fff0fff0fff0fff0f8103fe0fff0fff0fff0fff0fff0fff03ff00200eff0fff0fff0fff0fff0fff037d0e7d057d0f7d0f7d0f7d0f7d0f7d 31,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f0c0c0000401fbf1fbf1fbf1fbf1fbb0a011f8f00141fbf1fbf1fbf1fbf0a011fbb1f8f1fbb1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .lost .white (.line 1) [(3807, (.node 58 59 none (.line 0) (.line 1) [])), (3807, (.node 58 59 none (.line 0) (.line 1) []))]
    0x0f7d0f7d1000003100310030037d037d0fff0eff00310031003000fe04ff0eff0fff05ff04ff02ff0eff0eff0eff05ff05ff05ff0fff03ff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 27 13 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb08001fbf1fbf1fbf1fbb1f971f8e00011fbb1fbf1fbf1fbf0c000c01003f1f8f1f8e1fbf1fbf1fbf1f391f1500401f151f391f3d1f3d1f3d 5,
  .win .black (.node 33 1 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1f971fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1f971fbf1fbf1fbf08001fbf1fbf1fbf1fbf1f971fbf1fbf00011fbf1fbf1fbf1fbf1fbf1f971fbb00011fbb1fbf1fbf1fbf1fbf1fbb1f9700011f971f3d1f3d1f3d1f3d1f0c1f0d003d0040 0,
  .win .black (.node 54 55 none (.line 0) (.line 2) [])
    0x1f0d1f1501001f3d1f3d1f3d1f3d1f3d003f0c001f8f1f8f1f8f1f8f1f8f1f8f00401f951fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb0c001fbb1f971fbf1fbf1fbf1fbb1f970c011f971fbb1fbf1fbf1fbf1f0d1f0d080000401f3d1f3d01001f3d 4,
  .lost .black (.line 0) []
    0x1f0d1f0d1f0d080000401f3d1f3d1f3d1fbf1fbb0a011f8f1f95003a1fbf1fbf1fbf0a001fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .win .white (.node 11 14 none (.line 0) (.line 4) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff00200fff0fff0fff0fff057f03ff002900310fff0fff0fff0fff03ff0f8100010001002003ff03ff03ff057d037d10000e7d0f7d0f7d0f7d0f7d 5,
  .win .white (.node 2 11 none (.line 4) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0fff05ff0eff0fff0eff05ff0fff0fff0fff0eff00310030057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff0f7d00300e7d057d037d00200e7d0f7d 12,
  .win .white (.node 52 38 none (.line 5) (.line 7) [])
    0x0f7d037d0f7d0f7d057d0f7d0f7d0f7d0e8003ff0eff00200fff0fff0fff0fff1000003100010eff0fff0fff0fff0fff03ff0f8100300fff0fff0fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0f7d037d0f7d0f7d0f7d057d0f7d0f7d 47,
  .win .white (.node 8 32 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0f7d057d057d0e7d0f7d0fff0fff0fff0fff0fff04ff0031100003ff03ff03ff03ff03ff02ff0031003103ff03ff03ff03ff03ff02ff00310f810fff0fff0fff0fff0fff04ff003000010fff0fff0fff0fff05ff0fff0eff00010fff0fff0fff05ff0fff0fff0fff00300f7d0f7d057d0f7d0f7d0f7d0f7d037d 48,
  .win .white (.node 37 53 none (.line 2) (.line 5) [])
    0x0e7d057d037d10000e7d0f7d0f7d0f7d03ff03ff0f8103ff003103ff03ff03ff0eff05ff0001002900310fff0fff0fff05ff0eff00200eff00200fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 60,
  .win .black (.node 46 14 none (.line 3) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1f961fbf1fbf08001fbf1fbf1fbf1f971fbf1fbf1fbf00011fbf1fbf1f971fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbf1f9700011f971fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f00401f0d0a001f391f3d1f3d1f3d1f3d 7,
  .win .black (.node 13 4 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f971fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971f931f8b1fbb1fbb08001fbf1fbf1fbb08001f871f861f931fbb1fbf1f0d1f0d1f0d003d0c0100401f3d1f3d 2,
  .win .black (.node 9 8 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a001f8f1fbf1fbf1fbf1fbf1fbf00800c00003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f151f391f0d1f391fbf1fbf1fbf1fbf01001f971f8f1f971fbf1fbf1f8e1f8f1f8f1f8f080000401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f961fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 40,
  .win .white (.node 8 0 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff00300fff03ff0fff0fff0fff0fff0fff00310fff03ff0fff0fff0fff0fff002800310fff03ff0fff0fff0fff0fff0fff00210eff03ff0fff0fff0fff0fff0fff0eff002900300f7d0f7d0f7d0f7d0f7d0f7d10000f01 1,
  .win .white (.node 43 34 none (.line 7) (.line 2) [])
    0x0f7d0f7d057d0f7d0f7d037d0f7d0f7d0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff002003ff057f0eff03ff03ff03ff03ff03ff0f8100300fff0fff0fff0fff0eff05ff100000310eff0fff0fff0fff05ff0e800fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 26,
  .lost .black (.knight 62) []
    0x1f0d01001f0d1f0d1f0d1f0d1f0d1f0d1f950c0008001fbb1fbf1fbf1fbf1fbf004008011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .win .white (.node 52 60 (some .queen) .push (.line 4) [])
    0x0f7d0f7d0f7d000100310f7d0f7d0f7d0fff0fff0020000210000fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 51,
  .win .black (.node 27 63 none (.line 4) (.line 0) [])
    0x003d00401f3d1f3d1f3d1f3d1f3d1f3d0c0100011fbb1fbf1fbf1fbf1fbf1fbf0c010a0100011fbf1fbf1fbf1fbf1fbf08001fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .lost .black (.line 3) [(3966, (.node 47 63 none (.line 2) (.line 0) []))]
    0x003d00401f3d1f3d1f3d1f3d1f3d1f3d00010c0008011fbb1fbf1fbf1fbf1fbf08001fbb1fbb0a001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .black (.node 9 8 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a011fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf0a011fbb0a001f8f1f8f1f8f1f8f1f8f1f8f0a010c00003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .white (.node 29 25 none (.line 1) (.line 0) [])
    0x0f7d0f7d057d0f7d0f7d0f7d037d0f7d0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f03ff03ff00200001000100010f8110000fff0fff0fff0fff0eff002903ff05ff0fff0fff0fff0fff00290eff03ff0eff0f7d0f7d0f7d00280f7d0f7d037d0f7d 24,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0e8005ff0fff0fff0fff0fff0fff1000057f00040fff0fff0fff0fff0fff002003fe0fff0fff0fff0fff0fff0fff03ff05ff0eff0fff0fff0fff0fff0fff037d0e7d057d0f7d0f7d0f7d0f7d0f7d 31,
  .lost .white (.line 4) []
    0x0f7d003000200031037d037d037d037d0eff05ff003110000eff0fff0fff0fff05ff0eff03ff00290fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 52,
  .win .black (.node 2 17 none .knight (.knight 17) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003f1fbf1fbf1fbf1fbf1fbf0c000c010c011fbf1f3d1f3d0c000c010c0101000c010040 0,
  .win .black (.node 29 53 none (.line 2) (.line 3) [])
    0x1f391f1500401f151f391f3d1f3d1f3d1f8f1f8f003f1f8f1f8f1f8f1f8f1f8f1fbb0a0100011f951fbb1fbf1fbf1fbf0a001fbb00011fbb1f971fbf1fbf1fbf1fbf1fbf08001fbf1fbf1f971fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .lost .black (.line 0) [(512, (.node 2 9 none (.line 6) (.line 0) [])), (75, (.node 2 9 none (.line 6) (.line 4) [])), (80, (.node 2 9 none (.line 6) (.line 4) [])), (74, (.node 2 9 none (.line 6) (.line 4) [])), (83, (.node 2 9 none (.line 6) (.line 4) [])), (92, (.node 2 9 none (.line 6) (.line 4) [])), (101, (.node 2 9 none (.line 6) (.line 4) [])), (110, (.node 2 9 none (.line 6) (.line 4) [])), (119, (.node 2 9 none (.line 6) (.line 4) [])), (72, (.node 2 9 none (.line 6) (.line 4) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f0d1f3d1f9f1fbf1fbf1fbf1fbf1f8f1f8f1fbf1f971f9f1fbf1fbf1fbf1f8f1f8f1fbf1fbf1f971f9f0a001fbf1f8f1f8f1fbf1fbf1fbf1f971f9f0a011f8b1f8f1fbb1fbf1fbf1fbf1f971f9b0a011f8b1f971f8f1f8f1f8f1f8b1f871f8f003f1f8b1f0d1f0d1f0d1f0d1f0908000c010040 0,
  .lost .black (.line 0) []
    0x1f0d1f0d0c0000401f3d1f3d1f3d1f3d1fbb1f951f8f0a011fbb1fbf1fbf1fbf1f971fbb1f8f0a010a011fbf1fbf1fbf1fbf1fbf0a011fbf1fbf0a001fbf1fbf1fbf0a001f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 60,
  .win .white (.node 13 14 none (.line 0) (.line 6) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff03fe0eff0fff0fff0fff0fff0fff057f03ff00400eff0fff0fff0fff0fff03ff0f81002003ff03ff03ff03ff03ff1000037d057d0e7d0f7d0f7d0f7d0f7d 7,
  .lost .white (.line 2) []
    0x037d0f7d0f7d057d0f7d0f7d0f7d0f7d03ff0eff05ff0fff0fff0fff0fff0fff03ff057f0eff0fff0fff0fff0fff0fff003003fe0fff0fff0fff0fff0fff0fff100000290eff0fff0fff0fff0fff0fff0fff0eff00290fff0fff0fff0fff0fff0fff00300fff00280fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 31,
  .lost .white (.line 0) [(3709, (.node 62 57 none (.line 1) (.line 0) [])), (3709, (.node 62 57 none (.line 1) (.line 0) []))]
    0x037d00300f7d037d037d037d003010000fff0fff0fff0fff0eff05fe03ff05ff0fff0fff0fff0fff0fff000403ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .black (.node 61 60 none (.line 1) (.line 0) [])
    0x1f0d1f0d0c00003d00401f3d1f3d1f3d1fbf1fbb0a001f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .win .white (.node 17 9 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff03fe0eff0fff0fff0fff0fff0eff00400020057f03ff03ff03ff03ff03ff03ff0f8103ff0f7d0f7d0f7d0f7d0e7d057d1000057d 1,
  .lost .white (.line 5) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff00300eff0fff0fff0fff0fff00300fff0031100003ff03ff03ff03ff03ff03ff002003ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 32,
  .lost .white (.line 7) [(4087, (.node 46 54 none (.line 2) (.line 7) [])), (4023, (.node 46 54 none (.line 2) (.line 3) []))]
    0x047d037d047d047d0f7d0f7d0f7d0f7d10000381017f02ff03ff03ff03ff03ff01ff002001ff02ff03ff03ff03ff03ff04ff003004ff04ff0fff0fff0fff0fff0eff0fff0eff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05fe0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 55,
  .win .black (.node 20 11 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb08001f8f1f971fbb1fbf1fbf1f8e1f8f1f8f003f1f8f1f8f1f8f1f3d1f3d1f391f1500401f1501001f3d 3,
  .win .black (.node 50 32 none (.line 7) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf08001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb00010c001fbf1fbf1fbf1fbf0a001fbf0040003f1fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1f3d1f3d1f3d1f151f3d1f3d1f3d1f0d 33,
  .win .white (.node 9 8 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff0eff003003fe0fff0fff03fe03ff03ff03ff00300f810f7d0f7d0f7d0f7d0f7d0e7d00281000 0,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff00280fff05ff0eff00200eff05ff00290fff0fff0eff057f0031057f0fff0fff0fff037d037d037d003010000f7d0f7d0f7d 3,
  .win .black (.node 14 15 none (.line 0) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbf1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8f0a011fbb0a001fbf1fbf1fbf1fbf003f0c000a011f8f1f8f1f8f1f8f1f8f00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .win .black (.node 53 60 none (.line 6) (.line 0) [])
    0x1f3d1f3d0c00003d00401f3d1f3d1f3d1fbf1fbb08001f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb0c001fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .win .black (.node 46 62 none (.line 2) (.line 0) [])
    0x1f0d003d0c010c0100401f3d1f3d1f3d1f9100011f851f811fbf1fbb1fbf1fbf1f930c001f8b1f8308001fbf1fbf1fbf1f971f8f1f8f1f8f1f971fbf1fbf1fbf1fbf1f8f1f8f1f8f1fbf1f971fbf1fbf1fbf1f8f1f8f1f8f1fbf1fbf1f971fbf1fbf1f8f1f8f1f8f1fbf1fbf1fbf1f971f3d1f0d1f0d1f0d1f3d1f3d1f3d1f3d 59,
  .lost .black (.line 7) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c001fbf1fbf1fbf1fbf1fbf1fbb00400c011f8f1f8f1f8f1f8f1f8f1f8f080108001fbf1fbf1fbf1fbf1fbf1fbb1f950a001f3d1f3d1f3d1f3d1f3d1f151f391f3d 25,
  .lost .white (.line 7) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff00300eff05ff0fff0fff0fff0eff10000031057f0eff0f7d0f7d0020037d037d0020037d037d 11,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0e7d057d1000057d03ff03ff03ff03ff03ff03ff003003ff0fff0fff0fff0fff0eff05ff000405ff0fff0fff0fff0fff05ff00040fff0eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .win .black (.node 10 1 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a001fbf1f8f1fbf1fbf1fbf1fbf1fbf0a001fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbb08000a011f971f0d1f0d1f0d1f0d1f0d1f0d003d0040 0,
  .win .black (.node 53 39 none (.line 5) (.line 2) [])
    0x1f0d1f3d1f3d1f151f3d1f3d1f3d1f3d1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f00011fbb1fbf1fbf1fbf1fbf1fbf003f0c010c010c001fbf1fbf1fbf1fbf00401f951fbb1fbf1fbf1fbf1fbf1fbf1fbf003a1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 31,
  .win .white (.node 22 23 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0f8000290fff0fff0fff0fff0fff100000290fff0fff0fff0fff0fff0fff0f8100300fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 31,
  .win .black (.node 34 58 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d0040003d1f0d1f0d1fbf1fbf1fbf1fbb1fbf00011f951fbb1fbf1fbf1fbf1fbf080000011fbb1f971fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf0c000a011fbf1fbf1fbf1fbf1f3d1f3d0040003c1f3d1f3d1f3d1f3d 5,
  .win .white (.node 4 18 none (.line 6) (.line 0) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff05ff0fff0fff05ff0eff0eff02ff04ff0f810fff0fff0eff047f0030003100010eff0fff0fff037d037d0030002810000f7d0f7d0f7d 3,
  .win .white (.node 57 50 none (.line 5) (.line 0) [])
    0x037d037d037d037d037d0020002810000fff0fff0fff0eff04ff0f8101ff04800fff0fff0fff05ff0eff0eff02ff04ff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .lost .white (.line 1) []
    0x0f7d10000030037d037d037d037d037d0eff05ff03ff05ff0eff0fff0fff0fff00310eff03ff000405ff0fff0fff0fff00300fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 62,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f391f1500401f151fbf1fbf1fbf1fbf1fbf1fbf08001f8f1fbf1fbf1fbf1fbf0a010a001f8f1f951fbf1fbf1fbf0a011fbf1fbb1f8f1fbb1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 57,
  .win .white (.node 28 10 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff00200eff03ff0eff05ff0fff0fff0fff0eff000103ff057f0eff0fff0fff03fe03ff03ff0f8103fe0fff0f7d0f7d0f7d0e7d057d100000280e7d 2,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff00280fff0fff0fff0fff0fff003000290fff0fff0fff0f7d0f7d0f7d10000f000f7d0f7d0f7d 4,
  .lost .black (.line 2) []
    0x1f0d1f3d1f3d1f3d1f151f151f3d1f3d1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbb1f971f971fbf1fbf1fbf1fbf1f8f1f931f931fbf1fbf1fbf1fbf1fbf0c001f871f8b1f8e1fbf1fbf1fbf1fbf0c011f851f8a1fbf1fbf1fbf1fbf1fbf00401fbf08001fbf1fbf1fbf1fbf1fbf1f3d1f391f3d1f3d1f3d1f3d1f3d1f3d 15,
  .win .white (.node 6 4 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff0fff0fff05ff000403ff002805ff0fff0fff0fff0eff057f03ff057f0eff0fff0fff037d003000010f0110000f7d0f7d0f7d 3,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff00200fff10000fff0fff0fff0fff0fff0fff03fe00300fff0fff0fff0fff0fff0eff002903ff0fff0fff0fff0fff0fff00280eff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 32,
  .lost .black (.line 3) [(2532, (.node 31 39 none (.line 2) (.line 3) [])), (2532, (.node 31 39 none (.line 2) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d1fbf1fbb08001f971fbf1fbf1fbf1fbf00400a011f931fbf1fbf1fbf1fbf1fbf0c011f871f8b1fbf1f8f1f8f1f8f1f8f08001f851f8b1f8f1f8f1f8f1f8f1f8f1f8f1f911f931fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971f971fbf1fbf1fbf1fbf1f0d1f3d1f3d1f151f151f3d1f3d1f3d 47,
  .win .white (.node 18 32 none (.line 6) (.line 2) [])
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d037d0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0eff057f03ff0fff0fff0fff0fff0030003100310f810fff0fff0fff0fff0fff0eff000110000fff0fff0fff0fff0fff00200e800fff0fff0fff0fff0fff05ff0fff0fff0fff0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d 24,
  .lost .white (.line 4) []
    0x0f7d057d0f7d0f7d0f7d0f7d037d0f7d0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff002803ff03ff03ff03ff03ff03ff002003ff0fff0fff0fff0fff0eff05ff003110000f7d0f7d0f7d0f7d057d0e7d037d0e00 8,
  .lost .black (.knight 10) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb1f9701001f971fbb1f8f1f8f1f8f1f8f1f8f01001f8f1f8f1f3d1f3d1f3d1f391f150a001f150040 0,
  .win .black (.node 9 8 none (.line 1) (.line 2) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f9710001f8f1f8f1f8f1f8f1f8f1f8f0c00003f1f3d1f3d1f3d1f3d1f3d1f3900140040 0,
  .win .black (.node 49 53 none (.line 0) (.line 3) [])
    0x1f391f1500401f151f391f3d1f3d1f3d1f8f1f8f003f00010001000108001f8f1fbb1f951f8f1f9501001fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 45 61 none (.line 2) (.line 0) [])
    0x1f0d1f0d003d00401f3d1f3d1f3d1f3d1fbb1f9500011f951fbb1fbf1fbf1fbf1f9701000c000a011f971fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .lost .black (.line 2) [(196, (.node 18 4 none (.line 5) (.line 0) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf01001fbb1fbf1fbb08001fbf1fbf1fbf1fbb1f970c0000011fbb1fbf1fbf1f0d1f0d1f0d00401f3d1f3d1f3d1f3d 4,
  .lost .white (.line 0) []
    0x0f7d057d0f7d0f7d0f7d0f7d037d0f7d0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff003000310031057f03ff03ff03ff03ff03ff03ff003010000fff0fff0fff0fff0eff05ff003005ff0f7d0f7d0f7d0f7d057d0e7d0f7d0e7d 16,
  .win .black (.node 47 54 none (.line 6) (.line 3) [])
    0x1f1500401f151f391f3d1f3d1f3d1f3d1f8f003f0c010c010c010c001fbf1fbf08001f8f1f941fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .white (.node 40 58 none (.line 4) (.line 2) [])
    0x0f7d0f7d0f7d003000310f01037d037d0fff0fff0fff0eff05ff100000010eff0fff0fff0fff05ff0eff0fff0eff00200fff0fff05ff0fff0fff00280fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 50,
  .lost .black (.line 2) []
    0x1f3d1f391f151f0d1f151f391f3d1f3d1fbf1fbf1f8e08001f8f1f8f1f8f1f8f1fbf1fbb0a0100401f951fbb1fbf1fbf1fbf08000c010c011fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 44,
  .win .white (.node 61 54 none (.line 5) (.line 2) [])
    0x057d037d00200e7d0f7d0f7d0f7d0f7d00300f8103ff03fe0fff0fff0fff0fff0031100005ff0eff0fff0fff0fff0fff0eff0fff0e8005ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 46,
  .win .black (.node 55 53 none (.line 1) (.line 5) [])
    0x1f391f151f0d00401f391f3d1f3d1f3d08000001003f1f8f0c011f8f1f8f1f8f1fbb1f951f8f0a010c011fbf1fbf1fbf1f971fbb1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 50 32 none (.line 7) (.line 1) [])
    0x1f3d1f3d1f3d1f3d0a001f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf08001fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb00011f8f1fbf1fbf1fbf1fbf0a001fbf0040003f1fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1f3d1f3d1f3d1f151f3d1f3d1f3d1f0d 33,
  .win .black (.node 37 55 none (.line 4) (.line 2) [])
    0x1f0d1f151f391f3d1f3d1f3d1f3d1f3d003f0c010c001fbf1fbf1fbf1fbf1fbf004000011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 47,
  .lost .black (.line 3) [(3836, (.node 42 60 none (.line 4) (.line 0) []))]
    0x1f0d1f0d1f0d00401f3d1f3d1f3d1f3d1fbf1fbb1f950c0000011fbb1fbf1fbf1fbf01001fbb1fbf1fbb08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .white (.node 49 50 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0e7d057d037d057d0e7d0fff0fff00280fff10000f81002003ff0fff0fff0fff0eff05ff003105ff0eff0fff0fff0fff05ff0eff00300eff05ff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 51,
  .win .black (.node 49 48 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d0a0000401fbf1fbf1fbf1fbf1fbf1fbf0c00003f1fbf1fbf1fbf1fbf1fbf0a000c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 58 61 none (.line 0) (.line 1) [])
    0x0f7d10000f01000100010020037d037d0e8005ff03ff00290eff0fff0fff0fff05ff0eff03ff0eff00280fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 62,
  .lost .black (.line 6) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1f971f8f1f961fbb1fbf1fbf1fbf1fbf1f8f0a0008001fbf1fbf1fbf1fbf1fbf00400a001f151f391f3d1f3d1f3d1f3d 7,
  .lost .black (.line 5) [(3704, (.node 42 49 none (.line 6) (.line 3) [])), (3128, (.node 42 49 none (.line 6) (.line 0) [])), (3177, (.node 42 49 none (.line 6) (.line 5) []))]
    0x1f3d1f3d1f3d1f151f391f051f0900401f8f1f8f1f8f1f8b1f871f8f00011f8b1f8f1f8f1f8f1f8f1f8b08001f8f1f851fbf1fbf1fbf1fbb0a001f8b1f841fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 56,
  .win .white (.node 12 14 none (.line 0) (.line 6) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0eff03fe0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff03ff0f810001002000310031003100301000037d057d0e7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 2 16 none (.line 6) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05fe0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0e80057f03ff0fff0fff0fff0fff0fff0fff10000f810fff0fff0fff0fff0fff0eff000100300f7d0f7d0f7d0f7d0f7d00200e7d0f7d 17,
  .win .white (.node 56 57 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d100000310f0100300fff0fff00300031003101ff01ff04ff0fff0fff0fff05fe04ff02ff02fe04ff0fff0fff0fff05ff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 59,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff00280004057f0eff0fff0fff0fff0fff03ff003003ff03fe0fff0fff0fff0fff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .win .white (.node 6 4 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff00280fff0fff05ff0fff0fff05ff000403ff002905ff0fff0fff0fff0eff057f03ff057f0eff0fff0fff037d003000010f0110000f7d0f7d0f7d 3,
  .lost .white (.line 1) [(407, (.node 14 15 none (.line 0) (.line 2) [])), (396, (.node 14 15 none (.line 0) (.line 2) [])), (389, (.node 14 15 none (.line 0) (.line 2) [])), (389, (.node 14 15 none (.line 0) (.line 2) [])), (388, (.node 14 15 none (.line 0) (.line 2) [])), (388, (.node 14 15 none (.line 0) (.line 2) [])), (387, (.node 14 15 none (.line 0) (.line 2) [])), (387, (.node 14 15 none (.line 0) (.line 2) [])), (386, (.node 14 15 none (.line 0) (.line 2) [])), (386, (.node 14 15 none (.line 0) (.line 2) [])), (385, (.node 14 15 none (.line 0) (.line 2) [])), (385, (.node 14 15 none (.line 0) (.line 2) [])), (384, (.node 14 15 none (.line 0) (.line 2) [])), (384, (.node 14 15 none (.line 0) (.line 2) [])), (399, (.node 14 15 none (.line 0) (.line 2) [])), (399, (.node 14 15 none (.line 0) (.line 2) [])), (397, (.node 14 15 none (.line 0) (.line 2) [])), (397, (.node 14 15 none (.line 0) (.line 2) [])), (404, (.node 14 15 none (.line 0) (.line 2) [])), (404, (.node 14 15 none (.line 0) (.line 2) [])), (411, (.node 14 15 none (.line 0) (.line 2) [])), (411, (.node 14 15 none (.line 0) (.line 2) [])), (418, (.node 14 15 none (.line 0) (.line 2) [])), (418, (.node 14 15 none (.line 0) (.line 2) [])), (425, (.node 14 15 none (.line 0) (.line 2) [])), (425, (.node 14 15 none (.line 0) (.line 2) [])), (432, (.node 14 15 none (.line 0) (.line 2) [])), (432, (.node 14 15 none (.line 0) (.line 2) [])), (20877, (.node 14 15 none (.line 0) (.line 2) [])), (16781, (.node 14 15 none (.line 0) (.line 2) [])), (12685, (.node 14 15 none (.line 0) (.line 2) [])), (8589, (.node 14 15 none (.line 0) (.line 2) [])), (20879, (.node 14 15 none (.line 0) (.line 2) [])), (16783, (.node 14 15 none (.line 0) (.line 2) [])), (12687, (.node 14 15 none (.line 0) (.line 2) [])), (8591, (.node 14 15 none (.line 0) (.line 2) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff002800280fff0fff0fff0fff0fff0f8100300fff0fff0fff0fff0fff0fff100000300f7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 48 51 none (.line 0) (.line 3) [])
    0x0f7d0f7d0e7d057d1000057d0e7d0f7d03ff03ff03ff03ff0f810001000100200fff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff000403fe0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .win .white (.node 43 52 none (.line 4) (.line 1) [])
    0x0f7d0e7d057d037d057d0e7d0f7d0f7d00280fff10000f8103ff03ff03ff03ff0fff0eff002803ff00200eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 53,
  .win .black (.node 55 15 none (.line 3) (.line 4) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d08001fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbb1f961fbf1fbf1fbf1fbf1fbf00011f971fbb1fbf1fbf1fbf1fbf1fbf003f0c010c001fbf1fbf1fbf1fbf1fbf1f0d00401f391f3d1f3d1f3d1f3d1f3d 6,
  .win .white (.node 27 24 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff057f003003ff03ff03ff03ff0020000100010f810fff0fff0fff0fff0fff0eff05ff10000fff0fff0fff0fff0fff05ff0e800fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 16,
  .win .white (.node 57 33 none (.line 3) (.line 5) [])
    0x0f7d0f7d0f7d057d0f7d0f7d00200f7d0fff0fff0fff0fff05ff0eff00010eff0fff0fff0fff0fff0eff057f000110000fff0fff0fff0fff0fff00200f8103ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05fe0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 40,
  .lost .white (.line 6) []
    0x0f7d0f7d0f7d0f7d0e7d057d037d057d03ff03ff03ff03ff03ff0031002003ff0fff0fff0fff0fff0eff100003ff00280fff0fff0fff0fff0fff002903ff0eff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 42,
  .lost .white (.line 2) []
    0x037d037d037d037d037d037d037d00300fff0fff0fff0fff0fff0028002910000fff0fff0fff0fff0fff00290eff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .win .black (.node 42 41 none (.line 1) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f151f391f0d1f391fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f0800003f1f8f1fbf1fbf1fbf1fbf1fbb0a010c0100401fbf1fbf1fbf1fbf0a001fbb1f8f003a1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 32,
  .win .white (.node 2 11 none (.line 4) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00300fff05ff0fff0fff05ff0eff0fff0eff05ff0fff0fff0fff0eff00311000057f0eff0fff0fff0fff0fff00300f8103ff03ff03ff0f7d0f7d0e7d057d037d00200e7d0f7d 19,
  .lost .white (.line 5) []
    0x0e7d017d027d10000e7d0f7d0f7d0f7d017f03ff00290029003103ff03ff03ff02ff002803ff01ff00200fff0fff0fff05ff02ff01ff0eff05ff0fff0fff0fff0eff03ff02ff05ff0fff05ff0fff0fff0fff03ff03ff0fff05ff0fff05ff0fff0fff03ff03ff0fff0fff05ff0fff05ff0f7d037d037d0f7d0f7d0f7d057d0f7d 60,
  .win .black (.node 9 12 none (.line 0) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1f8e1fbb1f971fbf1fbf1fbf01001f971f8f1f971fbb1fbf1fbf1f8f1f8f1f8f003f0001000108001f8f1f3d1f391f1500401f151f391f3d1f3d 4,
  .lost .black (.line 2) [(1076, (.node 24 16 none (.line 3) (.line 2) [])), (1076, (.node 24 16 none (.line 3) (.line 2) []))]
    0x1f3d1f151f151f151f3d1f3d1f3d1f0d1fbf1fbf1f971fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971f971f971fbb1f8f1fbf1fbf1fbf1fbf1f971f931f931f8f1f8f1f8f1f8f1f8f1f8f1f831f830c001f8f1f8f1f8f1f8f1f8f1f8b1f850c011fbf1fbf1fbf1fbf1fbf08001f810c011f3d1f3d1f3d1f3d1f3d1f111f110040 0,
  .lost .black (.line 2) []
    0x1f0d1f0d1f0d1f0d1f0d08001f0d1f0d1fbf1fbf1fbf1fbb1f9500401f951fbb1fbf1fbf1fbf1f971fbb1fbf01001f971fbf1fbf1f971fbf1fbf0a001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 50,
  .win .white (.node 41 57 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d037c037d037d0f0110000fff0fff0fff0fff0eff05ff000105800fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff05ff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0e8005ff0fff0fff0fff0fff0fff1000057f0eff0fff0fff0fff0fff0fff003003ff03fe0fff0fff0fff0fff0fff03ff05ff00040fff0fff0fff0fff0fff037d0e7d057d0f7d0f7d0f7d0f7d0f7d 31,
  .win .black (.node 14 15 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbb08001f971fbf1fbf1fbf1fbf00401f931f931fbf1fbf1fbf1fbf1fbf0c011f871f8b1f8f1f8f1f8f1f8f1f8f003f08001f8b1f8e1fbf1fbf1fbf1fbf1f0d1f111f111f3d1f3d1f3d1f3d1f3d 31,
  .win .white (.node 43 22 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff00200fff0fff0fff0eff03ff0eff00010fff0fff0fff0fff057f03ff00010eff0fff0fff0fff0fff10000f8103fe0fff0fff0fff0fff0fff05ff03ff05ff00040fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 23,
  .lost .white (.line 0) [(3128, (.node 58 57 none (.line 1) (.line 4) [])), (3696, (.node 58 57 none (.line 1) (.line 0) [])), (3696, (.node 58 57 none (.line 1) (.line 0) []))]
    0x037d037d037d037d037d0020000110000fff0fff0fff0eff04ff002801ff0eff0fff0fff0fff05ff0eff0eff02ff04ff0fff0fff05ff0fff0fff0fff00280fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf01001f8f1fbf1fbf1fbf1fbf1f970a001f8b1f8b1f931fbf1fbf1fbf1fbb1f931f871f871f931f3d1f3d1f3d1f3d00400c010c001f0d 3,
  .win .white (.node 2 3 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d037d037d0f7d0f7d0f7d0fff0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff05ff05ff0fff0fff03ff03ff0fff05ff05ff0fff05ff004002ff02ff04ff05ff0fff0fff0eff047f017f017f047f0eff0fff0f7d0f7d100000310f010030037d037d 5,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf0c001fbf003e0a011fbf1fbf1fbf1fbf1f3d1f3d00400c010c001f3d1f3d1f3d 5,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f0c1f0d0c0000401fbf1fbf1fbf1fbf1fbb0a011f8f00141fbf1fbf1fbf1fbf0a011fbb1f8f1fbb1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .white (.node 55 62 none (.line 6) (.line 0) [])
    0x037d0f0110000f7d00280f7d0f7d0f7d002003ff00290eff0fff0fff0fff0fff0eff03fe0eff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 6 7 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf004000161fbb1fbf1fbf1fbf1fbf1fbf003d0c000c001f3d1f3d1f3d1f3d1f3d 15,
  .win .black (.node 8 9 none (.line 0) (.line 1) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f970c001f971fbf1fbf01001fbf1fbf0040003f08001f3d1f3d1f3d1f3d1f391f151f0d1f15 10,
  .lost .black (.knight 10) []
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1f8f1f8f1f8f1f8f1f8f01001f8f000e1f3d1f3d1f3d1f391f1508001f3d0040 0,
  .lost .white (.line 0) []
    0x037d037d037d037d037d037d003010000fff0fff0fff0fff0eff05ff03ff00020fff0fff0fff0fff05ff0eff03ff00300fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 39 63 none (.line 2) (.line 0) [])
    0x0f0110000f7d0f7d0f7d0f7d0f7d0f7d00010fff0eff0fff0fff0fff0fff0fff000100200fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .white (.node 9 16 none (.line 6) (.line 3) [])
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff003000310eff0fff0fff0fff0fff0fff0fff0eff057f100003ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff002003ff0f7d0f7d0f7d0f7d0f7d00280e7d037d 24,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00040fff0eff05ff0fff0fff0fff0fff057f0004057f0eff0fff0fff0fff0fff03ff003003ff03ff03ff03ff03ff03ff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .win .black (.node 24 0 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf0a001fbb00011fbf1fbf1fbf1fbf1fbf1fbb0a0100011f3d1f3d1f3d01001f3d1f3d0040003d 1,
  .win .black (.node 14 54 none (.line 2) (.line 1) [])
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d0040003f0c001fbf1fbf1fbf1fbf1fbf1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbf1fbf00011fbf1fbf1f961fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .black (.node 26 58 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f0c003d00401f3d1fbf1fbf1fbf1fbb1f9500010a011fbb1fbf1fbf1fbf1f971fbb00011fbb08001fbf1fbf1f971fbf1fbf00011fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 57,
  .lost .black (.line 1) [(411, (.node 4 6 none (.line 0) (.line 1) [])), (411, (.node 4 6 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f0d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1f8f1fbf1fbf1fbf1f971fbf1fbf1f8f1f8f1fbf1fbf1f971f971fbf1fbf1f8f1f8f1fbf1f971f971f971fbf1fbf1f8f1f8f1fbf1f971f971fbf1f9308001f8b1f831f931f971fbf1fbf1f930c011f871f831f931fbb1fbf1fbf00400c0100010c001f0d1f0d1f0d1f0d 7,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1f8e1f971fbb0a001fbf1fbf1fbf1fbf0c000c0108010c001fbf1fbf1fbf1fbf00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 43 61 none (.line 4) (.line 1) [])
    0x0f7d10000f01037d037d037d037d037d0e8005ff003100010eff0fff0fff0fff05ff0eff00310eff00200fff0fff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .white (.node 34 33 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d057d0f7d0f7d037d0f7d0fff0fff0fff0fff05ff0eff03ff0e800fff0fff0fff0fff0eff057f003110000fff0fff0fff0030003100200f8103ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 40,
  .lost .white (.line 1) [(3583, (.node 62 63 none (.line 0) (.line 2) []))]
    0x10000030037d037d037d037d037d037d0fff00210eff0fff0fff0fff0fff0fff0fff003100290fff0fff0fff0fff0fff0fff00310fff00290fff0fff0fff0fff0fff00300fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0e8005ff0fff0fff0fff0fff0fff1000057f0eff0fff0fff0fff0fff0fff003003fe0fff0fff0fff0fff0fff0fff03ff05ff00040fff0fff0fff0fff0fff037d0e7d057d0f7d0f7d0f7d0f7d0f7d 31,
  .win .black (.node 43 57 none (.line 6) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d0a00003d1f0d1fbf1fbf1fbf1fbf1fbb0001080100401fbf1fbf1fbf1fbf08001fbb1f8f1fbb1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 48,
  .win .black (.node 35 8 none (.line 7) (.line 3) [])
    0x1f3d1f151f151f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf08001f971fbb1fbf1fbf1fbf1fbf1fbf1fbf00010c0100401fbf1fbf1fbf1fbf1f8e1f8b00010c011fbf1fbf1fbf1fbf1fbf1fbb0c00003f1f3d1f3d1f3d1f3d1f3d1f391f111f0d 24,
  .win .white (.node 30 54 none (.line 2) (.line 3) [])
    0x057d1000057d0e7d0f7d0f7d0f7d0f7d03ff0f8103ff03ff03fe0fff0fff0fff05ff000105ff0eff0fff0fff0fff0fff000400010eff05ff0fff0fff0fff0fff0fff00200fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 62,
  .win .white (.node 43 22 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff00200fff0fff0fff000403ff0eff00010fff0fff0fff0fff057f03ff00010eff0fff0fff0fff0fff10000f8103fe0fff0fff0fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 5 22 none .knight (.knight 22) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003f1fbf1fbf1fbf1fbf1fbf1fbf003e003e1fbf1fbf1fbf1fbf1fbf1fbf00400c0101000c010c010c010c001f3d 7,
  .lost .black (.line 1) [(24, (.node 48 0 none (.line 3) (.line 1) [])), (24, (.node 48 0 none (.line 3) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a011f8f1f3d1f3d1f3d1f3d1f3d1f3d00400c00 1,
  .win .black (.node 36 15 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbb00011fbf1fbf1fbf1fbf1fbf100000011fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8e1fbf1fbf1fbf1fbf1fbf00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .win .black (.node 9 8 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a001f8f1fbf1fbf1fbf1fbf1fbf00800c00003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbb0c010c001fbf1fbf1fbf1fbf00400a001fbb1fbf1fbf1fbf1fbf1fbf08001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f1f951fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f151f3d1f3d1f3d 47,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d100000300f7d0f7d0fff0fff0fff0f80002900290fff0fff0fff0fff0fff00290fff0fff00280fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .win .white (.node 60 53 none (.line 5) (.line 7) [])
    0x0e001000037d00200e7d0f7d0f7d0f7d03ff00310f8103ff03ff03ff03ff03ff0eff05ff003105ff0eff0fff0fff0fff05ff0eff00300eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .white (.node 18 0 none (.line 7) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff00280fff00310fff0fff0fff0fff0fff0fff00200eff0fff0fff0fff0fff0fff0fff0eff00011000037d037d037d037d037d037d037d0f01 8,
  .win .white (.node 40 48 none (.line 2) (.line 7) [])
    0x0f7d0f7d0f7d0f7d0f7d0e001000037d0fff0fff0fff0fff0fff03fe00310f810fff0fff0fff0fff0fff0eff05ff00200fff0fff0fff0fff0fff05ff0eff00300fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .lost .white (.line 6) []
    0x0f7d0f7d0f7d0f7d0f7d0030003100200fff0fff0fff0fff0fff0eff100003ff0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0fff0fff00400fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 49,
  .win .black (.node 0 4 none (.line 0) (.line 1) [])
    0x1f3d1f0d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f8f1fbf1fbf1fbf1f971fbf1f8f1fbf1f8f1fbf1fbf1f971f971fbf1f8f1fbf1f8f1fbf1f971f971fbf1f931f8b1fbb1f8b1f931f971fbf1fbf1f930c010c001f831f931fbb1fbf1fbf00400c010c01003d0001000100010c00 7,
  .win .black (.node 45 61 none (.line 2) (.line 0) [])
    0x1f0d1f0d003d00401f3d1f3d1f3d1f3d1fbb1f9500011f95003a1fbf1fbf1fbf1f9701000c001fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .lost .black (.line 5) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f961fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f003a1fbf1fbf1fbf1fbf1fbb1f970c0100401fbf1fbf1fbf1fbf1fbf0c0008001f8f1f3d1f3d1f3d1f3d1f391f151f0d1f15 16,
  .win .white (.node 17 8 none (.line 7) (.line 2) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0eff002003ff0fff0fff0fff0fff0fff0fff00300f810f7d0f7d0f7d0f7d0f7d00300f7d1000 0,
  .win .black (.node 61 60 none (.line 1) (.line 0) [])
    0x1f0d1f0d0c00003d00401f3d1f3d1f3d1fbf1fbb0a001f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .lost .black (.line 7) []
    0x1f3d1f3d003800401f0d1f151f391f3d1f8f1f8f1f8f0c0108001f8f1f8f1f8f1fbf1fbf1fbb1f950c011f951fbb1fbf1fbf1fbf1f971fbb0c001fbb1f971fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .white (.node 45 53 none (.line 2) (.line 7) [])
    0x0e001000037d00280e7d0f7d0f7d0f7d03ff00310f8103ff03ff03ff03ff03ff0eff05ff002005ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 62,
  .win .black (.node 12 4 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1f8e08001fbf1fbf1fbf1fbf1fbb1f970c000a001fbb1fbf1fbf1f0d1f0d1f0d003d00401f3d1f3d1f3d 3,
  .win .black (.node 32 18 none (.line 5) (.line 1) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb08001fbf1fbf1fbf1fbb0c010c0000011fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1fbf1fbf1fbf003a1f951f8f1f951fbb1f3d1f3d1f3d1f151f391f0d1f391f15 19,
  .win .white (.node 9 16 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300eff0fff0fff0fff0fff0fff0fff0004057f100003ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff002003ff0f7d0f7d0f7d0f7d0f7d057d0e7d037d 24,
  .lost .white (.knight 53) []
    0x1000057d037d057d0e7d0f7d0f7d0f7d0fff0030000403fe0fff0fff0fff0fff0eff05ff002805ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 1) [(3583, (.node 62 63 none (.line 0) (.line 2) []))]
    0x10000030037d037d037d037d037d037d0fff00210eff0fff0fff0fff0fff0fff0fff003100290fff0fff0fff0fff0fff0fff00310fff00280fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 22 62 none (.line 2) (.line 1) [])
    0x0040003d1f0d1f0d1f0d1f0d1f0d1f0d0a0000011f951fbb1fbf1fbf1fbf1fbf1fbb00011fbb1f961fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 53 60 none (.line 6) (.line 0) [])
    0x1f3d1f3d0c00003d00401f3d1f3d1f3d1fbf1fbb08001f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb0c001fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .lost .black (.line 1) [(3828, (.node 58 59 none (.line 0) (.line 1) [])), (3828, (.node 58 59 none (.line 0) (.line 1) [])), (24308, (.node 58 59 none (.line 0) (.line 1) [])), (20212, (.node 58 59 none (.line 0) (.line 1) [])), (16116, (.node 58 59 none (.line 0) (.line 1) [])), (12020, (.node 58 59 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d00400c0108001f0d1f0d1fbf1fbf1fbb1fbb1f851f851f911fbb1fbf1fbf08001f931f8b1f8b1f931f971fbf1fbf1f971fbf1f8f1f8f1fbf1f971fbf1f971fbf1fbf1f8f1f8e1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 60,
  .win .white (.node 17 10 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff00280fff0fff0fff0eff057f03ff00200eff0fff0fff00280fff10000f8103ff03ff0f7d0f7d0f7d0e7d057d037d057d0e7d 11,
  .win .white (.node 61 60 none (.line 1) (.line 0) [])
    0x037d037d00300f0110000f7d0f7d00040fff0eff05ff03ff00290eff0fff0fff0fff05ff0eff03ff0eff00290fff0fff05ff0fff0fff03ff0fff0fff00280fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 59,
  .lost .white (.line 0) [(68, (.node 10 1 none (.line 7) (.line 0) [])), (68, (.node 10 1 none (.line 7) (.line 0) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00300fff0fff0fff0fff0fff05ff0eff00310eff0fff0fff0fff0fff0eff00200031057f037d037d037d0f7d037d037d00301000 0,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3908001f0d1f8f1f8f1f8f1f8f1f8f1f8f0c010c001fbf1fbf1fbf1fbf0c001fbf0c0100401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 40,
  .win .white (.node 20 6 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff002800280fff0fff0fff0eff0fff002900200fff0fff0fff0fff057f0fff00010eff0fff0fff0fff0fff10000f01037d037d037d037d037d037d 7,
  .win .white (.node 39 63 none (.line 2) (.line 0) [])
    0x0f0110000f7d0f7d0f7d0f7d0f7d0f7d000100290eff0fff0fff0fff0fff0fff00010eff00210fff0fff0fff0fff0fff00300fff003000280fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .white (.node 13 20 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00280fff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff0fff0eff057f100000280eff0fff0fff03ff03ff03ff0f8103ff03ff03ff03ff0fff0eff002003ff05ff0eff0fff0fff0f7d057d0e7d037d0e7d057d0f7d0f7d 28,
  .win .white (.node 25 24 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff057f003003ff03ff03ff03ff03ff03ff00300f810fff0fff0fff0fff0fff0eff058010000fff0fff0fff0fff0fff0fff0e800fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 16,
  .lost .black (.line 3) [(4031, (.node 47 63 none (.line 2) (.line 0) []))]
    0x00401f3d1f3d1f3d1f3d1f3d1f3d1f3d00010a011fbb1fbf1fbf1fbf1fbf1fbf0c000a010a011fbf1fbf1fbf1fbf1fbf0a001fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .black (.line 7) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d00401fbf10001fbf1fbf1fbf1fbf1fbf0c010a001fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .white (.node 25 24 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d037d0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff003003ff0fff0fff0fff0fff0fff0eff003103ff03ff03ff03ff03ff03ff03ff00300f810fff0fff0fff0fff0fff0eff002110000fff0fff0fff0fff0fff00290eff0fff0f7d0f7d0f7d0f7d00280f7d0f7d0f7d 16,
  .lost .white (.line 7) [(4087, (.node 46 47 none (.line 0) (.line 3) []))]
    0x0e7d007d047d057d0f7d0f7d0f7d0f7d10000031007f02ff03ff03ff03ff03ff0381002002ff03ff03ff03ff03ff03ff01ff003004ff0eff0fff0fff0fff0fff02fe0eff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 55,
  .lost .white (.line 6) []
    0x0f7d0004037d037d00310020037d037d0fff0fff0fff0eff1000003105ff0eff0fff0fff0fff0fff0eff00300eff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 51,
  .win .black (.node 21 14 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8e1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f08001fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f151f0d10001f391f3d1f3d1f3d1f3d 15,
  .win .black (.node 6 22 none (.line 2) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbb0c010a011fbf1fbf1fbf1fbf1fbf1f970c0100401fbb1fbf1fbf1fbf1fbf1f8f003f0c011f8f1f8f1f8f1f8f1f8f1f9500011f951fbb1fbf1fbf1fbf1fbf1f3908001f391f151f3d1f3d1f3d1f3d 29,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d0a0000381f3d1fbf1fbf1fbf1fbf1fbf1fbb0a0100401fbf1fbf1fbf1f8e1f8f1f8f1f8f0c001fbf1fbf1fbf1fbf1fbf1fbb1f951f8e1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d 48,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf0c000c010c011f971f8f0a001fbb1f3d1f3d1f3d1f3d00400c001f0d1f0d 3,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f0c080000401fbf1fbf1fbf1fbf1fbb1f950c011f951fbf1fbf1fbf1fbf1f971fbb0c011fbb1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf1f971fbf1fbf1fbf1fbf0c011fbf1f971fbf1fbf1fbf1fbf1fbf0c011fbf1f3d1f3d1f3d1f3d1f3d1f3d0c001f3d 56,
  .win .white (.node 22 6 none (.line 3) (.line 0) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05fe0fff0fff0fff0eff00200eff05ff0fff0fff0fff0fff00280001057f0e800fff0fff0fff0fff037d0f0110000f7d0f7d0f7d0f7d0f7d 5,
  .win .white (.node 53 52 none (.line 1) (.line 5) [])
    0x0f7d0e7d057d037d10000e000f7d0f7d0fff003000200f81003103ff03ff03ff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 59,
  .win .black (.node 33 32 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f151f111f1100401f8f1f8f1f8f1f8f1f8f1f830c010c011f8f1f8f1f8f1f8f1f8f1f8b0c010c011f8f1f8f1f8f1f8f1f8f1f830c00003f1fbf1fbf1fbf1fbf1f971f930c001f8f1fbf1fbf1fbf1f971f971fbf1fbb1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1f3d1f151f151f3d1f3d1f3d1f3d1f0d 56,
  .lost .black (.line 2) [(64, (.node 8 0 none (.line 3) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a011fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a0100801f8f1fbf1fbf1fbf1fbf1fbf1fbb0a010c001f3d1f3d1f3d1f3d1f3d1f3d1f3d0040 0,
  .win .white (.node 38 47 none (.line 4) (.line 3) [])
    0x0f7d0e00057d0f7d0f7d0f7d0f7d0f7d1000057f0eff0fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03ff03ff03ff03ff00200eff0fff0fff0fff0fff0fff03ff0eff00290fff0fff0fff0fff0fff03ff0fff0fff00290fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d037c037d037d002000300fff0fff0fff0fff0eff05ff100005ff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff05ff0fff0fff00280fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 49,
  .lost .white (.line 1) []
    0x0f7d0f7d10000030037d037d037d037d0fff0eff002903ff05ff0eff0fff0fff0fff00210eff03ff0eff05ff0fff0fff002800310fff03ff0fff0fff05ff0fff0fff00300fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 46 62 none (.line 2) (.line 1) [])
    0x0040003d0c010c001f3d1f3d1f3d1f3d1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1fbf1f8f0a011fbf1f971fbf1fbf1fbf1fbf1f8f1fbf0a001fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 10 3 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0a011fbb1fbf1fbb1f971fbf1fbf1fbf003a0a011f8e08001fbb1fbf1f3d1f3d1f3d0040003d1f0d1f0d1f0d 4,
  .win .white (.node 9 1 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d037d037d0f7d0fff0fff0fff0fff0fff03ff03ff0fff05ff0fff0fff0fff0fff03ff03ff0fff0fff05ff0fff0fff0fff03ff03ff0fff0fff0fff05ff0fff0fff03ff03ff0fff0fff0fff0fff05ff002802ff02ff04ff0fff0fff0fff0030047f017f0030047f0f7d0f7d0f7d0f7d100000310f01037d 3,
  .win .white (.node 39 47 none (.line 2) (.line 3) [])
    0x1000047d047d0f7d0f7d0f7d0f7d0f7d0031003102ff03ff03fe0fff0fff0fff0f81003102ff03ff03ff03ff03ff03ff0030003104ff0fff0fff0fff0fff0fff03ff003005ff05ff0fff0fff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff037d0f7d0f7d0f7d0f7d057d057d0f7d 63,
  .win .black (.node 21 14 none (.line 5) (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf08001fbf1fbf1f971fbf1fbf1fbf1fbb0c011fbb1f971fbf1fbf1fbf1fbf00400c010a001fbb1fbf1fbf1fbf1fbf000e003f1f8f1f8f1f8f1f8f1f8f1f8f1f151f0d1f151f391f3d1f3d1f3d1f3d 23,
  .win .white (.node 41 40 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d057d0e7d037d0fff0fff0fff0fff0fff0eff057f03ff0fff0fff0fff0fff0fff03fe00300f810fff0fff0fff0fff0fff0eff002910000fff0fff0fff0fff0fff00290e800fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0f7d0f7d00280f7d0f7d0f7d0f7d0f7d 32,
  .win .black (.node 3 18 none .knight (.knight 18) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003f1fbf1fbf1fbf0c000c010c010c010c011fbf1fbf1f3d1f3d1f3d0c0001000c0100401f3d 1,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d004008001f0d1f0d1f0d1fbf1fbf1fbb0a001f8f1f951fbb1fbf1fbf1fbf1fbf0a011f8f1fbb1f971fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1f971fbf1fbf1fbf1fbf1f8f0a001fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 60,
  .win .white (.node 16 10 none .knight (.knight 10) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0f810fff00310f7d0f7d0f7d0f7d0f7d00400f7d1000 0,
  .win .black (.node 49 57 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f0c1f0d003d00401fbf1fbf1fbf1fbf1fbb1f950c001f951fbf1fbf1fbf1fbf1f971fbb08011fbb1fbf1fbf1fbf1f971fbf0a000c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 14 6 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff03ff00040fff0fff0fff0fff0fff0eff03ff0eff00280fff0fff0fff0fff057f003000290eff0fff0fff0fff0fff037d0f0110000f7d0f7d0f7d0f7d0f7d 5,
  .win .white (.node 0 1 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff000403ff0eff0fff0fff0fff0fff0e80057e03ff057f0f7d0f7d0f7d0f7d0f7d10000f010020 2,
  .win .white (.node 57 9 none (.line 3) (.line 0) [])
    0x057d0f7d0f7d0f7d0f7d0f7d00200f7d0fff05ff0fff0fff0fff0fff00010fff0fff0fff05ff0fff0fff0fff00010fff0fff0fff0fff05ff0fff0fff00010fff0fff0fff0fff0fff05ff0eff00010eff0fff0fff0fff0fff0eff057f0001057f03ff03ff03ff03ff03ff03ff0f8110000f7d0f7d0f7d0f7d0e7d057d0030057d 8,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d057d0e7d037d0fff0fff0fff0fff0fff0eff057f03ff0fff0fff0fff0fff00280fff100000200fff0fff0fff0fff0fff0eff05ff03ff0fff0fff0fff0fff0fff05ff000403ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0f7d0f7d057d0f7d0f7d0f7d0f7d037d 41,
  .win .black (.node 47 54 none (.line 6) (.line 3) [])
    0x1f1500401f151f391f3d1f3d1f3d1f3d1f8f003f0c010c010c010c001fbf1fbf08001f8f1f941fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .white (.node 20 11 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff05fe0fff0fff00310fff0fff05ff0fff0fff05ff0eff00310eff05ff0fff0fff0fff0eff00200031057f0eff0fff03ff03ff03ff03ff0f8103ff03ff03ff0f7d0f7d0e7d057d1000057d0e7d0f7d 3,
  .win .black (.node 33 17 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbb1fbf1fbf1fbf1fbf1fbb100000011f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951f3d1f3d1f3d1f3d1f151f391f0d1f39 16,
  .win .white (.node 55 37 none (.line 7) (.line 2) [])
    0x0020017d027d037d037d037d037d037d002801ff02ff03ff03ff03ff03ff03ff1000000104ff0fff0fff0fff0fff0fff0fff0e800f8105ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 47,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d1fbb1fbf0a001f971fbf1fbf1fbf1fbf1f971fbf1f971fbb1fbf1fbf1fbf1fbf004008001f8f1f8f1f8f1f8f1f8f1f8f1f951f8f0a011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 39,
  .lost .black (.line 2) []
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d0c0008001f8f1f8f1f8f1f8f1f8f1f8f0c0100401f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 46,
  .win .white (.node 53 62 none (.line 4) (.line 6) [])
    0x037d0f01003100200f7d0f7d0f7d0f7d1000002800200eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .white (.node 57 50 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0e00057d037d00200e7d0fff0fff0fff0fff10000f8103ff03ff0fff0fff0fff0eff0031003005ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 51,
  .win .white (.node 51 59 none (.line 2) (.line 0) [])
    0x037d037d037d037d0f01003110000f7d0fff0fff0eff04ff003001ff0fff0eff0fff0fff05ff04fe02ff02ff00200fff0fff05ff0fff0fff03ff03fe0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 57,
  .lost .white (.line 2) [(3010, (.node 55 47 none (.line 3) (.line 2) [])), (3010, (.node 55 47 none (.line 3) (.line 2) []))]
    0x037d047d0e7d0f7d0f7d0f7d0f7d0f7d003000200eff0fff0fff0fff0fff0fff0031003102ff03ff03ff03ff03ff03ff100004ff04ff0fff0fff0fff0fff0fff0fff0e8005ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 39,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d00300031003110000fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff002900280fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 27 10 none .knight (.knight 10) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf003f0a01003e1f3d1f3d1f3d1f3d1f3d1f3d003c0040 0,
  .win .black (.node 58 51 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f390c010c0008001f391f3d1fbf1fbf1fbf0040003f1f8f1f8f1f8f1fbf1fbf1fbb1f951f8f1f951fbb1fbf1fbf1fbf0c001fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 52,
  .win .white (.node 28 7 none (.line 5) (.line 0) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff00200fff0fff0fff0fff03ff002800010fff0fff0fff0fff0fff03ff00010eff0fff0fff0fff0fff0fff0f0110000f7d0f7d0f7d0f7d0f7d0f7d 6,
  .win .white (.node 11 20 none (.line 4) (.line 1) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0e80057f03ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff0fff0eff0031003000200eff0fff0fff0f7d057d0e7d0f7d0e7d057d0f7d0f7d 21,
  .win .white (.node 30 31 none (.line 0) (.line 3) [])
    0x0f7d00300f7d0f7d057d0f7d0f7d0f7d0fff00310fff05ff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff1000057f0eff0fff0fff0fff0fff0fff0f81003003ff03ff03ff03ff03ff03ff03ff05ff00040fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff037d0f7d0f7d057d0f7d0f7d0f7d0f7d 39,
  .win .white (.node 36 37 none (.line 0) (.line 1) [])
    0x0f7d0f7d037d0f7d0f7d057d0f7d0f7d00200eff03ff0eff05ff0fff0fff0fff0031002903ff057f0eff0fff0fff0fff003110000f81002003ff03ff03ff03ff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0f7d0f7d037d0f7d0f7d0f7d057d0f7d 38,
  .lost .white (.line 7) []
    0x0f7d10000031003100300f7d0f7d0f7d0fff0f8000280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .lost .white (.line 7) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0031003100200fff0fff0fff0fff100003fe00290eff0fff0fff0fff0fff037d0020037c0f7d0f7d0f7d0f7d0f7d 15,
  .lost .white (.line 3) [(974, (.node 7 15 none (.line 2) (.line 3) []))]
    0x0f7d0f7d0f7d0f7d0f7d057d057d057d0fff0fff0fff0fff05ff05ff05ff0fff0fff00300fff05ff05ff05ff0fff0fff0fff003105ff05ff05ff0fff0fff0fff1000003104ff05ff0fff0fff0fff0fff0031007f00ff03ff03ff03ff03ff03ff0031057f02ff03ff03ff03ff03ff03ff0030007d007d037d037d037d037d037d 31,
  .win .black (.node 11 17 none .knight (.knight 17) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf01001f950c001f951f3d1f3d1f3d1f3d1f150a001f3d0040 0,
  .win .white (.node 56 57 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d100000310f0100300fff0fff00300031003101ff01ff04ff0fff0fff0fff05ff04ff02ff02fe04ff0fff0fff05fe05ff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 59,
  .lost .black (.line 2) []
    0x1f0d1f3d1f3d1f3d1f3d1f151f3d1f3d1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf0c001f8f1f8f1f8f1f8f1f8f1f8e1fbf00400a010a001fbf1fbf1fbf1fbf1fbf1f3d1f390a001f3d1f3d1f3d1f3d1f3d 15,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f151fbf0c001fbf1fbf1fbf1f971f971fbf1fbf0c011fbf1fbf1f971f971fbf1fbf1fbf0c011fbf1f971f971fbf1fbf1fbf1fbf0c011f971f971fbf1fbf1fbf1fbf00400c011f931fbf1fbf1fbf1fbf1fbf0c011f871f8b1f8f1f8f1f8f1f8f1f8f0c001f051f081f3d1f3d1f3d1f3d1f3d 23,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f111f111f0d1f8f1f8f1f8f1f8f1f8f1f8b1f870c001f8f1f8f1f8f1f8f1f8f1f8b1f850c011fbf1fbf1fbf1fbf1fbf0a001f9100401fbf1fbf1fbf1fbf1fbf1f971fbb0a001fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d 32,
  .win .white (.node 18 16 none (.line 1) (.line 2) [])
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff00300fff0fff0fff0fff0fff0eff057f003103ff03ff03ff03ff03ff002000010f810fff0fff0fff0fff0fff0eff05ff10000f7d0f7d0f7d0f7d0f7d057d0e000f7d 8,
  .win .white (.node 19 26 none (.line 6) (.line 0) [])
    0x0f7d057d0f7d0f7d0f7d037d0f7d0f7d0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff057f0eff03ff03ff03ff03ff03ff0f81100000310fff0fff0fff0eff002003ff002900310fff0fff0fff05ff0eff03ff0eff00200f7d0f7d057d0f7d0f7d037d0f7d0f7d 25,
  .win .white (.node 62 53 none (.line 7) (.line 0) [])
    0x0e7d0020003000310e7d0f7d0f7d0f7d03ff03ff0f8110000fff0fff0fff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff002805ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 52,
  .win .black (.node 19 3 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1f971fbf1fbf1f971fbb0c001fbb1f971fbf1fbf1fbf1fbb1f9700011f970c010c001f0d1f0d1f0d1f0d003d00401f3d1f3d 2,
  .lost .black (.knight 53) []
    0x00401f3d1f3d1f3d1f3d1f3d1f3d1f3d0c010c0101001fbf1fbf1fbf1fbf1fbf0c010c011fbf1fbf1fbf1fbf1fbf1fbf0c010c001fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf0a001fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0a011f8f1f971fbf1fbf1fbf1fbf1fbf01000c0000401f3d1f3d1f3d1f3d1f391f151f0d1f15 8,
  .lost .black (.line 5) [(3704, (.node 42 49 none (.line 6) (.line 3) [])), (3128, (.node 42 49 none (.line 6) (.line 0) [])), (3177, (.node 42 49 none (.line 6) (.line 5) []))]
    0x1f3d1f3d1f3d1f151f391f051f0900401f8f1f8f1f8f1f8b1f871f8f00011f8b1f8f1f8f1f8f1f8f1f8b08001f8f1f851fbf1fbf1fbf1fbb0a001f8b1f851fbb1fbf1fbf1fbf1fbf1fbb1f8f1f8a1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 56,
  .win .white (.node 38 14 none (.line 3) (.line 6) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff00200fff0fff05ff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff1000037d057d00040f7d0f7d0f7d0f7d 7,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f391f151f0d1fbf1fbf1fbf1fbf1fbf1f8e1f8f08001fbf1fbf1fbf1fbf1fbf00800a0000401fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 40,
  .lost .white (.line 1) []
    0x0f7d0f7d1000002000400f7d0f7d0f7d0fff0e8005ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 61,
  .lost .black (.line 2) []
    0x1f0d1f391f3d1f3d1f3d1f3d1f3d1f3d1f8f0a001fbb1fbf1fbf1fbf1fbf1fbf08001f8f1f8f1f8f1f8f1f8f1f8f1f8f00401f951fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf01001fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 39,
  .win .black (.node 11 4 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf0a000a001f8f1fbb1f971fbf1fbf1fbf1fbb0a011f8f08001fbb1fbf1fbf1f3d1f3d0040003d1f0d1f0d1f0d1f0d 5,
  .win .black (.node 23 30 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f9700400c011fbb1fbf1fbf1fbf1fbf1f8f003f0c001fbf1fbf1fbf1fbf1fbf08001f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 38,
  .win .white (.node 21 49 none (.line 6) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d057d0fff0fff0fff0fff0fff00300f8103ff0fff0fff0fff0fff0eff0001100005ff0fff0fff0fff0fff00010eff0fff0e800fff0fff0fff00010fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 41,
  .lost .white (.line 1) [(3047, (.node 38 39 none (.line 0) (.line 3) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff00200fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff100000300fff0fff0fff0fff0fff0fff0f800fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .win .black (.node 35 56 none (.line 6) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d0040003d1fbf1fbf1fbf1fbf1fbf003a00010c011fbf1fbf1fbf1fbf1fbf00011fbb0c011fbf1fbf1fbf1fbf08001fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .win .white (.node 13 5 none (.line 3) (.line 0) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff000403ff0eff05ff0fff0fff0fff0eff057f0030057f0eff0fff0fff0fff037d037d0f0110000f7d0f7d00040f7d 4,
  .lost .white (.line 3) [(1057, (.node 8 16 none (.line 2) (.line 3) []))]
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0eff003110000fff0fff0fff0fff003000310030003103ff03ff03ff03ff03ff02ff01ff00300f7d0f7d0f7d0f7d0f7d047d047d037d 24,
  .win .black (.node 18 10 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb0c010c000c010c001fbf1fbf1fbf1fbf0040003f1f8f1f8f1f3d1f3d1f3d1f390c010c001f151f39 11,
  .win .black (.node 26 40 none (.line 6) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f391f0d1fbf1fbf1fbf1fbf1fbf1fbb0a001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb000100401fbf1fbf1fbf1fbf0c0008001fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d 32,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d00280f7d0f7d0f7d0fff0fff0fff0fff0fff00290eff0fff0fff0fff0fff0fff00040eff0029100003ff03ff03ff03ff03ff03ff03ff00300fff0fff0fff0fff0fff0eff05ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0f7d0f7d0f7d057d0f7d0f7d0f7d037d 40,
  .win .black (.node 21 23 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf00401f970a001fbf1fbf1fbf1fbf1fbf003f000108001f8f1f8f1f8f1f8f1f8f1f8f0a001fbb1fbf1fbf1fbf1fbf1fbf1f0d1f391f3d1f3d1f3d1f3d1f3d1f3d 31,
  .win .white (.node 22 4 none (.line 7) (.line 1) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05ff00300fff03ff0fff0fff0fff0fff0fff00200eff03ff0eff0fff0fff0fff0fff0eff000103ff00280eff0fff0fff0f7d0f7d10000f01037d037d037d037d 5,
  .lost .black (.line 3) []
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f9700401f971fbf1fbf1fbf0c000c010c0108001f8f1f3d1f3d1f3d1f3d1f391f151f0d1f15 17,
  .win .white (.node 45 63 none (.line 4) (.line 0) [])
    0x0f01003110000f7d0f7d0f7d0f7d0f7d01ff000104800e800fff0fff0fff0fff02ff02ff00200fff0fff0fff0fff0fff03ff03ff0fff05ff0fff0fff0fff0fff03ff03ff0fff0fff05ff0fff0fff0fff03ff03ff0fff0fff0fff05ff0fff0fff03ff03ff0fff0fff0fff0fff05ff0fff037d037d0f7d0f7d0f7d0f7d0f7d057d 61,
  .win .black (.node 44 60 none (.line 2) (.line 1) [])
    0x1f3d1f3d0040003d1f0d1f0d1f0d1f0d1fbf1fbb1f95000108001fbb1fbf1fbf1fbf1f970a010c001fbb1fbf1fbf1fbf1f971fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 16 32 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f151f111f1100401f8f1f8f1f8f1f8f1f8f1f830c010c011f8f1f8f1f8f1f8f1f8f1f8b0c010c011fbf1fbf1fbf1fbf1fbf1f930c00003f1fbf1fbf1fbf1fbf1f971fbb1f9100011fbf1fbf1fbf1f971fbf1f971fbb0c001fbf1fbf1f971fbf1f971fbf1fbf1f8f1f3d1f151f3d1f151f3d1f3d1f3d1f0d 56,
  .lost .black (.knight 10) []
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f0c001f971fbf1fbf1fbf1fbb1f971f8f0c011fbb1f8f1f8f1f8f1f8f1f8f01000c01000e1f3d1f3d1f3d1f391f151f0d1f150040 0,
  .win .white (.node 57 56 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d00300031003100300f010fff0fff0fff0fff0fff0eff05ff10000fff0fff0fff0fff0fff05ff00310fff0fff0fff0fff0fff05ff0fff00310fff0fff0fff0fff05ff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .win .white (.node 13 14 none (.line 0) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0eff05fe0fff0fff0fff0fff057f0004057f0eff0fff0fff0fff0fff03ff0f81003003ff03ff03ff03ff03ff057d100000280e7d0f7d0f7d0f7d0f7d 6,
  .win .white (.node 38 11 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff05ff0fff0fff00010eff03fe0eff05ff0fff0fff0fff0004000103ff057f0eff0fff03ff03ff03ff03ff0f8103ff03ff03ff0f7d0f7d0e7d057d1000057d0e7d0f7d 3,
  .lost .white (.knight 41) [(2682, (.node 49 57 none (.line 2) (.line 0) [])), (2650, (.node 49 57 none (.line 2) (.line 0) [])), (2659, (.node 49 57 none (.line 2) (.line 0) [])), (2648, (.node 49 57 none (.line 2) (.line 0) [])), (2666, (.node 50 57 none (.line 6) (.line 0) [])), (2666, (.node 50 57 none (.line 6) (.line 0) [])), (2667, (.node 50 57 none (.line 6) (.line 0) [])), (2668, (.node 50 57 none (.line 6) (.line 0) [])), (2668, (.node 50 57 none (.line 6) (.line 0) [])), (2669, (.node 50 57 none (.line 6) (.line 0) [])), (2669, (.node 50 57 none (.line 6) (.line 0) [])), (2670, (.node 50 57 none (.line 6) (.line 0) [])), (2670, (.node 50 57 none (.line 6) (.line 0) [])), (2671, (.node 50 57 none (.line 6) (.line 0) [])), (2671, (.node 50 57 none (.line 6) (.line 0) [])), (2664, (.node 50 57 none (.line 6) (.line 0) [])), (2664, (.node 50 57 none (.line 6) (.line 0) [])), (2657, (.node 50 57 none (.line 6) (.line 0) [])), (2657, (.node 50 57 none (.line 6) (.line 0) [])), (2649, (.node 50 57 none (.line 6) (.line 0) [])), (2649, (.node 50 57 none (.line 6) (.line 0) [])), (2641, (.node 50 57 none (.line 6) (.line 0) [])), (2641, (.node 50 57 none (.line 6) (.line 0) [])), (2633, (.node 50 57 none (.line 6) (.line 0) [])), (2633, (.node 50 57 none (.line 6) (.line 0) [])), (2625, (.node 50 57 none (.line 6) (.line 0) [])), (2625, (.node 50 57 none (.line 6) (.line 0) [])), (2658, (.node 49 57 none (.line 2) (.line 0) [])), (2658, (.node 50 57 none (.line 6) (.line 0) [])), (2651, (.node 49 57 none (.line 2) (.line 0) [])), (2651, (.node 50 57 none (.line 6) (.line 0) [])), (2644, (.node 49 57 none (.line 2) (.line 0) [])), (2644, (.node 50 57 none (.line 6) (.line 0) [])), (2637, (.node 49 57 none (.line 2) (.line 0) [])), (2637, (.node 50 57 none (.line 6) (.line 0) [])), (2630, (.node 49 57 none (.line 2) (.line 0) [])), (2630, (.node 50 57 none (.line 6) (.line 0) [])), (2656, (.node 49 57 none (.line 2) (.line 0) [])), (2656, (.node 50 57 none (.line 6) (.line 0) [])), (2672, (.node 49 57 none (.line 2) (.line 0) []))]
    0x037d037d037d037d037d037d0f0110000fff0fff0fff0fff0eff0020003005ff0fff0fff0fff0fff05ff0eff00040eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 23 30 none (.line 6) (.line 0) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb0c001fbf1fbf1fbf1f8f003f00401fbf1fbf1fbf1fbf1fbf08000c000c011fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 29,
  .win .white (.node 45 47 none (.line 0) (.line 2) [])
    0x037d0e7d057d0f7d0f7d0f7d0f7d0f7d03ff057f0eff0fff0fff0fff0fff0fff0f810001002000300fff0fff0fff0fff100005ff0eff0fff0fff0fff0fff0fff0fff0e8005ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .win .white (.node 49 48 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d037d03ff03ff03ff03ff03ff03ff00300f810fff0fff0fff0fff0fff0eff000210000fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .lost .white (.line 1) [(3763, (.node 57 58 none (.line 0) (.line 1) [])), (3763, (.node 57 58 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d100000310030037d0fff0fff0fff0eff0eff01ff01ff04ff0fff0fff0fff0028002802ff02ff04ff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03fe03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 59,
  .lost .black (.line 2) []
    0x1f0d1f3d1f3d1f3d1f3d1f151f3d1f3d1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf08000c010c010c010c001fbf1fbf1fbf00401f951fbb1fbf1fbf1fbf1fbf1fbf1f3d00381f151f3d1f3d1f3d1f3d1f3d 15,
  .win .white (.node 16 25 none (.line 4) (.line 3) [])
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff00280fff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff0fff0eff057f1000002803ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff05ff03ff00200fff0fff0fff0fff05ff0eff03ff0eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 33,
  .win .black (.node 1 10 none (.line 4) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbb0a001f8f1f971fbb1fbf01001fbf1fbf0040003f1f8f1f8f1f3d1f3d1f3d1f391f151f0d08001f39 11,
  .win .white (.node 63 54 none (.line 7) (.line 6) [])
    0x0020037d057d0e7d0f7d0f7d0f7d0f7d03ff0f8103ff03ff03ff03ff03ff03ff100003ff00280eff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff00020fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .win .white (.node 49 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d00040500100003ff03ff03ff03ff03ff03ff00300f810fff0fff0fff0fff0fff0eff05ff03ff0fff0fff0fff0fff0fff05ff0eff03fe0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 39 47 none (.line 2) (.line 3) [])
    0x00401f3d0c010c010c010c001f3d1f3d0c011f871f8b1f8f1f8f1f8f1f8f1f8f003f1f851f8b1f8f1f8f1f8f1f8f1f8f08001f911f931fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f0d1f3d1f3d1f3d1f3d1f151f151f3d 63,
  .win .black (.node 9 8 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a001f8f1fbf1fbf1fbf1fbf1fbf00800c00003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .black (.node 35 8 none (.line 7) (.line 3) [])
    0x1f3d1f151f151f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf08001f971fbb1fbf1fbf1fbf1fbf1fbf1fbf00010c0100401fbf1fbf1fbf1f8e1f8f1f8b00010c011fbf1fbf1fbf1fbf1fbf1fbb0c00003f1f3d1f3d1f3d1f3d1f3d1f391f111f0d 24,
  .win .black (.node 30 51 none (.line 6) (.line 1) [])
    0x1f3d1f3d00381f151f0d1f151f391f3d1fbf1fbf1fbf0040003f1f8f1f8f1f8f1fbf1fbf1fbb00010c001f951fbb1fbf1fbf1fbf00011fbb1fbf1fbb1f971fbf1fbf08001fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 52,
  .win .white (.node 59 57 none (.line 1) (.line 2) [])
    0x037d037d037d037d003000010f01037d0fff0fff0fff0fff0eff0029100005800fff0fff0fff0fff0020003100310eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 49,
  .win .white (.node 59 63 none (.line 0) (.line 2) [])
    0x0f010001000100010030037d037d037d100000290eff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff002800280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .black (.node 5 3 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf01001f971f8f1f97003a1fbf1f0d1f0d08000001003d00401f3d1f3d 2,
  .win .black (.node 9 16 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1f971fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f9700401fbf1fbf1fbf1fbf1fbf0c000c01003f1fbf1fbf1fbf1fbf1fbf1fbb08001f8f1f3d1f3d1f3d1f3d1f3d1f151f391f0d 24,
  .win .black (.node 23 14 none (.line 7) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0a000c001fbf1fbf1fbf1fbf1fbf1fbf0c01003f1fbf1fbf1fbf1fbf1fbf1fbf0040003c1f3d1f3d1f3d1f3d1f3d1f3d 7,
  .win .black (.node 4 13 none (.line 4) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf003e1fbf003f1fbf1fbf1fbf1fbf1fbf1f3d00400c010a000c001f3d1f3d1f3d 6,
  .lost .black (.line 7) [(3583, (.node 45 54 none (.line 4) (.line 1) [])), (3511, (.node 45 54 none (.line 4) (.line 7) [])), (3511, (.node 45 54 none (.line 4) (.line 7) []))]
    0x00401f091f051f391f151f3d1f3d1f3d1fbb00011f8f1f871f8b1f8f1f8f1f8f1f950c0008001f8b1f8f1f8f1f8f1f8f1fbb1f941f8b1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f15 63,
  .lost .black (.line 1) [(340, (.node 4 5 none (.line 0) (.line 1) []))]
    0x1f3d1f0d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f8f1fbf1fbf1fbf1f971fbf1f8f1fbf1f8f1fbf1fbf1f971f971fbf1f8f1fbf1f8f1fbf1f971f971fbf08001f8b1fbb1f8f1f931f971fbf1fbf1fbf1f831f861f831f931fbb1fbf1fbf00400c010c010c001f0d1f0d1f0d1f0d 7,
  .win .white (.node 54 55 none (.line 0) (.line 3) [])
    0x1000057d00400f7d0f7d0f7d0f7d0f7d0f81003003ff03ff03ff03ff03ff03ff03ff00280eff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 14 22 none (.line 2) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff00300eff0fff0fff0fff0fff0fff057f003110000eff0fff0fff0fff0fff03ff0f81003103ff00280fff0fff0fff05ff002005ff0eff0fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 29,
  .lost .white (.line 1) []
    0x0f7d0f7d10000030037d037d037d037d0fff0eff0031003100300eff0fff0fff0fff05ff0eff00310eff0fff0fff0fff05ff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf003a00161f8f1f9701001f3d1f3d1f3d1f3d00400c001f0d1f0d 3,
  .lost .black (.line 3) [(574, (.node 0 8 none (.line 2) (.line 3) [])), (574, (.node 0 8 none (.line 2) (.line 3) []))]
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f97003a1fbf1fbf1fbf1fbf1fbf1fbf1f931f9300401f8f1f8f1f8f1f8f1f8f1f8b1f870c011f3d1f3d1f3d1f3d1f3d01001f050800 16,
  .win .white (.node 29 61 none (.line 2) (.line 1) [])
    0x0f7d10000f01037d037d037d037d037d0e800029000105ff0eff0fff0fff0fff00280eff00010eff05ff0fff0fff0fff0fff0fff00010fff0fff05ff0fff0fff0fff0fff00300fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 62,
  .win .white (.node 9 1 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00300fff0fff0fff0fff0fff05ff0eff00310eff0fff0fff0fff00300031057f0030057f0f7d0f7d0f7d0f7d0f7d10000f01037d 2,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0e800fff0fff0fff0fff0fff0fff00300fff10000f7d0f7d0f7d00300031003100310030 8,
  .win .black (.node 19 40 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f111f1100401f8f1f8f1f8f1f8f1f8f0a011f870c011fbf1fbf1fbf1fbf0a001f8b1f85003f1fbf1fbf1fbf1fbf1fbf1f9300011f8f1fbf1fbf1fbf1fbf1f9700011fbb1f8f1fbf1fbf1fbf1f9708001fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1f3d1f151f151f3d1f3d1f3d1f3d1f0d 56,
  .lost .black (.line 3) [(529, (.node 0 8 none (.line 2) (.line 3) [])), (529, (.node 0 8 none (.line 2) (.line 3) []))]
    0x1f151f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f97003a1fbf1fbf1fbf1fbf1fbf1fbf1f931fbb00401f8f1f8f1f8f1f8f1f8f1f8b1f870c011f3d1f3d1f3d1f3d1f3d01001f050800 16,
  .lost .white (.line 2) []
    0x00300f7d0f7d057d0f7d0f7d0f7d0f7d00310eff05ff0fff0fff0fff0fff0fff0031057f0eff0fff0fff0fff0fff0fff002003fe0fff0fff0fff0fff0fff0fff100005ff0eff0fff0fff0fff0fff0fff0fff0e8005ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 31,
  .win .black (.node 58 61 none (.line 0) (.line 1) [])
    0x00400001003d0001000108001f0d1f0d00121f851f871f911fbb1fbf1fbf1fbf1f931f8b1f8b1f931f971fbf1fbf1fbf1fbf1f8f1f8f1fbf1f971f971fbf1fbf1fbf1f8f1f8f1fbf1fbf1f971f971fbf1fbf1f8f1f8f1fbf1fbf1fbf1f971f971fbf1f8f1f8f1fbf1fbf1fbf1fbf1f971f3d1f0d1f0d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .white (.line 1) []
    0x10000030037d037d037d037d037d037d0fff003105ff0eff0fff0fff0fff0fff003000310eff05ff0fff0fff0fff0fff0fff00310fff0fff05ff0fff0fff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00300fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 2) []
    0x037d0e7d057d0f7d0f7d0f7d0f7d0f7d03ff057f0eff0fff0fff0fff0fff0fff003003fe0fff0fff0fff0fff0fff0fff100000280eff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0f7d00300f7d0f7d0f7d0f7d0f7d0f7d 39,
  .lost .black (.line 3) [(565, (.node 0 8 none (.line 2) (.line 3) [])), (565, (.node 0 8 none (.line 2) (.line 3) []))]
    0x1f151f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f97003a1fbf1fbf1fbf1fbf1fbf1fbf1f931f9300401f8f1f8f1f8f1f8f1f8f1f8b1f870c011f3d1f3d1f3d1f3d1f3d01001f050800 16,
  .lost .black (.line 3) [(556, (.node 0 8 none (.line 2) (.line 3) [])), (556, (.node 0 8 none (.line 2) (.line 3) []))]
    0x1f151f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f97003a1fbf1fbf1fbf1fbf1fbf1fbf1f931f9300401f8f1f8f1f8f1f8f1f8f1f8b1f870c011f3d1f3d1f3d1f3d1f3d01001f050800 16,
  .win .white (.node 4 10 none .knight (.knight 10) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f810f800f800f7d0030003100040031003100311000 0,
  .win .white (.node 55 62 none (.line 6) (.line 0) [])
    0x037d0f0110000f7d00280f7d0f7d0f7d002003ff05ff0eff0fff0fff0fff0fff0eff03ff000405ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .white (.node 53 52 none (.line 1) (.line 5) [])
    0x0f7d0e7d057d037d10000e000f7d0f7d03ff03ff00200f81003103ff03ff03ff0fff0eff05ff003105ff0eff0fff0fff0fff05ff0eff00300eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .lost .white (.knight 57) []
    0x0f7d0f7d0f7d0f7d0f7d00280004037d0fff0fff0fff0fff0eff05ff0fff05ff0fff0fff0fff0fff05ff0eff002910000fff0fff0fff05ff0fff002000310fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .black (.node 36 50 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d01001f1500401f151f391fbf1fbf1fbf1fbf1f8e003f1f8f1f8f1fbf1fbf1fbf1fbb00011f8f1f951fbb1fbf1fbf1fbf08001fbb1f8e1fbb1f971fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .lost .black (.line 3) [(523, (.node 0 8 none (.line 2) (.line 3) [])), (523, (.node 0 8 none (.line 2) (.line 3) []))]
    0x1f151f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f97003a1fbf1fbf1fbf1fbf1fbf1fbf1f931f9300401f8f1f8f1f8f1f8f1fbf1f8b1f870c011f3d1f3d1f3d1f3d1f3d01001f050800 16,
  .lost .black (.line 3) [(524, (.node 0 8 none (.line 2) (.line 3) [])), (524, (.node 0 8 none (.line 2) (.line 3) []))]
    0x1f151f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f97003a1fbf1fbf1fbf1fbf1fbf1fbf1f931f9300401f8f1f8f1f8f1fbf1f8f1f8b1f870c011f3d1f3d1f3d1f3d1f3d01001f050800 16,
  .lost .black (.line 3) [(526, (.node 0 8 none (.line 2) (.line 3) [])), (526, (.node 0 8 none (.line 2) (.line 3) []))]
    0x1f151f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f97003a1fbf1fbf1fbf1fbf1fbf1fbf1f931f9300401f8f1fbf1f8f1f8f1f8f1f8b1f870c011f3d1f3d1f3d1f3d1f3d01001f050800 16,
  .win .white (.node 16 8 none (.line 3) (.line 6) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00300fff0fff0fff0fff0fff05ff0eff00310fff0fff0fff0fff0fff0eff057f00200fff0fff0fff0fff002803ff00310f810f7d0f7d0f7d0f7d0f7d0e7d1000037d 1,
  .win .white (.node 58 49 none (.line 7) (.line 5) [])
    0x0f7d0f7d0f7d0f7d00300028003110000fff0fff0fff0fff0fff0fff0f810f800fff0fff0fff0fff0fff00020fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 1) [(204, (.node 2 3 none (.line 0) (.line 1) [])), (204, (.node 2 3 none (.line 0) (.line 1) [])), (20684, (.node 2 3 none (.line 0) (.line 1) [])), (16588, (.node 2 3 none (.line 0) (.line 1) [])), (12492, (.node 2 3 none (.line 0) (.line 1) [])), (8396, (.node 2 3 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff05ff0fff0fff05ff002802ff000404ff05ff0fff0fff0eff0eff017f017f047f0eff0f7d0f7d0f7d100000310030037d037d 4,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0eff05ff0fff0fff0fff0fff0fff0030057f0eff0fff0fff0fff0fff0fff002003ff03ff03ff03ff03ff03ff03ff100005ff0eff0fff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff00020fff0fff05ff0fff0fff0fff0fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 31,
  .lost .white (.line 2) [(3010, (.node 55 47 none (.line 3) (.line 2) [])), (3010, (.node 55 47 none (.line 3) (.line 2) []))]
    0x037d047d047d0f7d0f7d0f7d0f7d0f7d0020017f02ff03ff03ff03ff03ff03ff003100300eff0fff0fff0fff0fff0fff100004ff0eff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff002805ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .win .black (.node 61 52 none (.line 7) (.line 2) [])
    0x1f3d1f3908001f0d1f151f391f3d1f3d1f8f1f8f1f8f003f1f8f1f8f1f8f1f8f1fbf1fbb1f9500400a011fbb1fbf1fbf1fbf1f97003a1fbf1fbb08001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 44,
  .lost .black (.line 5) []
    0x0c001f391f3d1f3d1f3d1f3d1f3d1f3d0c0100401fbb1fbf1fbf1fbf1fbf1fbf080008011f8f1f8f1f8f1f8f1f8f1f8f0a001f951fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 54,
  .win .white (.node 18 17 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0eff0fff0fff0fff0fff0eff004003fe057f03ff03ff03ff03ff03ff00200f8110000fff0fff0fff0fff0eff05ff03ff05ff0f7d0f7d0f7d0f7d057d0e7d037d0e7d 16,
  .lost .white (.line 5) []
    0x0f7d0f7d0f7d0f7d0e7d057d037d1000003000310031003100310031002003ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03fe0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 35 49 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d1f151f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb00011f8e1f951fbf1fbf1fbf1fbf080001001fbf1fbb1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .white (.node 10 3 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff05ff05ff0fff00200eff0eff02ff04ff05ff0fff0fff0eff047f017e017f00200eff0fff0f7d0f7d100000310f01037d037d037d 5,
  .win .white (.node 17 1 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff00300fff00300fff0fff0fff0fff0fff00310eff00200eff0fff0fff0fff0fff0eff057f0001057f0f7d0f7d0f7d0f7d0f7d10000f01037d 2,
  .win .white (.node 55 39 none (.line 3) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d00200eff0fff0fff0fff0fff0fff0fff000100280eff0fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03ff03ff03ff100005ff0eff0fff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff0fff00300fff05ff0fff0fff0fff0fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 31,
  .win .black (.node 53 60 none (.line 6) (.line 0) [])
    0x1f3d1f3d0c00003d00401f3d1f3d1f3d1fbf1fbb08001f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb0c001fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .win .white (.node 54 49 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0e7d057d0030057d03ff002000010001000100010f8110000fff0fff0fff0fff0eff05fe03ff05ff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 48,
  .win .white (.node 58 49 none (.line 7) (.line 5) [])
    0x0f7d0f7d0f7d0f7d00300028003110000fff0fff0fff0fff0fff0fff0f810f800fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 0) []
    0x003010000f7d0f7d0f7d0f7d0f7d0f7d03ff000200310031003100300fff0fff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .black (.node 61 5 none (.line 3) (.line 0) [])
    0x1f3d1f3d0c001f3d1f3d1f3d1f3d1f3d1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1f971fbb00011fbb08001fbf1fbf1fbf1fbb1f9700010a011fbb1fbf1fbf1fbf1f0d1f0d003d00401f3d1f3d1f3d1f3d 4,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d0a0000381f3d1fbf1fbf1fbf1fbf1fbf1fbb0a0100401fbf1fbf1f8e1f8f1f8f1f8f1f8f0c001fbf1fbf1fbf1fbf1fbf1fbb1f951f8e1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d 48,
  .lost .black (.knight 17) []
    0x1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f01001f8f1fbf1fbf1fbf1fbf0c000c011f8f1f951f3d1f3d1f3d1f3d1f150040000c1f39 2,
  .win .white (.node 45 61 none (.line 2) (.line 1) [])
    0x100000310f010f7d0f7d0f7d0f7d0f7d0fff002900010fff0fff0fff0fff0fff0fff002800300fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00280fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .black (.line 3) []
    0x1f3d1f3d0a001f3d1f3d1f151f3d1f3d1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb1f9700401f971fbb1fbf1fbf1fbf1f8f1f8f08001f8f1f8f1f8f1f8f1f8f1fbb0a001f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f151f3d 45,
  .win .white (.node 37 23 none (.line 5) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d057d0f7d0f7d03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0eff00200fff0fff0fff0fff0fff03ff00010eff0fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03ff03ff03ff100000290eff0fff0fff0fff0fff0fff0f7d0e0000280f7d0f7d0f7d0f7d0f7d 15,
  .win .white (.node 6 30 none (.line 2) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff03ff0fff0fff05ff0fff0fff0fff000403ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03fe0fff0fff0fff05ff000105ff0eff0fff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff0f7d00200f7d0f7d057d0f7d0f7d0f7d 31,
  .win .white (.node 41 47 none (.line 0) (.line 3) [])
    0x0f7d0e7d00200f7d0f7d0f7d0f7d0f7d100000290eff0fff0fff0fff0fff0fff0f8100010001000100010001003003ff03ff05ff0eff0fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff037d0f7d0f7d0f7d0f7d057d0f7d0f7d 55,
  .win .black (.node 2 5 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf003a1f971f8f1f971fbb1fbf1fbf1fbf1f3d0040003d0001000108000c010c00 6,
  .win .black (.node 46 54 none (.line 2) (.line 3) [])
    0x1f1500401f151f391f3d1f3d1f3d1f3d1f8f003f0a011f8f1f8f1f8f1f8f1f8f1f9508000a001fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf0a001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .black (.node 9 1 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbb1fbb1f8b1f931fbf0c000c010c011f9300060c001f931f3d1f3d1f3d1f3d00400c01003d1f0d 3,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f9701001f8f1fbb1f971fbf0c000c010c011f971f8f1f971fbb1f3d1f3d1f3d1f3d00400c001f0d1f0d 3,
  .lost .black (.line 2) [(3569, (.node 63 55 none (.line 3) (.line 2) [])), (3569, (.node 63 55 none (.line 3) (.line 2) []))]
    0x0c000a001f391f3d1f3d1f3d1f3d1f3d0c011f851f8b1f8f1f8f1f8f1fbf1f8f00400c011f931fbf1fbf1fbf1fbf1fbf1fbf0c011f971f971fbf1fbf1fbf1fbf1fbf0c001fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f15 47,
  .win .white (.node 61 58 none (.line 1) (.line 4) [])
    0x037d037d0020000100010f010031037d0fff0fff0fff0eff05ff003110000e800fff0fff0fff05ff0eff00300eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 49,
  .win .black (.node 20 23 none (.line 0) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf0c001f971fbb1fbf1fbf1fbf1fbf1fbf003f0001000108001f8f1f8f1f8f1f8f00401f951fbb1fbf1fbf1fbf1fbf1fbf1f3d00381f151f3d1f3d1f3d1f3d1f3d 15,
  .win .black (.node 19 22 none (.line 0) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf01001f8f1fbb1fbf1fbf1fbf1fbf1fbf1f971f8f1f961fbb1fbf1fbf1fbf1fbf0040003f0001000108001f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1f391f0d1f391f151f3d1f3d1f3d1f3d 23,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d1fbb1fbf0a001f971fbf1fbf1fbf1fbf1f971fbf1f971fbb1fbf1fbf1fbf1fbf004008001f8f1f8f1f8f1f8f1f8f1f8f1f950c011f951fbb1fbf1fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 39,
  .lost .black (.line 3) [(4023, (.node 47 54 none (.line 6) (.line 3) []))]
    0x1f151f391f151f391f3d1f3d1f3d1f3d004000171f8a1fbf1fbf1fbf1fbf1fbf08000c0108001fbb1fbf1fbf1fbf1fbf1f8b1f851fbb1fbf1fbf1fbf1fbf1fbf1f8f1f8b1f971fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1f971fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1f0d1f0d1f3d1f3d1f3d1f151f3d1f3d 55,
  .win .black (.node 30 6 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c000a001fbf1fbf1fbf1fbf1fbf1fbb00011fbb0a001fbf1fbf1fbf1fbf1f9700010a011fbb1fbf1fbf1fbf1fbf0040003d1f0d1f0d1f0d1f0d1f0d1f0d 7,
  .lost .white (.line 4) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff00310eff05ff0fff0fff0fff0fff0fff0031057f0eff0fff0fff0fff0fff0fff0020003103ff03ff03ff03ff03ff03ff037d10000e000f7d0f7d0f7d0f7d0f7d 6,
  .lost .white (.line 1) []
    0x0f7d0f7d10000020037d037d037d037d0fff0e8005ff003105ff0eff0fff0fff0fff05ff0eff00310eff05ff0fff0fff05ff0fff0fff00310fff0fff05ff0fff0fff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .white (.node 0 54 none (.line 4) (.line 1) [])
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d10000f8103fe0fff0fff0fff0fff0fff05ff003000010eff0fff0fff0fff0fff0eff0fff0eff00010fff0fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff0fff00010fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0020 55,
  .lost .white (.line 5) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0eff00310eff0fff0fff0fff0fff0eff0004003110000f7d0f7d0f7d0f7d037c037d0028037d 8,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d057d0e000f7d0e7d057d0fff0fff0fff0eff057f100000310eff03ff03ff03ff03ff03ff002000300fff0fff0fff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff057d0f7d0f7d0f7d0f7d037d0f7d0f7d 50,
  .win .black (.node 3 7 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003a1f961fbf1fbf1fbf1fbf1fbf00401f971fbb1fbf1fbf1fbf1fbf1fbf003d00010001000108000c001f3d1f3d 15,
  .lost .black (.line 3) []
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f9700401f971f8f1f8f1f8f1f8f1f8f1f8f08001f8f1f3d1f3d1f3d1f3d01001f151f0d1f15 17,
  .win .white (.node 28 7 none (.line 5) (.line 0) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff00200fff0fff0fff0fff03ff0eff00010fff0fff0fff0fff0fff03ff00010eff00300fff0fff0fff0fff0f0110000f7d0f7d0f7d0f7d0f7d0f7d 6,
  .win .white (.node 37 30 none (.line 5) (.line 2) [])
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff00200eff0fff0fff0fff0fff03ff0f81003100300fff0fff0fff0fff05ff100005ff0eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0f7d00280f7d0f7d057d0f7d0f7d0f7d 22,
  .win .white (.node 61 60 none (.line 1) (.line 0) [])
    0x037d037d00200f0110000f7d0f7d0f7d0fff0eff05ff003105ff0e800fff0fff0fff05ff0eff00310eff05ff0fff0fff05ff0fff0fff00310fff0fff05ff0fff0fff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff100000310eff0fff0fff0fff0fff0fff0030003103ff03ff03ff03ff03ff03ff03ff00210eff0fff0fff0fff0fff0fff03ff003000290fff0fff0fff0fff0fff037d0f7d0f7d00280f7d0f7d0f7d0f7d 39,
  .lost .white (.line 0) []
    0x037d037d037d037d037d0020003110000fff0fff0fff0eff04fe01fe01ff04ff0fff0fff0fff0fff0eff0eff000204ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f111f1100401fbf1fbf1fbf1fbf01001f8b1f870c011f8f1f8f1f8f1f8f1f8f1f8b1f8508001fbf1fbf1fbf1fbf1fbf1f931f911f8f1fbf1fbf1fbf1fbf1f971f971fbb1f8f1fbf1fbf1fbf1f971f961fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1f3d1f151f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .white (.node 2 0 none (.line 1) (.line 3) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff003000310eff0fff0fff0fff0fff0fff0fff0eff057f10000f7d0f7d0f7d00300031002000010f01 8,
  .lost .black (.line 1) []
    0x1f391f0d1f391f3d1f3d1f3d1f3d1f3d1f970c010c001fbb1fbf1fbf1fbf1fbf00400c001f8f1f8f1f8f1f8f1f8f1f8f1f950c001f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .win .white (.node 32 24 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff00300fff0fff0fff0fff0fff0eff057f003003ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff058010000fff0fff0fff0fff0fff0fff0e800fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 16,
  .lost .white (.line 5) []
    0x037d10000e7d0f7d0f7d0f7d0f7d0f7d002003ff003103ff03ff03ff03ff03ff03ff002900300fff0fff0fff0fff0fff03ff0eff00280fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .black (.node 48 54 none (.line 0) (.line 7) [])
    0x00401f0d1f151f391f3d1f3d1f3d1f3d1f8f003f0001000100010001000108000a001f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 63,
  .win .black (.node 46 47 none (.line 0) (.line 2) [])
    0x1f0d1f391f151f3d1f3d1f3d1f3d1f3d1f8f1f9701001fbf1fbf1fbf1fbf1fbf003f0c001f8f1f8e1fbf1fbf1fbf1fbf00401f941fbb1fbf1fbf1fbf1fbf1fbf1fbf003a1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 39,
  .win .black (.node 50 49 none (.line 1) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d1f151f8f1f8f1f8f1f8f1f8f0800003f1f8f1fbf1fbf1fbf1fbf1fbb0a001f8f00401fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a001f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 40,
  .win .white (.node 53 52 none (.line 1) (.line 5) [])
    0x0f7d0e7d057d037d10000e7d0f7d0f7d0fff003000200f81002103ff03ff03ff0fff0eff05ff002805ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .win .white (.node 63 62 none (.line 1) (.line 4) [])
    0x00200f01003100300f7d0f7d0f7d0f7d05ff003110000eff0fff0fff0fff0fff0eff03ff0eff003100300fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 53,
  .win .black (.node 5 7 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a000a001fbf1fbf1fbf1fbf1fbf0a010a011fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf003d00010c001f0d1f0d1f0d1f0d1f0d 15,
  .win .black (.node 10 9 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c010040003e1fbf1fbf1fbf1fbf1fbf0c00003f1fbf1f3d1f3d1f3d1f3d0a0008001f3d1f3d 17,
  .win .black (.node 49 25 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbb00011fbb1fbf1fbf1fbf1fbf01001f9600011f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d 24,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf0c000c010c011f971f8f1f9701001f3d1f3d1f3d1f3d00400c001f0d1f0d 3,
  .lost .white (.line 1) [(251, (.node 2 3 none (.line 0) (.line 1) [])), (251, (.node 2 3 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff05ff0fff0fff05ff002802ff000404ff05ff0fff0fff0eff047f017f017f047f0eff0f7d0f7d0f7d100000310030037d037d 4,
  .win .black (.node 10 9 none (.line 1) (.line 4) [])
    0x0a001f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf0a011fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a011fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0a011f8f1f971f8f1f8f1f8f1f8f1f8f0800003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d0040 0,
  .lost .black (.line 0) [(1032, (.node 1 0 none (.line 1) (.line 3) []))]
    0x1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f931f8b1fbb1fbf1fbf1fbf1fbf1fbb0a001f831f971f8f1f8f1f8f1f8f1f8f1f8b0c0000401f0d1f0d1f0d1f0d1f091f010c000015 8,
  .lost .black (.line 0) []
    0x1f0d1f0d1f0d080000401f3d1f3d1f3d1fbf01001f951f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f0a001f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 59,
  .win .white (.node 56 57 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d100000310f0100300fff0fff00300031003101ff01ff04ff0fff0fff0fff05ff04ff02ff02fe04ff0fff0fff05ff05ff0fff03ff0fff0fff0fff05fe05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 59,
  .win .black (.node 9 8 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf0a011fbb0a001f8f1fbf1fbf1fbf1fbf1f8e0a010c00003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .lost .black (.knight 42) []
    0x1f3d1f3d1f3d1f151f391f0d0c001f151fbf1fbf1fbf1fbb1f971f8f0c0100401f8f1f8f1f8f1f8f1f8f01001f8f000e1fbf1fbf1fbf1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f151f3d1f3d1f3d1f3d1f0d1f3d1f3d 48,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a010a001fbf1fbf1fbf1fbf1fbf0a010a011fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf00400c010c001f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 7 6 none (.line 1) (.line 0) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff05ff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f000400300fff0fff0fff00200f0110000f7d0f7d0f7d0f7d0f7d 5,
  .win .black (.node 0 9 none (.line 4) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb01000c0100401fbf1fbf1fbf1fbf1fbf0c00003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d0800 16,
  .win .black (.node 14 15 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbb08001f971fbf1fbf1fbf1fbf00401f931f931fbf1fbf1fbf1fbf1fbf0c011f871f8b1f8f1f8f1f8f1f8f1f8f003f08001f8b1f8f1f8f1f8e1fbf1fbf1f0d1f111f111f3d1f3d1f3d1f3d1f3d 31,
  .win .black (.node 46 47 none (.line 0) (.line 2) [])
    0x1f0d1f391f151f3d1f3d1f3d1f3d1f3d1f8f1f9701001fbf1fbf1fbf1fbf1fbf003f0c001f8f1f8e1fbf1fbf1fbf1fbf00401f950a001fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 39,
  .win .black (.node 31 39 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d1fbf1fbb0c010c001fbf1fbf1fbf1fbf00401f971fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f0c001f9501001fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f151f3d1f3d1f3d 47,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a001fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0a011f8f1f971fbf1fbf1fbf1fbf1fbf01000c0000401f3d1f3d1f3d1f3d1f391f151f0d1f15 8,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f391f151f0d1fbf1fbf1fbf1fbf1f8e1f8f1f8f08001fbf1fbf1fbf1fbf1fbf00800a0000401fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 40,
  .win .white (.node 35 14 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0eff0fff0eff00010fff0fff0fff0fff057f004000010eff0fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .lost .white (.line 3) []
    0x0f7d0f7d0e7d057d10000f7d0031003003ff03ff03ff03ff002003ff03ff03ff0fff0fff0eff05ff03ff00280eff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 59,
  .lost .black (.line 0) [(147, (.node 3 2 none (.line 1) (.line 0) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1f971fbb1fbf1f8b1f931f971fbf1fbf1fbb1f930c000c010c011fbb1f3d1f3d0c000c010c000c0100401f3d 1,
  .lost .black (.line 7) [(398, (.node 12 14 none (.line 0) (.line 2) [])), (462, (.node 12 14 none (.line 0) (.line 6) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f97000e1f971fbb1fbf1fbf1fbf1fbf1f8f0040000108001f8e1fbf1fbf1fbf1f151f0d0a001f391f3d1f3d1f3d1f3d 14,
  .win .white (.node 15 6 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff00040fff0fff0fff0eff00310eff05ff0fff0fff0fff0fff00200031057f0eff0fff0fff0fff0fff037d0f0110000f7d0f7d0f7d0f7d0f7d 5,
  .win .white (.node 39 23 none (.line 3) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d057d0f7d0f7d03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff00300eff05ff0fff0fff0fff0fff0fff0001057f00280fff0fff0fff0fff0fff0f810fff0fff0fff0fff0fff0fff0fff100000290eff0fff0fff0fff0fff0fff0f7d0e7d00200f7d0f7d0f7d0f7d0f7d 15,
  .win .white (.node 15 23 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0f7d00280f7d0f7d0f7d0fff0fff0fff00290fff0fff0fff0fff0fff0fff002900280fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff100000290eff0fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03ff03ff03ff003005ff0eff0fff0fff0fff0fff0fff037d0e7d057d0f7d0f7d0f7d0f7d0f7d 31,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff00200eff00310fff0fff0fff0fff0fff0031057e0eff0fff0fff0fff0fff0fff003010000f7d0f7d0f7d0f7d0f7d0f7d 6,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff003005fe0fff0fff0fff0fff00200eff00310fff0fff0fff0fff0fff0031057f0eff0fff0fff0fff0fff0fff003010000f7d0f7d0f7d0f7d0f7d0f7d 6,
  .win .black (.node 36 4 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f8f1fbf1fbf1fbf1f971fbf1f8f1fbf0c001fbf1fbf1f971f971fbf1f8f1fbf00011fbf1f971f971fbf1f931f8b1fbb00011f931f971fbf1fbf1f930c010c0000011f931fbb1fbf1fbf00400c010c01003d1f0d1f0d1f0d1f0d 7,
  .win .black (.node 6 3 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb0c001fbb1f971fbf1fbf1fbf1fbb1f970c011f970c010c001f0d0c0000010001003d00401f3d1f3d 2,
  .lost .black (.line 1) [(966, (.node 5 7 none (.line 0) (.line 3) []))]
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf003a1f8f1fbb1f971fbf1fbf1fbf1fbb00801f8b1f971fbb1fbf1fbf1fbf003d004008001f0d1f0d1f0d1f0d1f0d 6,
  .lost .white (.line 2) []
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff00280fff0fff0fff0fff03ff0eff00290fff0fff0fff0fff0fff03ff00290eff0fff0fff0fff0fff0fff002003ff03ff03ff03ff03ff03ff03ff100005ff0eff0fff0fff0fff0fff0fff0f7d0e7d00300f7d0f7d0f7d0f7d0f7d 15,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1f971fbb0c011fbb1fbf1fbf1fbf0c000c011f970c011f971f3d1f3d1f3d1f3d1f3d00400c001f0d 2,
  .win .white (.node 28 22 none .knight (.knight 22) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0f8100290fff0fff0fff0fff0fff0f8000290fff0fff0fff0fff0fff0fff10000f000f7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 3 13 none .knight (.knight 13) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f970c001f8f1fbb1f971fbf1fbf1fbf1fbb0c011f8f1f971fbb1fbf1fbf1fbf000e0c01003f1f8f1f8f1f8f1f8f1f8f00401f151f0d1f1501001f3d1f3d1f3d 7,
  .win .black (.node 63 61 none (.line 1) (.line 0) [])
    0x0c000001003d0c0100401f3d1f3d1f3d1fbb1f911f851f840c010c010c001fbf1f971f931f8a1fbb1fbb1f971fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .win .black (.node 35 41 none .knight (.knight 41) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d003c00401fbf1fbf1fbf1fbf1fbf1fbf0a01003e1fbf1fbf1fbf1fbf1fbf0a01003f1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .lost .black (.line 5) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb0a010a0000401f3d1f3d1f3d1f3d08000c0108001f0d 8,
  .win .white (.node 25 9 none (.line 3) (.line 0) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff0fff0fff05ff000400200eff0fff0fff0fff0fff0eff057f0001057f0fff0fff0fff0fff0fff03fe0f8110000f7d0f7d0f7d0f7d0e7d057d037d057d 8,
  .lost .white (.line 1) [(396, (.node 5 6 none (.line 0) (.line 1) []))]
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff04ff002002ff04fe0fff0fff0fff0fff047f0031017f057e0eff0fff0fff0fff100000310030037d037d037d037d037d 7,
  .win .black (.node 30 14 none (.line 3) (.line 2) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbb1fbf1fbf1fbf1fbf1fbf100000011f961fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f1500401f151f391f3d1f3d1f3d1f3d 6,
  .lost .black (.line 1) [(3583, (.node 45 63 none (.line 4) (.line 2) []))]
    0x00400c001f3d1f3d1f3d1f3d1f3d1f3d1fbf00010a011fbf1fbf1fbf1fbf1fbf1fbf1fbb08000a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 21 5 none (.line 3) (.line 0) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff0020000405ff0fff0fff0fff0eff057f0001057f0e800fff0fff0fff037d037d0f0110000f7d0f7d0f7d0f7d 4,
  .win .white (.node 16 9 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff00300eff03ff0eff0fff0fff0fff0fff0031057f03ff00200fff0fff0fff0fff003110000f8103ff0f7d0f7d0f7d0f7d0e7d0028037d057d 10,
  .win .white (.node 51 49 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d002803ff03ff03ff03ff002000010f8103ff0fff0fff0fff0fff0eff05ff100005ff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff05ff0fff0fff00280fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 41,
  .win .black (.node 35 50 none .knight (.knight 50) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d003c00401fbf1fbf1fbf1fbf1fbf003f0a01003e1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 47 46 none (.line 1) (.line 4) [])
    0x0e7d037d0e7d057d0f7d0f7d0f7d0f7d057f03ff057f0eff0fff0fff0fff0fff00200f81003103ff00280fff0fff0fff05ff003110000eff0fff0fff0fff0fff0eff00300eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 37,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff00300fff05ff05ff0fff0fff03ff0fff003105ff0fff0fff05ff0eff03ff0eff00310fff0fff0fff0eff057f03ff057f0eff0fff0fff0f7d0f7d0030002010000f7d0f7d0f7d 3,
  .lost .white (.line 0) []
    0x037d037d003010000f7d0f7d0f7d0f7d0eff002803ff05800eff00300fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .black (.line 7) [(3511, (.node 46 54 none (.line 2) (.line 7) [])), (3511, (.node 46 54 none (.line 2) (.line 7) []))]
    0x00401f091f051f391f151f3d1f3d1f3d1fbb08011f8f1f871f8b1f8f1f8f1f8f1f9508000a001f8b1f8f1f8f1f8f1f8f1fbb1f841f8b1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f15 63,
  .win .white (.node 61 63 none (.line 0) (.line 2) [])
    0x0f0100010030037d037d037d037d037d100000290eff0fff0fff0fff0fff0fff0fff0eff00290fff0fff0fff0fff0fff00280fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .black (.node 26 25 none (.line 1) (.line 4) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f0800003f1f8f1fbf1fbf1fbf1fbf01001f951f8f00401fbf1fbf1fbf1fbf1f971fbb1f8f003a1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d 16,
  .win .black (.node 52 60 none (.line 2) (.line 0) [])
    0x1f0d1f0d1f0d003d00401f3d1f3d1f3d1fbf1fbb1f950c001f951fbf1fbf1fbf1fbf1f9701001f8e1fbb1f970a001fbf1f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .win .black (.node 18 32 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d0c001f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a0000401f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb00011f8f1fbf1fbf1fbf1fbf1fbf08001fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1f3d1f3d1f3d1f151f3d1f3d1f3d1f0d 40,
  .win .white (.node 16 25 none (.line 4) (.line 3) [])
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff00280fff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff0fff0eff057f1000057f03ff03ff03ff03ff03ff03ff0f8100300fff0fff0fff0fff0eff05ff03ff00200fff0fff0fff0fff05ff0eff03ff0eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 33,
  .lost .white (.knight 13) []
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff057f0eff0fff0fff0fff03ff03ff00040030003100300fff0fff0e7d057d037d057d10000f7d0f7d0f7d 3,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d057d0e7d037d0e7d0fff0fff0fff0fff0eff057f03ff057f0fff0fff0fff0fff0fff0030003003ff0fff0fff0fff0fff0eff0031100005ff0fff0fff0fff0fff05fe0eff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 33,
  .win .white (.node 11 14 none (.line 0) (.line 6) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff057f0040057f0eff0fff0fff0fff0fff03ff0f8100010001002003ff03ff03ff1000037d057d0e7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 16 2 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff0fff0fff05ff05ff0fff03ff0fff0fff0fff0fff0fff05ff04ff02ff0eff0eff00200fff0fff0eff00310031003000010eff0f7d0f7d0f7d100000310f01037c0f7d 4,
  .win .white (.node 57 56 none (.line 1) (.line 2) [])
    0x037d037d037d037d037d027d00200f0103ff03ff03ff03ff03ff02ff01ff00310fff0fff0fff0fff0fff04ff04ff10000fff0fff0fff0fff05ff00400eff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .lost .white (.knight 46) []
    0x100000310031003100300f7d0f7d0f7d0fff00310031003100300fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 9 8 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003a1fbf1fbf1fbf1fbf1fbf1fbf0100001600401f8f1f8f1f8f1f8f1f8f1f8f0c00003f1f3d1f3d1f3d1f3d1f3d1f391f151f0d 16,
  .lost .black (.line 7) []
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0c001fbb1f8f1fbb1f971fbf1fbf1fbf1fbb00400c011f971fbb1f3d1f3d0c000c010c0108001f0d1f0d 11,
  .lost .white (.line 0) []
    0x057d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff05ff0eff03ff00200fff0fff0fff0fff0eff057f03ff0fff0eff0fff0fff03ff03ff03ff003010000fff0fff0fff0fff0eff05ff003000310eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 35,
  .lost .black (.line 5) [(3704, (.node 16 56 none (.line 2) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d00401fbf1fbf1fbf1fbf1fbf1fbf0a0100011fbf1fbf1fbf1fbf0a000a001fbb00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .white (.node 21 20 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0eff002803ff057f0eff0fff0fff03ff03ff00200f8110000fff00280fff0fff0eff05ff03ff05ff0eff0fff0fff0f7d057d0e7d037d0e7d057d0f7d0f7d 19,
  .win .black (.node 37 55 none (.line 4) (.line 3) [])
    0x00401f151f391f3d1f3d1f3d1f3d1f3d003f0c010c010c010c001fbf1fbf1fbf1f8f00011fbb1fbf1fbf1fbf1fbf1fbf1f8e1fbb08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 4 3 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbb08001fbf1fbf1fbf08001fbf00400a011fbb1fbf1f0d1f0d1f0d0c00003d1f0d1f0d1f0d 11,
  .win .black (.node 50 48 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f151f0d1fbf1fbf1fbf1fbf0c0008000001003f1fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f970a011fbf1fbf1fbf1fbf1fbf1f970a001fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 40,
  .lost .white (.line 1) [(396, (.node 5 6 none (.line 0) (.line 1) []))]
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff04ff002002ff04fe05fe0fff0fff0fff047f0031017f057f0eff0fff0fff0fff100000310030037d037d037d037d037d 7,
  .lost .white (.line 5) []
    0x057d037d10000e7d0f7d0f7d0f7d0f7d03ff002003ff03ff03ff03ff03ff03ff05ff03ff00280eff00040fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf0c000c011fbb1fbf1fbf1fbf1fbf1fbf0c0000401f3d1f3d1f3d1f3d1f3d1f3d 6,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff057f003000310eff0fff0fff0fff0fff037d003010000f7d0f7d0f7d0f7d0f7d 5,
  .lost .black (.line 0) []
    0x1f0d0c0000401f3d1f3d1f3d1f3d1f3d1f950c000c011fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff100000310eff0fff0fff0fff0fff0fff003000300fff0fff0fff0fff0fff0fff037d057d0e7d0f7d0f7d0f7d0f7d0f7d 23,
  .lost .black (.line 2) []
    0x1f0d1f151f391f3d1f3d1f3d1f3d1f3d0c000c001fbf1fbf1fbf1fbf1fbf1fbf00400c011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 47,
  .lost .white (.line 1) []
    0x10000030037d037d037d037d037d037d05ff003005ff0eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d10000030037d037d0fff0fff0fff0eff0031003005ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb0c010c001f971fbb1f3d1f3d1f3d1f3d00400c001f0d1f0d 3,
  .win .black (.node 56 48 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f150c001fbf1fbf1fbf1fbf1fbf1fbf0c00003f1fbf1fbf1fbf1fbf1fbf1fbb0c0100401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 40,
  .lost .white (.line 0) []
    0x037d037d037d003010000f7d0f7d0f7d0fff0eff05ff003000310eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff100000310eff0fff0fff0fff0fff0fff003000300fff0fff0fff0fff0fff0fff03ff05ff0eff0fff0fff0fff0fff0fff037d0e7d057d0f7d0f7d0f7d0f7d0f7d 31,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0fff05ff0eff0fff0eff05ff0fff0fff0fff0eff00310030057f0eff0fff0f7d0f7d0f7d10000030037d037d037d 4,
  .win .black (.node 16 8 none (.line 3) (.line 2) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f970c001fbf1fbf1fbf1fbf1fbf1fbf0c00003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .black (.node 2 3 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb0c010c001f971fbb1fbf1f3d1f3d1f3d0040003d0c001f0d1f0d 4,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1fbf1fbf1fbf1fbf1fbf1fbf0c000c001fbf1fbf1fbf1fbf1fbf1fbb0c0100401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 16,
  .win .black (.node 40 32 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f970c001fbf1fbf1fbf1fbf1fbf1fbf0c00003f1fbf1fbf1fbf1fbf1fbf1fbb0c0100401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 24,
  .win .white (.node 32 24 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d037d0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0eff057f00300fff0fff0fff0fff0fff0fff00300f810fff0fff0fff0fff0fff0eff003110000fff0fff0fff0fff0fff05ff0eff0fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 16,
  .win .black (.node 56 58 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d0040003d00010c001fbf1fbf1fbf1fbb0c010c001f951fbb1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00200eff0fff0fff0fff0fff0fff0fff0eff00291000037d037d037d037d037d037d037d0030 8,
  .win .black (.node 6 4 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb1f970c000c011fbb1fbf1fbf1f0d0c000001003d00401f3d1f3d1f3d 3,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf08001fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a011f8f1f3d1f3d1f3d1f3d1f3d1f3d00400c00 1,
  .lost .white (.line 3) []
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d003000300fff0fff0fff0fff0fff0fff03ff05ff0eff0fff0fff0fff0fff0fff03ff0eff05fe0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a0100401f0d1f0d1f0d1f0d1f0d1f0d1f0d0c00 8,
  .win .black (.node 56 40 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f390c001fbf1fbf1fbf1fbf1fbf1fbb1f9700011fbf1fbf1fbf1fbf1fbf1fbf0c00003f1fbf1fbf1fbf1fbf1fbf1fbb0c0100401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d 32,
  .win .black (.node 7 23 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf00400c011fbb1fbf1fbf1fbf1fbf1fbf003f0c001fbf1fbf1fbf1fbf1fbf1fbf00011f951fbb1fbf1fbf1fbf1fbf1fbf0c001f391f151f3d1f3d1f3d1f3d1f3d 31,
  .win .white (.node 2 4 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff0fff0fff05ff0eff0fff0eff05ff0fff0fff0fff0eff00310030057f0eff0fff0fff0f7d0f7d10000f0100010030037d037d 5,
  .win .black (.node 3 5 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb0c010c001f971fbb1fbf1fbf1fbf1f3d0040003d00010c001f0d1f0d1f0d 6,
  .lost .black (.line 2) []
    0x1f0d1f151f391f3d1f3d1f3d1f3d1f3d0c000c001fbf1fbf1fbf1fbf1fbf1fbf00400c011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .win .black (.node 55 63 none (.line 2) (.line 0) [])
    0x003d00401f3d1f3d1f3d1f3d1f3d1f3d0c000a011fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .lost .white (.line 0) []
    0x037d003010000f7d0f7d0f7d0f7d0f7d05ff03ff00290eff0fff0fff0fff0fff0eff03ff0eff00200fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .white (.line 0) []
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff00200fff0fff0fff0fff057f03ff00290eff0fff0fff0fff0fff037d003010000f7d0f7d0f7d0f7d0f7d 5,
  .win .black (.node 8 0 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf08001fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a010c001f3d1f3d1f3d1f3d1f3d1f3d0040003d 1,
  .win .black (.node 16 8 none (.line 3) (.line 2) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f970c001fbf1fbf1fbf1fbf1fbf1fbf0c00003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .white (.node 55 62 none (.line 6) (.line 0) [])
    0x037d0f0110000f7d0f7d0f7d0f7d0f7d0020003000310eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff00200fff0fff0fff0fff0fff100000290eff0fff0fff0fff0fff0fff003003ff03ff03ff03ff03ff03ff03ff037d057d0e7d0f7d0f7d0f7d0f7d0f7d 23,
  .lost .black (.line 2) []
    0x1f0d1f151f391f3d1f3d1f3d1f3d1f3d0c001f8f1f8f1f8f1f8f1f8f1f8f1f8f00400a011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .lost .black (.line 2) []
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f970c001f8f1f8f1f8f1f8f1f8f1f8f1f8f08001f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .lost .black (.line 2) []
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f961fbb1fbf1fbf1fbf1fbf1fbf0c000c001fbf1fbf1fbf1fbf1fbf1fbf00400c011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 31,
  .win .black (.node 5 6 none (.line 0) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1f971f8f0a001fbb1fbf1fbf1fbf1fbf0040003d08001f0d1f0d1f0d1f0d1f0d 7,
  .lost .white (.line 1) []
    0x0f7d10000030037d037d037d037d037d0eff0031003005ff0eff0fff0fff0fff05ff0eff0fff0eff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .black (.node 22 15 none (.line 5) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f151f3d1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f08001fbb1fbf1fbf1fbf1fbf1fbf003f0c001fbf1fbf1fbf1fbf1fbf1fbf00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .win .black (.node 0 8 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a0100401f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1f3d1f3d1f3d1f3d1f3d1f391f150c00 16,
  .win .white (.node 0 1 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff00200eff03ff0eff0fff0fff0fff0fff0eff002903ff057f0f7d0f7d0f7d0f7d0f7d10000f010030 2,
  .win .white (.node 17 8 none (.line 7) (.line 2) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d037d0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0eff002003ff0fff0fff0fff0fff0fff0fff00300f810f7d0f7d0f7d0f7d0f7d0e7d057d1000 0,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c0100401fbf1fbf1fbf1fbf1fbf1fbf0c000c001fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1f3d1f3d1f3d1f3d1f151f3d1f3d1f0d 32,
  .win .white (.node 10 1 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff0fff0eff00200030057f037d037d037d037d037d037d0f011000 0,
  .win .black (.node 50 57 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d0c00003d00401fbf1fbf1fbf1fbf1fbb08001f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .black (.node 23 15 none (.line 3) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf08000a001fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f00401f151f391f3d1f3d1f3d1f3d1f3d 7,
  .lost .white (.line 3) []
    0x0f7d100000310031003100300f7d0f7d0fff00310fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .black (.node 16 8 none (.line 3) (.line 2) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f970c001fbf1fbf1fbf1fbf1fbf1fbf0c00003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .white (.node 9 8 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0eff002003ff03ff03ff03ff03ff03ff03ff00300f810f7d0f7d0f7d0f7d0f7d0e7d057d1000 0,
  .win .white (.node 49 57 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d10000f01037d0fff0fff0fff0fff0eff0029003005ff0fff0fff0fff0fff00200eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 58,
  .win .white (.node 9 1 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0eff00200030057f037d037d037d037d037d037d0f011000 0,
  .lost .black (.line 0) []
    0x1f0d1f0d0c0000401f3d1f3d1f3d1f3d1fbb1f951f8f0a011fbb1fbf1fbf1fbf1f971fbb1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 60]

theorem lib11_ok : lib11.all Entry.ok = true := by decide +kernel

end Chess.Box
