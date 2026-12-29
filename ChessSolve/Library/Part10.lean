import ChessSolve.BoxLost

set_option maxRecDepth 100000

namespace Chess.Box

def lib10 : List Entry := [
  .win .white (.node 16 0 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d037d05ff0fff0fff0fff0fff0fff03ff03ff0fff05ff0fff0fff0fff0fff03ff03ff0fff0fff05ff0fff0fff0fff03ff03ff0fff0fff0fff05ff05fe0fff03ff03ff0fff0fff0fff0fff05ff04ff02ff00300fff0fff0fff003000310031017f00010f7d0f7d0f7d0f7d0f7d100000310f01 2,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf003e0a010a001fbf1fbf1fbf1fbf1fbf00400c001f3d1f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 46 62 none (.line 2) (.line 0) [])
    0x037d0f01003110000f7d0f7d0f7d0f7d00300001003100310eff0fff0fff0fff04ff003002ff04ff05ff0fff0fff0fff0fff03ff03ff0fff05ff05ff0fff0fff0fff03ff03fe0fff0fff05ff05ff0fff0fff03ff0fff0fff0fff0fff05ff05ff0fff03ff0fff0fff0fff0fff0fff05ff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .white (.knight 26) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff00040fff00310fff0fff0fff0fff0fff0fff003110000fff0fff0fff0fff0fff0fff00310fff0f7d0f7d0f7d0f7d0f7d0f7d00300f7d 16,
  .win .black (.node 21 17 none (.line 1) (.line 0) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f0800000100010001003f00401fbf1fbf1fbf1fbf1fbb0a011f8f1f951f3d1f3d1f3d1f3d0a001f391f0d1f39 16,
  .lost .black (.line 4) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf0a000c011f3d1f3d1f3d1f3d1f3d10001f3d0040 0,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d0c000c0000401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb0a011fbb1fbf1fbf1fbf1f961fbf0a001f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .white (.node 48 40 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0e7d037d0fff0fff0fff0fff0fff0eff0028002003ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff002805ff10000fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d 32,
  .win .black (.node 35 8 none (.line 7) (.line 2) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf000101001fbf1fbf1fbf1fbf1fbf1fbf1fbb00011f8e1f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .black (.node 37 1 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf08001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf00011fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf000101001f8f1fbb1fbf1fbf1fbf1fbf1fbb00011f8f1f971f0d1f0d1f0d1f0d1f0d1f0d003d0040 0,
  .win .black (.node 39 53 none (.line 6) (.line 3) [])
    0x1f391f1500401f151f391f3d1f3d1f3d1f8f1f8f003f1f8f1f8f1f8f1f8f1f8f1fbb00011f8f1f951fbb1fbf1fbf1fbf080001001f8e1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 10 3 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1f971fbf1fbf0a011fbb1f8f1fbb1f971fbf1fbf1fbf003a0a011f8f08001fbb1fbf1f3d1f3d1f3d0040003d1f0d1f0d1f0d 4,
  .win .black (.node 60 46 none (.line 5) (.line 1) [])
    0x1f391f0d1f3908001f3d1f3d1f3d1f3d0a001f8f00011fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8e1f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .win .white (.node 54 62 none (.line 2) (.line 0) [])
    0x037d0f0110000f7d0f7d0f7d0f7d0f7d05ff003005ff0eff003100300fff0fff0eff00200eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf003a00161f8f0a001fbb1fbf1fbf1f3d1f3d00400c001f0d1f0d1f0d1f0d 5,
  .lost .black (.line 2) [(2618, (.node 48 40 none (.line 3) (.line 2) [])), (2618, (.node 48 40 none (.line 3) (.line 2) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f391f111f0d1f8f1f8f1f8f1f8f1f8f1f8b1f830c001fbf1fbf1fbf1fbf1fbf1fbb0c000c011fbf1fbf1fbf1f8e1f8f1f8b0c010c011fbf1fbf1fbf1fbf1fbf1f930c0100401fbf1fbf1fbf1fbf1f971f971fbb1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1f3d1f3d1f151f151f3d1f3d1f3d1f3d 24,
  .win .white (.node 10 8 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0eff057e03ff0fff0030003100310031002000010f810f7d0f7d0f7d0f7d0f7d0e7d057d1000 0,
  .win .white (.node 46 62 none (.line 2) (.line 0) [])
    0x037d0f0110000f7d0f7d0f7d0f7d0f7d05ff000100290fff0fff0fff0fff0fff0eff00300eff002800290fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .white (.node 52 50 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0e7d057d1000057d0e7d03ff03ff03ff002000010f8103ff03ff0fff0fff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff000405ff0fff0fff05ff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .lost .white (.line 3) []
    0x1000047d047d0f7d0f7d0f7d0f7d0f7d0031017f00020fff0fff0fff0fff0fff002001ff02ff03ff03ff03ff03ff03ff03ff04ff04ff0fff0fff0fff0fff0fff03ff0eff05ff05ff0fff0fff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff037d0f7d0f7d0f7d0f7d057d057d0f7d 63,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff00280fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff057f10000fff0fff0fff0fff0fff0030003100200fff0fff0fff0fff0fff0eff05ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0f7d0f7d0f7d0f7d057d0f7d0f7d037d 32,
  .win .black (.node 53 39 none (.line 5) (.line 2) [])
    0x1f0d1f3d1f3d1f151f3d1f3d1f3d1f3d1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f00011fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8e1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 31,
  .win .white (.node 45 46 none (.line 0) (.line 6) [])
    0x0e7d037d0e7d057d0f7d0f7d0f7d0f7d057f03ff057f0eff0fff0fff0fff0fff03ff0f81002003ff03ff03ff03ff03ff100003ff00290eff0fff0fff0fff0fff0eff0031003100200fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .win .black (.node 35 14 none (.line 5) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf08001fbf1fbf1fbf1fbb1f8f1fbb00011fbf1fbf1fbf1fbf00801f8f00011fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f00401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .win .black (.node 12 8 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf0a001fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a011f8f1f8f1f8f1f8f0800000100010001003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .lost .black (.line 3) []
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f9700400a001f8f1f8f1f8f1f8f1f8f1f8f08001f8f1f3d1f3d1f3d1f3d1f391f151f0d1f15 17,
  .win .white (.node 14 15 none (.line 0) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff03ff00300eff0fff0fff0fff0fff0fff0f81003000310031003100300fff0fff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .lost .white (.line 6) [(2543, (.node 54 38 none (.line 3) (.line 1) []))]
    0x057d037d057d0e7d057d0f7d0f7d0f7d02ff002002ff01ff03ff03ff03ff03ff10000001057f0eff0fff0fff0fff0fff0eff000102ff01ff03ff03ff03ff03ff05ff003005ff0eff05ff0fff0fff0fff0eff0fff0eff05ff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d057d0f7d057d 47,
  .win .black (.node 9 54 none (.line 4) (.line 3) [])
    0x1f1500400a001f391f3d1f3d1f3d1f3d1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f00011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb00011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf00011fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf00011fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf08001fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .win .black (.node 38 52 none (.line 6) (.line 3) [])
    0x1f3d1f391f1500401f1501001f3d1f3d1f8f1f8f1f8f003f1f8e1fbf1fbf1fbf1fbf1fbb00011f8f1f951fbb1fbf1fbf1fbf08001fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 20 17 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c001fbb1fbf1fbf1fbf1fbf1fbb1f960c0100401f8f1f8f1f8f080000010001003f1f8f1fbf1fbf1fbf1fbf1fbb1f951f8f1f951f3d1f3d1f3d1f3d1f151f391f0d1f39 24,
  .win .white (.node 52 55 none (.line 0) (.line 3) [])
    0x1000057d00040f7d0f7d0f7d0f7d0f7d0f8100010001002003ff03ff03ff03ff03ff05ff0eff0fff0fff0fff0fff0fff03ff0eff05fe0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 20 10 none .knight (.knight 10) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0004057f03ff00200eff0fff0fff03fe03ff03ff0f81003103ff0f7d0f7d0f7d0e7d057d037d057d1000 0,
  .win .white (.node 46 62 none (.line 2) (.line 0) [])
    0x037d0f0110000f7d0f7d0f7d0f7d0f7d05ff000100280031003100300fff0fff0eff00300eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 3 7 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf003a1f971fbf1fbf1fbf1fbf1fbf00401f971fbb1fbf1fbf1fbf1fbf1fbf003d00010001000108000c001f3d1f3d 15,
  .win .white (.node 52 50 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0e7d057d1000057d0e7d03ff03ff03ff002000010f8103ff03ff0fff0fff0fff0eff05ff03ff05ff00040fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .win .white (.node 27 48 none (.line 6) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d037d0fff0fff0fff0fff0020003100310f810fff0fff0fff0fff0fff0029000110000fff0fff0fff0fff0fff00010eff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .white (.node 42 58 none (.line 2) (.line 0) [])
    0x037d037d037d037d037d0f0110000f7d0fff0fff0fff0eff05ff000100290eff0fff0fff0fff05fe0eff00300eff00200fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .win .black (.node 33 50 none .knight (.knight 50) [])
    0x1f3d1f3d1f3d1f391f151f0d1f1500401fbf1fbf1f8e1f8f1f8f003f0c011f8f1fbf1fbf1fbf1fbb1f951f8f08001fbb1fbf1fbf1fbf1f971fbb1f8f01001fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 56,
  .lost .white (.line 3) [(4031, (.node 45 63 none (.line 4) (.line 0) []))]
    0x10000f7d0f7d0f7d0f7d0f7d0f7d0f7d003000010eff0fff0fff0fff0fff0fff0fff002900200fff0fff0fff0fff0fff0fff0fff002805ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 63,
  .lost .white (.line 5) []
    0x037d10000e000f7d0f7d0f7d0f7d0f7d0020003103ff03ff03ff03ff03ff03ff03ff00290eff0fff0fff0fff0fff0fff03ff0eff00280fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .lost .white (.line 3) [(3704, (.node 42 56 none (.line 6) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d10000fff0fff0fff0fff0fff0eff000100300fff0fff0fff0fff0fff002000290fff0fff0fff0fff0fff05ff00280fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .black (.line 2) [(324, (.node 18 4 none (.line 5) (.line 1) [])), (196, (.node 12 4 none (.line 3) (.line 0) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f970a001fbf1fbb08001fbf1fbf1fbf1fbb1f970c0000011fbb1fbf1fbf1f3d1f3d1f3d00401f0d1f0d1f0d1f0d 4,
  .win .white (.node 11 15 none (.line 0) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05fe0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff057f00040fff0fff0fff0fff0fff0f81000100010001003003ff03ff03ff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 42 51 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f391f1500401f151f391f3d1f8f1f8f1f8f1f8f003f1f8f1f8f1f8f1fbf1fbf1fbb10001f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 59,
  .win .white (.node 5 22 none .knight (.knight 22) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d0fff03fe0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff05ff003100200eff0fff0fff0fff0fff1000037d00040f7d0f7d0f7d0f7d0f7d 7,
  .lost .white (.line 1) []
    0x0f7d00300f7d0f7d0f7d057d0f7d0f7d0fff00310fff0fff05ff0fff0fff0fff0eff00310eff05ff0fff0fff0fff0fff057f0031057f0eff0fff0fff0fff0fff1000002003ff03ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03fe0eff05ff0fff0fff0fff0fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 31,
  .win .black (.node 12 14 none (.line 0) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f9710001f971fbb1fbf1fbf1fbf1fbf1f8f003f000108001f8f1f8f1f8f1f8f00401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff0fff0fff05ff002800200eff05ff0fff0fff0fff0eff057f0031057f0eff0fff0fff0f7d0f7d10000030037d037d037d037d 5,
  .win .black (.node 49 58 none (.line 4) (.line 1) [])
    0x1f3d1f3d1f3d1f3d0040003d1f0d1f0d1fbf1fbf1fbf003a1f951f8f08001fbb1fbf1fbf1fbf1f971fbb1f8f01001f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 59,
  .win .white (.node 46 47 none (.line 0) (.line 3) [])
    0x1000047d047d0f7d0f7d0f7d0f7d0f7d0031017f00200fff0fff0fff0fff0fff0f81003002ff03ff03ff03ff03fe0fff03ff04ff04ff0fff0fff0fff0fff0fff03ff0eff05ff05ff0fff0fff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff037d0f7d0f7d0f7d0f7d057d057d0f7d 63,
  .win .black (.node 8 18 none .knight (.line 2) [])
    0x1f3d1f151f151f3d1f3d1f3d1f3d1f0d1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1f931f931f8f1fbf1fbf1fbf1fbf1fbf003f1f8708001fbf1fbf1fbf1fbf1fbf1f8a1f8501001f3d1f3d1f3d1f3d1f3d1f111f110040 0,
  .win .black (.node 49 57 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d0100003d00401fbf1fbf1fbf1fbf1fbb0a010c001f951fbf1fbf1fbf1fbf0a011fbb1f8f1fbb1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0c001fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f0a001f3d1f3d1f3d1f3d1f3d004008001f0d 2,
  .win .white (.node 9 16 none (.line 6) (.line 3) [])
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0e800fff0fff0fff0fff0fff0fff0004057f100003ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff002003ff0f7d0f7d0f7d0f7d0f7d057d0e7d037d 24,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbb0c0108001fbf1fbf1fbf1fbf1fbf1f970c011fbf1fbb1fbf1fbf1fbf1fbf1f0d0c0000401f3d1f3d1f3d1f3d1f3d 5,
  .win .black (.node 29 50 none (.line 6) (.line 7) [])
    0x1f3d1f3d1f3d1f3900401f0d1f151f391f8f1f8f1f8f1f8f0801003f1f8f1f8f1fbf1fbf1fbf1fbb000108001f951fbb1fbf1fbf1fbf00011fbb1fbf1fbb1f971fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .win .black (.node 34 41 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f0d1f391fbf1fbf1fbf1fbf1fbb10001f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb08001f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 40,
  .lost .black (.line 1) [(3826, (.node 58 59 none (.line 0) (.line 1) [])), (24306, (.node 58 59 none (.line 0) (.line 1) [])), (20210, (.node 58 59 none (.line 0) (.line 1) [])), (16114, (.node 58 59 none (.line 0) (.line 1) [])), (12018, (.node 58 59 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d00400c0108001f0d1f0d1fbf1fbf1fbb0a011f851f8f1f911fbb1fbf1fbf08001f931f8b1f8b1f931f971fbf1fbf1f971fbf1f8f1f8f1fbf1f971fbf1f971fbf1fbf1f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f0d1f3d1f3d 60,
  .lost .white (.line 1) []
    0x0f7d0f7d10000030037d037d037d037d0fff0eff0021003100300eff0fff0fff0fff00290eff03ff0eff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 61,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d10000fff0fff0fff0fff0fff03fe03ff00200fff0fff0fff0fff0fff0eff05ff03fe0fff0fff0fff0fff0fff05fe00040fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 28 25 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f970c000c010c01080000010001003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d 24,
  .win .black (.node 37 58 none (.line 6) (.line 0) [])
    0x1f0d1f0d1f0d1f0d1f0d003d0c0100401fbf1fbf1fbf1fbb00011f851f851f911fbf1fbf1fbf00011f931f8b0a001f931fbf1fbf08001f971fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 56,
  .lost .black (.line 1) [(3808, (.node 58 59 none (.line 0) (.line 1) [])), (3808, (.node 58 59 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d00400c0108001f0d1f0d1fbf1fbf1fbb0a011f851f851f911fbb1fbf1fbf08001f931f8b1f8b1f931f971fbf1fbf1f971fbf1f8f1f8f1fbf1fbf1fbf1f971fbf1fbf1f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f0d1f3d1f3d 60,
  .lost .black (.line 1) [(3795, (.node 58 59 none (.line 0) (.line 1) [])), (3795, (.node 58 59 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d00400c0108001f0d1f0d1fbf1fbf1fbb0a011f851f851f911fbb1fbf1fbf08001f931f8b1f8b1f931f971fbf1fbf1f971fbf1f8f1f8f1fbf1f971fbf1f971fbf1fbf1f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f0d1f3d1f3d 60,
  .win .white (.node 1 6 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff057f003100200eff0fff0fff0fff0fff10000f0100010001000100010030037d 7,
  .win .white (.node 1 46 none (.line 4) (.line 1) [])
    0x0e7d037d0e7d0f7d0f7d0f7d0f7d0f7d057f03ff00280eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff03ff00010eff0fff0fff0fff0fff0eff03ff0eff00010fff0fff0fff0fff0fff03ff0fff0fff00010fff0fff0fff0fff03ff0fff0fff0fff00010fff0fff0f7d037d0f7d0f7d0f7d0f7d00200f7d 47,
  .win .white (.node 50 41 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d057d0e7d037d0e7d0fff0fff0fff0fff0eff002003ff057f0fff0fff03fe03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff003105ff0fff0fff0fff0fff05ff0eff00310eff0fff0fff0fff05ff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00300fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .lost .white (.line 4) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0eff0fff0fff0fff0fff0eff057e0040057f03ff03ff03ff03ff03ff03ff002003ff0f7d0f7d0f7d0f7d0e7d057d037d1000 0,
  .lost .black (.line 1) [(3803, (.node 58 59 none (.line 0) (.line 1) [])), (3803, (.node 58 59 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d00400c0108001f0d1f0d1fbf1fbf1fbb0a011f851f851f911fbb1fbf1fbf08001f931f8b1f8b1f931f971fbf1fbf1f971fbf1f8f1f8f1fbf1f971fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f0d1f3d1f3d 60,
  .win .white (.node 53 61 none (.line 2) (.line 1) [])
    0x100000310f01037d037d037d037d037d04ff01ff003004ff0eff0fff0fff0fff004002ff02ff04ff05ff0fff0fff0fff0fff03ff03ff0fff05ff05ff0fff0fff0fff03ff03ff0fff0fff05ff05ff0fff0fff03ff03ff0fff0fff0fff05ff05ff0fff03ff03ff0fff0fff0fff0fff05ff0f7d037d037d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 50 58 none (.line 2) (.line 0) [])
    0x037d037d037d037d037d0f01003110000fff0fff0fff0eff04ff003001ff04ff0fff0fff0fff05ff04ff02ff02ff00400fff0fff05ff05ff0fff03ff03ff0fff0fff05ff05ff0fff0fff03ff03ff0fff05ff05ff0fff0fff0fff03ff03ff0fff05ff0fff0fff0fff0fff03ff03ff0fff0f7d0f7d0f7d0f7d0f7d037d037d0f7d 56,
  .lost .white (.line 3) [(4031, (.node 45 63 none (.line 4) (.line 0) []))]
    0x10000f7d0f7d0f7d0f7d0f7d0f7d0f7d00300001003100300fff0fff0fff0fff0fff0eff00200fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 63,
  .lost .white (.line 2) []
    0x037d0e7d057d0f7d0f7d0f7d0f7d0f7d03ff057f0eff0fff0fff0fff0fff0fff0030003100300fff0fff0fff0fff0fff100005800eff0fff0fff0fff0fff0fff0fff0e800fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .win .black (.node 18 9 none (.line 7) (.line 2) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1f8e01001fbf1fbf1fbf1fbf1fbb08001f8f1f971fbf1fbf1fbf1fbf1f8e1f8f003f1f8f1f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .win .white (.node 25 9 none (.line 3) (.line 0) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff00200eff0fff0fff0fff0fff0eff057f0001057f0fff0fff0fff0fff0fff03fe0f8110000f7d0f7d0f7d0f7d0e7d0028037d057d 8,
  .win .black (.node 60 46 none (.line 5) (.line 1) [])
    0x1f391f0d1f3908001f3d1f3d1f3d1f3d1f971f8f00011fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8e1fbf1fbf1fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf01001f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d 47,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb0a001fbf1fbf1fbf1fbb1f971f8f0a011fbb1fbf1f0d1f0d1f0d1f0d0c0000401f3d0a00 2,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff0fff0fff05ff05ff0fff03ff0fff0fff0fff0fff0fff05ff04ff02ff0eff0eff05ff0030003100310031017f017e047f0eff0f7d0f7d0f7d100000310030037d037d 4,
  .win .white (.node 28 12 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff00200eff05ff0fff0fff0fff0eff057f0001057f0eff0fff0fff03ff03ff03ff0f8103fe0fff0fff0fff0f7d0e7d057d1000057d00040f7d0f7d 4,
  .win .white (.node 31 22 none (.line 7) (.line 2) [])
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff002003ff057f0eff0fff0fff0fff0fff03ff0f8100300fff0fff0fff0fff0fff05ff100000310eff0fff0fff0fff0fff0e000f7d0e7d057d0f7d0f7d0f7d0f7d 14,
  .win .white (.node 26 17 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0eff0fff0eff0fff0fff0fff0fff0eff002003fe057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff000203ff05ff0f7d0f7d0f7d0f7d0f7d0e7d037d0e7d 16,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c001fbf1fbf1fbf1fbf1fbf00401f9701001fbf1fbf1fbf1fbf1fbf08001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f0d1f151f391f3d1f3d1f3d1f3d1f3d 23,
  .win .white (.node 35 49 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0e7d057d1000057d03ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff000103ff00400fff0fff0fff0fff00200eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 57,
  .lost .white (.line 1) [(396, (.node 5 6 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff04ff00200eff0eff0fff0fff0fff0fff047f0031017e057e0eff0fff0fff0fff100000310030037d037d037d037d037d 7,
  .win .black (.node 50 10 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f971fbf1fbf1fbf1fbf08001fbf1fbf1fbf1f971fbf1fbf1fbf00011fbf1fbf1fbf1fbf1f971fbf1fbf00011fbf1fbf1fbf1fbf1fbf1f971fbb00011fbb1fbf1fbf1fbf1fbf1fbb1f9700010a001fbb1f8f1f8f1f8f1f8f1f8f003f1f8f1f8f1f3d1f3d1f3d1f391f1500401f151f39 2,
  .win .white (.node 10 8 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff0eff057e004003ff03ff03ff03ff03ff002000010f810f7d0f7d0f7d0f7d0f7d0e7d057d1000 0,
  .win .black (.node 17 1 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1fbf0a001f971fbb08001fbb1fbf1fbf1fbf1fbf1fbf1f9700011f971f3d1f3d1f3d1f3d1f3d0040003d1f0d 2,
  .win .black (.node 11 3 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf0a001fbb1f8f1fbb1f971fbf1fbf1fbf1fbb0a010c001f970c010c001f0d1f0d1f0d1f0d003d00401f3d1f3d 2,
  .win .black (.node 38 52 none (.line 6) (.line 3) [])
    0x1f3d1f391f1500400a001f391f3d1f3d1f8f1f8f1f8f003f1f8e1fbf1fbf1fbf1fbf1fbb00011f8f1f951fbb1fbf1fbf1fbf08001fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .lost .black (.knight 26) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf0c000c011fbf1fbf1fbf1fbf1fbf01000c010c011fbf1fbf1fbf1fbf1fbf1fbf1fbf00401fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 16,
  .lost .black (.line 2) []
    0x0c001f0d1f0d1f0d1f0d1f0d1f0d1f0d00400a011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a011fbf1fbf1fbf1fbf1fbf1fbf0c001fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .white (.node 52 55 none (.line 0) (.line 3) [])
    0x100005000e7d0f7d0f7d0f7d0f7d0f7d0f8100010001003000300fff0fff0fff03ff05ff0eff0fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff037d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .lost .white (.line 2) []
    0x037d0e7d057d0f7d0f7d0f7d0f7d0f7d03ff057f0eff0fff0fff0fff0fff0fff003003ff03ff03ff03ff03ff03ff03ff100000280eff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0f7d00300f7d0f7d0f7d0f7d0f7d0f7d 39,
  .win .black (.node 20 4 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb0c001fbb1f971fbf1fbf0c000c011f9700011f971fbb1fbf1fbf1f3d1f3d0040003d0c001f3d1f3d1f3d 5,
  .win .black (.node 16 9 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f9701001f8e1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f08001f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .win .black (.node 12 9 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbb0c011fbb1fbf1fbf1fbf1fbf1fbb1f960c011f971f8f1f8f1f8f080000010001003f1f8f1f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .lost .white (.line 2) [(64, (.node 8 0 none (.line 3) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff00290eff03ff0fff0fff0fff003000310031002100300f7d0f7d0f7d0f7d0f7d0f7d0f7d1000 0,
  .win .white (.node 7 6 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0eff003100290fff0fff0fff0fff0fff057f003105000eff0fff0fff0fff0fff00300f0110000f7d0f7d0f7d0f7d0f7d 5,
  .win .white (.node 13 5 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff000403ff0eff05ff0fff0fff0fff0eff057f0030057f0e800fff0fff0fff037d037d0f0110000f7d0f7d0f7d0f7d 4,
  .lost .white (.line 2) []
    0x0030017d027d037d037d037d037d037d003101ff02ff03ff03ff03ff03ff03ff1000003104fe0fff0fff0fff0fff0fff0fff003105fe0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .win .black (.node 3 2 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbb1f960c011f97003a1f0d1f0d1f0d1f0d0800003d00401f3d 1,
  .win .black (.node 31 38 none (.line 6) (.line 0) [])
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f00401fbf0a001fbf1fbf1fbf08001f8f0a001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 37,
  .win .white (.node 10 8 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0eff0fff0fff0fff0fff0fff0fff0eff057f004003ff03ff03ff03ff03ff002000010f810f7d0f7d0f7d0f7d0f7d0e7d057d1000 0,
  .win .black (.node 56 48 none (.line 3) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1508001fbf1fbf1fbf1fbf1fbf0c000c01003f1fbf1fbf1fbf1fbf1fbf1fbb00400c011fbf1fbf1fbf1fbf1fbf1fbf003a1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 41,
  .win .white (.node 54 30 none (.line 3) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff00200fff0fff05ff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff002803fe05ff0eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 31,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d0c000c010c010c001fbf1fbf1fbf1fbf1fbf1fbb001400401fbf1fbf1fbf1fbf1fbf1fbf003a1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .white (.node 10 13 none (.line 0) (.line 6) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff05ff0eff0fff0eff05ff0fff0fff0fff0eff057f0020057f0eff0fff0fff0fff03ff00210f8100010001002003ff03ff0e7d1000037d057d0e7d0f7d0f7d0f7d 6,
  .win .white (.node 11 9 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00290eff0fff0eff0fff0fff0fff0fff0eff002903fe057f03ff03ff03ff03ff002000010f8103ff0f7d0f7d0f7d0f7d0e7d057d1000057d 1,
  .win .white (.node 41 48 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d10000fff0fff03fe03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff002000310fff0fff0fff0fff0fff05ff0eff00310fff0fff0fff0fff05ff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00310fff0fff05ff0fff0fff0fff0fff00300f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 42 14 none (.line 5) (.line 2) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf08001fbf1fbf1fbf1f8f1fbf1fbf00011fbf1fbf1fbf1fbb1f8f1fbb00011fbf1fbf1fbf1fbf1f971f8f00011fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8e1fbf1fbf1fbf1fbf1f1500401f151f391f3d1f3d1f3d1f3d 6,
  .win .black (.node 0 54 none (.line 4) (.line 3) [])
    0x1f1500401f151f391f3d1f3d1f3d1f3d1f8f003f0c001fbf1fbf1fbf1fbf1fbf1f951f8f00011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb00011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf00011fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf00011fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf00011fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d0800 62,
  .win .white (.node 9 2 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff00280eff03ff0eff05ff0fff0fff0fff0eff002903ff00200eff0f7d0f7d00280f7d10000f01037d037d 3,
  .lost .white (.line 1) [(396, (.node 5 6 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff04ff00200eff0eff05fe0fff0fff0fff047f0031017e057f0eff0fff0fff0fff100000310030037d037d037d037d037d 7,
  .win .black (.node 29 61 none (.line 2) (.line 0) [])
    0x1f0d1f0d003d00401f3d1f3d1f3d1f3d1fbb080000010c011fbb1fbf1fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbf1fbf00011fbf1fbf1f971fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 9 54 none (.line 4) (.line 6) [])
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f00400c0100011fbb1fbf1fbf1fbf1fbf1fbb0c001fbb00011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 47,
  .win .black (.node 57 59 none (.line 0) (.line 6) [])
    0x1f0d1f0d1f0d0c01003d000108001f0d1fbf1fbf003a00400c011f951fbb1fbf1fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 52,
  .win .white (.node 24 16 none (.line 3) (.line 2) [])
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00300fff0fff0fff0fff0fff05ff0eff00310fff0fff0fff0fff0fff0eff057f002003ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff05ff10000f7d0f7d0f7d0f7d0f7d057d0e000f7d 8,
  .win .white (.node 41 34 none (.line 5) (.line 2) [])
    0x0f7d0f7d057d0f7d0f7d037d0f7d0f7d0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff00200eff03ff03ff03ff03ff03ff0f8103ff03ff0fff0fff0fff0eff0029100005ff0eff0fff0fff0fff0020003100310eff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 26,
  .win .black (.node 42 14 none (.line 5) (.line 2) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf08001fbf1fbf1fbf1f8f1fbf1fbf00011fbf1fbf1fbf1fbb1f8f1fbb00011fbf1fbf1fbf1fbf1f971f8f00011fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f1500401f1501001f3d1f3d1f3d1f3d 6,
  .win .black (.node 37 1 none (.line 7) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf08001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf00011fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf00011fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb00010c0108001f3d1f3d1f3d1f3d1f3d0040003d1f0d 2,
  .win .black (.node 54 30 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf08001fbf1fbf1f971fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbf1f9700011f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f0a001f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8e1fbb1f971fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 31,
  .win .black (.node 60 59 none (.line 1) (.line 0) [])
    0x1f0d1f0d1f0d0800003d00401f3d1f3d1fbf1fbf1fbb1f951f8f0a001fbb1fbf1fbf1fbf1f971fbb1f8f1fbb0c001fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 58,
  .win .white (.node 4 25 none (.line 6) (.line 0) [])
    0x0f7d0f7d057d0f7d0f7d0f7d037d0f7d0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f0fff0fff00300031003100310f8110000fff0fff0fff0fff0eff000103ff05ff0fff0fff0fff0fff00010eff03ff0eff0f7d0f7d0f7d00200f7d0f7d037d0f7d 24,
  .win .black (.node 1 2 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf08001fbb1fbb1f8b1f931f971fbf1fbf1fbb1f931f861f871f931fbb1f3d1f3d1f3d00400c01003d08001f0d 4,
  .lost .black (.line 2) [(196, (.node 12 4 none (.line 3) (.line 0) []))]
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a001fbf1fbf1fbf1fbb0c000c0008011fbb1fbf1fbf1f3d1f3d1f0c00401f3d1f3d1f3d1f3d 4,
  .lost .white (.line 5) []
    0x0030003100310031003110000f7d0f7d0fff0fff0fff0fff00290f800f800fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .lost .black (.line 2) []
    0x1f3d1f3d1f151f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1f8f1f8f1f8f1f8f1f8f08001f8f1f8f1fbf1fbf1fbf1fbb1f9500400a011fbb1fbf1fbf1fbf1f971fbb0c010c0108001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 26,
  .win .white (.node 52 50 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0e7d057d1000057d0e7d03ff03ff03ff002000010f8103ff03ff0fff0fff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff000403ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03fe0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .win .white (.node 14 30 none (.line 2) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f00040fff0fff0fff0fff10000f8103ff03ff03fe0fff0fff0fff05ff000105ff0eff0fff0fff0fff0fff0eff00200eff05ff0fff0fff0fff0fff0f7d037d0f7d0f7d057d0f7d0f7d0f7d 31,
  .win .white (.node 41 57 none (.line 2) (.line 0) [])
    0x037d037d037d037d037d037d0f0110000fff0fff0fff0fff0eff0029000105ff0fff0fff0fff0fff00290eff00200eff0fff0fff0fff00290fff0fff03ff0fff0fff0fff00290fff0fff0fff03ff0fff0fff00290fff0fff0fff0fff03ff0fff00280fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .black (.node 60 46 none (.line 5) (.line 1) [])
    0x1f391f0d1f3908001f3d1f3d1f3d1f3d0a001f8f00011fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8e1fbb1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .lost .black (.line 1) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1f971f8f1f961fbb1fbf1fbf1fbf1fbf004008001f8f1f8f1f8e1fbf1fbf1fbf1f951f8f0a011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a011fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d0a001f3d1f3d1f3d 31,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d00400c001fbf1fbf1fbf1fbf1fbf1fbb0a011f8f1fbf1fbf1fbf1fbf1fbf08011fbb1f8f1fbf1fbf1fbf1fbf0a010c011fbf1f8f1fbf1fbf1fbf0a001fbf0c001fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 57,
  .win .white (.node 28 22 none .knight (.knight 22) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d0fff03fe0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f00040fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff05ff003100200eff0fff0fff0fff0fff1000037d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 53 60 none (.line 6) (.line 0) [])
    0x037d037d037d0f0110000f7d0f7d0f7d0fff0eff002003ff05ff0e800fff0fff0fff00280eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .win .black (.node 10 8 none (.line 1) (.line 3) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f970a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f9700401fbf1fbf1fbf1fbf0c0008000001003f1f3d1f3d1f3d1f3d1f3d1f391f151f0d 16,
  .win .black (.node 57 41 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f151f3908001f391fbf1fbf1fbf1fbf003a1f9700011f971fbf1fbf1fbf1fbf1fbf0040003f1f8f1fbf1fbf1fbf1fbf1fbb0c010c001f951fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 42,
  .win .black (.node 50 48 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f39001400401f8f1f8f1f8f1f8f1f8f0c000001003f1fbf1fbf1fbf1fbf1fbf1fbb0a001f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 44 41 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d057d0e7d037d0e7d0fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff0020000100010f8110000fff0fff0fff0fff0eff05ff003105ff0fff0fff0fff0fff05fe0eff00300eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .white (.node 12 3 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff05ff0fff0fff00280eff03ff002905ff0fff0fff0fff0eff002003ff057f0eff0fff037d037d037d037d0f0110000f7d0f7d 2,
  .win .black (.node 42 14 none (.line 5) (.line 2) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf08001fbf1fbf1fbf1f8f1fbf1fbf00011fbf1fbf1fbf1fbb1f8f1fbb00011fbf1fbf1fbf1fbf1f971f8f00011fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8e1fbf1fbf1fbf1fbf0a0000401f151f391f3d1f3d1f3d1f3d 6,
  .win .black (.node 12 8 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a001fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a011f8f1f8f1f8f1f8f0800000100010001003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .black (.node 36 38 none (.line 0) (.line 1) [])
    0x1f3d1f0d1f3d1f3d0a001f3d1f3d1f3d1fbb1f8f1fbb0a011fbf1fbf1fbf1fbf1f971f8f0a011fbb1fbf1fbf1fbf1fbf0040003f000108001f8f1f8f1f8f1f8f1f951f8e1f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 39,
  .win .white (.node 52 55 none (.line 0) (.line 2) [])
    0x037d047d047d0f7d0f7d0f7d0f7d0f7d0f8100010001003003ff03ff03ff03ff003101ff02ff03ff03ff03ff03ff03ff1000003104ff0fff0fff0fff0fff0fff0fff003105ff05ff0fff0fff0fff0fff0fff00300fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d057d057d0f7d 39,
  .win .white (.node 54 38 none (.line 3) (.line 1) [])
    0x0f7d037d0f7d0f7d057d0f7d0f7d0f7d0eff00200eff05ff0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff003105fe0eff0fff0fff0fff0fff0eff00310eff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .lost .white (.line 0) []
    0x037d003010000f7d00280f7d0f7d0f7d05ff03ff05ff0eff0fff0fff0fff0fff000403ff0eff05ff0fff0fff0fff0fff0fff03fe0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 5 3 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbb1fbf1fbf1fbf1fbf1fbb1f970c010040003a1fbf1f0d1f0d08000001003d0c011f0d1f0d 10,
  .win .white (.node 27 11 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff05ff0fff0fff05ff0eff00200eff05ff0fff0fff0fff0eff057f0001057f00040fff03ff03ff03ff03ff0f8103ff03ff03ff0f7d0f7d0e7d057d1000057d0e7d0f7d 3,
  .win .white (.node 18 2 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff002800290fff0fff0fff0fff0fff0fff0fff003000290fff0fff0fff0fff0fff0fff000100290fff0f7d0f7d0f7d0f7d0f7d0f0100311000 0,
  .lost .black (.line 1) [(3583, (.node 45 63 none (.line 4) (.line 2) []))]
    0x00400c001f3d1f3d1f3d1f3d1f3d1f3d1fbf00011fbb01001fbf1fbf1fbf1fbf1fbf1fbb08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 63,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f9701001fbf1fbf1fbf0a001f8f0c001f8f1f8f1f8f1f3d1f3d1f391f1500401f151f391f3d 3,
  .win .white (.node 46 30 none (.line 3) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0eff00200eff0fff0fff0fff0fff0fff057f0001057e0eff0fff0fff0fff0fff10000f8103fe0fff0fff0fff0fff0fff002803ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0f7d037d0f7d0f7d057d0f7d0f7d0f7d 31,
  .win .white (.node 14 30 none (.line 2) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff03ff0fff0fff05ff0fff0fff0fff000403ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03fe0fff0fff0fff05ff000105ff0eff0fff0fff0fff0fff0eff00200eff05ff0fff0fff0fff0fff0f7d037d0f7d0f7d057d0f7d0f7d0f7d 31,
  .win .black (.node 3 2 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbb1f8e1fbb1f971fbf1fbf1fbf1fbb0a011f8f1f97003a1f0d1f0d1f0d1f0d0800003d00401f3d 1,
  .win .black (.node 33 25 none (.line 3) (.line 6) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f9708001f971fbf1fbf1fbf08000c010c01003f1f8f1fbf1fbf1fbf1fbf0a0100400c011f951fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 18,
  .win .white (.node 56 0 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d00300fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff00200eff00010fff0fff0fff0fff0fff0eff002900010f7d0f7d0f7d0f7d0f7d0f7d10000f01 1,
  .win .white (.node 37 30 none (.line 5) (.line 2) [])
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff00200eff0fff0fff0fff0fff03ff0f8100300fff0fff0fff0fff0fff05ff100005ff0eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0f7d00280f7d0f7d057d0f7d0f7d0f7d 22,
  .win .white (.node 42 41 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d037d0e000fff0fff0fff0fff0eff002803ff100003ff03ff03ff03ff03ff00200f8103ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0f7d057d0f7d0f7d0f7d0f7d037d0f7d 48,
  .win .white (.node 19 3 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff00300eff05ff0fff0fff0fff0eff00280001057f00310030037d037d037d037d0f0110000f7d0f7d 2,
  .win .black (.node 18 54 none (.line 4) (.line 1) [])
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f950c0100011fbb1fbf1fbf1fbf1fbf1fbb0c011fbb00011fbf1fbf1fbf1fbf1fbf0c001fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 55,
  .win .black (.node 51 49 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f391f1500401f151fbf1fbf0c000c0108000001003f1f8f1fbf1fbf1fbf1fbf1fbb1f941f8f1f951fbf1fbf1fbf1fbf1fbf1fbb1f8e1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .win .black (.node 52 48 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401fbf1fbf0c000800000100010001003f1fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f961fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .white (.node 53 55 none (.line 0) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f810001002003ff03fe0fff0fff0fff004005ff0eff0fff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .black (.node 17 3 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf08001fbb1f8f1fbb08001fbf1fbf1fbf1fbb0a011f8f00011fbb1fbf1f3d1f3d1f3d0040003d1f0c1f3d1f3d 4,
  .lost .black (.line 2) []
    0x08001f0d1f0d0a001f3d1f3d1f3d1f3d00401f950a011fbf1fbf1fbf1fbf1fbf1fbf01001f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 55,
  .win .black (.node 35 33 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f08000001003f00401fbf1fbf1fbf1fbf01001f951f8e1f951fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d 32,
  .win .white (.node 24 17 none (.line 5) (.line 3) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff003110000fff0fff0fff0fff0fff0eff003000280fff0fff0fff0fff0fff0eff0f8100200fff0fff0fff0fff0fff0eff04ff03ff0f7d0f7d0f7d0f7d0f7d057d0e7d037d 32,
  .win .black (.node 39 12 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf08001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf00011fbb1f8f1fbb0a001fbf1fbf1fbf1fbb00011f8f0a011fbb1fbf1fbf1f8f1f8f1f8f003f1f8f1f8e1fbf1fbf1f3d1f391f1500401f151f391f3d1f3d 4,
  .win .black (.node 20 10 none .knight (.knight 10) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf01001f9701001f971fbb1f8f1f8f1f8f1f8f1f8f003f000e1fbf1f3d1f3d1f3d1f391f151f0d1f150040 0,
  .win .white (.node 28 12 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff00200eff05ff0fff0fff0fff0004057f0001057f0eff0fff0fff03ff03ff03ff0f8103fe0fff0fff0fff0f7d0e7d057d1000057d0e7d0f7d0f7d 4,
  .win .white (.node 24 48 none (.line 2) (.line 6) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d037d0fff0fff0fff0fff0fff003000310f810fff0fff0fff0fff0fff0eff100000010fff0fff0fff0fff0fff0fff0e8000010fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 41,
  .win .white (.node 20 48 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d100003ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff000103fe0fff0fff0fff0fff0fff00010eff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0f7d00280f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00280fff0fff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff0fff0eff057f1000057f0eff03ff03ff03ff03ff03ff002003ff03ff0f7d0f7d0f7d0e7d0028037d057d0e7d 18,
  .win .black (.node 54 62 none (.line 2) (.line 0) [])
    0x1f0d003d0c0100401f3d1f3d1f3d1f3d1f910c001fbf1f910c010c010c001fbf1f930a001fbb1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .lost .black (.line 1) [(405, (.node 5 6 none (.line 0) (.line 1) []))]
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1f931f8b1fbf1fbb1f971fbf1fbf1fbf0a000c010c001f931fbb1fbf1fbf1fbf00400c010c001f0d1f0d1f0d1f0d1f0d 7,
  .lost .black (.line 7) []
    0x003800401f0d1f151f391f3d1f3d1f3d1f8f0c0108000c001fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 62,
  .win .white (.node 14 9 none (.line 1) (.line 2) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff0fff0eff057f0031057f03ff002000010001000100010f8103ff0f7d0f7d0f7d0f7d0e7d057d1000057d 1,
  .win .black (.node 13 14 none (.line 0) (.line 2) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0c00003f0c001f8f01001fbf1fbf1fbf1f1500401f151f391f3d1f3d1f3d1f3d 6,
  .win .black (.node 33 24 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb08001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb0a0000401fbf1fbf1fbf1fbf1fbf0c001fbb1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 16,
  .win .black (.node 22 38 none (.line 2) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f0c010c010c010c010c001fbf1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb08001fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d 39,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f0c080000401fbf1fbf1fbf1fbf1fbb0a011f8f1f951fbf1fbf1fbf1fbf0a011fbb1f8f1fbb1fbf1fbf1fbf0a011fbf1fbf1f8f1fbf1fbf1fbf0a011fbf1fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1fbf1fbf1f8f1fbf0a001fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .lost .white (.line 3) [(3129, (.node 40 48 none (.line 2) (.line 3) [])), (3129, (.node 40 48 none (.line 2) (.line 3) []))]
    0x0f7d0f7d0f7d0f7d0f7d047d0e7d100003ff03ff03ff03ff03ff02ff017f00310fff0fff0fff0fff0fff000401ff00200fff0fff0fff0fff0fff04ff04ff03fe0fff0fff0fff0fff05ff05ff0eff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0f7d057d057d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff003005ff0fff0fff0fff0eff00200eff00310fff0fff0fff0fff057f0031057f0eff0fff0fff0fff0fff037d003010000f7d0f7d0f7d0f7d0f7d 5,
  .lost .white (.line 3) [(3078, (.node 40 48 none (.line 2) (.line 3) [])), (3078, (.node 40 48 none (.line 2) (.line 3) []))]
    0x0f7d0f7d0f7d0f7d0f7d047d047d100003ff03ff03ff03ff03ff02ff017f00310fff0fff0fff0fff0fff000401ff00200fff0fff0fff0fff0fff04ff04ff03fe0fff0fff0fff0fff05ff05ff0eff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 38 30 none (.line 3) (.line 0) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f970c001f970c010c001fbf1fbf1fbf1f8f003f00401fbf1fbf1fbf1fbf1fbf1f950c000c011fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 29,
  .win .white (.node 25 9 none (.line 3) (.line 0) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff00200eff0fff0fff0fff0fff0eff057f0001057f0fff0fff0fff0fff03fe03ff0f8110000f7d0f7d0f7d0f7d0e7d0028037d057d 8,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff003005ff0fff0fff0fff0eff00300eff00310fff0fff0fff0fff057f0031057f0eff0fff0fff0fff0fff037d002010000f7d0f7d0f7d0f7d0f7d 5,
  .lost .black (.line 3) [(3769, (.node 41 50 none (.line 4) (.line 3) [])), (3641, (.node 49 57 none (.line 2) (.line 0) []))]
    0x1f0d1f0d1f0d1f091f011f0500401f111f8f1f8f1f8f1f8f1f8b00050c001f851fbf1fbf1fbf1fbb1f911f8108001f911fbf1fbf1fbf1f971f931f8b1fbb1f931fbf1fbf1f971f971fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1f151f3d1f3d1f3d1f3d1f0d1f3d1f3d 57,
  .win .white (.node 42 49 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d00300f7d1000057d03ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff002003ff05ff0fff0fff0fff0fff00280eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 57,
  .win .white (.node 20 48 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d10000fff0fff0fff00300031003100310f810fff0fff0fff0fff0fff0eff000103ff0fff0fff0fff0fff0fff00010eff03ff0fff0fff0fff0fff00010fff0fff03ff0fff0fff0fff00200fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0f7d057d0f7d0f7d0f7d0f7d0f7d037d 56,
  .lost .white (.line 1) []
    0x0f7d0e7d057d037d057d0e7d0f7d0f7d00280fff1000002003ff03ff03ff03ff0fff0eff05ff03ff00280eff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 53,
  .win .black (.node 22 4 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f0d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1f971fbf1fbf1f8f1f8f1fbf1fbf1fbf1f971f971fbf1f8f1f8f1fbf1fbf1fbf1fbf08001f931f8b1f8b08001fbf1fbf1fbf1fbb00011f871f871fbf1fbb1fbf1f0d1f0d1f0d003d0c0100401f3d1f3d 2,
  .win .black (.node 46 53 none (.line 6) (.line 5) [])
    0x1f391f151f0d00401f391f3d1f3d1f3d1f8f1f8f003f1f8f1f8f0a001fbf1fbf1fbb08001f8f0a001fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 60,
  .win .white (.node 21 5 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff05ff0eff003000290fff0fff0fff0fff0eff057f000105000eff0fff0fff0fff037d037d0f0110000f7d0f7d0f7d0f7d 4,
  .win .white (.node 57 59 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d10000f0100010020037d0fff0fff0e8005ff03ff00280eff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .white (.node 54 38 none (.line 3) (.line 1) [])
    0x0f7d037d0f7d0f7d057d0f7d0f7d0f7d0eff00200eff05ff0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff03ff05fe0eff0fff0fff0fff0fff0eff03ff00040fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .lost .white (.line 0) []
    0x037d037d037d002010000f7d00280f7d0fff0eff05ff03ff00280eff0fff0fff0fff05ff0eff03fe0eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .lost .white (.line 4) []
    0x0020003100300f7d0f7d0f7d0f7d0f7d003110000eff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff00310fff0fff0fff0fff0fff0fff03ff00300fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 54,
  .win .white (.node 4 21 none .knight (.knight 21) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f810fff0fff0fff0fff0fff0fff0f800f800fff0fff0fff0fff0fff0f7d1000003100040031003100300f7d 6,
  .win .white (.node 13 4 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff00200fff0fff0fff0fff0eff002000300fff0eff0fff0fff037d037d037d0f0110000f7d0f7d0f7d 3,
  .win .black (.node 18 9 none (.line 7) (.line 2) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb08001f8f10001fbf1fbf1fbf1fbf1fbf1f8e003f1f8f1f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .win .white (.node 25 16 none (.line 7) (.line 2) [])
    0x0f7d057d057d0f7d0f7d0f7d0f7d037d0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff0fff0fff05ff05ff0eff03ff0fff0fff0fff0fff0fff04ff002003ff0fff0fff0fff03fe03ff02ff01ff0f8103ff03ff03ff03ff03ff02ff01ff00010f7d0f7d0f7d0f7d0f7d00300f7d1000 0,
  .lost .white (.line 1) []
    0x0f7d100000300f7d0f7d0f7d0f7d0f7d0fff002900290fff0fff0fff0fff0fff00200fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .black (.node 9 1 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c001fbb1fbf1fbf1fbf1fbf1fbb00160c001f971f3d1f3d1f3d0a001f3d0040003d1f0d 2,
  .lost .black (.line 3) []
    0x1f1500401f151f391f3d1f3d1f3d1f3d0c010c000c001fbf1fbf1fbf1fbf1fbf0c001f8e1f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .lost .black (.line 0) []
    0x1f0d1f0d080000401f3d1f3d1f3d1f3d1fbb1f951f8f0a001fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f01001fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 60,
  .win .white (.node 57 49 none (.line 3) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0e7d057d0020057d0fff0fff03fe03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff002803ff10000fff0fff0fff0fff0fff0eff03ff0e800fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 40,
  .win .black (.node 26 33 none (.line 6) (.line 4) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf1fbf1fbf1f8e003f1f8f1fbf1fbf1fbf1fbf1fbb08001f8f00401fbf1fbf1fbf1fbf08000c010c011fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 24,
  .lost .white (.line 2) []
    0x037d037d037d037d037d0020037d037d0fff0fff0fff0eff05ff100000280eff0fff0fff0fff0030003100310eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 50,
  .lost .white (.line 0) []
    0x037d037d037d037d037d037d003010000fff0fff0fff0fff0eff002803ff05ff0fff0fff0fff0fff0fff0eff00290eff0fff0fff0fff0fff0fff002903ff0fff0fff0fff0fff0fff00290fff03ff0fff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .black (.node 60 62 none (.line 0) (.line 1) [])
    0x0040003d00010c001f0d1f0d1f0d1f0d1f951f8f0a011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a001fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 42 58 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d00400c01003d1f0d1f0d0c000c010c010c011f8500011f911fbb1fbf1fbf1f971f931f8b0c001f931f971fbf1f971f971fbf1f8f1f8f1fbf1f971f971f971fbf1fbf1f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f0d1f3d1f3d 60,
  .lost .black (.line 1) [(3697, (.node 56 57 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d00400c010c001fbf1fbf1fbf1fbf003a1f911f951f851fbf1fbf1fbf1fbf1f971f9308001f8b1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1f971f971fbf1fbf1fbf1fbf1f8f1f971f971fbf1fbf1fbf1fbf1fbf1f8f1f151f3d1f3d1f3d1f3d1f3d1f3d1f0d 58,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf08001fbb1f971fbf01001fbf1fbf1fbf0c011f971fbb1fbf1fbf1fbf1fbf1fbf0c0000401f3d1f3d1f3d1f3d1f3d1f3d 6,
  .lost .black (.line 3) [(2610, (.node 32 40 none (.line 2) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f111f1100401f8f1f8f1f8f1f8f1f8f1f8f0c010c011fbf1fbf1fbf1fbf1fbf1fbb0c000c011f8f1f8f1f8f1f8f1f8f1f8b1f810c001fbf1fbf1fbf1fbf1fbf1f931f911f8f1fbf1fbf1fbf1fbf1f971f961fbb1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1f3d1f3d1f151f3d1f3d1f3d1f3d1f0d 56,
  .win .white (.node 14 12 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff00040fff0fff0fff0fff0eff057f03ff057e0eff0fff0fff03ff002000010f8103ff03ff03ff03ff0f7d0e7d057d1000057d0e7d0f7d0f7d 4,
  .lost .white (.line 2) []
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff00280fff0fff0fff0fff03ff0eff00290fff0fff0fff0fff0fff03ff00290eff0fff0fff0fff0fff0fff002003ff03ff03ff03ff03ff03ff03ff100005ff0eff0fff0fff0fff0fff0fff0f7d0e00057d0f7d0f7d0f7d0f7d0f7d 15,
  .lost .white (.line 5) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0eff0fff0eff0fff0fff0fff0fff0eff00200028100003ff03ff03ff03ff03ff03ff002803ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 40,
  .win .black (.node 3 24 none (.line 6) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb000100401fbf1fbf1fbf1fbf1fbf0001003a1fbf1f3d1f3d1f3d1f3d08001f3d1f3d1f3d 16,
  .win .black (.node 34 50 none (.line 2) (.line 7) [])
    0x1f3d1f3d1f3d1f3900401f0d1f151f391fbf1fbf08000c010c01003f1f8f1f8f1fbf1fbf1fbf1fbb1f9500011f951fbb1fbf1fbf1fbf1f971fbb08001fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 59,
  .win .black (.node 54 55 none (.line 0) (.line 2) [])
    0x1f0d1f151f391f3d1f3d1f3d1f3d1f3d003f0c001f8f1f8f1f8f1f8f1f8f1f8f00400a011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb08010c010c001fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .win .black (.node 62 54 none (.line 3) (.line 6) [])
    0x0a0008001f151f391f3d1f3d1f3d1f3d1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f00400c011f951fbb1fbf1fbf1fbf1fbf003a1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 47,
  .lost .black (.knight 19) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf0c000c010c011fbf1fbf1fbf1f3d0c000c010c010c0100401f3d1f3d 2,
  .win .white (.node 49 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d00040f0010000fff0fff0fff0fff0fff0fff00300f810fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 6) []
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d03ff002003ff03ff03ff03ff03ff03ff100003fe00290eff0fff0fff0fff0fff0eff0031003100200fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .lost .black (.line 2) [(2088, (.node 56 32 none (.line 3) (.line 2) [])), (2088, (.node 56 32 none (.line 3) (.line 2) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d0c001fbf1fbf1fbf1fbf1fbf1fbf1fbb00011fbf1fbf1fbf1fbf1fbf1fbb1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf0c000c001fbf1fbf1fbf1fbf1fbf1fbb0c0100401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 24,
  .win .white (.node 59 61 none (.line 0) (.line 1) [])
    0x100000310f0100010020037d037d037d048001fe01ff04ff0eff0fff0fff0fff0eff0eff02ff04ff05ff0fff0fff0fff0fff0fff03ff0fff05ff05ff0fff0fff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff0fff0fff05ff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 39 55 none (.line 2) (.line 5) [])
    0x037d10000e000f7d0f7d0f7d0f7d0f7d0f810fff0fff0fff0fff0fff0fff0fff000100200eff0fff0fff0fff0fff0fff00200eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .white (.node 1 0 none (.line 1) (.line 3) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff00200eff0fff0fff0fff0fff0fff0fff04ff047f10000fff0fff0fff0fff03fe02ff017f0031037d037d037d037d037d027d00200f01 16,
  .win .white (.node 33 57 none (.line 2) (.line 0) [])
    0x037d037d037d037d037d037d0f0110000fff0fff0fff0fff0eff0029000105ff0fff0fff0fff0fff00290eff00010eff0fff0fff0fff00290fff0fff00200fff0fff0fff00290fff0fff0fff03ff0fff0fff00280fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 41 57 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d00040f0110000fff0fff0fff0fff0eff05ff000105ff0fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff05ff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 16 2 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf0a001f8f1fbb08001fbf1fbf1fbf1fbb0a001f8f00011fbb1f3d1f3d1f3d1f3d0040003d1f0d1f0d 3,
  .win .black (.node 14 54 none (.line 2) (.line 5) [])
    0x1f151f0d00401f391f3d1f3d1f3d1f3d1f8f003f0c010c001fbf1fbf1fbf1fbf1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbf1fbf00011fbf1fbf1f971fbf1fbf1fbf1fbf00011fbf1fbf1fbf1f971fbf1fbf1fbf08001fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 61,
  .lost .black (.line 0) []
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f0a001fbb1fbf1fbf1fbf1fbf1fbf080000400c011fbf1fbf1fbf1fbf1fbf1f8f1f950c011fbf1fbf1fbf1fbf1fbf1f0d1f390c001f3d1f3d1f3d1f3d1f3d 22,
  .win .white (.node 11 13 none (.line 0) (.line 2) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff057f0eff0fff0fff0fff0fff00300f810001003003ff03ff03ff0e7d057d100005000e7d0f7d0f7d0f7d 5,
  .win .black (.node 26 62 none (.line 4) (.line 1) [])
    0x0040003d1f0d1f0d1f0d1f0d1f0d1f0d1f950c0100011fbb1fbf1fbf1fbf1fbf1fbb0c011fbb00011fbf1fbf1fbf1fbf1fbf0c011fbf1fbf00011fbf1fbf1fbf1fbf0c001fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .black (.line 0) []
    0x1f3d1f0d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1f8f1fbf1fbf1fbf1fbf1f971fbf1f8f1f8f1fbf1fbf1fbf1f971fbf1fbf1f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1f8f1f8f1fbf1f971fbf1fbf1fbf1f931f8b1f8b1f931fbf1fbf1fbf1fbf1f931f871f870012003a1fbf1fbf1fbf1f0d08000c0100401f3d1f3d1f3d1f3d 4,
  .lost .white (.line 1) []
    0x10000030037d037d037d037d037d037d05ff03ff05ff0eff0fff0fff0fff0fff000403ff0eff05ff0fff0fff0fff0fff0fff00040fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 2) [(578, (.node 17 9 none (.line 3) (.line 2) [])), (578, (.node 17 9 none (.line 3) (.line 2) []))]
    0x0f7d057d0f7d0f7d0f7d0f7d037d0f7d0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff047f03ff047f0fff0fff0fff0fff0eff00200020017f03ff03ff03ff03ff02ff0031002101ff0f7d0f7d0f7d0f7d047d0e7d1000047d 1,
  .win .black (.node 8 10 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb0c010c001f971fbb1fbf1fbf1fbf1fbf0040003f00010c001f3d1f3d1f3d1f390c010c001f151f39 11,
  .win .white (.node 8 1 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff00040fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff00200f7d0f7d0f7d0f7d0f7d10000f010030 2,
  .win .white (.node 11 3 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff0fff0fff05ff05ff0fff03ff03fe0fff05ff0fff0fff05ff04ff02ff02ff04ff05ff0fff0fff003000310030003100310eff037d037d037d037d0f01003110000f7d 1,
  .lost .black (.line 0) []
    0x080000401f3d1f3d1f3d1f3d1f3d1f3d0c011f951fbb1fbf1fbf1fbf1fbf1fbf0c011fbb1f971fbf1fbf1fbf1fbf1fbf0c001fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a011fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a011f8f1fbf1fbf1fbf1fbf0a001fbf004008001f3d1f3d1f3d1f3d1f3d1f391f151f0d 9,
  .win .white (.node 9 25 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05fe0eff03ff0eff0fff0fff0fff0fff0004057f03ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff000105ff0fff0fff0fff0fff05ff0eff00200eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 24,
  .lost .white (.line 1) [(706, (.node 1 3 none (.line 0) (.line 3) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff05ff0fff0fff0fff0fff0fff0fff05ff0eff0031003100200eff0fff0fff0eff057f0eff00290031057f037d037d037d037d0f0110000020037d 2,
  .win .black (.node 29 2 none (.line 7) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf08001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf00011fbb1f8f1fbb1f971fbf1fbf1fbf003a00011f8f1f971fbb1f3d1f3d1f3d1f3d0040003d1f0d1f0d 3,
  .win .white (.node 5 14 none (.line 4) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff03fe0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03fe0fff0fff057d037d002000040f7d0f7d0f7d0f7d 15,
  .win .white (.node 52 50 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0e7d057d1000057d0e7d03ff03ff03ff002000010f8103ff03ff0fff0fff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff000403ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03fe0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .win .white (.node 40 48 none (.line 2) (.line 7) [])
    0x0f7d0f7d0f7d0f7d0f7d0e001000037d03ff03ff03ff03ff03ff03ff00310f810fff0fff0fff0fff0fff0eff002900200fff0fff0fff0fff0fff00280eff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 57,
  .lost .white (.line 1) []
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0e80057f03ff057f00040fff0fff0fff0f7d10000020037d037d037d037d037d 6,
  .win .black (.node 30 62 none (.line 2) (.line 1) [])
    0x0040003d1f0d1f0d1f0d1f0c1f3d1f3d1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbf1fbf00011fbf1fbf1f971fbf1fbf1fbf1fbf08001fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 1 2 none (.line 0) (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf0a011f8f1fbb1fbf1fbf1fbf1fbf1fbb00401f8f0a001fbb1f0d1f0d1f0d1f0d0c01003d08001f0d 11,
  .win .black (.node 11 9 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb0a000a0000401f8f1f8f1f8f1f8f08000001003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d1f15 16,
  .lost .white (.knight 57) []
    0x0f7d0f7d0f7d0f7d0f7d002800040f7d0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff002910000fff0fff0fff0fff0fff002000310fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .black (.node 12 5 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1f971fbb1f8f1fbb0a011fbf1fbf1fbf003a1f971f8f08001fbb1fbf1fbf1fbf1f3d0040003d1f0d1f0d1f0d1f0d1f0d 6,
  .win .black (.node 30 3 none (.line 7) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf08001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf00011fbb1f8f1fbb1fbf1fbf1fbf1fbf003a00011f8f0a001fbb1fbf1f3d1f3d1f3d0040003d1f0d1f0d1f0d 4,
  .win .black (.node 21 23 none (.line 0) (.line 3) [])
    0x1f3d0c001f3d1f3d1f151f151f3d1f3d1fbf0c011fbf1f971f971fbf1fbf1fbf1fbf0c011f971f971fbf1fbf1fbf1fbf00400c011f931fbf1fbf1fbf1fbf1fbf0c011f871f8b1f8f1f8f1f8f1f8f1f8f003f00010c001f8f1f8f1f8f1f8f1f8f1f8f1f911f931fbf1fbf1fbf1fbf1fbf1f0d1f391f151f151f3d1f3d1f3d1f3d 39,
  .win .white (.node 29 5 none (.line 3) (.line 0) [])
    0x0f7d0f7d037d037d0f7d0f7d0f7d0f7d0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff05ff0fff0fff03ff03ff0fff0fff05ff05ff05ff0fff003003ff0fff05ff05ff0fff05ff04ff000102ff04ff05ff0fff0fff0eff047f0001017f0031003100300fff037d037d0f01003110000f7d0f7d0f7d 3,
  .win .white (.node 51 49 none (.line 1) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d057d03ff03ff03ff03ff002000010f8103ff0fff0fff0fff0fff0eff002903ff10000fff0fff0fff0fff0020003100310eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 40,
  .lost .white (.line 5) [(3901, (.node 54 52 none (.line 1) (.line 3) []))]
    0x057d027d10000e7d057d0e7d0f7d0f7d03ff00200001038103ff03ff03ff03ff05ff02ff002802ff05fe0eff0fff0fff0eff03ff0eff03ff0eff0fff0fff0fff0fff03ff0fff03ff0fff0fff0fff0fff0fff03ff0fff03ff0fff0fff0fff0fff0fff03ff0fff03ff0fff0fff0fff0fff0f7d037d0f7d037d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 5 22 none .knight (.knight 22) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f01001fbf1fbf1fbf1fbf1fbf1f95000e1f951fbb1fbf1fbf1fbf1fbf00401f3d01001f151f3d1f3d1f3d1f3d 7,
  .win .black (.node 34 32 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf0a00003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a0100401fbf1fbf1fbf1fbf1f8e0c000001003f1fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1f3d1f3d1f3d1f151f3d1f3d1f3d1f0d 40,
  .win .black (.node 39 53 none (.line 6) (.line 3) [])
    0x1f391f1500401f151f391f3d1f3d1f3d1f8f1f8f003f1f8f1f8f1f8f1f8f1f8f1fbb00011f8f1f951fbb1fbf1fbf1fbf080001001f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 62 63 none (.line 0) (.line 2) [])
    0x003d0c001f0d1f0d1f0c1f3d1f3d1f3d00400a011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a001fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .lost .white (.line 0) []
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05ff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff04ff02ff0eff0eff05ff0fff0fff0fff047f017f017e047f0031003100300fff037d0020003110000f7d0f7d0f7d0f7d 4,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff003003ff0eff0fff0fff0fff0fff0e800fff03ff057f0f7d0f7d0f7d0f7d0f7d100000300030 2,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0c0001001f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1f3d1f3d1f3d1f3d004008001f0d1f0d 3,
  .lost .white (.knight 19) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0030003100310fff0fff0fff0fff0f7d0f7d0f7d10000031003100310030 4,
  .win .black (.node 2 0 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf0a001fbf0c011fbf1fbf1fbf1fbf1fbf1fbf0a011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a0100401f0d1f0d1f0d1f0d1f0d0c000001003d 8,
  .win .black (.node 6 7 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f961fbf1fbf1fbf1fbf1fbf00401f930a001fbf1fbf1fbf1fbf1fbf0c010c001fbb1fbf1fbf1fbf1fbf1fbf003d0c001f091f0d1f0d1f0d1f0d1f0d 23,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf01001f971fbf1fbf1fbf1fbf1fbf00401f970a001fbf1fbf1fbf1fbf1fbf08001f0d1f0d1f0d1f0d1f0d1f0d1f0d 15,
  .lost .white (.line 1) []
    0x0f7d10000020037d037d037d037d037d0eff05ff03ff00290eff0fff0fff0fff05ff002903ff0eff00280fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .lost .black (.line 5) []
    0x0c001f391f3d1f3d1f3d1f3d1f3d1f3d0c010040003a1fbf1fbf1fbf1fbf1fbf08000c011f8f1f8f1f8f1f8f1f8f1f8f1f8f1f951fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f151f3d1f3d 54,
  .win .white (.node 28 10 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05fe0fff0fff03ff0fff0fff0fff0fff0fff00200eff03ff0eff05ff0fff0fff0fff0eff000103ff057f000403ff03ff03ff03ff03ff0f8103ff03ff0f7d0f7d0f7d0e7d057d1000057d0e7d 2,
  .win .white (.node 32 33 none (.line 0) (.line 7) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0e8003ff0eff0fff0fff0fff0fff0eff10000031057f0fff0fff0fff0fff003000310f8100200fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 42,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00310eff0fff0fff0fff0fff0fff0fff0031057e003100300fff0fff0fff0fff003010000f7d0f7d0f7d0f7d0f7d0f7d 6,
  .lost .black (.line 0) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf0a010a001fbf1fbf1fbb1f8f1fbb0a010a011fbf1fbf1fbf1f971f8f0a011fbf1fbf1fbf1fbf1fbf1f0d0c0000401f3d1f3d1f3d1f3d1f3d 5,
  .win .white (.node 31 13 none (.line 7) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff00200eff0fff0eff05ff0fff0fff0fff0eff00010030057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff0e00057d037d057d0e7d0f7d0f7d0f7d 14,
  .win .black (.node 26 2 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1f971fbb00011fbb1fbf1fbf1fbf1fbf1fbb0c0100010c001fbb1f3d1f3d1f3d1f3d0040003d1f0d1f0d 3,
  .win .black (.node 3 2 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f961fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f0a00003a1f0d1f0d1f0d1f0d0800003d00401f3d 1,
  .win .white (.node 54 38 none (.line 3) (.line 1) [])
    0x0f7d037d0f7d0f7d057d0f7d0f7d0f7d0eff00200eff05ff0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff003105ff0eff0fff0fff0fff0fff0eff00310eff05fe0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .lost .white (.line 1) []
    0x1000003100300f7d0f7d0f7d0f7d0f7d0fff00290fff0fff0fff0fff0fff0fff0fff000200290fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.knight 55) []
    0x037d057d10000f7d0f7d0f7d0f7d0f7d00040031002903800fff0fff0fff0fff03ff00200eff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 21 17 none (.line 1) (.line 0) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f970c000c010800000100010001003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951f3d1f3d1f3d1f3d1f151f391f0d1f39 16,
  .win .white (.node 2 0 none (.line 1) (.line 3) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00280fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff057f10000f7d0f7d0f7d00300031002000010f01 8,
  .win .white (.node 22 50 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0e7d057d100000280e7d0fff0fff0fff0fff03fe0f8103ff03ff0fff0fff0fff0eff000103ff05ff0eff0fff0fff0fff00010eff03ff0eff05ff0fff0fff00010fff0fff03ff0fff0fff0fff00200fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 58,
  .win .black (.node 26 8 none (.line 7) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c0008001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb000100401f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1f3d1f3d1f3d1f3d1f3d1f391f151f0d 16,
  .lost .black (.line 2) []
    0x0c001f041f391f3d1f3d1f3d1f3d1f3d0c011f851f8a1fbf1fbf1fbf1fbf1fbf00400c011f931fbf1fbf1fbf1fbf1fbf1fbf0c011f971f971fbf1fbf1fbf1fbf1fbf0c001fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f15 47,
  .win .white (.node 3 17 none (.line 6) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0eff057e03ff057f0fff0fff0fff0fff0fff00200f8103ff0fff0fff0fff0fff0eff0001002110000f7d0f7d0f7d0f7d00200e7d037d0e7d 8,
  .lost .white (.line 0) [(406, (.node 7 6 none (.line 1) (.line 0) [])), (406, (.node 7 6 none (.line 1) (.line 0) []))]
    0x037d037d0f7d0f7d0f7d0f7d0f7d0f7d03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff02ff0eff00200fff0fff0fff0fff0fff017f017f00280eff0fff0fff0fff0fff0030003110000f7d0f7d0f7d0f7d0f7d 5,
  .win .black (.node 61 60 none (.line 1) (.line 0) [])
    0x1f0d1f0d0c00003d00401f3d1f3d1f3d1fbf1fbb0a001f8e1f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .win .black (.node 51 58 none (.line 6) (.line 0) [])
    0x1f0d1f0d1f0d1f0d1f0d003d00401f3d1fbf1fbf1fbf1fbb08001f8f0a001fbb1fbf1fbf1fbf1f971fbb1f8f0a011fbf1fbf1fbf1f971fbf1fbf0a001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .win .white (.node 17 1 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00300fff0fff0fff0fff0fff05ff0eff00200eff0fff0fff0fff00300eff057f0001057f0f7d0f7d0f7d0f7d0f7d10000f01037d 2,
  .win .white (.node 5 7 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff10000fff00200fff0fff0fff0fff0fff0f0100010030037d037d037d037d037d 15,
  .win .black (.node 57 56 none (.line 1) (.line 2) [])
    0x1f0d1f0d1f0d1f0d1f0d1f0d0c00003d1fbf1fbf1fbf1fbf1fbf1fbb0a0100401fbf1fbf1fbf1fbf1fbf0a011fbb1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf0a001fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .black (.node 45 61 none (.line 2) (.line 0) [])
    0x1f0d1f0d003d00401f3d1f3d1f3d1f3d1fbb1f9500010a001fbb1fbf1fbf1fbf1f971fbb08000a011fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 9 16 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf0a001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a0100401f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb08001f8f1f3d1f3d1f3d1f3d1f3d1f151f391f0d 24,
  .win .black (.node 11 51 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f391f1500401f151f391f3d1f8f1f8f1f8f1f8f003f1f8f1f8f1f8f1fbf1fbf1fbb1f9500011f951fbb1fbf1fbf1fbf1f971fbb00011fbb1f971fbf1fbf1f971fbf1fbf00011fbf1fbf1f971f971fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1f3d1f3d1f3d1f3d0c001f3d1f3d1f3d 59,
  .win .black (.node 54 55 none (.line 0) (.line 2) [])
    0x1f0d1f1501001f3d1f3d1f3d1f3d1f3d003f0c001f8e1fbf1fbf1fbf1fbf1fbf00401f951fbb1fbf1fbf1fbf1fbf1fbf1fbf003a1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .lost .black (.line 1) [(3681, (.node 56 57 none (.line 0) (.line 1) [])), (3681, (.node 56 57 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d00400c010c001fbf1fbf1fbf1fbf1fbb0a001f851f851fbf1fbf1fbf1fbf1fbf08001f8b1f8b1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f0d 58,
  .win .white (.node 35 32 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0eff003003ff0fff0fff0fff00300030000100010f810fff0fff0fff0fff0fff0eff003110000fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff05ff0fff0fff0fff0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d 24,
  .win .white (.node 21 23 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff100000310fff0fff0fff0fff0fff0fff003100210fff0fff0fff0fff0fff0fff0f81000100300fff0fff0fff0fff0fff0fff00300fff00290fff0fff0fff0fff0f7d0f7d0f7d0f7d00280f7d0f7d0f7d 39,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0eff00310eff00300fff0fff0fff0fff057f0031057f0eff0fff0fff0fff0fff037d002010000f7d0f7d0f7d0f7d0f7d 5,
  .win .black (.node 51 49 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f391f1500401f151fbf1fbf0c000c0108000001003f1f8f1fbf1fbf1fbf1fbf1fbb1f941f8f1f951fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .win .white (.node 28 12 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff00200eff05ff0fff0fff0fff0004057f0001057f0eff0fff0fff03ff03ff03ff0f8103ff03fe0fff0fff0f7d0e7d057d1000057d0e7d0f7d0f7d 4,
  .lost .white (.line 6) []
    0x0f7d0f7d0f7d0f7d0f7d0030003100200fff0fff0fff0fff0fff0eff100000310fff0fff0fff0fff003000310eff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 49,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00290eff0fff0fff0fff0fff0fff00040eff00291000037d037d037d037d037d037d037d0030 8,
  .win .black (.node 53 60 none (.line 6) (.line 0) [])
    0x1f3d1f3d0c00003d00401f3d1f3d1f3d1fbf1fbb08001f8e1f951fbb1fbf1fbf1fbf1f971fbb1fbf1fbb0c001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .lost .white (.line 2) []
    0x037d0f7d0f7d0f7d0f7d057d057d0f7d03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff003005ff05ff0fff0fff0fff0fff03ff003104ff0fff0fff0fff0fff0fff0030003102ff03ff03ff03ff03ff03ff0031003102fe0fff0fff0fff0fff0fff1000047d047d0f7d0f7d0f7d0f7d0f7d 7,
  .lost .white (.line 1) []
    0x0f7d057d0f7d0f7d0f7d0f7d037d0f7d0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f0fff0fff0fff00280fff1000002003ff0fff0fff0fff0fff0eff05ff03ff00280f7d0f7d0f7d0f7d057d0e7d037d0e7d 18,
  .win .black (.node 3 6 none (.line 0) (.line 7) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c010c0108001fbf1fbf1fbf1fbf00401f8f0a011fbb1fbf1fbf1fbf1fbf1f0d003d0001000108001f0d1f0d1f0d 15,
  .lost .black (.line 6) [(389, (.node 12 14 none (.line 0) (.line 2) []))]
    0x1f3d1f0d1f3d1f0d1f3d1f3d1f3d1f151fbf1f8f1fbf1f8f1fbf1fbf1f971fbf1fbf1f8f1fbf1f8f1fbf1f971fbf1f971f971f8f1fbf1f8f1f971fbf1f971fbf1fbb1f871fbb1f871fbb1f971fbf1fbf1f971f8b1f971f8b1f971fbb1fbf1fbf1f8f000f000108000c010c001fbf1fbf1f151f3900401f091f151f391f3d1f3d 5,
  .win .white (.node 3 17 none (.line 6) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05fe0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f0fff0fff0fff0fff0fff00200f8103ff0fff0fff0fff0fff0eff0001002110000f7d0f7d0f7d0f7d00200e7d037d0e7d 8,
  .win .black (.node 60 53 none (.line 5) (.line 7) [])
    0x003800401f0d08001f391f3d1f3d1f3d1f8f0c01003f0c001fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 62,
  .win .black (.node 51 49 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d00401f8f1f8f1f8f1f8f08000001003f1f8f1fbf1fbf1fbf1fbf1fbb10001f8f1f951fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .lost .black (.line 0) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf0a011fbf1fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1fbf1fbb1f8f0a000a011fbf1fbf1fbf1fbf1f971f8f0a011fbb1fbf1fbf1fbf1fbf1f0d0c0000401f3d1f3d1f3d1f3d1f3d 5,
  .win .black (.node 34 32 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf0a01001600401fbf1fbf1fbf1fbf08000c000001003f1fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1f3d1f3d1f3d1f151f3d1f3d1f3d1f0d 40,
  .win .white (.node 50 49 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d050003ff03ff03ff03ff03ff00300f8110000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff000403ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 48,
  .win .white (.node 11 3 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff05ff0fff0fff0fff002900310eff05ff0fff0fff0fff0eff05000030057f0eff0fff0f7d0f7d0f7d10000f01037d037d037d 4,
  .win .white (.node 53 55 none (.line 0) (.line 2) [])
    0x037d057d0e7d0f7d0f7d0f7d0f7d0f7d0f810001003003ff03ff03ff03fe0fff100000290eff0fff0fff0fff0fff0fff0fff0e8000290fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .win .white (.node 23 47 none (.line 2) (.line 0) [])
    0x037d0e7d057d0f7d0f7d0f7d0f7d0f7d03ff057f0eff0fff0fff0fff0fff0fff0f81100000310fff0fff0fff0fff0fff0001002900310fff0fff0fff0fff0fff00010eff00200fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 46,
  .lost .black (.line 6) []
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f08000c010c001fbf1fbf1fbf1fbf00400c011f951fbb1fbf1fbf1fbf1fbf003a1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d 31,
  .lost .black (.line 7) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf003a1f8f1fbb1f971fbf1fbf1fbf1fbf00400c011f971fbb1fbf1fbf1fbf1fbf1f8f08001f8f1f8f1f8f1f8f1f8f1f8f1f950c001f951fbb1fbf1fbf1fbf1fbf1f391f3d1f391f151f3d1f3d1f3d1f3d 31,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d004008001fbf1fbf1fbf1fbf1fbf003a1f950c011fbf1fbf1fbf1fbf1fbf1f971fbb0c011fbf1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf1f971fbf1fbf1fbf1fbf0c001fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .win .white (.node 16 52 none (.line 4) (.line 3) [])
    0x0f7d0e7d057d1000057d00040f7d0f7d03ff03ff03ff0f8103ff03ff03ff03ff0fff0eff05ff03ff00010eff0fff0fff0fff05ff0eff03ff0eff00010fff0fff05ff0fff0fff03ff0fff0fff00010fff0fff0fff0fff03ff0fff0fff0fff00200fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 60,
  .win .white (.node 31 38 none (.line 6) (.line 7) [])
    0x0f7d00200f7d0f7d057d0f7d0f7d0f7d0eff00310eff05ff0fff0fff0fff0fff10000031057f0eff0fff0fff0fff0fff03ff0f8103fe0fff0fff0fff0fff0fff002003ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0f7d037d0f7d0f7d0f7d057d0f7d0f7d 47,
  .win .black (.node 17 33 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f9400011f951fbf1fbf1fbf1fbf1fbf010008001fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 32,
  .win .white (.node 48 57 none (.line 4) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d10000f01037d0fff0fff0fff0fff0eff05ff03ff00200fff0fff0fff0fff0030000403ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 58,
  .win .black (.node 47 54 none (.line 6) (.line 3) [])
    0x1f1500401f151f391f3d1f3d1f3d1f3d1f8f003f0c010c010c010c001fbf1fbf08001f8e1f941fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .black (.node 11 9 none (.line 1) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f961fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f00801f8f1f8f1f8f1f8f08000001003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d0040 0,
  .win .black (.node 4 32 none (.line 6) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f931f8f1fbf1fbf1fbf1fbf1fbf1fbb0c00003f1f8f1f8f1f8f1f8f1f8f1f8b00010c011fbf1fbf1fbf1fbf1fbf00010c0100401fbf1fbf1fbf1fbf00011f971fbb1fbf1f3d1f3d1f3d08001f151f3d1f3d1f3d 16,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a01003e003e1f3d1f3d1f3d0c000c010c0100401f3d 1,
  .win .white (.node 27 11 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff05ff0fff0fff05ff0eff00200eff05ff0fff0fff0fff0eff057f0001057f0eff0fff03ff03ff03ff03ff0f810031003100300f7d0f7d0e7d057d1000057d0e7d0f7d 3,
  .win .white (.node 13 9 none (.line 1) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05fe0eff03ff0eff0fff0fff0fff0fff0eff057f03ff002803ff03ff00200001000100010f8103ff0f7d0f7d0f7d0f7d0e7d057d037d1000 0,
  .win .white (.node 16 26 none .knight (.knight 26) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff10000fff0fff0fff0fff0fff0f81003100310fff0fff0fff0fff0fff0fff003100040fff0fff0fff0fff0fff0fff003000310f7d0f7d0f7d0f7d0f7d0f7d0f7d0030 32,
  .lost .white (.line 6) []
    0x0f7d0f7d0f7d0f7d0f7d0030003100200fff0fff0fff0fff0fff0eff100003ff0fff0fff0fff0fff00300031003103ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 49,
  .lost .white (.line 0) []
    0x037d037d003010000f7d0f7d0f7d0f7d0eff05ff003105ff0eff0fff0fff0fff05ff0eff00200eff00310fff0fff0fff0fff0fff0fff0fff003005ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .black (.node 23 29 none .knight (.knight 29) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00401fbf1fbf1fbf1fbf1fbf1fbf1fbf0c010c01003f1fbf1fbf1fbf1fbf1fbf01000c011fbf1fbf1fbf1fbf1fbf1fbf0c000c011fbf1fbf1fbf1fbf1fbf1fbf1f3d0c001f3d1f3d1f3d1f3d1f3d1f3d 39,
  .win .white (.node 54 62 none (.line 2) (.line 0) [])
    0x037d0f0110000f7d0f7d00040f7d0f7d05ff003000290eff0fff0fff0fff0fff0eff03fe0eff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .white (.line 1) [(3583, (.node 61 54 none (.line 5) (.line 1) []))]
    0x1000003000200e7d0f7d0f7d0f7d0f7d05ff038101ff02ff03ff03ff03ff03ff04ff03ff04ff04fe0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05fe0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 11 14 none (.line 0) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1f8e1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f0001000108001f8f1f8f1f8f00401f0d1f1501001f3d1f3d1f3d1f3d 7,
  .win .black (.node 32 59 none (.line 4) (.line 1) [])
    0x1f3d1f3d1f3d0040003d1f0d1f0d1f0d1fbf1fbf1fbb1f950c0100011fbb1fbf1fbf1fbf1f970a010c011fbb00011fbf1fbf1f971fbf1fbf08001fbf1fbf08001f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .white (.node 44 53 none (.line 4) (.line 3) [])
    0x00300f7d1000057d0e7d0f7d0f7d0f7d03ff03ff0f8100300fff0fff0fff0fff0eff05ff03ff00200eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 61,
  .win .white (.node 54 38 none (.line 3) (.line 1) [])
    0x0f7d037d0f7d0f7d057d0f7d0f7d0f7d0eff00200eff05ff0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff000405fe0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .win .black (.node 39 21 none (.line 7) (.line 6) [])
    0x0c001f3d1f3d1f3d1f3d1f3d1f3d1f3d0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c0100011fbf1fbf1fbf1fbf1fbf1fbf0c011fbf003f1fbf1fbf1fbf1fbf1fbf0c010a011fbf1fbf1fbf1fbf1fbf1fbf0040003c1f3d1f3d1f3d1f3d1f3d1f3d 7,
  .win .black (.node 18 2 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1f970a0008001fbb1f971fbf1fbf1fbf1fbb1f9700011f971fbb1f3d1f3d1f3d1f3d0040003d1f0d1f0d 3,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf0a001fbb1fbf1fbf1fbf1fbf1fbf01001fbb0a0100401f8f1f8f1f8f1f8f1f8f1f8f1f8f0c001fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1f3d1f3d1f3d1f151f3d1f3d1f3d1f0d 40,
  .win .white (.node 9 1 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0eff00310eff0fff0fff0fff00300031057e0030057f0f7d0f7d0f7d0f7d0f7d10000f01037d 2,
  .win .black (.node 56 62 none (.line 0) (.line 1) [])
    0x0040003d0001000100010001000108001f950c011f951fbb1fbf1fbf1fbf1fbf1fbb0c011fbb1f971fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 3 2 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbb1f971fbf1fbf1fbf1fbb1f970c011f97003a1f0d1f0d1f0d1f0d0800003d00401f3d 1,
  .win .black (.node 12 30 none (.line 4) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a001fbf1fbf1fbf1fbf1f971f8f0a011fbb1fbf1fbf1fbf1fbf0040003f1f8e1fbf1fbf1fbf1fbf1fbf1f951f8e00011fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb08001fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 31,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0a001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf01001f971fbf1fbf1fbf1fbf1fbf00401f971fbb1fbf1fbf1fbf1fbf1fbf08001f0d1f0d1f0d1f0d1f0d1f0d1f0d 15,
  .win .white (.node 1 10 none (.line 4) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00280fff0fff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff0fff0eff057f1000057f0eff03ff03ff03ff03ff03ff0f8103ff03ff0f7d0f7d0f7d0e7d0028037d00200e7d 18,
  .lost .white (.line 7) []
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0eff03ff0eff0fff0fff0fff0fff0fff1000002900280eff0fff0fff0fff0fff03ff002000280fff0fff0fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0f7d037d0f7d0f7d0f7d057d0f7d0f7d 47,
  .win .black (.node 51 54 none (.line 0) (.line 7) [])
    0x00401f0d1f1501001f3d1f3d1f3d1f3d1f8f003f0001000108001f8f1f8f1f8f1f951f8e1f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 63,
  .win .black (.node 26 24 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f9700401f8f1f8f1f8f1f8f1f8f08000001003f1fbf1fbf1fbf1fbf1fbf1fbb0a001f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 32,
  .win .black (.node 46 14 none (.line 3) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1f961fbf1fbf1fbf00011fbf1fbf1f971fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbf1f9700011f971fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f00401f0d0a001f391f3d1f3d1f3d1f3d 7,
  .win .black (.node 58 10 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d08001f3d1f3d1f971fbf1fbf1fbf1fbf00011fbf1fbf1fbf1f971fbf1fbf1fbf00011fbf1fbf1fbf1fbf1f971fbf1fbf00011fbf1fbf1fbf1fbf1fbf1f971fbb00011fbb1f971fbf1fbf1fbf1fbb1f9700011f971fbb1fbf1fbf1fbf1fbf0c00003f1f8f1f8f1f3d1f3d1f3d1f391f1500401f151f39 2,
  .lost .black (.line 0) []
    0x1f3d0c000c010c0000401f3d1f3d1f3d1fbf1fbb1f951f8f1f950c010c010c001fbf1f971fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 59,
  .lost .black (.knight 62) []
    0x1f0d01001f0d1f0d1f0d1f0d1f0d1f0d1f950c0108001fbb1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf1fbf000e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .win .white (.node 25 32 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0fff0fff0fff0fff0fff05ff0e800fff0fff0fff0fff0fff0fff0eff057f100003ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0004002003ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0f7d0f7d0f7d057d0f7d0f7d0f7d037d 40,
  .win .black (.node 9 8 none (.line 1) (.line 2) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1fbf1fbf0c000c010c010c010c00003f1f3d1f3d1f3d1f3d1f3d1f3900140040 0,
  .win .white (.node 7 4 none (.line 1) (.line 7) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0eff00300eff05ff0fff0fff0fff0e8010000031057f0eff0fff0fff0020000100010f01037d037d037d037d 13,
  .win .white (.node 41 25 none (.line 3) (.line 4) [])
    0x0f7d0f7d057d0f7d0f7d0f7d037d0f7d0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff00200eff0fff0fff0fff0fff0eff057f0001057f03ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff05ff003110000fff0fff0fff0fff05ff0eff00310eff0f7d0f7d0f7d057d0f7d0f7d00200f7d 16,
  .win .white (.node 41 57 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d037c0f0110000fff0fff0fff0fff0eff05ff000105800fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff05ff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d100000200fff0fff0fff0fff0030000405ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff057d0f7d0f7d0f7d0f7d0f7d0f7d037d 57,
  .win .white (.node 23 7 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff00300fff0fff0fff0fff05ff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00310fff0fff05ff0fff0fff0fff0fff00200eff05ff0fff0fff0fff0fff0fff0001057f0e800fff0fff0fff0fff0fff0f0110000f7d0f7d0f7d0f7d0f7d0f7d 6,
  .win .white (.node 10 1 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d00280fff0fff0fff0fff0fff03ff0fff0fff00290fff0fff0fff0fff03ff0fff0fff0fff00290fff0fff0fff03ff0fff0fff0fff0fff00290fff0fff03ff0fff0fff0fff0fff0fff00290eff03ff0eff0fff0fff0fff0fff0eff002003ff057f0f7d0f7d037c037d037d037d0f011000 0,
  .win .white (.node 9 1 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff00280eff03ff0eff0fff0fff0fff0fff0eff0029003005000f7d0f7d0f7d037c037d037d0f011000 0,
  .lost .white (.line 7) []
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0e8003ff0eff00280fff0fff0fff0fff1000003100290eff0fff0fff0fff0fff03ff002003ff03ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 31,
  .lost .black (.line 0) [(3941, (.node 62 61 none (.line 1) (.line 0) [])), (3941, (.node 62 61 none (.line 1) (.line 0) []))]
    0x1f0d0c000c0100401f3d1f3d1f3d1f3d1f9108000c010c011fbb1fbf1fbf1fbf1fbb1fbb1f8b1f921f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .white (.node 31 52 none (.line 6) (.line 3) [])
    0x0f7d0e7d057d1000057d00040f7d0f7d03ff03ff03ff0f8103ff03ff03ff03ff0fff0eff000103fe05ff0eff0fff0fff0fff00010eff0fff0eff05ff0fff0fff00200fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .white (.node 45 47 none (.line 0) (.line 2) [])
    0x037d0e7d057d0f7d0f7d0f7d0f7d0f7d03ff057f0eff0fff0fff0fff0fff0fff0f810001002000300fff0fff0fff0fff100005fe0eff0fff0fff0fff0fff0fff0fff0e800fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .win .white (.node 36 33 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d057d0f7d0f7d037d0f7d0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff0020000100010f8110000fff0fff0fff0fff0eff002903ff05ff0fff0fff0fff0fff00290eff03ff0eff0fff0fff0fff00290fff0fff03ff0fff0f7d0f7d00280f7d0f7d0f7d037d0f7d 32,
  .win .white (.node 25 33 none (.line 2) (.line 7) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d00200f7d0fff0fff0fff0fff0fff002900310eff0fff0fff0fff0fff0eff10000031057f03ff03ff03ff03ff03ff00310f8103ff0fff0fff0fff0fff0eff05ff002005ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 42,
  .win .white (.node 45 54 none (.line 4) (.line 3) [])
    0x057d1000057d0e7d0f7d0f7d0f7d0f7d03ff0f8103fe0fff0fff0fff0fff0fff05ff03ff00200eff0fff0fff0fff0fff0eff03fe0eff00290fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00280fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .white (.node 7 23 none (.line 2) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300eff0fff0fff0fff0fff0fff0fff003110000e800fff0fff0fff0fff0fff0f81003103ff03ff03ff03ff03ff03ff000105ff0eff0fff0fff0fff0fff0fff00200e7d057d0f7d0f7d0f7d0f7d0f7d 30,
  .win .white (.node 42 49 none (.line 6) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d100003ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0004002003ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 1) [(3814, (.node 58 59 none (.line 0) (.line 1) [])), (3814, (.node 58 59 none (.line 0) (.line 1) []))]
    0x0f7d0f7d1000003100310030037d037d0fff0eff00310031003000fe04ff0eff0fff05ff04ff02ff0eff0eff0eff05ff05ff0fff0fff03fe0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .white (.line 1) [(3807, (.node 58 59 none (.line 0) (.line 1) [])), (3807, (.node 58 59 none (.line 0) (.line 1) []))]
    0x0f7d0f7d1000003100310030037d037d0fff0eff00310031003000fe04ff0eff0fff05ff04ff02ff0eff0eff0eff05ff05ff05ff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 0 9 none (.line 4) (.line 1) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf003a1f971f8f1f971fbf1fbf1fbf1fbf1fbf0040003f1f8f1f3d1f3d1f3d1f3d1f390c010c000800 10,
  .lost .black (.line 5) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d003c00401fbf1fbf1fbf1fbf1fbf0c000a000c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 3 0 none (.line 1) (.line 3) [])
    0x057d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff00300fff0fff0fff0fff0fff05ff05ff00310fff0fff0fff0fff0fff0fff04ff047f100003ff03ff03ff03ff03ff02ff017f0031037d037d037d037d0020000100010f01 16,
  .win .white (.node 44 30 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d057d0f7d0f7d0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff00200fff0fff0fff0fff057f03ff000100040fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03fe0eff05ff0fff0fff0fff0fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 31,
  .win .black (.node 47 54 none (.line 6) (.line 7) [])
    0x00401f3d1f3d1f3d1f3d1f3d1f3d1f3d0c01003f10001fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 44 47 none (.line 0) (.line 2) [])
    0x037d0e7d0f7d0f7d0f7d0f7d0f7d0f7d03ff00200eff0fff0fff0fff0fff0fff0f8100010001003003fe0fff0fff0fff100000310eff0fff0fff0fff0fff0fff0fff0eff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .win .white (.node 39 47 none (.line 2) (.line 5) [])
    0x00300e7d0f7d0f7d0f7d0f7d0f7d0f7d003110000e800fff0fff0fff0fff0fff0f81003103ff03ff03ff03ff03ff03ff002005ff0eff0fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff037d0f7d0f7d0f7d0f7d057d0f7d0f7d 54,
  .lost .black (.line 1) []
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf003a00801f8f1f971fbb1fbf1fbf1fbf1f3d004008001f0d1f0d1f0d1f0d1f0d 6,
  .win .white (.node 11 8 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00290eff0fff0fff0fff0fff0fff0fff0eff002903fe03ff03ff03ff03ff0020000100010f810f7d0f7d0f7d0f7d0f7d0e7d057d1000 0,
  .win .black (.node 0 9 none (.line 4) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f961fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f97080100401fbf1fbf1fbf1fbf1fbf0800003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d0800 16,
  .win .black (.node 42 41 none (.line 1) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f0d1f391fbf1fbf1fbf1fbf1fbb0a001f8f1f971f8f1f8f1f8f1f8f1f8f0800003f1f8f1fbf1fbf1fbf1fbf1fbb1f950c0100401fbf1fbf1fbf1fbf1f971fbb1f8f003a1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 32,
  .win .white (.node 9 1 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d037d037d0f7d0fff0fff0fff0fff0fff03ff03ff0fff05ff0fff0fff0fff0fff03ff03ff0fff0fff05ff0fff0fff0fff03ff03ff0fff0fff0fff05ff0fff0fff03ff03ff0fff0fff0fff0fff05ff04fe02ff02ff04ff0fff0030003100310031017f0030047f0f7d0f7d0f7d0f7d100000310f01037d 3,
  .win .white (.node 31 21 none .knight (.knight 21) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d00300fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff00310fff0f810fff0fff0fff0fff0fff100000310fff0fff0fff0fff0fff0fff0f7d00300f7d0f7d0f7d0f7d0f7d0f7d 15,
  .win .white (.node 38 54 none (.line 2) (.line 1) [])
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d10000f8103ff03ff03ff03fe0fff0fff05ff000100290eff0fff0fff0fff0fff0eff00200eff00290fff0fff0fff0fff0fff03ff0fff0fff00290fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .white (.node 58 41 none .knight (.knight 41) [])
    0x0f7d0f7d0f7d0f7d00300004003110000fff0fff0fff0fff0fff0fff0fff0f800fff0fff0fff0fff0fff0fff0f8100280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 43 36 none (.line 5) (.line 2) [])
    0x1f151f3d1f3d1f0d1f3d1f3d1f151f3d1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f08001fbb1fbf1fbf1f8f1f8f1f8f003f0c001fbf1fbf1fbf1fbf1fbb1f9500400c011fbb1fbf1fbf1fbf1f97003a1fbf1fbb1f971fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 28,
  .win .white (.node 18 32 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff00280e800fff0fff0fff0fff0fff0fff0eff0029100003ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff000103ff0fff0fff0fff0fff0fff00200eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0f7d0f7d0f7d057d0f7d0f7d0f7d037d 40,
  .lost .black (.line 0) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f961fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f97003a1fbf1fbf1fbf1fbf1f8f080000401fbf1fbf1fbf1fbf1fbf1f150c000c011f391f3d1f3d1f3d1f3d 13,
  .win .black (.node 21 39 none (.line 4) (.line 0) [])
    0x1f0d1f3d1f3d1f151f3d1f3d1f3d1f3d1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbb0c001fbf1fbf1fbf1fbf003f00401fbf1fbf1fbf1fbf1fbf1fbf0c0000011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 38,
  .win .black (.node 52 51 none (.line 1) (.line 4) [])
    0x1f3d1f3d1f391f151f0d1f151f391f3d1f8f1f8f1f8f0800003f0c011f8f1f8f1fbf1fbf1fbb1f950c010040003a1fbf1fbf1fbf1f971fbb0c001fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 42,
  .lost .black (.knight 18) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf003e003e1fbf1f3d0c000c010c010c010c0100401f3d 1,
  .win .white (.node 13 15 none (.line 0) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff00280fff0fff0fff0fff03ff0eff00290fff0fff0fff0fff0fff03ff00290eff0fff0fff0fff0fff0fff0f810001003003ff03ff03ff03ff03ff100005000e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 5 14 none (.line 4) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0e800fff0eff00200fff0fff0fff0fff057f100000290eff0fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff057d037d00200e7d0f7d0f7d0f7d0f7d 22,
  .lost .white (.line 1) [(406, (.node 5 6 none (.line 0) (.line 1) [])), (406, (.node 5 6 none (.line 0) (.line 1) []))]
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff05ff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff04ff0eff000404ff0fff0fff0fff0fff047f017f017f047e0eff0fff0fff0fff100000310020037d037d037d037d037d 7,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0e7d057d1000057d0fff0fff0fff03fe03ff0031003000300fff0fff0fff0fff0eff003003ff05ff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 57,
  .win .black (.node 21 39 none (.line 4) (.line 0) [])
    0x1f0d1f3d1f3d1f151f3d1f3d1f3d1f3d1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf003f00401fbf0a001fbf1fbf1fbf1fbf0c0000011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 38,
  .lost .white (.line 1) [(418, (.node 5 6 none (.line 0) (.line 1) [])), (418, (.node 5 6 none (.line 0) (.line 1) []))]
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff05ff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff04ff02ff000404ff0fff0fff0fff0fff047f017f017f047e0eff0fff0fff0fff100000310020037d037d037d037d037d 7,
  .win .black (.node 21 14 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f08001fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f151f0d10001f391f3d1f3d1f3d1f3d 15,
  .lost .white (.line 1) [(414, (.node 5 6 none (.line 0) (.line 1) [])), (414, (.node 5 6 none (.line 0) (.line 1) []))]
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff05ff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff04ff02ff000404ff0fff0fff0fff0fff047f017f017f047e0eff0fff0fff0fff100000310020037d037d037d037d037d 7,
  .lost .white (.line 7) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0eff00300eff0fff0fff0fff0fff0e8010000031057f03ff03ff03ff03ff03ff0031002003ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 42,
  .lost .black (.line 0) [(3761, (.node 59 58 none (.line 1) (.line 0) []))]
    0x1f0d1f0d1f0d1f0d0c000c010c0100401fbf1fbf1fbb1f911f811f851f891f911fbf1fbf1f971f931f831f8b08001f931fbf1f971f971f971f8f1f8f1fbf1fbf1f971f971f971fbf1f8f1f8f1fbf1fbf1f971f971fbf1fbf1f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1f8f1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f0d1f3d1f3d 56,
  .win .white (.node 52 53 none (.line 0) (.line 7) [])
    0x0e7d1000037d057d0e7d0f7d0f7d0f7d03ff00210f81002003ff03ff03ff03ff0eff05ff002800280eff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .white (.node 50 58 (some .queen) .push (.line 6) [])
    0x0f7d0f7d0f7d0f7d0031000100200f7d0fff0fff0fff0fff1000000200300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 51,
  .lost .white (.line 0) []
    0x037d037d037d037d037d037d003010000fff0fff0fff0fff0eff0030003100020fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .lost .white (.knight 50) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f0010000fff0fff0fff0fff0fff000400290f800fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 2 3 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a011fbf1fbf1f8f1fbf1fbf1f971fbf0a000a011fbb1f8f1fbb1f971fbf1fbf1fbf1fbf0a011f8f1f971fbb1fbf1f3d1f3d1f3d0040003d0c001f0d1f0d 4,
  .lost .black (.line 1) [(3691, (.node 56 57 none (.line 0) (.line 1) [])), (3691, (.node 56 57 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d00400c010c010c001fbf1fbf1fbf1fbb0c010c010c010c001fbf1fbf1fbf1f971fbb1f831f8b1f931fbf1fbf1f971f971f961f8f1f8f1fbf1fbf1f971f971fbf1fbf1f8f1f8f1fbf1f971f971fbf1fbf1fbf1f8f1f8f1fbf1f971fbf1fbf1fbf1fbf1f8f1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f0d1f3d 59,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f9700401f8f1f8f1f8f1f8f1f8f1f8f1f8f08001fbf1fbf1fbf1fbf1fbf1fbb0a001f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 32,
  .win .white (.node 10 14 none (.line 0) (.line 2) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d057d0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff000403ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff03ff0f81000100010001002003ff03ff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .lost .white (.line 0) []
    0x037d037d037d002010000f7d0f7d0f7d0fff0eff05ff03ff00280eff0fff0fff0fff05ff0eff03ff0eff0fff0fff000405ff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 59,
  .win .black (.node 18 32 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f151f3d0c001f3d1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f9700401fbf1fbf1fbf1fbf1fbf1fbf0c00003f1fbf1fbf1fbf1fbf1fbf1fbb00011f8f1fbf1fbf1fbf1fbf1fbf08001fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1f3d1f3d1f3d1f151f3d1f3d1f3d1f0d 40,
  .win .black (.node 31 15 none (.line 3) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbf08001fbb1f971fbf1fbf1fbf1fbf1fbf00011f971fbb1fbf1fbf1fbf1fbf1fbf003f0c010c0108001fbf1fbf1fbf1fbf1f0d00401f391f3d1f3d1f3d1f3d1f3d 6,
  .win .black (.node 27 24 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1f8f1f8f1f8f1f8f0c0000010001003f1fbf1fbf1fbf1fbf1fbf1fbb0a0100401fbf1fbf1fbf1fbf1fbf0a01003a1fbf1f3d1f3d1f3d1f3d0a001f3d1f3d1f3d 16,
  .lost .black (.line 1) [(3677, (.node 56 57 none (.line 0) (.line 1) [])), (3677, (.node 56 57 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d00400c010c010c001fbf1fbf1fbf1fbb0c010c010c010c001fbf1fbf1fbf1f971f931f831f8b1f931fbf1fbf1f971f971f961f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1f8f1f8f1fbf1f971f971fbf1fbf1fbf1f8f1f8f1fbf1f971fbf1fbf1fbf1fbf1f8f1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f0d1f3d 59,
  .win .black (.node 17 8 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf0a010a001fbb1f8f1fbf1fbf1fbf1fbf1fbf0a0108001f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .black (.node 17 49 none (.line 2) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d00401f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf01001f9500011f951fbf1fbf1fbf1fbf1f971fbb00011fbb1fbf1fbf1fbf1f971fbf1fbf00011fbf1fbf1fbf1f971fbf1fbf1fbf08001fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .lost .black (.line 0) [(332, (.node 6 5 none (.line 1) (.line 0) [])), (332, (.node 6 5 none (.line 1) (.line 0) []))]
    0x1f3d1f0d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1f8f1fbf1fbf1fbf1fbf1f971fbf1f8f1f8f1fbf1fbf1fbf1f971fbf1fbf1f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1f8f1f8f1fbf1f971fbf1fbf1fbf1f931f8b1f8b1f930a001fbf1fbf1fbf1f931f871f871fbb003a1fbf1fbf1fbf1f0d08000c0100401f3d1f3d1f3d1f3d 4,
  .win .white (.node 10 15 none (.line 0) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff0020057f0eff0fff0fff0fff0fff0fff0f810001000100010001002003ff03ff037d10000e7d0f7d0f7d0f7d0f7d0f7d 6,
  .win .white (.node 13 4 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff00280fff0fff0fff0eff002003ff00290eff0fff0fff037d037d037d0f0110000f7d00280f7d 3,
  .win .white (.node 61 47 none (.line 5) (.line 2) [])
    0x037d0e7d00200f7d0f7d0f7d0f7d0f7d03ff00010eff0fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03ff03ff03ff100000290eff0fff0fff0fff0fff0fff0fff0e8000290fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .lost .white (.line 1) [(3825, (.node 58 59 none (.line 0) (.line 1) []))]
    0x0f7d0f7d1000003100310030037d037d0fff0eff00310031003000fe05ff0eff0fff05ff04ff02ff0eff0eff0eff05ff05ff05ff0fff03fe0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 24 18 none .knight (.knight 18) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf0c000c011fbf1fbf1fbf1fbf1fbf1fbf0c0101001fbf1fbf1fbf1fbf1fbf003f0c010c011fbf1fbf1fbf1fbf1fbf1fbf1fbf00401f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 8,
  .win .black (.node 18 54 none (.line 4) (.line 1) [])
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f00011fbb1fbf1fbf1fbf1fbf01001f8f1fbb00011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf00011fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf08001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 55,
  .win .black (.node 32 56 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d0040003d1fbf1fbf1fbf1fbf1fbf1fbf0a0100011fbf1fbf1fbf1fbf0a000a011fbb00011fbf1fbf1fbf1fbf0a001fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 57,
  .lost .black (.line 0) [(3128, (.node 59 56 none (.line 1) (.line 2) []))]
    0x1f0d1f0d1f0d1f0d0c000001000100401fbf1fbf1fbf1fbf1fbf1fbb0a011fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a010a001fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 53 61 none (.line 2) (.line 1) [])
    0x100000310f01037d037d037d037d037d04800180003004ff0eff0fff0fff0fff0eff0eff02ff04ff05ff0fff0fff0fff0fff0fff03ff0fff05ff05ff0fff0fff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff0fff0fff05ff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 61 54 none (.line 5) (.line 2) [])
    0x057d037d00200e7d0f7d0f7d0f7d0f7d00300f8103ff03ff03ff03ff03ff03ff0031100005fe0eff0fff0fff0fff0fff0eff0fff0e800fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 46,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d037c002000300fff0fff0fff0fff0eff05ff100005ff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff05ff0fff0fff00280fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 49,
  .lost .white (.line 0) []
    0x037d002010000f7d00280f7d0f7d0f7d05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff000405ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .white (.line 1) [(3820, (.node 58 59 none (.line 0) (.line 1) []))]
    0x0f7d0f7d1000003100310030037d037d0fff0eff00310031003000fe04ff0eff0fff05ff04ff03ff0eff0eff0eff05ff05ff05ff0fff03fe0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .white (.line 3) [(2052, (.node 24 32 none (.line 2) (.line 3) [])), (2052, (.node 24 32 none (.line 2) (.line 3) []))]
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0fff0fff0fff05ff00200eff0fff0fff0fff0fff0fff0fff04ff0029100003ff03ff03ff03ff03ff02ff017f003103ff03ff03ff03ff03ff02ff01ff00200fff0fff0fff0fff0fff04ff04ff03ff0fff0fff0fff0fff05ff05ff0eff03ff0f7d0f7d0f7d0f7d057d0f7d0f7d037d 40,
  .win .black (.node 2 3 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf0a001f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1f3d1f3d1f3d0040003d08000c010c00 4,
  .win .black (.node 50 2 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1f971fbf1fbf1fbf1fbf00011fbf1fbf1fbf1f971fbf1fbf1fbf00011fbf1fbf1fbf1fbf1f971fbf1fbf00011fbf1fbf1fbf1fbf1fbf1f971fbb00011fbb1fbf1fbf1fbf1fbf1fbb0c01000108001fbb1f3d1f3d1f3d1f3d0040003d1f0d1f0d 3,
  .win .black (.node 54 30 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf0c001fbf1fbf1f971fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbf001600011f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f950c001f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 31,
  .win .white (.node 10 17 none (.line 6) (.line 0) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f0fff0fff0fff0fff03fe03ff0f8110000fff0fff0fff0fff0eff002003ff05ff0f7d0f7d0f7d0f7d057d0e7d037d0004 16,
  .win .white (.node 56 40 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d057d0e7d00200fff0fff0fff0fff0fff0eff057f000103ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff000210000fff0fff0fff0fff0fff0fff0e800fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 32,
  .lost .white (.line 2) []
    0x037d0e7d057d0f7d0f7d0f7d0f7d0f7d03ff057f0eff0fff0fff0fff0fff0fff0020003100300fff0fff0fff0fff0fff100005ff0eff0fff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .win .black (.node 51 58 none (.line 6) (.line 0) [])
    0x1f0d1f0d1f0d1f0d1f0d003d00401f3d1fbf1fbf1fbf1fbb08001f8f0a001fbb1fbf1fbf1fbf1f971fbb1f8f1fbb0c001fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 57,
  .win .white (.node 10 55 none (.line 4) (.line 5) [])
    0x037d10000e7d0f7d0f7d0f7d0f7d0f7d0f81003100300fff0fff0fff0fff0fff03fe00010eff0fff0fff0fff0fff0fff0fff0eff00010fff0fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 62,
  .win .white (.node 16 52 none (.line 4) (.line 3) [])
    0x0f7d0e7d057d1000057d0e7d0f7d0f7d03ff03ff03ff0f8103ff03ff03ff03ff0fff0eff05ff03ff00010eff0fff0fff0fff05ff000403ff0eff00010fff0fff05ff0fff0fff03ff0fff0fff00010fff0fff0fff0fff03ff0fff0fff0fff00200fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 60,
  .win .black (.node 15 11 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f01001f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf0800000100010001003f1f8f1f8f1f8f1f3d1f3d1f391f1500401f151f391f3d 3,
  .lost .black (.line 5) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d00401fbf1fbf1fbf1fbf1fbf0a010a010c011fbf1fbf1fbf1fbf0a000a001fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 37 23 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d057d057d0f7d0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff03fe0eff002005ff0fff0fff0fff0fff03ff000104ff0fff0fff0fff0fff0fff0f81017f02ff03ff03ff03ff03ff03ff003101ff00280fff0fff0fff0fff0fff1000047d047d0f7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 1 46 none (.line 4) (.line 6) [])
    0x0e7d037d0e7d057d0f7d0f7d0f7d0f7d057f03ff057f0eff0fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff1000003100010eff0fff0fff0fff0fff0eff00300eff00010fff0fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff0fff00010fff0fff0f7d0f7d0f7d0f7d0f7d0f7d00200f7d 39,
  .lost .white (.line 3) [(556, (.node 0 8 none (.line 2) (.line 3) [])), (556, (.node 0 8 none (.line 2) (.line 3) []))]
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff00040fff0fff0fff0fff0fff0eff003110000fff0fff0fff0fff0fff0eff00300031037d037d037d037d037d027d017d0030 16,
  .lost .white (.line 3) [(2066, (.node 24 32 none (.line 2) (.line 3) [])), (2066, (.node 24 32 none (.line 2) (.line 3) []))]
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0fff0fff0fff05ff00200eff0fff0fff0fff0fff0fff0fff04ff0029100003ff03ff03ff03ff03ff02ff017f003103ff03ff03ff03ff03ff02ff01ff00200fff0fff0fff0fff0fff0eff04ff03ff0fff0fff0fff0fff05ff05ff0eff03ff0f7d0f7d0f7d057d057d0f7d0f7d037d 40,
  .win .black (.node 25 49 none (.line 2) (.line 5) [])
    0x1f3d1f3d1f3d1f3d01001f151f0d00401f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb1f9500011f951fbf1fbf1fbf1fbf1f961fbb00011fbb1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .white (.node 23 13 none .knight (.knight 13) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff003000310fff0fff0fff0fff0fff0fff000400310fff0fff0fff0fff0fff0fff003100310f810fff0fff0fff0fff0fff10000f7d0f7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 9 16 none (.line 6) (.line 3) [])
    0x0f7d0f7d057d057d0f7d0f7d0f7d0f7d0fff0fff0fff05ff05ff0fff00300fff0fff0fff0fff0fff05ff05ff00310fff0fff0fff0fff0fff0fff04ff047f100003ff03ff03ff03ff03ff02ff017f00310fff0fff0fff0fff0fff0eff01fe0f810fff0fff0fff0fff0fff0eff002003ff0f7d0f7d0f7d0f7d0f7d057d0e7d037d 32,
  .win .white (.node 40 56 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d100000310f010fff0fff00300031003104ff01fe00010fff0fff0fff0fff05ff0eff0eff00200fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff05ff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 58,
  .lost .white (.line 3) [(2059, (.node 24 32 none (.line 2) (.line 3) [])), (2059, (.node 24 32 none (.line 2) (.line 3) []))]
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0fff0fff0fff05ff00200eff0fff0fff0fff0fff0fff0fff04ff0029100003ff03ff03ff03ff03ff02ff017f003103ff03ff03ff03ff03ff02ff01ff00200fff0fff0fff0fff0fff04ff04ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0f7d0f7d0f7d057d057d0f7d0f7d037d 40,
  .win .black (.node 53 51 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f391f151f0d00401f391f3d1f8f1f8f08000001003f0c010c0108001fbf1fbf1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 58,
  .lost .black (.line 1) [(4013, (.node 59 62 none (.line 0) (.line 1) []))]
    0x00400c00000100010c001f0d1f0d1f0d1f950c001f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a011fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a011f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f0c001fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f970c011fbf1f3d1f3d1f3d1f3d1f151f3d0c001f3d 16,
  .win .white (.node 13 9 none (.line 1) (.line 2) [])
    0x057d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0004057f03ff057f03ff03ff00200001000100010f8103ff0f7d0f7d0f7d0f7d0e7d057d1000057d 1,
  .win .white (.node 40 48 none (.line 2) (.line 7) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d1000037d0fff0fff0fff0fff002803ff00310f810fff0fff0fff0fff0fff0eff002900200fff0fff0fff0fff0fff00280eff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 57,
  .lost .black (.line 7) [(4031, (.node 45 54 none (.line 4) (.line 3) [])), (3518, (.node 45 54 none (.line 4) (.line 7) [])), (3518, (.node 45 54 none (.line 4) (.line 7) []))]
    0x00401f391f151f391f151f3d1f3d1f3d1f8b00010c001f971fbb1fbf1fbf1fbf1f851f8d08001f8b1f8f1f8f1f8f1f8f1fbb1f851f8a1f951fbb1fbf1fbf1fbf1f971f8b1fbf1fbb1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 63,
  .win .white (.node 42 41 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d057d0e7d037d0e000fff0fff0fff0fff0eff057f003110000fff0fff0fff0fff003000200f8103ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0f7d057d0f7d0f7d0f7d0f7d037d0f7d 48,
  .lost .white (.line 1) [(3583, (.node 61 54 none (.line 5) (.line 1) []))]
    0x1000003000200e7d0f7d0f7d0f7d0f7d05ff038101ff02ff03ff03ff03ff03ff04ff03ff04ff04ff0fff0fff0fff0fff0eff03ff0eff05ff05ff0fff0fff0fff0fff03ff0fff0fff05ff05fe0fff0fff0fff03ff0fff0fff0fff05fe0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 23 31 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c001fbf1fbf1fbf1fbf1fbf00401f971fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f08001f951fbb1fbf1fbf1fbf1fbf1fbf0c011fbb1f971fbf1fbf1fbf1fbf1fbf0c001f3d1f3d1f151f3d1f3d1f3d1f3d 39,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d004008001f0d1f0d1f0d1fbf1fbf1fbb0a001f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf01001f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 60,
  .win .white (.node 1 10 none (.line 4) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff00280eff0fff0fff00280fff10000f8103ff03ff0f7d0f7d0f7d0e7d057d037d00200e7d 11,
  .lost .white (.line 1) [(398, (.node 5 6 none (.line 0) (.line 1) []))]
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff05ff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff04ff02ff000404ff0fff0fff0fff0fff047f057f017f047e0eff0fff0fff0fff100000310020037d037d037d037d037d 7,
  .win .black (.node 18 2 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf08001fbf1fbf1fbf1fbf1fbf1f971fbb0c000a011fbf1fbf1fbf1fbf1fbb1f97000100161fbb1f0d1f0d1f0d1f0d1f0d003d00401f3d 1,
  .lost .black (.line 0) [(145, (.node 4 2 none (.line 1) (.line 0) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1f971fbf1fbf1fbf1fbb1f970c000c011fbb1f0d1f0d1f0d0c0000010c0000401f3d 1,
  .win .white (.node 54 62 none (.line 2) (.line 0) [])
    0x037d0f0110000f7d0f7d00040f7d0f7d05ff003000290eff0fff0fff0fff0fff0eff03ff0eff00280fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .white (.line 7) [(2007, (.node 14 30 none (.line 2) (.line 1) []))]
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff057f03ff057e0eff0fff0fff0fff0fff0eff038102ff03ff03ff03ff03ff03ff1000000100280eff0fff0fff0fff0fff02ff002002ff03ff03ff03ff03ff03ff057d037d057d0e7d0f7d0f7d0f7d0f7d 23,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d100000310fff0fff0fff0fff0fff0fff003000210fff0fff0fff0fff0fff0fff0fff002000290fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .black (.node 14 11 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0a011fbb1fbf1fbb1f971fbf1fbf1fbf1fbb0a011f8e1f971fbb1fbf1f8f080000010001003f1f8f1f8f1f8f1f3d1f3d1f391f1500401f151f391f3d 3,
  .win .white (.node 39 3 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff00200fff0fff0fff03ff0fff0fff0fff0fff00010fff0fff03ff0fff0fff0fff0fff0fff00010eff03ff0eff00200fff0fff0fff0eff000103ff00290eff0fff037d037d037d037d0f0110000f7d0f7d 2,
  .win .white (.node 13 22 none (.line 4) (.line 6) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff057f03ff057e0eff0fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff100003ff00200eff0fff0fff0fff0fff0e7d0031003100200f7d0f7d0f7d0f7d 15,
  .win .white (.node 21 14 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05fe0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff00200eff0fff0fff0fff0fff10000f8100400fff0fff0fff0fff0fff057d037d057d0e7d0f7d0f7d0f7d0f7d 15,
  .win .white (.node 16 24 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff00200fff10000fff0fff0fff0fff03fe02ff017f00310fff0fff0fff0fff0fff02fe01ff0f810fff0fff0fff0fff0fff04ff04ff00300fff0fff0fff0fff05ff05ff0eff03ff0f7d0f7d0f7d057d057d0f7d0f7d037d 40,
  .win .black (.node 39 45 none .knight (.knight 45) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d00401fbf1fbf1fbf1fbf1fbf1fbf1fbf0c010c01003f1fbf1fbf1fbf1fbf1fbf01000c001fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .lost .black (.line 1) [(3882, (.node 59 60 none (.line 0) (.line 1) [])), (3882, (.node 59 60 none (.line 0) (.line 1) []))]
    0x1f3d1f3d00400c010c001f0d1f0d1f0d1fbf1fbb0c010c001f851f911fbb1fbf1fbf1f971fbb0c001f8b1fbb1f971fbf1f971fbf1fbf1fbf1f8f1fbf1f971f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 61,
  .win .white (.node 12 14 none (.line 0) (.line 6) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff057f03fe057f0eff0fff0fff0fff0fff03ff0f810001002000310031003100301000037d057d0e7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 44 30 none (.line 5) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb08001fbf1fbf1fbf1fbf1f971f8f00011fbb1fbf1fbf1fbf1fbf0040003f1f8e1fbf1fbf1fbf1fbf1fbf1f951f8e0a011fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb0a001fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 31,
  .lost .black (.line 1) [(3891, (.node 59 60 none (.line 0) (.line 1) [])), (24371, (.node 59 60 none (.line 0) (.line 1) [])), (20275, (.node 59 60 none (.line 0) (.line 1) [])), (16179, (.node 59 60 none (.line 0) (.line 1) [])), (12083, (.node 59 60 none (.line 0) (.line 1) []))]
    0x1f3d1f3d00400c010c001f0d1f0d1f0d1fbf1fbb0c010c001f8f1f911fbb1fbf1fbf1f971fbb0c001f8b1f931f971fbf1f971fbf1fbf1fbf1f8f1fbf1f971f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 61,
  .lost .black (.line 1) [(3879, (.node 59 60 none (.line 0) (.line 1) [])), (3879, (.node 59 60 none (.line 0) (.line 1) []))]
    0x1f3d1f3d00400c010c001f0d1f0d1f0d1fbf1fbb0c010c001f851f911fbb1fbf1fbf1f971fbb0c001f8b1f931f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1f971f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 61,
  .win .black (.node 24 10 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb08001fbf1fbf1fbf003a1f971f8f00011fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f3d1f3d1f3d1f390c010c001f151f39 11,
  .lost .black (.line 0) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f08001fbf1fbf1fbf1fbf1fbf1f971f8f1fbf1fbb1fbf1fbf1fbf1fbf10000c0000401f3d1f3d1f3d1f3d1f3d 5,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0eff05ff0fff0fff0fff0fff0fff0030057f0eff0fff0fff0fff0fff0fff002003ff03ff03ff03ff03ff03ff03ff100005ff0eff0fff0fff0fff0fff0fff0fff0eff003100300fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 31,
  .win .white (.node 1 0 none (.line 1) (.line 3) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff00200eff0fff0fff0fff0fff0fff0fff04ff047f10000fff0fff03fe03ff03ff02ff017f0031037d037d037d037d037d027d00200f01 16,
  .win .white (.node 41 57 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d037c037d0f0110000fff0fff0fff0fff0eff05ff000105800fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff05ff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 60 61 none (.line 0) (.line 1) [])
    0x1f3d0040003d0c001f0d1f0d1f0d1f0d1fbb1f950c0108001fbb1fbf1fbf1fbf1f970a001f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 62,
  .win .black (.node 3 0 none (.line 1) (.line 3) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1f971fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1f970c011fbf1fbf1fbf1fbf1fbf1fbf1fbb1f9700401f3d1f3d1f3d0c000c0000010001003d 8,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0c001f8f1f971f8f1f8f1f8f1f8f1f8f0c010c000c001fbf1fbf1fbf1fbf1fbb0c0100400c011f3d1f3d1f3d1f3d1f151f391f3d1f39 9,
  .win .white (.node 9 1 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff00300fff0fff0fff0fff0fff0eff03ff00310fff0fff0fff0fff0eff002800300fff0f7d0f7d0f7d037c037d037d0f011000 0]

theorem lib10_ok : lib10.all Entry.ok = true := by decide +kernel

end Chess.Box
