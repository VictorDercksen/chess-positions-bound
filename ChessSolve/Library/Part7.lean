import ChessSolve.BoxLost

set_option maxRecDepth 100000

namespace Chess.Box

def lib7 : List Entry := [
  .win .white (.node 46 54 none (.line 2) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f8103ff03ff03ff03ff03fe0fff05ff002000280eff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 49 57 none (.line 2) (.line 0) [])
    0x037d037d037d037d037d037d0f0110000fff0fff0fff0fff0eff0028003005800fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 33 49 none (.line 2) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d100003ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff05ff000100280fff0fff0fff0fff05ff0eff00200eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .black (.node 30 14 none (.line 3) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb08001fbb1f971fbf1fbf1fbf1fbf0a0000011f971fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f00401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .win .black (.node 17 9 none (.line 3) (.line 4) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f9708001f971fbf1fbf1fbf0c000c010c01003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d0040 0,
  .win .black (.node 10 17 none (.line 6) (.line 0) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb08000c011f951f3d1f3d1f3d1f3d1f151f390c001f39 16,
  .win .white (.node 5 14 none (.line 4) (.line 6) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0eff00310eff05ff0fff0fff0fff0fff057f0031057f0eff0fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff1000037d00200e7d0f7d0f7d0f7d0f7d 7,
  .lost .white (.line 6) []
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff057f002003ff03ff03ff03ff03ff03ff002100200f7d0f7d0f7d0f7d0f7d0e7d1000037d 1,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb0a001f8e1f971f8f1f8f1f8f1f8f1f8f1f8f080000401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d 24,
  .win .white (.node 51 33 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d0fff0fff0fff0fff00200eff0fff0eff0fff0fff0fff0fff0eff00010030057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 32,
  .win .white (.node 52 54 none (.line 0) (.line 1) [])
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d10000f810001002003ff03ff03ff03ff002803ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 55,
  .win .black (.node 18 25 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f971f8e1f971fbf1fbf1fbf1fbf1fbf0c00003f00401fbf1fbf1fbf1fbf1fbb08001f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d 24,
  .win .black (.node 25 11 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb08001fbf1fbf1fbf1fbb1f971f8f00011fbb1fbf1f8f1f8f1f8f1f8f003f1f8f1f8f1f8f1f3d1f3d1f390a0000401f151f391f3d 3,
  .lost .black (.line 0) []
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f9701001f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f080000401f3d1f3d1f3d1f3d1f391f151f0d1f15 8,
  .win .white (.node 33 51 none (.line 4) (.line 3) [])
    0x0f7d0f7d0e7d057d100000280e7d0f7d03ff03ff03ff03ff0f8103ff03ff03ff0fff0fff0eff05ff03ff00010eff0fff0fff0fff05ff0eff03ff0eff00200fff0fff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 59,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0eff0fff0fff0fff0fff0fff0fff0eff0031100003ff03ff03ff03ff03ff03ff003100300f7d0f7d0f7d0f7d0f7d0e7d0020037d 16,
  .win .black (.node 60 57 none (.line 1) (.line 4) [])
    0x1f0d1f0d1f0d080000010001003d1f0d1fbf1fbf1fbf1fbf1fbb1f950c0100401fbf1fbf1fbf1fbf1f971fbb0c001fbb1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .black (.node 56 62 none (.line 0) (.line 1) [])
    0x0040003d000100010001000100010c001f950c001f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 33 60 none (.line 4) (.line 1) [])
    0x1f3d1f3d0040003d1f0d1f0d1f0d1f0d1fbf1fbb0c010c0000011fbb1fbf1fbf1fbf1f971fbb1fbf1fbb00011fbf1fbf1f971fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .lost .black (.line 2) []
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1fbf1fbf1f8f1f8f08000c010c010c001fbf1fbf1f391f1500401f151f391f3d1f3d1f3d 5,
  .win .white (.node 51 59 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d10000f01037d037d037d0fff0fff0eff0029003005ff0eff0fff0fff0fff00200eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .black (.node 30 14 none (.line 3) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbb0a001fbf1fbf1fbf1fbf1f9700010a011fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f00401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .win .white (.node 18 9 none (.line 7) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff00280eff03ff0eff0fff0fff0fff0fff0eff002003ff057f03ff03ff03ff03ff03ff03ff0f8103ff0f7d0f7d0f7d0f7d0e7d057d037d1000 0,
  .lost .white (.line 0) []
    0x037d003010000f7d0f7d0f7d0f7d0f7d05ff03ff00290e800fff0fff0fff0fff0eff03ff0eff00290fff0fff0fff0fff0fff03ff0fff0fff00280fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 19 10 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb08000c001f971fbb1f8f1f8f1f8f1f8f1f8f003f1f8f1f8f1f3d1f3d1f3d1f391f1500401f151f39 2,
  .win .white (.node 30 22 none (.line 3) (.line 6) [])
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f0020057f0eff0fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff1000003105ff0eff0fff0fff0fff0fff0e7d00300e7d057d0f7d0f7d0f7d0f7d 15,
  .win .black (.node 3 17 none (.line 6) (.line 0) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb00010c001f951f3d1f3d1f3d1f3d08001f391f3d1f39 16,
  .win .white (.node 20 6 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0eff0fff0eff00200fff0fff0fff0fff057f03fe00010eff0fff0fff0fff0fff10000f01037d037d037d037d037d037d 7,
  .win .white (.node 21 14 none (.line 5) (.line 6) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0eff00310eff05ff0fff0fff0fff0fff057f003100200eff0fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff1000037d057d0e7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 9 1 (some .queen) .push (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbb1fbf1fbf1fbf1fbf1fbb1f97008000401f0d1f0d1f0d1f0d1f0d1f0d00011f0d 8,
  .win .white (.node 52 55 none (.line 0) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f8100010001002000300fff0fff0fff03ff05ff0eff0fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff037d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .white (.node 3 17 none (.line 6) (.line 0) [])
    0x0f7d057d0f7d0f7d0f7d0f7d037d0f7d0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff0001003005ff0f7d0f7d0f7d0f7d00200e7d0f7d0e7d 16,
  .win .white (.node 51 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d10000fff0fff0fff00300020000100010f810fff0fff0fff0fff0fff0eff05ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0f7d057d0f7d0f7d0f7d0f7d0f7d037d 56,
  .lost .white (.line 3) []
    0x0004057d1000057d0e7d0f7d0f7d0f7d03ff03ff002003ff03ff03ff03ff03ff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf00400c011fbb1fbf1fbf1fbf1fbf1fbf0c000c011f8e1fbf1fbf1fbf1fbf1fbf1f8f08001fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3908001f0d1fbf1fbf1fbf1fbf1f8e1f8f0c010c001fbf1fbf1fbf1fbf1fbf1fbb0c0100401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 40,
  .win .black (.node 53 61 none (.line 2) (.line 0) [])
    0x1f0d1f0d003d0c0100401f3d1f3d1f3d1fbb1f910c001f851fbf1fbb1fbf1fbf1f971f931f8b1f8b08001fbf1fbf1fbf1f971fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f0d1f3d1f3d1f3d1f3d 59,
  .win .white (.node 17 8 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff00290eff03fe0fff0fff0fff0fff0fff0eff002003ff03ff03ff03ff03ff03ff03ff03ff0f810f7d0f7d0f7d0f7d0f7d0e7d057d1000 0,
  .win .white (.node 1 0 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff00290e800fff0fff0fff0fff0fff0fff0eff00291000037d037d037d037d037d037d00300f01 8,
  .win .black (.node 51 49 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d0a001f8f1f8f1f8f1f8f08000001003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 48,
  .win .white (.node 18 9 none (.line 7) (.line 2) [])
    0x057d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff002003ff057f0fff0fff0fff0fff0fff03fe0f8103ff0f7d0f7d0f7d0f7d0e7d00281000057d 1,
  .win .white (.node 45 47 none (.line 0) (.line 3) [])
    0x0f7d0e7d00200f7d0f7d0f7d0f7d0f7d100000290eff0fff0fff0fff0fff0fff0f810001003003ff03ff03ff03ff03ff03ff05ff0eff0fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff037d0f7d0f7d0f7d0f7d057d0f7d0f7d 55,
  .win .black (.node 12 14 none (.line 0) (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf00400c011f971fbb1fbf1fbf1fbf1fbf1f8f003f000108001f8f1f8f1f8f1f8f1f151f0d1f151f391f3d1f3d1f3d1f3d 23,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1fbf1fbb1f970c011f971f3d1f0c1f0d1f0d1f0d1f0d0c000040 0,
  .win .white (.node 40 49 none (.line 4) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0004057d1000057d03ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff05ff03ff00200fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 57,
  .win .white (.node 41 49 none (.line 2) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0004057d037d100003ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff05ff002005ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 33 49 none (.line 2) (.line 7) [])
    0x0f7d0f7d0f7d0f7d0e7d1000037d057d0fff0fff0fff0fff003000310f8103ff0fff0fff0fff0fff0eff05ff000105ff0fff0fff0fff0fff05ff0eff00200eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 58,
  .lost .white (.line 1) []
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff03fe0fff0fff0fff0fff0fff05ff04ff02ff0eff0fff0fff0fff0fff0eff0031003100300f7d0f7d0f7d0f7d0f7d100000310030 2,
  .win .white (.node 38 54 none (.line 2) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f81003100300fff0fff0fff0fff05ff000105ff0eff0fff0fff0fff0fff0eff00200eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 63,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f3d1f3d1f3d1f3d1f3d100008000040 0,
  .win .white (.node 53 55 none (.line 0) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f810001002003ff03fe0fff0fff0fff03ff00280eff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 16 9 none (.line 5) (.line 2) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff0fff0eff057f03fe002003ff03ff03ff03ff03ff03ff0f8103ff0f7d0f7d0f7d0f7d0e7d00281000057d 1,
  .win .black (.node 10 12 none (.line 0) (.line 2) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1fbf1f8f1f8f1f8f003f000108000c001fbf1f3d1f391f1500401f151f391f3d1f3d 4,
  .win .white (.node 52 38 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d00280f7d0f7d0f7d0eff03ff0eff00200fff0fff0fff0fff057f03ff00010eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0f7d037d0f7d0f7d0f7d057d0f7d0f7d 39,
  .win .black (.node 34 52 none (.line 4) (.line 3) [])
    0x1f3d1f391f1500400a001f391f3d1f3d1f8f1f8f1f8f003f1f8f1f8f1f8f1f8f1fbf1fbb1f951f8f00011fbb1fbf1fbf1fbf1f971fbb1f8f1fbb08001fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 59 60 none (.line 0) (.line 1) [])
    0x1f3d1f3d0040003d0c001f0d1f0d1f0d1fbf1fbb0a011f8f1f951fbb1fbf1fbf1fbf08001fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .lost .black (.line 5) []
    0x1f3d1f3d1f3d1f3d1f391f151f0d00401f8f1f8f1f8f1f8f1f8f1f8f08001f8f1fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f01001fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .black (.node 10 17 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0a001f8f1f971fbf1fbf1fbf1f8e1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb08001f8f1f951f3d1f3d1f3d1f3d1f151f391f0d1f39 16,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0eff00300eff0fff0fff0fff0fff0eff057f0031057f03ff03ff03ff03ff03ff03ff002010000f7d0f7d0f7d0f7d0e7d057d037d057d 8,
  .win .black (.node 61 54 none (.line 5) (.line 7) [])
    0x00401f0d080001001f3d1f3d1f3d1f3d1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 63,
  .win .black (.node 16 0 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a001fbb0c001fbf1fbf1fbf1fbf1fbf003a0a0100011f3d1f3d1f3d1f3d1f3d1f3d0040003d 1,
  .lost .black (.line 5) []
    0x1f3d1f3d1f3d1f3d1f390a001f0d00401fbf1fbf1fbf1f8e1f8f1f8f08001f8f1fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .black (.node 60 62 none (.line 0) (.line 1) [])
    0x0040003d000108001f0c1f3d1f3d1f3d1f951f8f0a001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 47 54 none (.line 6) (.line 3) [])
    0x1f1500401f151f391f3d1f3d1f3d1f3d1f8f003f0c010c010c001fbf1fbf1fbf08001f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .win .black (.node 46 47 none (.line 0) (.line 2) [])
    0x1f0d1f391f151f3d1f3d1f3d1f3d1f3d1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf003f0c001f8f1f8f1f8f1f8f1f8f1f8f00400a011fbb1fbf1fbf1fbf1fbf1fbf1fbf003a0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 39,
  .win .black (.node 33 49 none (.line 2) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d00401f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb1f9500010a001fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .black (.node 11 14 none (.line 0) (.line 2) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1f971f8f0a001fbb1fbf1fbf1fbf1fbf1f8f003f0001000108001f8f1f8f1f8f1f1500401f151f391f3d1f3d1f3d1f3d 6,
  .win .black (.node 51 49 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d00401f8f1f8f1f8f1f8f08000001003f1f8f1fbf1fbf1fbf1fbf1fbb1f951f8f0a001fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .white (.node 25 49 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d057d03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff0028000105ff0fff0fff0fff0fff0fff0eff00010eff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 48,
  .win .white (.node 28 55 none (.line 4) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f8103ff03ff03ff03ff03ff03ff03ff03ff00010eff0fff0fff0fff0fff0fff03ff0eff00010fff0fff0fff0fff0fff03ff0fff0fff00200fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 22 14 none (.line 3) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf1f971fbf1fbf1fbf1fbb0c011fbb1f971fbf1fbf1fbf1fbf1f9708001f971fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f00401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .win .white (.node 60 61 none (.line 0) (.line 1) [])
    0x100000310f010030037d037d037d037d04ff0031003004fe0eff0fff0fff0fff04ff02ff0eff0eff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 44 51 none (.line 6) (.line 3) [])
    0x0f7d0f7d0e7d057d100000280e7d0f7d03ff03ff03ff03ff0f8103ff03ff03ff0fff0fff0eff002003fe05ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .lost .black (.line 3) []
    0x1f391f1500401f1501001f3d1f3d1f3d1f8f1f8f08001f8f1f8f1f8f1f8f1f8f1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 61,
  .win .white (.node 53 54 none (.line 0) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f8100200031003100300fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 63,
  .win .white (.node 62 55 none (.line 5) (.line 2) [])
    0x037d00200e7d0f7d0f7d0f7d0f7d0f7d0f8100300fff0fff0fff0fff0fff0fff100005ff0eff0fff0fff0fff0fff0fff0fff0e8005ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 47,
  .lost .white (.line 0) []
    0x057d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff000403ff0eff0fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff03ff03ff03ff002010000f7d0f7d0f7d0f7d0e7d057d037d057d 8,
  .win .black (.node 4 6 none (.line 0) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbb1f8f1fbb0a011fbf1fbf1fbf1fbf1f971f8f0a011fbb1fbf1fbf1fbf1fbf0040003d000108001f0d1f0d1f0d1f0d 7,
  .win .black (.node 21 14 none (.line 5) (.line 2) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1fbf1fbb1f8f1fbb0a011fbf1fbf1fbf1fbf1f971f8f08001fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f1500401f151f391f3d1f3d1f3d1f3d 6,
  .win .black (.node 50 49 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d00401f8f1f8f1f8f1f8f1f8f0800003f1f8f1fbf1fbf1fbf1fbf1fbb1f950c011f951fbf1fbf1fbf1fbf1f971fbb0c011fbb1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .black (.node 46 62 none (.line 2) (.line 1) [])
    0x0040003d1f0c1f3d1f3d1f3d1f3d1f3d1f95000108001fbb1fbf1fbf1fbf1fbf1fbb0c001fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 45 54 none (.line 4) (.line 3) [])
    0x057d1000057d00040f7d0f7d0f7d0f7d03ff0f8103ff03ff03ff03ff03ff03ff05ff03ff00200eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 62,
  .win .white (.node 6 22 none (.line 2) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff002803ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff000105ff0eff0fff0fff0fff0fff0e7d00200e7d057d0f7d0f7d0f7d0f7d 23,
  .win .white (.node 45 54 none (.line 4) (.line 1) [])
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d10000f8103ff03ff03ff03ff03ff03ff05ff03ff00200eff0fff0fff0fff0fff0eff03ff0eff00290fff0fff0fff0fff0fff03ff0fff0fff00290fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .black (.node 11 14 none (.line 0) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f970c001f971fbb1fbf1fbf1fbf1fbf1f8f003f0001000108001f8f1f8f1f8f00401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .win .black (.node 35 14 none (.line 5) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbb1fbf1fbb00011fbf1fbf1fbf1fbf1f970c0000011fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f00401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .win .black (.node 17 1 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbb1fbf1fbf1fbf1fbf1fbb0a0000011f971f3d1f3d1f3d1f3d1f0c1f0d003d0040 0,
  .win .black (.node 34 58 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d0040003d1f0d1f0d1fbf1fbf1fbf1fbb0a0100011f951fbb1fbf1fbf1fbf08001fbb00011fbb1f971fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 59,
  .lost .white (.line 0) [(3696, (.node 58 57 none (.line 1) (.line 0) [])), (3696, (.node 58 57 none (.line 1) (.line 0) []))]
    0x037d037d037d037d037d0020003110000fff0fff0fff0eff04ff01fe00300eff0fff0fff0fff05ff0eff0eff0eff0eff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .black (.node 38 14 none (.line 3) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf08001fbf1fbf1f971fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbf1f9700011f971fbb1fbf1fbf1fbf1fbf1f8f003f0c001fbf1fbf1fbf1fbf1fbf00401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .win .black (.node 36 50 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f391f1500400a001f391f8f1f8f1f8f1f8f1f8f003f1f8f1f8f1fbf1fbf1fbf1fbb00011f8f1f951fbb1fbf1fbf1fbf08001fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 58,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f961fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f0a001fbb1fbf1f8f1f8f1f8f1f8f08001f8f1f8f1f8f1f3d1f3d1f391f1500401f151f391f3d 3,
  .lost .black (.line 0) []
    0x1f0d1f0d1f0d1f0d0c0000401f3d1f3d1fbf1fbf1fbb1f951f8f0a011fbb1fbf1fbf1fbf1f971fbb1f8f1fbb08001fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .win .white (.node 58 49 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0e7d0020037d057d03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff000403ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 48,
  .win .black (.node 16 9 none (.line 5) (.line 4) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbb1fbf1fbf1fbf1fbf1fbb1f970c0108001fbf1fbf1fbf1fbf1fbf1f8e003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d0040 0,
  .win .black (.node 21 30 none (.line 4) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f0c001fbf1fbf1fbf1fbf1fbf1f951f8e08001fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 31,
  .win .black (.node 12 30 none (.line 4) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f0a001f8f00011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb08001fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 31,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f151f391f0d1f391fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f080000401fbf1fbf1fbf1fbf1fbb1f950c011f951fbf1fbf1fbf1fbf1f971fbb0c011fbb1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 40,
  .win .white (.node 27 54 none (.line 4) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f8100300fff0fff0fff0fff0fff05ff03ff00010eff0fff0fff0fff0fff0eff03ff0eff00010fff0fff0fff0fff0fff03ff0fff0fff00200fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 63,
  .win .black (.node 21 14 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1f8e1fbb1f971fbf1fbf1fbf1fbf1f971f8f08001fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f0a0000401f151f391f3d1f3d1f3d1f3d 6,
  .win .black (.node 40 49 none (.line 4) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f390a001f0d00401f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb1f941f8f08001fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .black (.node 36 9 none (.line 7) (.line 2) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf08001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf00011fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb00011f8f1f971fbf1fbf1fbf1fbf1fbf0c00003f1f8f1f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .win .white (.node 31 39 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0eff00200fff0fff0fff0fff0fff100000290eff0fff0fff0fff0fff0fff0f8103ff03ff03fe0fff0fff0fff0fff003005ff0eff0fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff037d0f7d0f7d0f7d057d0f7d0f7d0f7d 47,
  .win .white (.node 10 1 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff00290eff03ff0eff0fff0fff0fff0fff0eff002003ff057f0f7d0f7d0f7d0f7d0f7d037c0f011000 0,
  .win .white (.node 20 22 none (.line 0) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff10000f810001002003ff03ff03ff03ff05ff03ff00280eff0fff0fff0fff0fff0e7d037d0e7d0f7d0f7d0f7d0f7d0f7d 23,
  .win .white (.node 51 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d100003ff03ff03ff03ff0030000100010f810fff0fff0fff0fff0fff000405ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0f7d057d0f7d0f7d0f7d0f7d0f7d037d 56,
  .win .black (.node 51 48 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401fbf1fbf1fbf0c00080000010001003f1fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1f3d1f151f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .white (.node 57 48 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d0020037d03ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff002810000fff0fff0fff0fff0fff0fff0e800fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .black (.node 52 49 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f391f1500401f151f8f1f8f1f8f080000010001003f1f8f1fbf1fbf1fbf1fbf1fbb0a001f8f1f951fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 57,
  .lost .black (.line 1) []
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf08001fbf1fbf1fbf1fbf1fbf1f970a010c011fbf1fbf1fbf1fbf1fbf1fbb1f970c011f3d1f3d1f3d1f3d1f3d1f3d00400800 1,
  .win .black (.node 52 38 none (.line 5) (.line 1) [])
    0x1f3d1f0d1f3d1f3d0a001f3d1f3d1f3d1fbb1f8f1fbb08001fbf1fbf1fbf1fbf1f971f8f00011fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d 39,
  .win .white (.node 15 13 none (.line 1) (.line 2) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff057f0eff0fff0fff0fff002000010f8103ff03ff03ff03ff03ff0e7d00281000057d0e7d0f7d0f7d0f7d 5,
  .lost .white (.line 3) []
    0x0f7d0e7d057d1000057d0e7d0f7d0f7d0fff0fff0030002003ff03fe0fff0fff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 60,
  .lost .white (.line 1) [(121, (.node 0 1 none (.line 0) (.line 1) [])), (121, (.node 0 1 none (.line 0) (.line 1) []))]
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff05ff0fff0fff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff0fff0fff05ff05ff0fff03ff0fff0fff0fff0fff0fff05ff04ff02ff0eff0fff0fff0fff0fff0eff0031003100200f7d0f7d0f7d0f7d0f7d100000310030 2,
  .win .white (.node 36 22 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff00200fff0fff0fff0fff002803ff00010eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 23,
  .lost .white (.line 1) [(101, (.node 0 1 none (.line 0) (.line 1) [])), (101, (.node 0 1 none (.line 0) (.line 1) []))]
    0x057d0f7d0f7d0f7d0f7d0f7d037d0f7d05ff05ff0fff0fff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff05ff05ff0fff03ff0fff0fff0fff0fff0fff05ff04ff02ff0eff0fff0fff0fff0fff0eff0031003100200f7d0f7d0f7d0f7d0f7d100000310030 2,
  .lost .white (.line 3) [(3130, (.node 40 48 none (.line 2) (.line 3) []))]
    0x0f7d0f7d0f7d0f7d0f7d057d047d100003ff03ff03ff03ff03ff02ff003100310fff0fff0fff0fff0fff0eff002000300fff0fff0fff0fff0fff0eff04ff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0f7d0f7d057d0f7d0f7d0f7d0f7d037d 56,
  .win .black (.node 8 1 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf003a1f970c0008001f3d1f3d1f3d1f3d1f3d0040003d1f0d 2,
  .win .white (.node 51 48 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d0020037d03ff03ff03ff03ff0030000100010f810fff0fff0fff0fff0fff0eff003110000fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff003110000fff0fff0fff0fff03fe03ff003100300fff0fff0fff0fff0fff0eff002003ff0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 40,
  .win .white (.node 11 3 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff0fff0fff05ff0eff03ff0eff00200fff0fff0fff0eff057f003000290eff0fff037d037d037d037d0f0110000f7d0f7d 2,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0eff0fff0eff05ff0fff0fff0fff0fff057f0030057f0eff0fff0fff0fff0fff1000002003ff03ff03ff03ff03ff03ff05ff03fe05ff0eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d 39,
  .lost .white (.line 2) [(513, (.node 16 8 none (.line 3) (.line 2) [])), (513, (.node 16 8 none (.line 3) (.line 2) []))]
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d037d0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0eff047f03ff0fff0fff0fff0fff0fff0eff0020003003ff03ff03ff03ff03ff02ff003100310f7d0f7d0f7d0f7d0f7d047d0e7d1000 0,
  .win .black (.node 13 4 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb08001fbf1fbf1fbf1fbb08001f8f0a011fbb1fbf1fbf1f0d1f0d1f0d003d00401f3d1f3d1f3d 3,
  .win .white (.node 33 17 none (.line 3) (.line 0) [])
    0x0f7d057d0f7d0f7d0f7d0f7d037d0f7d0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff00200eff0fff0fff0fff0fff0eff057f0001057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff003005ff0f7d0f7d0f7d0f7d057d0e7d0f7d0e7d 16,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f960c001f971fbf1fbf1fbf1fbf1f8e1f8f080000401f3d1f3d1f3d1f3d1f391f151f0d1f15 8,
  .win .white (.node 41 50 none (.line 4) (.line 3) [])
    0x0f7d0f7d0f7d0e7d057d1000057d0e7d03ff03ff03ff03ff03ff0f8103ff03ff0fff0fff0fff0eff002903ff00200eff0fff0fff0fff00290eff03ff0eff05ff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 58,
  .win .black (.node 45 52 none (.line 6) (.line 3) [])
    0x1f3d1f391f1500401f151f391f3d1f3d1f8f1f8f1f8f003f1f8f1f8f1f8f1f8f1fbf1fbb08000c001f951fbb1fbf1fbf1fbf1f961fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .lost .black (.line 0) []
    0x1f0d0c0000401f3d1f3d1f3d1f3d1f3d1f951f8f0a01003a1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0eff057e03ff03ff03ff03ff03ff03ff03ff03ff00300fff0fff0fff0fff0fff0eff002910000fff0fff0fff0fff0fff00200eff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 16,
  .win .black (.node 18 11 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb1f970c0008001fbb1fbf1f8f1f8f1f8f1f8f003f1f8f1f8f1f8f1f3d1f3d1f391f1500401f151f391f3d 3,
  .win .black (.node 36 57 none (.line 6) (.line 0) [])
    0x1f0d1f0d1f0d1f0d1f0d1f0d003d00401fbf1fbf1fbf1fbf1fbb00011f8f1f951fbf1fbf1fbf1fbf00011fbb1f8f1fbb1fbf1fbf1fbf08001fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .white (.node 14 6 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff00300eff0fff0fff0fff0fff0fff057f003000300eff0fff0fff0fff0fff10000f01037d037d037d037d037d037d 7,
  .win .white (.node 40 49 none (.line 4) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d100003ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff000405ff03ff00200fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .black (.node 41 25 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1fbf1fbb1f9700011f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d 24,
  .win .black (.node 17 10 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f08001fbb1f8f1f8f1f8f1f8f1f8f003f1f8f1f8f1f3d1f3d1f3d01001f1500401f151f39 2,
  .win .black (.node 16 9 none (.line 5) (.line 2) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf01001f971f8f08001f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .win .black (.node 18 9 none (.line 7) (.line 2) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb08001f8e1f971fbf1fbf1fbf1fbf0c000c01003f1f8f1f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .win .black (.node 14 30 none (.line 2) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f0a0000011f951fbb1fbf1fbf1fbf1fbf1fbb08001fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 31,
  .win .black (.node 34 41 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f151f391f3d1f391fbf1fbf1fbf1fbf1fbb1f970c001f971fbf1fbf1fbf1fbf1fbf1f8e003f00401fbf1fbf1fbf1fbf1fbb08001f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 40,
  .win .black (.node 53 62 none (.line 4) (.line 1) [])
    0x0040003d1f0d1f0d1f0d1f0d1f0d1f0d1f950c0108001fbb1fbf1fbf1fbf1fbf1fbb0c011fbb1f971fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1f971fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 33 49 none (.line 2) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d10000fff0fff0fff0fff0fff00300f8103ff0fff0fff0fff0fff0eff05fe000105ff0fff0fff0fff0fff0fff0eff00200eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .black (.node 11 9 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f960c001f971f8f1f8f1f8f1f8f08000001003f00401f3d1f3d1f3d1f3d1f391f151f0d1f15 8,
  .lost .white (.line 3) [(523, (.node 0 8 none (.line 2) (.line 3) [])), (523, (.node 0 8 none (.line 2) (.line 3) []))]
    0x057d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0eff0fff0fff0fff0fff0fff0fff04ff0031100003ff03ff03ff03ff0fff02ff003100310f7d0f7d0f7d0f7d0f7d0e7d00200030 16,
  .win .white (.node 34 48 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d002810000fff0fff0fff0fff0fff0fff03fe0f810fff0fff0fff0fff0fff0eff000103ff0fff0fff0fff0fff0fff00200eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0f7d057d0f7d0f7d0f7d0f7d0f7d037d 56,
  .win .white (.node 49 51 none (.line 0) (.line 3) [])
    0x0f7d0f7d0e7d057d1000057d0e7d0f7d03ff03ff03ff03ff0f810001002000300fff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 59,
  .win .black (.node 14 12 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1fbf0c0008000001003f1f8f1f8f1f8f1f8f1f3d1f391f1500401f151f391f3d1f3d 4,
  .win .black (.node 38 52 none (.line 6) (.line 3) [])
    0x1f3d1f391f1500401f151f391f3d1f3d1f8f1f8f1f8f003f1f8f1f8f1f8f1f8f1fbf1fbb00011f8f1f951fbb1fbf1fbf1fbf08001fbb1f8f1fbb1f971fbf1fbf0a001fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 60,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1fbf1f8f1f8f1f8f08001f8f1f8f1f8f1f8f1f3d1f390a0000401f151f391f3d1f3d 4,
  .win .white (.node 42 7 none (.line 5) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0eff00010fff0fff0fff0fff0fff100000010eff0fff0fff0fff0fff0fff0f0100300f7d0f7d0f7d0f7d0f7d0f7d 15,
  .win .white (.node 45 0 none (.line 7) (.line 3) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff0fff00010eff0fff0fff0fff0fff0fff0fff0eff000110000f7d0f7d0f7d0f7d0f7d0f7d00300f01 8,
  .win .black (.node 12 15 none (.line 0) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f151f3d1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf003f0001000108001f8f1f8f1f8f1f8f00400a001f391f3d1f3d1f3d1f3d1f3d 7,
  .win .black (.node 20 13 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f08001fbb1fbf1fbf1fbf1f8f1f8f003f1f8e1fbf1fbf1fbf1fbf1f391f1500400a001f391f3d1f3d1f3d 5,
  .lost .black (.line 0) [(512, (.node 2 0 none (.line 1) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a01003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a011fbf1f0d1f0d1f0d1f0d1f0d0c0000010040 0,
  .win .black (.node 10 9 none (.line 1) (.line 4) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f9701001f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f0800003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d0040 0,
  .win .black (.node 61 54 none (.line 5) (.line 7) [])
    0x00401f0d08001f391f3d1f3d1f3d1f3d1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf01001f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f15 63,
  .win .black (.node 18 17 none (.line 1) (.line 0) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1f8e1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf1fbf0c000800003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951f3d1f3d1f3d1f3d1f151f391f0d1f39 16,
  .win .white (.node 5 14 none (.line 4) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff00300eff05fe0fff0fff0fff0fff057f0031057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff057d037d00200e7d0f7d0f7d0f7d0f7d 15,
  .win .white (.node 53 54 none (.line 0) (.line 1) [])
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d10000f81002003ff03ff03ff03ff03ff05ff003105ff0eff0fff0fff0fff0fff0eff00300eff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .lost .white (.line 2) []
    0x037d002000300f7d0f7d0f7d0f7d0f7d05ff100000310eff0fff0fff0fff0fff0e800fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 54,
  .win .white (.node 57 33 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d057d0f7d0f7d00200f7d0fff0fff0fff0fff05ff0eff00010eff0fff0fff0fff0fff0eff057f0001057f0fff0fff0fff0fff0fff00300f8110000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 32,
  .win .black (.node 19 12 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f08001fbb1fbf1fbf1f8f1f8f1f8f003f1f8f1f8f1f8f1f8f1f3d01001f1500401f151f391f3d1f3d 4,
  .win .black (.node 38 22 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb08001fbb1f971fbf1fbf1fbf1fbf1f9700011f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f0a001f8f1f951fbb1fbf1fbf1fbf1fbf1f391f0d1f391f151f3d1f3d1f3d1f3d 23,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f0c0c0000401f3d1fbf1fbf1fbf1fbb08000c010c011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 57,
  .win .white (.node 43 25 none (.line 7) (.line 0) [])
    0x0f7d0f7d057d0f7d0f7d0f7d037d0f7d0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff00200eff03ff0eff0fff0fff0fff0fff0eff000103ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff03ff00280fff0fff0fff0fff05ff0eff03ff0eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 24,
  .win .black (.node 58 49 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3908001f0d1f151f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f01001fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 48,
  .win .black (.node 48 56 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d0040003d1fbf1fbf1fbf1fbf1fbf003a0a010c001fbf1fbf1fbf1fbf1fbf0a001fbb1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .lost .black (.line 0) []
    0x1f0d1f0d1f0d0c000c0100401f3d1f3d1fbf1fbb1f911f851f851fbf1fbb1fbf1fbf1f971f931f8b1f8b08001fbf1fbf1f971f971fbf1f8f1f8f1fbf1fbf1fbf1f971fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f0d1f3d1f3d1f3d 58,
  .lost .white (.line 5) []
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff0031100000290fff0fff0fff0fff0fff00200031003100200f7d0f7d0f7d0f7d 14,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbb0c011fbf1fbf1fbf1fbf1fbf1fbb1f960c011f8f1f8f1f8f1f8f1f8f1f8f1f8f08001f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .black (.node 15 14 none (.line 1) (.line 4) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f961fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0800003f0c010c001fbf1fbf1fbf1fbf1f151f0d00401f391f3d1f3d1f3d1f3d 5,
  .win .black (.node 52 55 none (.line 0) (.line 2) [])
    0x1f0d08001f391f3d1f3d1f3d1f3d1f3d003f000100010c001f8f1f8f1f8f1f8f00400c011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 47,
  .win .black (.node 51 48 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3908001f0d1f8f1f8f1f8f1f8f0c0000010001003f1fbf1fbf1fbf1fbf1fbf1fbb0c0100401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 40,
  .lost .white (.line 1) []
    0x0f7d037d0f7d0f7d057d0f7d0f7d0f7d0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f00040fff0fff0fff0fff1000002003ff03ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0f7d037d0f7d0f7d0f7d057d0f7d0f7d 39,
  .win .white (.node 36 22 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff00200fff0fff0fff0fff057f03ff00010eff0fff0fff0fff0fff10000f81003100300fff0fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0e7d037d0e7d057d0f7d0f7d0f7d0f7d 23,
  .win .white (.node 35 17 none (.line 7) (.line 0) [])
    0x0f7d057d0f7d0f7d0f7d0f7d037d0f7d0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff00200eff03ff0eff0fff0fff0fff0fff0eff000103ff057f0fff0fff0fff0fff003000310f8110000fff0fff0fff0fff0eff05ff03ff05ff0f7d0f7d0f7d0f7d057d0e7d037d0e7d 16,
  .win .white (.node 32 48 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d10000fff0fff0fff0fff0030003100310f810fff0fff0fff0fff0fff0eff05ff00010fff0fff0fff0fff0fff05ff0eff00200fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0f7d057d0f7d0f7d0f7d0f7d0f7d037d 56,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f391f150c001f151f8f1f8f1f8f1f8f1f8f1f8f080000401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f391f151f0d1f151f8f1f8f1f8f1f8f1f8f1f8f080000401fbf1fbf1fbf1fbf1fbb0a011f8f1f951fbf1fbf1fbf1fbf0a001fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .lost .black (.line 0) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf01001f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f97003a1fbf1fbf1fbf1fbf1f0d0c0000401f3d1f3d1f3d1f3d1f3d 5,
  .win .white (.node 43 50 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0e7d057d1000057d000403ff03ff03ff03ff03ff0f8103ff03ff0fff0fff0fff0eff002003ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 58,
  .win .black (.node 39 53 none (.line 6) (.line 3) [])
    0x1f391f1500401f151f391f3d1f3d1f3d1f8f1f8f003f1f8f1f8f1f8f1f8f1f8f1fbb00011f8f0a011fbb1fbf1fbf1fbf08001fbb1f8f1fbb0a001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 44 51 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f391f1500401f151f391f3d1fbf1fbf1fbf1f8e003f1f8f1f8f1f8f1fbf1fbf1fbb08001f8f1f951fbb1fbf1fbf1fbf0a001fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 59,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f970c001f971fbf1fbf1fbf1fbf1fbf1f8e080000401f3d1f3d1f3d1f3d1f391f151f0d1f15 8,
  .lost .white (.line 2) []
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff057f004003ff03ff03ff03ff03ff03ff03ff00200f7d0f7d0f7d0f7d0f7d0e7d057d1000 0,
  .win .white (.node 20 13 none (.line 5) (.line 2) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff00200eff0fff0fff0fff03ff03ff0f8103fe0fff0fff0fff0fff0e7d057d100000280e7d0f7d0f7d0f7d 5,
  .win .white (.node 1 17 none (.line 2) (.line 5) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff0fff0eff057f0031100003ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff05ff000105ff0f7d0f7d0f7d0f7d057d0e7d00200e7d 24,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f970c001f971fbf1fbf1fbf1fbf1f8e1f8f080000401f3d1f3d1f3d1f3d1f391f151f0d1f15 8,
  .win .black (.node 45 61 none (.line 2) (.line 1) [])
    0x00400c01003d1f3d1f3d1f3d1f3d1f3d003e0a0100011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 23 31 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf00400c011fbb1fbf1fbf1fbf1fbf1fbf003f0c011f8e1fbf1fbf1fbf1fbf1fbf0c0008001fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 39,
  .win .black (.node 22 38 none (.line 2) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf0a001f8f1f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb08001fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d 39,
  .win .white (.node 46 55 none (.line 4) (.line 3) [])
    0x100000280e7d0f7d0f7d0f7d0f7d0f7d0f8103fe0fff0fff0fff0fff0fff0fff03fe00200eff0fff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .white (.node 38 54 none (.line 2) (.line 3) [])
    0x057d1000057d0e7d0f7d0f7d0f7d0f7d03ff0f8103ff03ff03ff03ff03ff03ff05ff000105ff0eff0fff0fff0fff0fff0eff00200eff05ff0fff0fff0fff0fff0fff00310fff0fff05ff0fff0fff0fff0fff00300fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 62,
  .win .white (.node 13 14 none (.line 0) (.line 6) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0eff03fe0eff05ff0fff0fff0fff0fff002803ff057f0eff0fff0fff0fff0fff03ff0f81002003ff03ff03ff03ff03ff1000037d057d0e7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 37 53 none (.line 2) (.line 3) [])
    0x0e7d057d1000057d0e7d0f7d0f7d0f7d03ff03ff0f81003100300fff0fff0fff0eff05ff000105ff0eff0fff0fff0fff05ff0eff00200eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 61,
  .win .white (.node 34 50 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0e7d057d1000057d0e7d0fff0fff0fff003000310f8103ff03ff0fff0fff0fff0eff05ff000105ff0eff0fff0fff0fff05ff0eff00200eff05ff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 58,
  .lost .white (.line 0) []
    0x037d037d037d037d037d037d003010000fff0fff0fff0fff0eff002903ff05800fff0fff0fff0fff00280eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .black (.node 52 61 none (.line 4) (.line 1) [])
    0x00400c01003d1f0d1f0d1f0d1f0d1f0d1f910c010c0008001fbb1fbf1fbf1fbf1f931f8b1fbb1fbb1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 18 9 none (.line 7) (.line 0) [])
    0x057d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff000403ff0eff0fff0fff0fff0fff0eff002003ff057f03ff03ff03ff03ff03ff03ff0f8110000f7d0f7d0f7d0f7d0e7d057d037d057d 8,
  .win .black (.node 44 30 none (.line 5) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb08001fbf1fbf1fbf1fbf1f971f8f00011fbb1fbf1fbf1fbf1fbf0040003f0c010c001fbf1fbf1fbf1fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 31,
  .win .white (.node 9 11 none (.line 0) (.line 2) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff057f0eff0fff03ff03ff03ff03ff0f810001002000300f7d0f7d0e7d057d1000057d0e7d0f7d 3,
  .win .white (.node 13 14 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0eff03fe0eff05ff0fff0fff0fff0fff002803ff057f0eff0fff0fff0fff0fff10000f81002003ff03ff03ff03ff03ff057d037d057d0e7d0f7d0f7d0f7d0f7d 15,
  .win .white (.node 41 57 none (.line 2) (.line 0) [])
    0x037d037d037d037d037d037d0f0110000fff0fff0fff0fff0eff0029000105ff0fff0fff0fff0fff00290eff00200eff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 19 10 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff002003ff057f0eff0fff0fff0030003100310f8103ff03ff0f7d0f7d0f7d0e7d057d1000057d0e7d 2,
  .win .black (.node 10 9 none (.line 1) (.line 4) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f0800003f1f8f1f3d1f3d1f3d1f3d1f390a001f0d0040 0,
  .lost .black (.line 3) [(2052, (.node 24 32 none (.line 2) (.line 3) [])), (2052, (.node 24 32 none (.line 2) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c0100401fbf1fbf1fbf1fbf1fbf1fbb0c000c011f8f1f8f1f8f1f8f1f8f1f8b1f8508001fbf1fbf1fbf1fbf1fbf1f931f911f8f1fbf1fbf1fbf1fbf1f971f971fbb1f8f1f3d1f3d1f3d1f3d1f151f3d1f3d1f0d 40,
  .win .white (.node 31 15 none (.line 3) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d057d0f7d03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff00200eff05ff0fff0fff0fff0fff0fff0001057f0eff0fff0fff0fff0fff0fff0f810031003100300fff0fff0fff0fff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 45 0 none (.line 7) (.line 1) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff0fff00010eff0fff0fff0fff0fff0fff0fff0eff000100300f7d0f7d0f7d0f7d0f7d0f7d10000f01 1,
  .lost .white (.line 0) []
    0x037d037d003010000f7d0f7d0f7d0f7d0eff05ff03ff00290e800fff0fff0fff05ff0eff03ff0eff00290fff0fff0fff0fff0fff03ff0fff0fff00280fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d10000030037d037d0fff0fff0fff0e80002903ff05ff0eff0fff0fff0fff00290eff03ff0eff05ff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 59,
  .win .black (.node 26 2 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1f971fbb00011fbb1fbf1fbf1fbf1fbf1fbb0c01000108001fbb1f3d1f3d1f3d1f3d0040003d1f0d1f0d 3,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff05fe0fff0fff0fff0eff0020003100310eff0fff0fff037d037d037d003010000f7d0f7d0f7d 3,
  .win .white (.node 16 9 none (.line 5) (.line 2) [])
    0x057d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0004057f03ff002003ff03ff03ff03ff03ff03ff0f8103ff0f7d0f7d0f7d0f7d0e7d057d1000057d 1,
  .win .white (.node 2 7 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff00200fff0fff0fff0fff0fff100000290eff0fff0fff0fff0fff0fff0f0100010001000100010030037d037d 15,
  .win .white (.node 5 0 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00200eff0fff0fff0fff0fff0fff0fff0eff00291000037d037d003000010001000100010f01 8,
  .win .black (.node 34 10 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbb0a0000011f971fbb1f8f1f8f1f8f1f8f1f8f003f1f8f1f8f1f3d1f3d1f3d1f391f1500401f151f39 2,
  .win .black (.node 37 61 none (.line 2) (.line 1) [])
    0x1f3d0040003d1f0d1f0d1f0d1f0d1f0d1fbb0c01000108001fbb1fbf1fbf1fbf1f971fbb00011fbb1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 62,
  .lost .black (.line 2) []
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1fbf1fbf1fbf1fbf1fbf1fbf0c000c001fbf1fbf1fbf1fbf1fbf1fbb1f9500401f3d1f3d1f3d1f3d1f3d0c001f391f3d 8,
  .win .white (.node 35 8 none (.line 7) (.line 2) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d037d0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff00200fff0fff03ff0fff0fff0fff0fff0fff00010eff03ff0fff0fff0fff0fff0fff0eff000103ff0fff0fff0fff0fff0fff003000310f810f7d0f7d0f7d0f7d0f7d0e7d057d1000 0,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0eff002803ff03ff03ff03ff03ff03ff03ff03ff00300f7d0f7d0f7d0f7d0f7d00300f7d1000 0,
  .win .black (.node 17 10 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f080001001f8f1f8f1f8f1f8f1f8f003f1f8f1f8f1f3d1f3d1f3d1f391f1500401f151f39 2,
  .win .white (.node 21 13 none (.line 3) (.line 2) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f0020057f0eff0fff0fff0fff03ff03ff0f8103fe0fff0fff0fff0fff0e7d057d100000280e7d0f7d0f7d0f7d 5,
  .win .white (.node 18 17 none (.line 1) (.line 0) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff0fff0eff057f03fe057f03ff03ff03ff03ff03ff00200f8110000fff0fff0fff0fff0eff002803ff05ff0f7d0f7d0f7d0f7d0f7d0e7d037d0e7d 16,
  .win .white (.node 26 17 none (.line 7) (.line 0) [])
    0x0f7d057d0f7d0f7d0f7d0f7d037d0f7d0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff002003ff00280fff0fff0fff0fff03fe03ff0f8110000fff0fff0fff0fff0eff05ff03ff05ff0f7d0f7d0f7d0f7d057d0e7d037d0e7d 16,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f391f0d1f391fbf1fbf1fbf1fbf1fbb0a001f8f1f971f8f1f8f1f8f1f8f1f8f1f8f080000401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f961fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 40,
  .win .white (.node 35 49 none (.line 6) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d057d0fff0fff0fff0fff0fff00300f8110000fff0fff0fff0fff0eff000103ff05ff0fff0fff0fff0fff00200eff03fe0eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .win .white (.node 13 14 none (.line 0) (.line 6) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d057d0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff000403ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff03ff0f81002003ff03ff03ff03ff03ff1000037d057d0e7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 0 9 none (.line 4) (.line 6) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f9708001f971f8f1f8f1f8f1f8f1f8f0801003f1f8f1f3d1f3d1f3d1f3d1f3900401f0d0800 2,
  .win .black (.node 22 14 none (.line 3) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f961fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f9708001f971fbb1fbf1fbf1fbf1fbf1f8f003f0c010c001fbf1fbf1fbf1fbf00401f0d1f151f391f3d1f3d1f3d1f3d 7,
  .win .white (.node 16 9 none (.line 5) (.line 2) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff03fe0eff0fff0fff0fff0fff0eff057f03ff002003ff03ff03ff03ff03ff03ff0f8100300f7d0f7d0f7d0f7d0e7d057d1000057d 1,
  .win .white (.node 44 47 none (.line 0) (.line 3) [])
    0x0f7d0e7d057d0f7d0f7d0f7d0f7d0f7d100000310eff0fff0fff0fff0fff0fff0f8100010001003003ff03ff03ff03ff03ff00200eff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .lost .black (.line 1) []
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0c010c0108001fbb1fbf1fbf1fbf1f3d00400c001f0d1f0c1f3d1f3d1f3d 6,
  .win .white (.node 10 17 none (.line 6) (.line 0) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00300fff0fff0fff0fff0fff05ff0eff00310eff0fff0fff0fff0fff0eff057f0031057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff002003ff05ff0f7d0f7d0f7d0f7d057d0e7d037d0e7d 16,
  .win .black (.node 14 15 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf003a0a011fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf003f0c001f8f1f8f1f8f1f8f1f8f1f8f1f0d1f151f391f3d1f3d1f3d1f3d1f3d 23,
  .win .white (.node 22 14 none (.line 3) (.line 6) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d057d0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f0020057f00040fff0fff0fff0fff03ff0f8103ff03ff03ff03ff03ff03ff1000037d057d0e7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 6 7 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff100000280eff0fff0fff0fff0fff0fff0f010030037d037d037d037d037d037d 15,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f391f1500401f151f8f1f8f1f8f1f8f1f8f1f8f08001f8f1fbf1fbf1fbf1fbf1fbb0a011f8f1f951fbf1fbf1fbf1fbf0a011fbb1f8f1fbb1fbf1fbf1fbf0a011fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 57,
  .win .white (.node 59 45 none (.line 5) (.line 7) [])
    0x1000003100310031002800300f7d0f7d0f8000290fff00010fff0fff0fff0fff0fff0fff0f810fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 17 1 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbb1fbf1fbf1fbf1fbf1fbb0a0000011f971f3d1f3d1f0c1f0d1f0d1f0d003d0040 0,
  .win .black (.node 14 38 none (.line 2) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f0c001fbf1fbf1fbf1fbf1fbf1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbf1fbf08001fbf1fbf1f971fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d 39,
  .lost .black (.line 3) []
    0x1f1500401f151f391f3d1f3d1f3d1f3d1f8f08000c010c001fbf1fbf1fbf1fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .win .white (.node 53 54 none (.line 0) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f810020003100300fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0eff03fe0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 63,
  .win .white (.node 26 62 none (.line 4) (.line 1) [])
    0x10000f01037d037d037d037d037d037d05ff003000010eff0fff0fff0fff0fff0eff0fff0eff00010fff0fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 46 55 none (.line 4) (.line 3) [])
    0x100000280e7d0f7d0f7d0f7d0f7d0f7d0f8103ff03fe0fff0fff0fff0fff0fff03fe00200eff0fff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .white (.node 57 49 none (.line 3) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0e7d057d0020057d0fff0fff0fff0fff0fff00200f8103ff0fff0fff0fff0fff0eff05ff002110000fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 40,
  .lost .black (.line 0) [(1032, (.node 9 8 none (.line 1) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb08011fbf1f8f1f8f1f8f1f8f1f8f1f8f0c0000401f3d1f3d1f3d1f3d1f3d1f390c001f0d 8,
  .win .white (.node 26 17 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05fe0eff03ff0eff0fff0fff0fff0fff0eff002003ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff002803ff05ff0f7d0f7d0f7d0f7d0f7d0e7d037d0e7d 16,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d057d0f7d0f7d037d0f7d0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff03ff03ff03ff002010000fff0fff0fff0fff0eff05ff03ff00020fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 32,
  .lost .black (.line 0) [(3901, (.node 62 60 none (.line 1) (.line 0) [])), (3901, (.node 62 60 none (.line 1) (.line 0) []))]
    0x1f0d0c001f3d0c0000401f3d1f3d1f3d1fbf1fbb1f950c000c011fbb1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .win .white (.node 34 6 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff00010fff0fff0fff0eff0fff0eff00010fff0fff0fff0fff057f003000010eff0fff0fff0fff0fff10000f01037d037d037d037d037d037d 7,
  .win .black (.node 37 55 none (.line 4) (.line 3) [])
    0x00401f151f391f3d1f3d1f3d1f3d1f3d003f0c010c001fbf1fbf1fbf1fbf1fbf1f8e00011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 63,
  .win .white (.node 10 17 none (.line 6) (.line 0) [])
    0x0f7d057d0f7d0f7d0f7d0f7d037d0f7d0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff002003ff05ff0f7d0f7d0f7d0f7d057d0e7d037d0004 16,
  .win .black (.node 50 48 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401f8f1f8f1f8f1f8f1f8f0c000001003f1fbf1fbf1fbf1fbf1fbf01001f941f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .lost .white (.line 0) []
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff00290fff0fff0fff0fff03ff0eff00290fff0fff0fff0fff0fff03ff00290e800fff0fff0fff0fff0fff003010000f7d0f7d0f7d0f7d0f7d0f7d 6,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f151f391f0d1f391fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f080000401fbf1fbf1fbf1fbf1fbb1f951f8f0a001fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f961fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 40,
  .win .white (.node 41 57 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d037c0f0110000fff0fff0fff0fff0eff05ff000105ff0fff0fff0fff0fff05ff000400300eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .black (.node 46 54 none (.line 2) (.line 5) [])
    0x1f151f0d00401f391f3d1f3d1f3d1f3d1f8f003f0c010c001fbf1fbf1fbf1fbf1f9508001f951fbb1fbf1fbf1fbf1fbf1fbb1f8e1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 61,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f960c001f971fbf1fbf1f8e1f8f1f8f1f8f080000401f3d1f3d1f3d1f3d1f391f151f0d1f15 8,
  .win .white (.node 43 50 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0e7d057d1000057d0e7d0fff0fff0fff003000310f8103ff03ff0fff0fff0fff0eff002003fe05ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .win .black (.node 26 17 none (.line 7) (.line 0) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb08001f8f1f971fbf1fbf1fbf1f8e1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb0a001f8f1f951f3d1f3d1f3d1f3d1f3d1f391f0d1f39 16,
  .win .black (.node 30 39 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbb08001fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f08001fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f151f3d1f3d1f3d 47,
  .win .white (.node 26 17 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff00280eff03ff0eff0fff0fff0fff0fff0eff002003ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05fe03ff05ff0f7d0f7d0f7d0f7d0f7d0e7d037d0e7d 16,
  .win .black (.node 11 9 none (.line 1) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f970c001f971f8f1f8f1f8f1f8f08000001003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d0040 0,
  .win .black (.node 36 50 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f391f1500401f151f391fbf1fbf1fbf0c000c01003f1f8f1f8f1fbf1fbf1fbf1fbb00011f8f1f951fbb1fbf1fbf1fbf08001fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 58,
  .win .black (.node 43 50 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f391f1500400a001f391f8f1f8f1f8f1f8f1f8f003f1f8f1f8f1fbf1fbf1fbf1fbb08001f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .win .white (.node 51 55 none (.line 0) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f81000100010001002003ff03ff03ff03ff00280eff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 9 8 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8e1fbf1fbf1fbf1fbf1fbf01001f961f8f1f8f1f8f1f8f1f8f1f8f1f8f0c00003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .black (.node 12 8 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a001f8f1f8f1f8f1f8f0800000100010001003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .black (.node 38 54 none (.line 2) (.line 1) [])
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb08001fbb1f971fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1f971fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 55,
  .win .white (.node 28 31 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff00200fff0fff0fff0fff0fff100000290eff0fff0fff0fff0fff0fff0f8100010001003003ff03ff03ff03ff03ff05ff0eff0fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff037d0f7d0f7d057d0f7d0f7d0f7d0f7d 39,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff00300eff05ff0fff0fff0fff0fff0fff0031057f0e800fff0fff0fff0fff0fff002010000f7d0f7d0f7d0f7d0f7d0f7d 6,
  .win .black (.node 20 12 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f9708001f971fbb1fbf1fbf1fbf1f8e1f8f003f0c001fbf1fbf1fbf1f3d1f391f1500401f151f391f3d1f3d 4,
  .win .black (.node 29 38 none (.line 4) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d01001f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d 39,
  .win .black (.node 45 54 none (.line 4) (.line 1) [])
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8e1fbb0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .white (.node 57 56 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d037c037d00300f010fff0fff0fff0fff0fff0eff002910000fff0fff0fff0fff0fff00280e800fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .win .white (.node 33 51 none (.line 4) (.line 7) [])
    0x0f7d0f7d0e7d1000037d057d0e7d0f7d0fff0fff003000310f8103ff03ff03ff0fff0fff0eff05ff03ff00010eff0fff0fff0fff05ff0eff03ff0eff00200fff0fff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 60,
  .win .white (.node 34 41 none (.line 6) (.line 0) [])
    0x0f7d0f7d0f7d0f7d057d0e7d037d00040fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff002003ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0f7d057d0f7d0f7d0f7d0f7d037d0f7d 40,
  .lost .white (.line 3) [(3704, (.node 41 49 none (.line 2) (.line 3) []))]
    0x0f7d0f7d0f7d0f7d0e7d047d057d100003ff03ff03ff03ff03ff03ff038100300fff0fff0fff0fff0eff04ff002001ff0fff0fff0fff0fff05ff0eff02ff02ff0fff0fff0fff05ff0fff0fff03ff03ff0fff0fff05ff0fff0fff0fff03ff03ff0fff05ff0fff0fff0fff0fff03ff03ff057d0f7d0f7d0f7d0f7d0f7d037d037d 56,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f391f1500401f151f391f8f1f8f1f8f1f8f1f8f08001f8f1f8f1fbf1fbf1fbf1fbb0a011f8f1f951fbb1fbf1fbf1fbf0a001fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .win .white (.node 63 55 none (.line 3) (.line 2) [])
    0x0030057d0e7d0f7d0f7d0f7d0f7d0f7d0f8103ff03fe0fff0fff0fff0fff0fff100000290eff0fff0fff0fff0fff0fff0fff0e8000280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .win .black (.node 51 49 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d00401fbf1fbf0c000c0108000001003f1f8f1fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .white (.node 9 25 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff00280eff03ff0eff0fff0fff0fff0fff0eff002903ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff05ff000105ff0fff0fff0fff0fff05ff0eff00200eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 24,
  .win .black (.node 38 6 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbb00011fbb1fbf1fbf1fbf1fbf1fbf1f9700010a001fbb1fbf1fbf1fbf1fbf0040003d1f0d1f0d1f0d1f0d1f0d1f0d 7,
  .win .white (.node 22 13 none (.line 7) (.line 2) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff05fe0fff0fff0fff0eff002003ff057f0eff0fff0fff0fff03ff03ff0f8103ff03ff03ff03ff03ff0e7d00281000057d0e7d0f7d0f7d0f7d 5,
  .win .white (.node 16 9 none (.line 5) (.line 2) [])
    0x057d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff00200fff0fff03fe03ff03ff03ff0f8103ff0f7d0f7d0f7d0f7d0e7d057d10000028 1,
  .win .white (.node 57 33 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d057d0f7d0f7d00200f7d0fff0fff0fff0fff05ff0eff00010eff0fff0fff0fff0fff0eff057f0001057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff002803ff05ff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 32,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d057d0f7d0f7d037d0f7d0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f0fff0fff0fff0fff0fff03fe002010000fff0fff0fff0fff0eff05ff003105ff0fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff05ff0fff0fff0fff0fff0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d 32,
  .win .black (.node 37 46 none (.line 4) (.line 1) [])
    0x1f391f0d1f391f151f3d1f3d1f3d1f3d1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8f01001f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d 47,
  .win .black (.node 38 22 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbb0a001fbf1fbf1fbf1fbf1f9700010a011fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1f391f0d1f391f151f3d1f3d1f3d1f3d 23,
  .win .white (.node 4 6 none (.line 0) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff05ff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f00040fff0fff0fff0fff10000f0100010020037d037d037d037d 7,
  .win .white (.node 43 25 none (.line 7) (.line 5) [])
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff00200eff00300eff0fff0fff0fff0fff0eff00010031100003ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 32,
  .win .black (.node 53 55 none (.line 0) (.line 3) [])
    0x00401f151f391f3d1f3d1f3d1f3d1f3d003f000108001f8f1f8f1f8f1f8f1f8f1f8e0a011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff00300fff0fff0fff05ff0fff0fff0fff00310fff0fff05ff0fff0fff0fff0eff00310eff05ff0fff0fff0fff0fff057f0031057f0eff0fff0fff0fff0fff1000002003ff03ff03ff03ff03ff03ff057d037d057d0e7d0f7d0f7d0f7d0f7d 15,
  .win .black (.node 35 8 none (.line 7) (.line 2) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb00011f8e1fbf1fbf1fbf1fbf1fbf1fbf0c00003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .win .black (.node 9 12 none (.line 0) (.line 2) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f0a001fbb1fbf1fbf1f8f1f8f1f8f003f0001000108001f8f1f3d1f391f1500401f151f391f3d1f3d 4,
  .win .black (.node 19 12 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbb00801f8f08001fbb1fbf1fbf1f8f1f8f1f8f003f1f8f1f8f1f8f1f8f1f3d1f391f1500401f151f391f3d1f3d 4,
  .win .black (.node 38 6 none (.line 3) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbb00011fbb1fbf1fbf1fbf1fbf1fbf1f97000108001fbb1fbf1fbf1fbf1fbf0040003d1f0d1f0d1f0d1f0d1f0d1f0d 7,
  .win .black (.node 35 17 none (.line 7) (.line 5) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbb0c001fbb1fbf1fbf1fbf1fbf1fbb00010c0100401f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb1f951f8f1f951f3d1f3d1f3d1f3d1f151f391f0d1f39 24,
  .win .white (.node 8 10 none (.line 0) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0eff002803fe057f0eff03ff03ff03ff03ff03ff0f81000100200f7d0f7d0f7d0e7d057d1000057d0e7d 2,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf0a00003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a0100401f8f1f8f1f8f1f8f1f8f1f8f1f8f0c001fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1f3d1f3d1f3d1f151f3d1f3d1f3d1f0d 40,
  .win .black (.node 19 12 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001f971fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1f971fbb1f8f1fbb0a011fbf1fbf1fbf1fbb1f971f8f08001fbb1fbf1fbf1f8f1f8f1f8f003f1f8f1f8f1f8f1f8f1f3d1f391f1500401f151f391f3d1f3d 4,
  .win .black (.node 10 17 none (.line 6) (.line 0) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f9701001f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb08001f8f1f951f3d1f3d1f3d1f3d1f151f391f0d1f39 16,
  .win .black (.node 37 38 none (.line 0) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f08001f8f1f8f1f8f1f8f1f8f1f951f8f1f9501001fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d 39,
  .win .black (.node 45 54 none (.line 4) (.line 1) [])
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d0040003f1f8f1f8f1f8f1f8f1f8f1f8f0a001f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f961fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .white (.node 38 6 none (.line 3) (.line 0) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0eff00010eff00200fff0fff0fff0fff057f000100290eff0fff0fff0fff0fff037d0f0110000f7d0f7d0f7d0f7d0f7d 5,
  .win .white (.node 56 58 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d10000f01000100300fff0fff0fff0e80002903ff05ff0eff0fff0fff0fff00280eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 59,
  .lost .white (.line 3) []
    0x1000057d00040f7d0f7d0f7d0f7d0f7d002003ff03ff03fe0fff0fff0fff0fff03ff05ff0eff0fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff037d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .black (.node 7 5 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb0a001fbf1fbf1fbf1fbb1f971f8f0a01003a1fbf1fbf1fbf0c000001003d00401f3d1f3d1f3d1f3d 4,
  .win .black (.node 33 9 none (.line 3) (.line 4) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1f971fbf1fbf08001fbf1fbf1fbf1fbf1fbf1f971fbb00011fbb1fbf1fbf1fbf1fbf1fbb1f9700011f971f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d0040 0,
  .win .black (.node 41 50 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f391f1500401f151f391f8f1f8f1f8f1f8f1f8f003f1f8f1f8f1fbf1fbf1fbf1fbb1f951f8f08001fbb1fbf1fbf1fbf1f971fbb1f8f01001f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 58,
  .win .white (.node 50 41 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d057d0e7d037d0e7d0fff0fff0fff0fff0eff002003ff057f0fff0fff0fff0fff0fff03fe0f8110000fff0fff0fff0fff0eff05ff003105ff0fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .white (.node 42 41 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d057d0e7d037d00040fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff03ff03ff00200f8110000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0f7d057d0f7d0f7d0f7d0f7d037d0f7d 40,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0e7d057d037d057d03ff03ff03ff03ff03ff03ff002010000fff0fff0fff0fff0eff000203fe05ff0fff0fff0fff0fff0fff0eff0fff0eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .win .white (.node 29 15 none (.line 5) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d057d0f7d03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0eff00200fff0fff0fff0fff0fff03ff00010eff0fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03ff03ff03ff1000057d00040f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 17 1 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb08001fbb1fbf1fbf1fbf1fbf1fbb0a0000011f971f3d1f0c1f0d1f0d1f0d1f0d003d0040 0,
  .win .black (.node 21 30 none (.line 4) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8f01001f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 31,
  .win .black (.node 34 33 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f971fbb1f8f01001fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f0800003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d 32,
  .lost .black (.line 1) []
    0x00400c001f3d1f3d1f3d1f3d1f3d1f3d1fbf08011fbf1fbf1fbf1fbf1fbf1fbf1fbf08000a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 53 54 none (.line 0) (.line 7) [])
    0x1000037d057d0e7d0f7d0f7d0f7d0f7d03ff0f810020003100300fff0fff0fff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03fe0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 63,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f97003a1fbf1fbf1f3d1f3d0c00080000401f3d1f3d1f3d 3,
  .win .white (.node 52 38 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d057d0f7d0f7d0f7d0eff03ff0eff00200fff0fff0fff0fff057f03ff00010eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff003105ff0eff0fff0fff0fff0fff0eff00300eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d 39,
  .win .white (.node 46 53 none (.line 6) (.line 3) [])
    0x0e7d057d1000057d0e7d0f7d0f7d0f7d03ff03ff0f81003100300fff0fff0fff0eff002003ff05fe0eff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 14 15 none (.line 0) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f151f3d1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf003f0c000c001fbf1fbf1fbf1fbf1fbf004000141f391f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 22 6 none (.line 3) (.line 0) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff00300eff00280fff0fff0fff0fff057f000100290e800fff0fff0fff0fff037d0f0110000f7d0f7d0f7d0f7d0f7d 5,
  .win .white (.node 54 38 none (.line 3) (.line 1) [])
    0x0f7d037d0f7d0f7d057d0f7d0f7d0f7d0eff00200eff05ff0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff03ff00290eff0fff0fff0fff0fff0eff03ff0eff00280fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 39,
  .lost .white (.line 2) []
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0eff0fff0fff0fff0fff0fff0fff03ff057e00040fff0fff0fff0fff0fff003003ff03ff03ff03fe0fff0fff0fff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .lost .black (.line 0) []
    0x1f3d1f3d1f0c1f0d1f0d0c0000401f3d1fbf1fbf1fbf1fbb08000c010c011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 57,
  .win .white (.node 37 30 none (.line 5) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff00280fff0fff0fff0fff057f03ff00200eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05fe0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 31,
  .win .black (.node 23 14 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf08001f8f1f971fbb1fbf1fbf1fbf1fbf0c00003f1f8f1f8f1f8f1f8f1f8f1f8f1f1500401f151f391f3d1f3d1f3d1f3d 6,
  .win .white (.node 10 1 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff00290eff03ff0eff0fff0fff0fff0fff0eff002003ff057f0f7d0f7d037c037d037d037d0f011000 0,
  .win .white (.node 44 30 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0eff00300eff00200fff0fff0fff0fff057f003100010eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0f7d037d0f7d0f7d057d0f7d0f7d0f7d 31,
  .win .white (.node 41 57 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d037c037d0f0110000fff0fff0fff0fff0eff05ff000105ff0fff0fff0fff0fff05ff000400300eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 29 11 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff00200eff03ff0eff00280fff0fff0fff0eff000103ff00290eff0fff03ff03ff03ff03ff0f8103ff03ff03ff0f7d0f7d0e7d057d1000057d0e7d0f7d 3,
  .lost .white (.line 2) []
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0eff05fe0fff0fff0fff0fff0fff03ff057f00040fff0fff0fff0fff0fff003003ff03ff03ff03fe0fff0fff0fff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .lost .black (.line 0) []
    0x1f3d1f3d1f0c0c0000401f3d1f3d1f3d1fbf1fbb08000c010c011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 59,
  .lost .white (.line 2) [(1516, (.node 31 23 none (.line 3) (.line 2) [])), (1516, (.node 31 23 none (.line 3) (.line 2) []))]
    0x037d0f7d0f7d0f7d057d057d0f7d0f7d03ff0fff0fff05ff05ff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff047f04ff0fff0fff0fff0fff0fff0020017f02ff03ff03ff03ff03ff03ff003100300eff0fff0fff0fff0fff0fff100000310eff0fff0fff0fff0fff0fff0f7d0e7d057d0f7d0f7d0f7d0f7d0f7d 15,
  .win .black (.node 12 10 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8e1fbb1f971fbf1fbf1fbf1fbb0a001f8f1f971fbb1f8f1f8f1f8f08000001003f1f8f1f8f1f3d1f3d1f3d1f391f1500401f151f39 2,
  .win .white (.node 25 16 none (.line 7) (.line 2) [])
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d037d0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0eff002003ff03ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff002910000f7d0f7d0f7d0f7d0f7d00200e7d0f7d 8,
  .win .black (.node 46 54 none (.line 2) (.line 5) [])
    0x1f151f0d00401f391f3d1f3d1f3d1f3d1f8f003f0c010c001fbf1fbf1fbf1fbf1f9508001f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 61,
  .win .white (.node 3 12 none (.line 4) (.line 6) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff0fff0f810fff0fff0fff0fff0f7d0f7d10000031002800300f7d0f7d 5,
  .win .white (.node 57 48 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d0020037d0fff0fff0fff0fff0020003100310f810fff0fff0fff0fff0fff002905ff10000fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .black (.node 4 13 none (.line 4) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb1f9708001f971fbb1fbf1fbf1fbf1f8f0801003f1f8f1f8f1f8f1f8f1f8f1f3900401f0d08001f391f3d1f3d1f3d 6,
  .win .black (.node 28 30 none (.line 0) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a001fbf1fbf1fbf1fbf1f971f8f0a011fbb1fbf1fbf1fbf1fbf0040003f000108001f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 31,
  .win .white (.node 36 9 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff00200fff0fff03ff0fff0fff0fff0fff0fff00010eff03ff0eff0fff0fff0fff0fff0eff000103ff057f03ff03ff03ff03ff03ff03ff0f8103ff0f7d0f7d0f7d0f7d0e7d057d1000057d 1,
  .win .white (.node 42 41 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d057d0e7d037d0e7d0fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff03ff03ff00200f8110000fff0fff0fff0fff000405ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0f7d057d0f7d0f7d0f7d0f7d037d0f7d 40,
  .win .black (.node 45 47 none (.line 0) (.line 3) [])
    0x0040003c1f3d1f3d1f3d1f3d1f3d1f3d0c010a011fbf1fbf1fbf1fbf1fbf1fbf003f00010c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 26 24 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c0100401fbf1fbf1fbf1fbf1f8e0c000001003f1fbf1fbf1fbf1fbf1fbf1fbb08001f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 32,
  .win .white (.node 51 49 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d100003ff03ff03ff03ff002000010f8103ff0fff0fff0fff0fff0eff05ff003005ff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f961fbf1fbf1fbf1fbf1fbf00401f970a011fbf1fbf1fbf1fbf1fbf08000c010c0108001f3d1f3d1f3d1f3d 15,
  .win .white (.node 61 54 none (.line 5) (.line 1) [])
    0x057d037d00200e7d0f7d0f7d0f7d0f7d10000f8103ff03ff03ff03ff03ff03ff000203ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d057d 55,
  .win .black (.node 45 54 none (.line 4) (.line 1) [])
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .white (.node 22 15 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00300fff0fff05ff0fff0fff0fff0fff00310eff05ff0fff0fff0fff0fff0fff003100200eff0fff0fff0fff0fff0fff0f8103ff03fe0fff0fff0fff0fff0fff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 25 49 none (.line 2) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0e7d00281000057d03ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff05ff000105ff0fff0fff0fff0fff05ff0eff00010eff0fff0fff0fff05ff0fff0fff00200fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 57,
  .lost .white (.line 1) [(3583, (.node 61 54 none (.line 5) (.line 1) []))]
    0x1000003100200e7d0f7d0f7d0f7d0f7d0fff000103ff03ff03ff03ff03ff03ff05ff03ff00290eff0fff0fff0fff0fff0eff03ff0eff00290fff0fff0fff0fff0fff03ff0fff0fff00280fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 5 1 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbb1fbf1fbf1fbf1fbf1fbb1f970c0100401f0d1f0d0800000100010001003d1f0d 8,
  .win .black (.node 12 9 none (.line 1) (.line 4) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f080000010001003f1f8f1f3d1f3d1f3d1f3d1f390a001f0d0040 0,
  .lost .white (.knight 41) []
    0x0f7d0f7d0f7d0f7d0f7d0e7d037d10000fff0fff0fff0fff0eff00200031057f03ff03ff03ff03ff03ff03ff000403ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0f7d057d0f7d0f7d0f7d0f7d037d0f7d 56,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f970c001f971fbf1fbf1fbf1fbf1fbf1f8e080000401f3d1f3d1f3d1f3d1f391f151f0d1f15 8,
  .win .white (.node 50 52 none (.line 0) (.line 7) [])
    0x0f7d0e7d1000037d057d0e7d0f7d0f7d0fff003000310f810001002003ff03ff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 2 0 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a01003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a0100401f0d1f0d1f0d1f0d1f0d0c000001003d 8,
  .lost .black (.line 5) []
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f003a1fbf1fbf1fbf1fbf1fbf1fbf0c0100401fbb1fbf1fbf1fbf1fbf1fbf08000c010c001f3d1f3d1f3d1f3d1f3d 14,
  .win .white (.node 54 61 (some .queen) .cap (.line 1) [])
    0x0f7d10000f00037d037d037d037d037d0eff0002003005ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .lost .white (.line 1) []
    0x0f7d037d0f7d0f7d0f7d0f7d057d0f7d0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff057f03ff057f0eff0fff0fff0fff0fff1000002003fe0fff0fff0fff0fff0fff05ff003105ff0eff0fff0fff0fff0fff0e7d00300e7d057d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 22 13 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf0a001fbb1f8f1fbb1f971fbf1fbf1fbf1fbb08001f8f1f971fbb1fbf1fbf1fbf1f8f1f8f003f1f8f1f8f1f8e1fbf1fbf1f391f1500401f151f391f3d1f3d1f3d 5,
  .win .black (.node 14 30 none (.line 2) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f9500010a011fbb1fbf1fbf1fbf1fbf1fbb08001fbb0a001fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 31,
  .win .white (.node 49 33 none (.line 3) (.line 4) [])
    0x0f7d0f7d0f7d057d0f7d0f7d037d0f7d0fff0fff0fff0fff05ff0eff00200eff0fff0fff0fff0fff0eff057f0001057f03ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff05ff003110000fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff05ff0fff0fff0fff0fff0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d 24,
  .win .black (.node 11 14 none (.line 0) (.line 2) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f0001000108001f8f1f8f1f8f0a0000401f151f391f3d1f3d1f3d1f3d 6,
  .win .black (.node 19 1 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf08001fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb00011f8f1f971f3d1f3d0c000c010c010c01003d0040 0,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f961f8f1f971fbf1fbf1fbf1fbf1fbf1f8e080000401f3d1f3d1f3d1f3d1f391f150c001f15 8,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a001fbf1fbf1fbf1fbf1fbf00400a010a011fbf1fbf1fbf1fbf1fbf0c001f8f1f8f0a001fbf1fbf1fbf1fbf1f0d1f151f391f3d1f3d1f3d1f3d1f3d 23,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d037d03ff03ff03ff03ff03ff03ff03ff00300fff0fff0fff0fff0fff0028002910000fff0fff0fff0fff0fff00280eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .black (.node 61 58 none (.line 1) (.line 0) [])
    0x1f0d1f0d0c0000010001003d00401f3d1fbf1fbf1fbf1fbb1f951f8f0a011fbb1fbf1fbf1fbf1f971fbb1f8f1fbb08001fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 57,
  .win .white (.node 9 11 none (.line 0) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0eff002803fe057f0eff0fff03ff03ff03ff03ff0f810001002003ff0f7d0f7d0e7d057d1000057d0e7d0f7d 3,
  .win .black (.node 14 30 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1f970c011f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb08001fbb1f971fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 31,
  .win .black (.node 59 41 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f3d08001f390c001f391fbf1fbf1fbf1fbf1fbb00010c011f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 40,
  .win .black (.node 37 13 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf08001fbf1fbf1f971fbf1fbf1f971fbb00011fbb1f971fbf1fbf1fbf1fbb1f9700011f971fbb1fbf1fbf1fbf1f8f1f8f003f1f8f1f8f1f8f1f8f1f8f1f391f1500401f151f391f3d1f3d1f3d 5,
  .win .black (.node 28 10 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbb1f8e1fbb1f971fbf1fbf1fbf1fbb00011f8f1f971fbb1fbf1fbf1fbf1fbf0c00003f1f8f1f8f1f3d1f3d1f3d1f391f1500401f151f39 2,
  .win .black (.node 61 54 none (.line 5) (.line 1) [])
    0x1f151f0d08001f391f3d1f3d1f3d1f3d0040003f1f8f1f8f1f8e1fbf1fbf1fbf1f951f8f0a001fbb1fbf1fbf1fbf1fbf1fbb1f8e1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .white (.node 43 25 none (.line 7) (.line 0) [])
    0x0f7d0f7d057d0f7d0f7d0f7d037d0f7d0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff00200eff03ff0eff0fff0fff0fff0fff0eff000103ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff002903ff05ff0fff0fff0fff0fff00280eff03ff0eff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 24,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbb0a001f8f1f97003a1f0d1f0d1f0d1f0d1f0d080000401f3d 1,
  .win .white (.node 9 1 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280eff03fe0eff0fff0fff0fff0fff0e8000290030057f0f7d0f7d0f7d0f7d0f7d10000f01037d 2,
  .win .white (.node 9 25 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0eff002803ff057f0fff0fff0fff0fff0fff03fe0f8110000fff0fff0fff0fff0eff05ff000105ff0fff0fff0fff0fff05ff0eff00200eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 24,
  .win .black (.node 22 6 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f8e1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb0c0001001f971fbf1fbf1fbf1fbf1f9700011f971fbb1fbf1fbf1fbf1fbf0040003d1f0d1f0d1f0d1f0d1f0d1f0d 7,
  .win .black (.node 31 13 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf08001fbb1f8e1fbb1f971fbf1fbf1fbf1fbb00011f8f1f971fbb1fbf1fbf1fbf1f8f1f8f003f0c001fbf1fbf1fbf1fbf1f391f1500401f151f391f3d1f3d1f3d 5,
  .win .black (.node 56 48 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1508001fbf1fbf1fbf1fbf08000c010c01003f1fbf1fbf1fbf1fbf1fbf0a011f9500401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 40,
  .lost .black (.line 4) []
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f971f8e1f971f8f1f8f1f8f1f8f1f8f1f8f08001f8f1f3d1f3d1f3d1f3d01001f151f0d0040 0,
  .win .white (.node 18 2 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d037d037d0f7d05ff0fff0fff0fff0fff03ff03ff0fff0fff05ff0fff0fff0fff03ff03ff0fff0fff0fff05ff0fff0fff03ff03ff0fff0fff0fff0fff05ff0fff03ff03ff0fff0fff0fff0fff0fff04ff003002ff04ff0fff0fff0fff0eff003000010031047f037d037d037d037d037d0f0100311000 0,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d10000030037d037d037d0fff0fff0e80002903fe05ff0eff0fff0fff0fff00280eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .black (.line 0) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1fbf1fbb1f8f1fbb0a011fbf1fbf1fbf1fbf1f971f8f0a01003a1fbf1fbf1fbf1fbf1f0d0c0000401f3d1f3d1f3d1f3d1f3d 5,
  .win .white (.node 23 14 none (.line 7) (.line 2) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d057d0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff002003ff057f0eff0fff0fff0fff0fff00300f8103ff03ff03ff03fe0fff0fff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .win .black (.node 41 57 none (.line 2) (.line 0) [])
    0x1f0d1f0d1f0d1f0d1f0d1f0d003d00401fbf1fbf1fbf1fbf1fbb1f9500010a001fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .lost .black (.line 2) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f08001f8e1fbf1fbf1fbf1fbf1fbf1f1500401f1501001f3d1f3d1f3d1f3d 6,
  .win .white (.node 29 11 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff05ff0fff0fff00200eff03ff0eff05ff0fff0fff0fff0eff000103ff057f0eff0fff03ff03ff03ff03ff0f81003100300fff0f7d0f7d0e7d057d1000057d0e7d0f7d 3,
  .win .white (.node 41 25 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff00200eff0fff0fff0fff0fff0eff00280001057f0fff0fff0fff0fff0fff03fe0f8110000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 24,
  .win .black (.node 22 38 none (.line 2) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f1f8e1fbf1fbf1fbf1fbf1fbf1f9500010a001fbb1fbf1fbf1fbf1fbf1fbb08001fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 39,
  .win .black (.node 3 13 none .knight (.knight 13) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbb08001f8f1f971fbb1fbf1fbf1fbf1f8f0c01003f1f8f1f8f1f8f1f8f1f8f00401f151f0d1f1501001f3d1f3d1f3d 7,
  .win .black (.node 62 38 none (.line 3) (.line 1) [])
    0x1f3d08001f3d1f3d1f3d1f3d1f3d1f3d1fbb00011fbb1fbf1fbf1fbf1fbf1fbf1f9700010a001fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d 39,
  .win .black (.node 43 41 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d0a001f391f0d1f391fbf1fbf1fbf1fbf1fbb0a011f8f1f971f8f1f8f1f8f1f8f08000001003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 40,
  .win .white (.node 28 14 none (.line 5) (.line 2) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff00280fff0fff0fff0eff03ff0eff00200fff0fff0fff0fff057f03ff00010eff0fff0fff0fff0fff03ff0f8103ff03fe0fff0fff0fff0fff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .win .white (.node 51 49 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0e7d057d1000057d03ff03ff03ff03ff002000010f8103ff0fff0fff0fff0fff0eff000203ff05ff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 57,
  .win .black (.node 62 46 none (.line 3) (.line 1) [])
    0x1f3908001f391f151f3d1f3d1f3d1f3d1f9700011f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8e1fbf1fbf1fbf1f951f8f0a001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f961fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf0c000c010c0108001f8f1f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .win .white (.node 43 41 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d057d0e7d037d0e7d0fff0fff0fff0fff0eff057f03ff057f0fff0fff00300031002000010f8110000fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0f7d057d0f7d0f7d0f7d0f7d037d0f7d 40,
  .win .white (.node 41 57 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d037c0f0110000fff0fff0fff0fff0eff0029000105ff0fff0fff0fff0fff00280eff00200eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .lost .white (.line 3) []
    0x10000f7d0f7d0f7d0f7d0f7d0f7d0f7d0030002100200fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 0) []
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00300fff0fff0fff0fff0fff05ff0eff00310eff0fff0fff0fff0fff0eff057f0031057f0fff0fff0fff0fff0fff03fe002010000f7d0f7d0f7d0f7d0e7d057d037d057d 8,
  .win .white (.node 51 49 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d100003ff03ff03ff03ff002000010f8103ff0fff0fff0fff0fff0eff002903ff05ff0fff0fff0fff0fff00290eff03ff0eff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .lost .white (.line 7) []
    0x0e7d00300e7d057d0f7d0f7d0f7d0f7d10000031057f0eff0fff0fff0fff0fff03ff002003ff03ff03ff03ff03ff03ff05ff03fe05ff0eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 55,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1fbf1f8f1f8f1f8f08000c010c001fbf1fbf1f3d1f391f1500401f151f391f3d1f3d 4,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f151f391f0d1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1fbf1fbf1fbf1fbf1fbf1fbf0c000c001fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 32,
  .win .white (.node 18 9 none (.line 7) (.line 4) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00300fff0fff0fff0fff05ff0fff0fff00310fff0fff0fff0fff0fff05ff0eff00310eff0fff0fff0fff0fff0eff00200031057f03ff03ff03ff03ff03ff03ff0f8103ff0f7d0f7d0f7d0f7d0e7d057d037d1000 0,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d037d03ff03ff03ff03ff03ff03ff03ff00300fff0fff0fff0fff0fff0eff002910000fff0fff0fff0fff0fff00280eff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .black (.node 60 61 none (.line 0) (.line 1) [])
    0x1f3d0040003d0c001f0d1f0d1f0d1f0d1fbb0c010c0108001fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .black (.node 35 59 none (.line 2) (.line 0) [])
    0x1f0d1f0d1f0d1f0d003d00401f3d1f3d1fbf1fbf1fbb1f9500010a011fbb1fbf1fbf1fbf1f971fbb00011fbb08001fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 58,
  .win .black (.node 34 48 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb00011f8f1fbf1fbf1fbf1fbf1fbf080001001f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1f3d1f151f3d1f3d1f3d1f3d1f3d1f0d 56,
  .win .white (.node 46 62 none (.line 2) (.line 1) [])
    0x10000f01037d037d037d037d037d037d0580000100280eff0fff0fff0fff0fff0eff00300eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .black (.line 1) []
    0x1f3d1f3d00400c001f0d1f0d1f0c1f3d1fbf1fbb0c010c0108001fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 3 1 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a001fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0a011f8f1f971f3d1f3d1f3d1f0c08000001003d0040 0,
  .win .white (.node 5 12 none (.line 6) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f810031003100300fff0f7d00300028003110000f7d0f7d0f7d 3,
  .win .white (.node 34 48 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d002810000fff0fff03fe03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff000103ff0fff0fff0fff0fff0fff00200eff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0f7d057d0f7d0f7d0f7d0f7d0f7d037d 56,
  .lost .white (.line 0) []
    0x037d037d002010000f7d0f7d0f7d0f7d0eff05ff003105ff0e800fff0fff0fff05ff0eff00300eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .white (.line 3) [(1567, (.node 16 24 none (.line 2) (.line 3) [])), (1567, (.node 16 24 none (.line 2) (.line 3) []))]
    0x0f7d0f7d057d057d0f7d0f7d0f7d0f7d0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff05ff05ff0eff0fff0fff0fff0fff0fff0fff04ff003110000fff03ff03ff03ff03ff02ff003100310fff0fff0fff0fff0fff0eff002000300fff0fff0fff0fff0fff0eff04ff03ff0f7d0f7d0f7d0f7d0f7d057d0e7d037d 32,
  .win .black (.node 20 6 none (.line 5) (.line 1) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb08001fbf1fbf1fbf1fbf0a001f8f00011fbb1fbf1fbf1fbf1fbf0040003d1f0c1f3d1f3d1f3d1f3d1f3d 7,
  .win .black (.node 26 24 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c0100401fbf1fbf1fbf1f8e1f8f0c000001003f1fbf1fbf1fbf1fbf1fbf1fbb08001f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 32,
  .win .white (.node 53 62 (some .queen) .cap (.line 1) [])
    0x10000f00037d037d037d037d037d037d05ff003000020eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 5) []
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff057f0031100000290fff0fff0fff0fff037d00200031003100200f7d0f7d0f7d 13,
  .win .black (.node 62 55 none (.line 5) (.line 2) [])
    0x1f0d08001f391f3d1f3d1f3d1f3d1f3d003f0c010c0108001fbf1fbf1fbf1fbf00401f950a011fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 47,
  .win .black (.node 57 48 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3908001f0d1fbf1fbf1fbf1fbf08000c010c01003f1fbf1fbf1fbf1fbf1fbf0a011f9500401fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 40,
  .win .white (.node 49 57 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d00300f0110000fff0fff0fff0fff0eff05fe003005800fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d037d037d0f7d0f7d0f7d0fff0fff0fff03ff03ff0fff0fff0fff0fff0fff0fff03ff03ff0fff0fff0fff05ff0fff0fff03ff03ff0fff0fff05ff0fff05ff0fff03ff03ff0fff05ff05ff0fff0fff04ff02ff02ff04ff05ff0fff0fff0eff00300031003100310eff0fff037d037d037d0030003110000f7d0f7d 2,
  .win .black (.node 12 9 none (.line 1) (.line 4) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f0a001f8f1f8f1f8f080000010001003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d0040 0,
  .win .black (.node 42 51 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f391f1500400a001f391f3d1f8f1f8f1f8f1f8f003f1f8f1f8f1f8f1fbf1fbf1fbb1f951f8f08001fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1f961fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 59,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d057d0f7d0f7d037d0f7d0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f0fff0fff0fff03fe03ff03ff002010000fff0fff0fff0fff0eff05ff003105ff0fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff05ff0fff0fff0fff0fff0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d 32,
  .win .white (.node 18 9 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff00300eff0fff0fff0fff0fff0eff00200031057f03ff03ff03ff03ff03ff03ff0f8103ff0f7d0f7d0f7d0f7d0e7d057d1000057d 1,
  .lost .white (.line 5) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff00300eff0fff0fff0fff0fff0eff057e0031100003ff03ff03ff03ff03ff03ff002003ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 32,
  .win .black (.node 7 15 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a001fbf1fbf1fbf1fbf1fbf00400a010a011fbf1fbf1fbf1fbf1fbf003f1f8f1f8f0a001fbf1fbf1fbf1fbf0c001f151f391f3d1f3d1f3d1f3d1f3d 23,
  .win .black (.node 43 50 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f391f1500400a001f391f8f1f8f1f8f1f8f1f8f003f1f8f1f8f1fbf1fbf1fbf1fbb08001f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f961fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 58,
  .win .white (.node 43 57 none (.line 6) (.line 4) [])
    0x0f7d0f7d0f7d0f7d037c037d0f01037d0fff0fff0fff0fff0eff0001003110000fff0fff0fff0fff00200eff00300eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .win .white (.node 24 33 none (.line 4) (.line 5) [])
    0x0f7d0f7d0f7d057d0f7d0f7d037d0f7d0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f002110000fff0fff0fff0fff0fff00200f8103ff0fff0fff0fff0fff0eff05ff03ff00200fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 40,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff00290fff0fff0fff0eff0fff0eff00290fff0fff0fff0fff057f03fe00290eff0fff0fff0fff0fff10000020037d037d037d037d037d037d 7,
  .lost .black (.line 1) []
    0x004008001f0c1f3d1f3d1f3d1f3d1f3d1f951f8f1f951fbb1fbf1fbf1fbf1fbf01001f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .white (.line 5) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0eff00300eff0fff0fff0fff0fff0eff057f0031100003ff03ff03ff03ff03ff03ff002003ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0f7d0f7d0f7d057d0f7d0f7d037d0f7d 32,
  .win .black (.node 9 1 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f0d1f3d1f971fbf1fbf1fbf1fbf1f8f1f8f1fbf1f971f971fbf1fbf1fbf1f8f1f8f1fbf1fbf1f971f971fbf1fbf1f8f1f8f1fbf1fbf1fbf1f971f971fbf1f8f1f8f1fbf1fbf1fbf1fbf1f971f931f8b1f8b1f931fbf1fbf0c000c010c011f870c001f931f3d1f3d1f3d1f3d00400c01003d1f0d 3,
  .win .black (.node 40 49 none (.line 4) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d00401fbf1fbf0c000c010c010c01003f1f8f1fbf1fbf1fbf1fbf1fbb1f951f8f08001fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .white (.node 18 9 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff00280eff03ff0eff0fff0fff0fff0fff0eff002003ff057f0fff0fff0fff0fff0fff03fe0f8110000f7d0f7d0f7d0f7d0e7d057d037d057d 8,
  .win .white (.node 20 47 none (.line 4) (.line 2) [])
    0x037d0e7d0f7d0f7d0f7d0f7d0f7d0f7d03ff057e0eff0fff0fff0fff0fff0fff0f8100300fff0fff0fff0fff0fff0fff100000010eff0fff0fff0fff0fff0fff0fff0eff00010fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d 39,
  .win .black (.node 35 11 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf08001fbf1fbf1f971fbf1fbf1f971fbb00011fbb1f971fbf1fbf1fbf1fbb1f9700011f971fbb1fbf1f8f1f8f1f8f1f8f003f1f8f1f8f1f8f1f3d1f3d1f390a0000401f151f391f3d 3,
  .win .black (.node 25 41 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f151f391f0d1f391fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf1fbf1fbf0c00003f00401fbf1fbf1fbf1fbf1fbb1f9500011f951fbf1fbf1fbf1fbf1f961fbb08001fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 40,
  .win .white (.node 8 10 none (.line 0) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0eff002803ff057f0eff03ff03ff03ff03ff03ff0f81000100200f7d0f7d0f7d0e7d057d1000057d0e7d 2,
  .win .black (.node 23 7 none (.line 3) (.line 0) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbf0c001fbb0a011fbf1fbf1fbf1fbf1fbf00010a01003a1fbf1fbf1fbf1fbf1fbf003d00401f3d1f3d1f3d1f3d1f3d1f3d 6,
  .win .black (.node 11 13 none (.line 0) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb1f971f8e1f971fbb1fbf1fbf1fbf1f8f1f8f003f000108000c001fbf1fbf1f391f1500401f151f391f3d1f3d1f3d 5,
  .win .black (.node 16 9 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb00801f8f08001fbf1fbf1fbf1fbf1fbf1f8e003f1f8f1f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .win .white (.node 17 1 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff002000040fff0fff0fff0fff0eff057f0001057f037d037d037d037d037d037d0f011000 0,
  .win .black (.node 41 25 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1fbf1fbb1f9700011f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f950c011f951fbf1fbf1fbf1fbf1f971fbb0c001fbb1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 24,
  .win .white (.node 25 9 none (.line 3) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff00290eff00200eff0fff0fff0fff0fff0eff00290001057f03ff03ff03ff03ff03ff03ff0f8103ff0f7d0f7d0f7d0f7d0e7d057d037d1000 0,
  .win .white (.node 46 30 none (.line 3) (.line 1) [])
    0x0f7d00300f7d0f7d0f7d057d0f7d0f7d0fff00310fff0fff05ff0fff0fff0fff0eff00200eff05ff0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff03ff03ff03ff05ff03ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0f7d037d0f7d0f7d057d0f7d0f7d0f7d 31,
  .lost .white (.line 2) []
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d037d0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0eff047f03ff0fff0fff0fff0fff0fff0eff01fe00200fff0fff0fff0fff0fff0eff003000010f7d0f7d0f7d0f7d0f7d0e7d047d1000 0,
  .win .black (.node 37 10 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf08001fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf00011fbb1f8f1fbb1f971fbf1fbf1fbf1fbb00011f8f1f971fbb1f8f1f8f1f8f1f8f1f8f003f1f8f1f8f1f3d1f3d1f3d1f391f1500401f151f39 2,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0e8005ff0fff0fff0fff0fff0fff1000057f0eff0fff0fff0fff0fff0fff00200031003100300f7d0f7d0f7d0f7d 15,
  .win .black (.node 33 25 none (.line 3) (.line 4) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f9708001f971fbf1fbf1fbf1fbf1fbf0800003f1f8f1fbf1fbf1fbf1fbf1fbb1f95080100401fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d 16,
  .lost .white (.line 4) [(2608, (.node 57 49 none (.line 3) (.line 4) []))]
    0x0f7d0f7d0f7d0f7d0e7d057d0020057d0fff0fff0fff0fff0fff0020000110000fff0fff0fff0fff0eff05ff00210fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff057d0f7d0f7d0f7d0f7d0f7d037d0f7d 48,
  .win .white (.node 19 1 none (.line 7) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff00200eff03ff0eff0fff0fff0fff0fff0eff0001002110000f7d0f7d0f7d0f7d0f7d00200f01037d 8,
  .lost .black (.line 0) []
    0x1f0d1f0d1f0d080000401f3d1f3d1f3d1fbf1fbb1f950c011f951fbb1fbf1fbf1fbf1f971fbb0c010a011f971fbf1fbf1f971fbf1fbf08001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .lost .black (.line 3) [(2532, (.node 31 39 none (.line 2) (.line 3) [])), (2532, (.node 31 39 none (.line 2) (.line 3) []))]
    0x1f3d1f3d1f3d1f151f151f3d1f3d1f3d1fbf1fbb1f971f971fbf1fbf1fbf1fbf00400c011f931fbf1fbf1fbf1fbf1fbf0c010c011f8b1fbf1f8f1f8f1f8f1f8f0c0008001fbb1fbf1fbf1fbf1fbf1fbf1f8f1f911fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f151f3d1f3d1f3d1f3d 47,
  .win .white (.node 29 15 none (.line 5) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05fe0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0eff00200fff0fff0fff0fff0fff03ff00010eff0fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03ff03ff03ff100000280e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 25 9 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff00290eff00200eff0fff0fff0fff0fff0eff00290001057f03ff03ff03ff03ff03ff03ff0f8110000f7d0f7d0f7d0f7d0e7d057d037d057d 8,
  .lost .black (.line 6) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f08001f8f1f8e1fbf1fbf1fbf1fbf00401f0d1f1501001f3d1f3d1f3d1f3d 7,
  .win .white (.node 45 61 none (.line 2) (.line 1) [])
    0x0f7d10000f01037c0f7d0f7d0f7d0f7d0eff0031000100200eff0fff0fff0fff05ff0eff00300eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 62,
  .lost .black (.line 2) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbb1f8f1fbb0a011fbf1fbf1fbf1fbf1f971f8f0a011fbb1fbf1fbf1fbf1fbf1f8f08001f8f1f8f1f8e1fbf1fbf1fbf1f1500401f151f391f3d1f3d1f3d1f3d 6,
  .win .black (.node 33 57 none (.line 2) (.line 0) [])
    0x1f0d1f0d1f0d1f0d1f0d1f0d003d00401fbf1fbf1fbf1fbf1fbb1f9500011f951fbf1fbf1fbf1fbf1f971fbb00011fbb1fbf1fbf1fbf1f971fbf1fbf08001fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf1f971fbf1fbf1fbf1fbf0c001fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .black (.node 41 57 none (.line 2) (.line 0) [])
    0x1f0d1f0d1f0d1f0d1f0d1f0d003d00401fbf1fbf1fbf1fbf1fbb1f9500010a001fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 41 40 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d057d0e7d0f7d0fff0fff0fff0fff0fff0eff003110000fff0fff0fff0fff03fe03ff00300f810fff0fff0fff0fff0fff0eff002003fe0fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .win .black (.node 45 61 none (.line 2) (.line 0) [])
    0x1f0d1f0d003d0c0100401f3d1f3d1f3d1fbb1f9100010c000c011fbb1fbf1fbf1f971f9308001fbb1fbb1f971fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 59,
  .win .black (.node 41 49 none (.line 2) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d00401fbf1fbf1f8e1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb1f9508001f951fbf1fbf1fbf1fbf1f971fbb0c011fbb1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 33 40 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d057d0e7d0f7d0fff0fff0fff0fff0fff0eff003110000fff0fff0fff0fff0fff0fff00300f810fff0fff0fff0fff0fff0eff002003fe0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .win .black (.node 47 55 none (.line 2) (.line 3) [])
    0x00401f1501001f3d1f3d1f3d1f3d1f3d003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f08001f951fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f961fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 37 39 none (.line 0) (.line 2) [])
    0x1f0d1f3d1f3d1f151f3d1f3d1f3d1f3d1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf003f0001080008001fbf1fbf1fbf1fbf00401f950a011fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 31,
  .win .black (.node 25 9 none (.line 3) (.line 4) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb08001fbb1fbf1fbf1fbf1fbf1fbb1f9700010a001fbf1fbf1fbf1fbf1fbf1f8e003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d0040 0,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f0d1f3d1f971fbf1fbf1fbf1fbf1f8f1f8f1fbf1f971f971fbf1fbf1fbf1f8f1f8f1fbf1fbf1f971f971fbf1fbf1f8f1f8f1fbf1fbf1fbf1f971f971fbf1f8f1f8f1fbf1fbf1fbf1fbf1f971f931f8b1f8b08001fbf1fbf1fbf1fbb1f931f871f871fbf1f0d1f0d1f0d1f0d1f0d0c000c010040 0,
  .win .black (.node 2 1 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f003a1fbf1fbf1fbf1fbf1fbb0a001f8f00401f0d1f0d1f0d1f0d1f0d0800003d1f0d 8,
  .win .black (.node 27 48 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb00011f8f1fbf1fbf1fbf1fbf1fbf00011fbb1f8f1fbf1fbf1fbf1fbf08001fbf1fbf1f8f1fbf1fbf1fbf0a011fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .lost .black (.line 2) []
    0x0c001f0d1f0c1f3d1f3d1f3d1f3d1f3d00400a011fbb1fbf1fbf1fbf1fbf1fbf1fbf003a0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .white (.node 57 59 none (.line 0) (.line 1) [])
    0x0f7d00280f7d10000f0100010030037d0fff0fff0eff05ff003005ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .white (.node 36 57 none (.line 6) (.line 0) [])
    0x037d037d037d037d037d037d0f0110000fff0fff0fff0fff0eff000103ff05ff0fff0fff0fff0fff00010eff03ff0eff0fff0fff0fff00200fff0fff03ff0fff0fff0fff00290fff0fff0fff03ff0fff0fff00280fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf00401f970a011fbf1fbf1fbf1fbf1fbf08000c010c0108001f3d1f3d1f3d1f3d 15,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f391f1500401f151f8f1f8f1f8f1f8f1f8f1f8f08001f8f1fbf1fbf1fbf1fbf1fbb0a011f8f1f951fbf1fbf1fbf1fbf0a011fbb1f8f1fbb1fbf1fbf1fbf0a001fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .win .white (.node 37 10 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff00200fff0fff03ff0fff0fff0fff0fff0fff00010eff03ff0eff05ff0fff0fff0fff0eff000103ff057f0eff03ff03ff03ff03ff03ff0f8103ff03ff0f7d0f7d0f7d0e7d057d1000057d0e7d 2,
  .win .white (.node 54 55 none (.line 0) (.line 2) [])
    0x037d057d0e7d0f7d0f7d0f7d0f7d0f7d0f81003003ff03ff03ff03ff03ff03ff100000280eff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .lost .white (.line 4) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0eff057e03ff057f03ff03ff03ff03ff03ff03ff002003ff0f7d0f7d0f7d0f7d0004057d037d1000 0,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0eff00290fff0fff0fff0fff0fff1000002900280fff0fff0fff0fff0fff0030037d037d037d037d037d037d037d 15,
  .win .black (.node 3 2 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbb0a001f8f1f97003a1f0d1f0d1f0d1f0d0800003d00401f3d 1,
  .win .black (.node 50 48 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f391f1500401f8f1f8f1f8f1f8f1f8f0c000001003f1fbf1fbf1fbf1fbf1fbf01001f951f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f961fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 56,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f391f150c001f151f8f1f8f1f8f1f8f1f8f1f8f080000401fbf1fbf1fbf1fbf1fbb1f951f8e1f951fbf1fbf1fbf1fbf1f961fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .black (.node 54 62 none (.line 2) (.line 1) [])
    0x0040003d1f0d1f0d1f0d1f0d1f0d1f0d1f950c000c001fbb1fbf1fbf1fbf1fbf1fbb0c011fbb1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 53 61 none (.line 2) (.line 1) [])
    0x1f3d0040003d1f3d1f3d1f3d1f3d1f3d1fbf0a010c001fbf1fbf1fbf1fbf1fbf08001fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .black (.node 47 55 none (.line 2) (.line 5) [])
    0x1f0d00401f391f3d1f3d1f3d1f3d1f3d003f0c010c0108001fbf1fbf1fbf1fbf08001f951fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f151f3d 62,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff00290fff0fff0fff0eff03fe0eff00290fff0fff0fff0fff057f03ff00290eff0fff0fff0fff0fff10000020037d037d037d037d037d037d 7,
  .win .black (.node 21 5 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f961fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbb080000010c011fbb1fbf1fbf1fbf1f0d1f0d003d00401f3d1f3d1f3d1f3d 4,
  .win .black (.node 17 8 none (.line 7) (.line 2) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1f8e1fbf1fbf1fbf1fbf1fbf010008001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1f3d1f3d1f3d1f3d1f3d1f391f150040 0,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f961fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf1fbf1fbf1f8e080000401f3d1f3d1f3d1f3d1f391f150c001f15 8]

theorem lib7_ok : lib7.all Entry.ok = true := by decide +kernel

end Chess.Box
