import ChessSolve.BoxLost

set_option maxRecDepth 100000

namespace Chess.Box

def lib5 : List Entry := [
  .win .black (.node 50 41 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f151f391f0d01001fbf1fbf1fbf1fbf1fbb08001f8f1f971fbf1fbf1fbf1fbf1f8e1f8f003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 40,
  .win .black (.node 0 16 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb008000401f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb1f9500011f3d1f3d1f3d1f3d1f3d1f151f390800 24,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf00401f971fbb1fbf1fbf1fbf1fbf1fbf08000c010c001fbf1fbf1fbf1fbf1fbf1f8f1f951fbb1fbf1fbf1fbf1fbf1fbf1f0d1f391f151f3d1f3d1f3d1f3d1f3d 31,
  .win .white (.node 11 2 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff00300fff0fff0fff0eff002003ff00280eff037d037d037d037d037d0f0110000f7d 1,
  .win .black (.node 50 15 none (.line 5) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbb00011fbf1fbf1fbf1fbf1fbf1f8e00011fbb1fbf1fbf1fbf1fbf1fbf003f0c010c001fbf1fbf1fbf1fbf1fbf1f0d00401f391f3d1f3d1f3d1f3d1f3d 6,
  .win .black (.node 40 12 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf08001f971fbf1fbf1f8f1fbf1fbf00011fbf1fbf1f9701001f8f1fbb00011fbf1fbf1fbf1fbb1f971f8f00011fbb1fbf1fbf1f8f1f8f1f8f003f1f8f1f8f1f8f1f8f1f3d1f391f1500401f151f391f3d1f3d 4,
  .win .white (.node 55 51 none (.line 1) (.line 3) [])
    0x0f7d0f7d0e7d057d1000057d0e7d0f7d00200001000100010f8103ff03ff03ff0fff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff000405ff0fff0fff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 59,
  .lost .white (.line 4) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff002800280fff00310fff0fff0fff0fff0fff0029002900310f7d0f7d0f7d0f7d0f7d0f7d0f7d1000 0,
  .win .black (.node 29 47 none (.line 4) (.line 3) [])
    0x00401f111f111f3d1f3d1f3d1f3d1f3d0c011f870a001fbf1fbf1fbf1fbf1fbf003f1f851f8b1f8f1f8f1f8f1f8f1f8f1f8f00011f931fbf1fbf1fbf1fbf1fbf1f8e1fbb08001f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f151f3d 63,
  .win .black (.node 57 22 none (.line 5) (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d08001f3d1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbb0c001fbb00011fbf1fbf1fbf1fbf00400c0100011fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f951fbb1fbf1fbf1fbf1fbf1f391f0d1f391f151f3d1f3d1f3d1f3d 31,
  .lost .black (.line 2) [(3092, (.node 56 48 none (.line 3) (.line 2) [])), (3092, (.node 56 48 none (.line 3) (.line 2) []))]
    0x1f0d1f0d1f0d1f0d1f0d1f091f050c001fbf1fbf1fbf1fbf1fbf1fbb0c000c011fbf1fbf1fbf1fbf1fbf1fbb0c0100401fbf1fbf1fbf1fbf1fbf1f971fbb01001fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 40,
  .lost .black (.line 2) [(1578, (.node 32 24 none (.line 3) (.line 2) [])), (1578, (.node 32 24 none (.line 3) (.line 2) []))]
    0x1f3d1f3d1f3d1f151f151f3d1f3d1f0d1fbf1fbf1fbf1fbf1f971f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f931f8f1f8f1f8f1f8f1f8f1f8f1f8b1f8708001f8f1f8f1f8f1f8f1f8f1f8b1f850c011fbf1fbf1fbf1fbf1fbf1f930a0100401fbf1fbf1fbf1fbf1f9708001fbb1fbf1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 16,
  .win .white (.node 33 9 none (.line 3) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff05fe0eff00010eff0fff0fff0fff0fff0eff057f0001057f03ff03ff03ff03ff03ff03ff0f8103ff0f7d0f7d0f7d0f7d0004057d037d1000 0,
  .win .black (.node 47 53 none .knight (.knight 53) [])
    0x00401f3d1f3d1f3d1f3d1f3d1f3d1f3d0c010c01003f1fbf1fbf1fbf1fbf1fbf01000c011fbf1fbf1fbf1fbf1fbf1fbf0c000c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 49 40 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f391f0d1fbf1fbf1fbf1fbf1fbf1fbb08001f8f1fbf1fbf1fbf1fbf1fbf1fbb1f86003f1f8f1f8f1f8f1f8f1f8f1f8b1f850c011fbf1fbf1fbf1fbf1fbf1f931f9100401fbf1fbf1fbf1fbf1f971f970c011fbf1fbf1fbf1fbf1f971f971fbf0c001fbf1f3d1f3d1f151f151f3d1f3d1f3d1f3d 24,
  .win .black (.node 16 0 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f971fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbb1fbb08001fbf1fbf0c000c010c011f931f8600011f3d1f3d1f3d1f3d1f3d00400c01003d 2,
  .lost .black (.line 2) [(1587, (.node 32 24 none (.line 3) (.line 2) [])), (1587, (.node 32 24 none (.line 3) (.line 2) []))]
    0x1f3d1f3d1f3d1f151f151f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1f931f931f8f1f8f1f8f1f8f1f8f1f8f1f8b1f8708001f8f1f8f1f8f1f8f1f8f1f8b1f850c011fbf1fbf1fbf1fbf1fbf1f930a0100401fbf1fbf1fbf1fbf1f9708001fbb1fbf1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 16,
  .win .white (.node 13 11 none (.line 1) (.line 4) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff057f0eff0fff03ff03ff002000010f810031003100200f7d0f7d0e7d057d037d10000e7d0f7d 2,
  .lost .white (.line 1) [(405, (.node 3 6 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0eff0fff0fff05ff0fff0fff0fff0fff057f0030057f0eff0fff0fff0fff0fff10000030000100010030037d037d037d 7,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d057d0f7d00300f7d0fff0fff0fff0fff0fff05ff00310fff0fff0fff0fff0fff0fff0eff057f100003ff03ff03ff03ff03ff03ff03ff00300fff0fff0fff0fff0fff0eff002903ff0fff0fff0fff0fff0fff00290eff03ff0fff0fff0fff0fff00280fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 40,
  .win .black (.node 53 49 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f391f1500401f151f8f1f8f0800000100010001003f1f8f1fbf1fbf1fbf1fbf01001f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1f151f3d1f3d1f3d1f3d1f3d1f0d1f3d 57,
  .win .black (.node 16 8 none (.line 3) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0a001fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a0108001fbf1fbf1fbf1fbf0a001f8f0c01003f1f3d1f3d1f3d1f3d1f3d1f3900401f0d 1,
  .lost .white (.line 6) [(391, (.node 21 14 none (.line 5) (.line 2) [])), (902, (.node 21 14 none (.line 5) (.line 6) [])), (902, (.node 21 14 none (.line 5) (.line 6) []))]
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d057d0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff05ff02ff0fff0eff05ff0fff0fff0fff0eff017f02fe057f0eff0fff0fff0fff017f037f002002ff03ff03ff03ff03ff02ff0001003005ff0eff0fff0fff0fff10000e7d057d0e7d057d0f7d0f7d0f7d 7,
  .win .black (.node 18 17 none (.line 1) (.line 4) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf1fbf0c000800003f1f8f1fbf1fbf1fbf1fbf1fbb1f950c0100401f3d1f3d1f3d1f3d1f151f391f0d0038 8,
  .lost .black (.line 1) [(967, (.node 5 14 none (.line 4) (.line 1) []))]
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f961fbf1fbf1fbf1f8f1fbf1fbf1f971f961fbf1fbf1fbb1f8f1fbb1f971f971fbf1fbf1fbf1f931f8f1f931f931fbf1fbf1fbf1fbf1f97000f1f871f8b1f8f1f8f1f8f1f8f00400c0008001f391f3d1f3d1f3d1f3d 7,
  .win .white (.node 47 39 none (.line 3) (.line 2) [])
    0x00300f7d0f7d057d0f7d0f7d0f7d0f7d00310eff05ff0fff0fff0fff0fff0fff0020057f0eff0fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03ff03ff03ff100005ff0eff0fff0fff0fff0fff0fff0fff0eff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 31,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff000403ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0eff002803ff057f0eff0fff0f7d0f7d0f7d10000020037d037d037d 4,
  .win .black (.node 57 50 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f391f151f0d08001f391fbf1fbf0a001fbf0040003f1f8f1f8f1fbf1fbf1fbf1fbb1f951f8f0a001fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 51,
  .lost .black (.line 1) [(4022, (.node 61 62 none (.line 0) (.line 1) []))]
    0x00400c0108001f0d1f0d1f0d1f0d1f0d1f911f951f851f901fbb1fbf1fbf1fbf1f931f8b01001f931fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 42 58 none (.line 2) (.line 0) [])
    0x037d037d037d037d037d0f0110000f7d0fff0fff0fff0eff05ff000105800eff0fff0fff0fff05ff0eff003000290fff0fff0fff05ff0fff0fff00200fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .lost .white (.line 0) [(3753, (.node 60 58 none (.line 1) (.line 0) []))]
    0x037d037d037d00300001003010000f7d0fff0fff0fff0eff05ff003000310eff0fff0fff0fff05ff0eff0fff0fff05ff0fff0fff05ff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .win .black (.node 14 6 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a001fbf1fbf1fbf1fbf1f970c000a011fbb1fbf1fbf1fbf1fbf1f0d003d00401f3d1f3d01001f3d1f3d 5,
  .lost .black (.line 6) [(2543, (.node 54 38 none (.line 3) (.line 1) []))]
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d1f8b08001f8b1f8f1f8f1f8f1f8f1f8f004000010a001fbb1fbf1fbf1fbf1fbf1fbb000f1f8b1f8f1f8f1f8f1f8f1f8f1f951f8f1f941fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 47,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf08000a011fbf1fbf1fbf1fbf1fbf0c0008011fbf1fbf1fbf1fbf1fbf1fbf00400c011fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 15,
  .win .white (.node 54 51 none (.line 1) (.line 3) [])
    0x0f7d0f7d0e7d057d1000057d0e7d0f7d03ff0020000100010f8103ff03ff03ff0fff0fff0eff002903fe05ff0eff0fff0fff0fff00290eff0fff0eff05ff0fff0fff00280fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .win .black (.node 31 59 none (.line 6) (.line 0) [])
    0x1f0d1f0d1f0d1f0d003d00401f3d1f3d1fbf1fbf1fbb00011f8f0a011fbb1fbf1fbf1fbf00011fbb1f8f1fbb08001fbf1fbf00011fbf1fbf1f8f1fbf1fbf1fbf08001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 58,
  .win .black (.node 53 46 none (.line 5) (.line 7) [])
    0x1f390c010c0108001f3d1f3d1f3d1f3d00401f8f08001fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f951f8f1f941fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .black (.node 45 54 none (.line 4) (.line 1) [])
    0x1f151f0d1f151f391f3d1f3d1f3d1f3d0040003f10001fbf1fbf1fbf1fbf1fbf1f951f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f961fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .win .black (.node 40 32 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f3d1f151f151f3d1f3d1f0d1fbf1fbf1fbf1fbf1f971f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1f931f930c001fbf1fbf1fbf1fbf1fbf1f8a1f87003f1fbf1fbf1fbf1fbf1f8e1f8b1f850c011fbf1fbf1fbf1fbf1fbf08001fbf00401fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 16,
  .win .white (.node 31 21 none .knight (.knight 21) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d00300fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff000400300fff0fff0fff0fff0fff0fff003100310f810fff0fff0fff0fff0fff10000fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 15,
  .lost .white (.line 1) [(274, (.node 3 4 none (.line 0) (.line 1) [])), (274, (.node 3 4 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff05ff05ff0fff05ff0eff003002ff0eff05ff0fff0fff0eff00310030017f047f0eff0fff0f7d0f7d100000310030037d037d037d 5,
  .win .black (.node 52 54 none (.line 0) (.line 7) [])
    0x00401f0d1f151f391f3d1f3d1f3d1f3d1f8f003f000108000c010c010c010c001f951f8e1f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 63,
  .win .white (.node 20 38 none (.line 4) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0eff0fff0eff00280fff0fff0fff0fff057f03fe00290eff0fff0fff0fff0fff10000f8103fe0fff0fff0fff0fff0fff05ff03ff00010eff0fff0fff0fff0fff0eff03ff0eff00200fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0f7d037d0f7d0f7d0f7d057d0f7d0f7d 39,
  .lost .white (.line 1) [(267, (.node 3 4 none (.line 0) (.line 1) [])), (20747, (.node 3 4 none (.line 0) (.line 1) [])), (16651, (.node 3 4 none (.line 0) (.line 1) [])), (12555, (.node 3 4 none (.line 0) (.line 1) [])), (8459, (.node 3 4 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff05ff05ff0fff05ff0eff003002ff04ff05ff0fff0fff0eff0031003003ff047f0eff0fff0f7d0f7d100000310030037d037d037d 5,
  .lost .white (.line 1) [(287, (.node 3 4 none (.line 0) (.line 1) [])), (287, (.node 3 4 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff05ff05ff0fff05ff0eff003002ff04ff05ff0fff0fff0eff00310030017f047f0eff0fff0f7d0f7d100000310030037d037d037d 5,
  .win .white (.node 32 50 none (.line 4) (.line 1) [])
    0x0f7d0f7d0f7d0e7d00310030057d0e7d0fff0fff0fff0fff10000f8103ff03ff0fff0fff0fff0e8005ff03ff00010eff0fff0fff0fff05ff0eff03ff0eff00200fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 51,
  .lost .white (.line 0) []
    0x0040003010000f7d0f7d0f7d0f7d0f7d05ff03ff0fff0eff0fff0fff0fff0fff0eff03ff00200fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbb0c010c001fbf1fbf1fbf1fbf00401f971fbb1fbf1fbf1fbf1fbf1fbf08001f8f1f8f1f8f1f8f1f8f1f8f1f8f0c001f951fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 39,
  .win .black (.node 57 56 none (.line 1) (.line 2) [])
    0x1f0d1f0d1f0d1f0d1f0d1f090800003d1fbf1fbf1f8e1f8f1f8f1f8b1f850c011fbf1fbf1fbf1fbf1fbf1f931f9100401fbf1fbf1fbf1fbf1f9708001fbb1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 40,
  .win .black (.node 17 1 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbb1fbf1fbf1fbf1fbf1fbb1f97000100161f3d1f3d1f3d1f3d1f0c1f0d003d0040 0,
  .win .white (.node 4 5 none (.line 0) (.line 1) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05ff002803ff0eff0fff0fff0fff0fff0eff057f003100200eff0fff0fff0fff0f7d10000f010030037d037d037d037d 6,
  .win .white (.node 59 56 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d00300030000100010f010fff0fff0fff0fff0fff0eff05ff10000fff0fff0fff0fff0fff05ff00310fff0fff0fff0fff0fff05ff0fff00310fff0fff0fff0fff05ff0fff0fff00300fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d057d0e7d0f7d0e7d0fff0fff0fff0fff0eff00311000003103ff03ff03ff03ff03ff0031003000300fff0fff0fff0fff0eff003003ff05ff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 49,
  .win .black (.node 49 57 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f0c1f0d1f0d003d00401fbf1fbf1fbf1fbf1fbb0a000c001fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f0c011fbf1fbf1fbf1fbf1fbf1fbf1f8f0c001fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 56,
  .win .black (.node 13 41 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f151f391f0d1f391fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb00011f8f1f951fbf1fbf1fbf1fbf00011fbb1f8e1fbb1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1f3d0a001f3d1f3d1f3d1f3d1f3d1f3d 40,
  .win .black (.node 39 12 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f9708001fbf1fbf1fbf1fbf1fbf1f971fbf1fbf00011fbb1f8e1fbb1f971fbf1fbf1fbf1fbb00011f8f1f971fbb1fbf1fbf1f8f1f8f1f8f003f1f8f1f8f1f8f1f8f1f3d1f391f1500401f1501001f3d1f3d 4,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf0c000c011f971f8f1f9701001fbf1fbf1f3d1f3d00400c001f0d1f0d1f0d1f0d 5,
  .win .white (.node 19 46 none (.line 4) (.line 7) [])
    0x0e7d00300e7d057d0f7d0f7d0f7d0f7d10000031057f0eff0fff0fff0fff0fff03ff0f8103ff03ff03ff03fe0fff0fff05ff03ff00010eff0fff0fff0fff0fff0eff03ff0eff00010fff0fff0fff0fff0fff03ff0fff0fff00200fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0f7d037d0f7d0f7d0f7d0f7d057d0f7d 55,
  .win .white (.node 3 20 none .knight (.knight 20) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0f810fff0fff0fff0fff0fff0fff0fff0f800fff0fff0fff0fff0f7d0f7d10000031000400300f7d0f7d 5,
  .win .black (.node 55 31 none (.line 3) (.line 0) [])
    0x1f0d1f3d1f3d1f3d1f151f3d1f3d1f3d08001fbf1fbf1f971fbf1fbf1fbf1fbf00011fbb1f971fbf1fbf1fbf1fbf1fbf00011f971fbb1fbf1fbf1fbf1fbf1fbf003f00400c011fbf1fbf1fbf1fbf1fbf1f8f0a010c011fbf1fbf1fbf1fbf1fbf1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 30,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf0a001fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf01001f9700401f971fbb1fbf1fbf1f0d1f0d1f0d08001f0d1f0d1f0d1f0d 12,
  .win .white (.node 49 52 none (.line 0) (.line 3) [])
    0x0f7d0e7d057d1000057d0e7d0f7d0f7d03ff03ff03ff0f8100010001002003ff0fff000405ff03fe05ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .white (.line 0) []
    0x037d003010000f7d0f7d0f7d0f7d0f7d05ff03ff00020eff0fff0fff0fff0fff0eff03ff00200fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 15 14 none (.line 1) (.line 4) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf0800003f0c011f8f1f8f1f8f1f8f1f8f0a001f0d004000381f3d1f3d1f3d1f3d 5,
  .lost .black (.line 2) [(1577, (.node 32 24 none (.line 3) (.line 2) []))]
    0x1f3d1f3d1f3d1f151f151f3d1f3d1f0d1fbf1fbf1fbf1fbf1f971f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1f931f971f8f1f8f1f8f1f8f1f8f1f8f1f8b1f8708001f8f1f8f1f8f1f8f1f8f1f8b1f850c011fbf1fbf1fbf1fbf1fbf1f930a0100401fbf1fbf1fbf1fbf1f9708001fbb1fbf1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 16,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0e7d0028037d057d03ff03ff03ff03ff03ff03ff002003ff0fff0fff0fff0fff0eff05ff100005ff0fff0fff0fff0fff0030003100310eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 41,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0eff003003ff03ff03ff03ff03ff03ff03ff003100300fff0fff0fff0fff0fff0004003110000fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff05ff0fff0fff0fff0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d 24,
  .win .black (.node 59 44 none .knight (.knight 44) [])
    0x1f3d1f3d00400c0101000c001f3d1f3d1fbf0c001fbf003e1fbf1fbf1fbf1fbf1fbf1fbf1fbf003f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 23 30 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d1fbf0a001fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f9700401f971fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f08000c001f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 38,
  .lost .black (.line 2) [(1545, (.node 32 24 none (.line 3) (.line 2) []))]
    0x1f3d1f3d1f3d1f151f151f3d1f3d1f0d1fbf1fbf1fbf1fbf1f971f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1f931f931f8f1f8f1f8f1f8f1f8f1f8f1f8b1f8708001f8f1f8f1f8f1f8f1f8f1f8b1f850c011fbf1fbf1fbf1fbf1fbf1f930a0100401fbf1fbf1fbf1fbf1f9708001fbf1fbf1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 16,
  .win .white (.node 58 57 none (.line 1) (.line 0) [])
    0x0f7d003000310031003100300f0110000fff0fff0fff0fff0eff05ff03ff05800fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05fe0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 56 63 none (.line 0) (.line 2) [])
    0x0f010001000100010001000100010030003101ff02ff03ff03ff03ff03ff03ff10000fff00200fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .win .black (.node 54 47 none (.line 5) (.line 2) [])
    0x1f0d1f391f151f3d1f3d1f3d1f3d1f3d1f8f08001fbb1fbf1fbf1fbf1fbf1fbf003f1f8e1fbf1fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf1fbf003a0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 39,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff00290eff03ff0eff0fff0fff0fff0fff0eff002903ff05000f7d0f7d0f7d0f7d0f7d037c00301000 0,
  .lost .black (.line 1) [(231, (.node 2 3 none (.line 0) (.line 1) [])), (231, (.node 2 3 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1f971f971fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971f931f8b1fbb1fbb1fbb1f971fbf1fbb0c010c010c001f821f931fbb1f3d1f3d00400c010c010c001f0d1f0d 5,
  .win .white (.node 35 53 none (.line 4) (.line 3) [])
    0x0e7d057d1000057d0e7d0f7d0f7d0f7d003000310f8103ff03fe0fff0fff0fff0eff05ff03fe00010eff0fff0fff0fff05ff0eff0fff0eff00200fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .white (.node 25 57 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d037c037d0f0110000fff0fff0fff0fff0eff05ff000105ff0fff0fff0fff0fff05ff0eff00010eff0fff0fff0fff05ff0fff0fff00010fff0fff0fff05ff0fff0fff0fff00200fff0fff05ff0fff0fff0fff0fff00310fff05ff0fff0fff0fff0fff0fff00300fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .white (.node 14 15 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff1000057f0eff0fff0fff0fff0fff0fff0f81003003ff03ff03ff03ff03ff03ff037d057d00040f7d0f7d0f7d0f7d0f7d 23,
  .lost .white (.line 0) []
    0x037d037d002010000f7d0f7d00040f7d0eff05ff003105ff0eff0fff0fff0fff05ff0eff00300eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff00280eff03ff0eff05ff0fff0fff0fff0eff002903ff057f0e800fff0fff037d037d037d002010000f7d0f7d0f7d 3,
  .win .black (.node 51 54 none (.line 0) (.line 5) [])
    0x1f151f0d00401f391f3d1f3d1f3d1f3d1f8f003f0001000108001f8f1f8f1f8f1f951f8f0a010c011fbf1fbf1fbf1fbf1fbb1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 58 51 none (.line 5) (.line 1) [])
    0x1f3d0c001f391f151f0d08001f391f3d1fbf1fbf1fbf0040003f1f8f1f8f1f8f1fbf1fbf1fbb0c010c001f951fbb1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 52,
  .win .black (.node 12 30 none (.line 4) (.line 6) [])
    0x1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1f971f8f1f971fbb1fbf1fbf1fbf1fbf1f8f003f0c001fbf1fbf1fbf1fbf1fbf00400c0100011fbb1fbf1fbf1fbf1fbf003a1f8f1fbb08001fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f151f3d1f3d1f3d 23,
  .win .black (.node 48 24 none (.line 3) (.line 2) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1f971fbf1fbb00011fbf1fbf1fbf1fbf1fbf1f930c0000011f8f1f8f1f8f1f8f1f8f1f8b0c01003f1f8f1f8f1f8f1f8f1f8f1f8b0c010c011fbf1fbf1fbf1fbf1fbf1f930c0100401f3d1f3d1f3d1f3d1f151f151f391f3d 8,
  .win .black (.node 29 13 none (.line 3) (.line 4) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb08001fbb08001fbf1fbf1fbf1fbb1f9700010a010c011fbf1fbf1fbf1f8f1f8f003f1f8f0c011f8f1f8f1f8f1f391f151f0d00401f391f3d1f3d1f3d 4,
  .win .white (.node 22 54 none (.line 2) (.line 7) [])
    0x1000037d00280e7d0f7d0f7d0f7d0f7d03ff0f8103ff03ff03ff03ff03ff03ff05ff000105ff0eff0fff0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff0fff00010fff0fff05ff0fff0fff0fff0fff00200fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05fe0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 53 60 none (.line 6) (.line 0) [])
    0x037d037d037d0f01003110000f7d0f7d0fff0eff002001ff01fe04ff0eff0fff0fff05ff04ff02ff0eff0eff00200fff05ff05ff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 58,
  .win .white (.node 49 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d10000fff0fff0fff0fff0fff000200300f810fff0fff0fff0fff0fff0eff002803ff0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05fe0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f0fff0fff03fe03ff03ff03ff002010000fff0fff0fff0fff000405ff03ff05ff0f7d0f7d0f7d0f7d057d0e7d037d0e7d 16,
  .win .black (.node 48 56 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d0040003d1fbf1fbf1fbf1fbf1fbf1fbb0a010c001fbf1fbf1fbf1fbf1fbf08011fbb1f8f1fbf1fbf1fbf1fbf0a000c011fbf1f8f1fbf1fbf1fbf1fbf1fbf0c011fbf1f8f1fbf1fbf1fbf1fbf1fbf0c001fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 57,
  .win .black (.node 19 26 none (.line 6) (.line 3) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f97003a1fbf1fbb1f971fbf1fbf1fbf1fbb1f9700400c011fbb1f8f1f8f1f8f1f8f1f8f003f0c001fbf1fbf1fbf1fbf1fbb08001f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971f3d1f3d1f151f3d1f3d1f0d1f3d1f3d 34,
  .lost .white (.knight 6) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff100000210eff0fff0fff0fff0fff0fff057f003000200eff0fff0fff0fff0fff037d0004037d037d037d037d037d037d 23,
  .win .black (.node 12 4 (some .queen) .push (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0800008000401fbf1fbf1fbf1f3d1f3d1f3d00010c011f3d1f3d1f3d 11,
  .win .white (.node 35 7 none (.line 5) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff00200fff0fff0fff00200fff0fff00010fff0fff0fff0fff0031002900010fff0fff0fff0fff0fff003100010eff0fff0fff0fff0fff0fff0f0110000f7d0f7d0f7d0f7d0f7d0f7d 6,
  .lost .white (.line 2) [(326, (.node 23 7 none (.line 3) (.line 0) []))]
    0x037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff00200eff0eff00280fff0fff0fff0fff0001003000210eff0fff0fff0fff0fff0f0110000f7d0f7d0f7d0f7d0f7d0f7d 6,
  .win .white (.node 49 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d100003ff03ff03ff03ff03ff002900300f810fff0fff0fff0fff00290eff002803ff0fff0fff0fff00290fff0fff0eff03ff0fff0fff00280fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 56,
  .win .black (.node 37 33 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d0a001f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf0a011fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0a011f8f1f971f8f1f8f0800000100010001003f00401fbf1fbf1fbf1fbf1fbb1f951f8f1f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d 32,
  .lost .black (.line 2) []
    0x1f0d1f391f151f3d1f3d1f3d1f3d1f3d1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf08001f8e1fbf1fbf1fbf1fbf1fbf1fbf00401f9501001fbf1fbf1fbf1fbf1fbf1fbf003a1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f151f3d1f3d 39,
  .lost .black (.line 5) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1f971fbb1f8f0a011fbf1fbf1fbf1fbf1fbb1f970c0100401fbb1fbf1fbf1fbf1f3d0c0008000c011f0d1f0d1f0d1f0d 12,
  .win .white (.node 58 41 none .knight (.knight 41) [])
    0x0f7d0f7d0030003100310004003110000fff0fff0fff0fff0030003100310fff0fff0fff0fff0fff0fff0fff0f810fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .white (.node 37 13 none (.line 3) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff00200fff0fff05ff0fff0fff00280eff00010eff05ff0fff0fff0fff0eff00290001057f0eff0fff0fff0fff03ff03ff0f8103ff03ff03ff03ff03ff0e7d057d1000057d0e7d0f7d0f7d0f7d 5,
  .lost .white (.line 0) [(3128, (.node 58 49 none (.line 7) (.line 0) [])), (3699, (.node 58 49 none (.line 7) (.line 5) [])), (3688, (.node 58 49 none (.line 7) (.line 5) [])), (3698, (.node 58 49 none (.line 7) (.line 5) [])), (3691, (.node 58 49 none (.line 7) (.line 5) [])), (3684, (.node 58 49 none (.line 7) (.line 5) [])), (3677, (.node 58 49 none (.line 7) (.line 5) [])), (3670, (.node 58 49 none (.line 7) (.line 5) [])), (3663, (.node 58 49 none (.line 7) (.line 5) [])), (3696, (.node 58 49 none (.line 7) (.line 5) []))]
    0x037d037d037d037d027d00200031100003ff03ff03ff02ff01ff03ff0f8102ff0fff0fff0fff05ff06ff002902ff05ff0fff0fff05ff07ff002902ff03ff0eff0fff05ff07ff00280fff03ff03ff0fff05ff07ff0fff0fff0fff03ff03ff0fff07ff0fff0fff0fff0fff03ff03ff0fff0f7d0f7d0f7d0f7d0f7d037d037d0f7d 56,
  .lost .white (.line 0) []
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff002803ff0fff0fff0fff0fff0fff0fff0fff00290fff0fff00280fff0fff05ff0eff03ff002900290fff0fff0fff0eff057f03ff00290eff0fff0fff0fff037d037d003010000f7d0f7d0f7d0f7d 4,
  .win .black (.node 53 54 none (.line 0) (.line 7) [])
    0x00401f0d1f151f391f3d1f3d1f3d1f3d1f8f003f08001f8f1f8f1f8f1f8f1f8f1f951f8f10001fbb1fbf1fbf1fbf1fbf1fbb1f8e1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf0c001fbf0a001fbf1fbf1fbf1fbf1fbf1fbb0a011fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf0c001f8e1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f951fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f151f3d1f3d1f3d1f3d 39,
  .lost .black (.line 0) [(69, (.node 6 1 none (.line 1) (.line 0) [])), (69, (.node 6 1 none (.line 1) (.line 0) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf01001f8f1fbb1fbf1fbf1fbf1fbf1fbb1f961f8f1f971f0d0c001f3d1f0d1f0d1f0d0c000040 0,
  .win .white (.node 5 4 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0eff03ff0eff00200fff0fff0fff0eff002803ff057f0eff0fff0fff037d037d00300f0110000f7d0f7d0f7d 3,
  .win .black (.node 41 49 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f391f1500401f151f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb100008001f951fbf1fbf1fbf1fbf1fbf1fbb1f8e1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 57,
  .lost .black (.line 4) []
    0x1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f1f8f08001f8f1fbf1fbf1fbf1fbf0c001fbf0c0100401fbf1fbf1fbf1fbf1fbf1fbb0c001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 24,
  .lost .black (.line 6) [(463, (.node 22 14 none (.line 3) (.line 6) [])), (399, (.node 22 14 none (.line 3) (.line 2) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971f961fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbb1fbf1fbb1f971f971fbf1fbf1fbf1f930c001f931f931fbf1fbf1fbf1fbf1f8708001f871f8b1f8f1f8f1f8f1f8f0040000f1f851f8b1f8f1f8f1f8f1f8f1f111f0d1f111f111f3d1f3d1f3d1f3d 15,
  .win .white (.node 44 51 none (.line 6) (.line 3) [])
    0x0f7d0f7d0e7d057d1000057d00040f7d0fff03fe03ff03ff0f8103ff03ff03ff0fff0fff0eff002003ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03fe0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .win .white (.node 10 24 none (.line 6) (.line 1) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d037d0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0eff057f03ff0fff0fff0fff0fff00280fff10000f810fff0fff0fff0fff0fff0eff000100300fff0fff0fff0fff0fff00200eff0fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 25,
  .win .black (.node 49 48 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f390a0000401fbf1fbf1f8e1f8f1f8f1f8f0c00003f1fbf1fbf1fbf1fbf1fbf1fbb0c001f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .lost .black (.line 0) []
    0x1f0d1f0d1f0d0c0000401f3d1f3d1f3d1fbf1fbb1f950c011f951fbf1fbf1fbf1fbf1f971fbb08001fbb1f970a011fbf1f971fbf1fbf1fbf1fbf1fbf1f970a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .win .white (.node 54 55 none (.line 0) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f810030002903ff03ff03ff03ff03ff03ff00290eff00280fff0fff0fff0fff03ff0eff00290fff0fff0fff0fff0fff03ff0fff0fff00280fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 13 4 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff0fff0fff05ff0eff03ff0eff00300fff0fff0fff0eff002003ff057f0eff0fff0fff0f7d0f7d00300f0110000f7d0f7d0f7d 3,
  .win .white (.node 22 6 none (.line 3) (.line 0) [])
    0x0f7d037d037d037d0f7d0f7d0f7d0f7d0fff03ff03ff03ff0fff0fff0fff05ff0fff03ff03ff03ff0fff0fff05ff0fff0fff03ff03ff03ff0fff05ff0fff0fff05ff03ff03ff03ff05ff0fff0fff0fff04ff003002ff00ff00200fff0fff0fff047f0001017f007f0fff0eff0fff0fff037d0f010031003110000f7d0f7d0f7d 3,
  .lost .white (.line 6) []
    0x0f7d0f7d0f7d0f7d0f7d057d0e7d0f7d0fff0fff0fff0fff0fff0eff057f002803ff03ff03ff03ff03ff03ff002100200fff0fff0fff0fff0fff0eff100000310fff0fff0fff0fff0fff0fff0eff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 33,
  .lost .black (.line 6) []
    0x1f3d1f3d08001f0d1f0d08001f0d1f0d1fbf1fbf1fbf1fbb00400c011f951fbb1fbf1fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 51,
  .lost .black (.line 2) []
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f9701001fbf1fbb1fbf1fbf1fbf1fbf1fbb1f9701001f971f8f1f8f1f8f1f8f1f8f1f8f0c001f8f1f3d1f3d1f3d1f3d1f391f1500401f15 1,
  .win .white (.node 50 57 none (.line 6) (.line 0) [])
    0x037d037d037d037d037d037d0f0110000fff0fff0fff0fff0eff0020002905ff0fff0fff0fff0fff00280fff03ff0eff0fff0fff0fff0fff00280fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .white (.node 13 31 none (.line 4) (.line 3) [])
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0e8005ff0fff0fff0fff0fff0fff1000057f0eff0fff0fff0fff0fff0fff0f810031003100300fff0fff0fff0fff03ff00010eff0fff0fff0fff0fff0fff03ff0eff00200fff0fff0fff0fff0fff037d0f7d0f7d057d0f7d0f7d0f7d0f7d 39,
  .win .black (.node 46 47 none (.line 0) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf003f0c001fbf1fbf1fbf1fbf1fbf1fbf00400a011fbf1fbf1fbf1fbf1fbf1fbf1fbf003e0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 39,
  .win .white (.node 26 2 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff002000010eff05ff0fff0fff0fff0eff0fff0001057f0eff0f7d0f7d0f7d0f7d10000f01037d037d 3,
  .lost .white (.line 3) []
    0x0f7d0f7d10000f000f7d0f7d0f7d0f7d0fff0fff003000290fff0fff0fff0fff00040fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .win .black (.node 60 42 none (.line 7) (.line 0) [])
    0x1f0d1f0d0c000a0000401f3d1f3d1f3d1fbb1f910c000c0100011fbb1fbf1fbf1f971fbb1fbb1f8b1f93003f1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 59,
  .win .black (.node 1 10 none (.line 4) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbb1fbb1f8b1f931fbf1fbf1fbf1fbb1f93003f1f8700121f0d1f0d1f0d1f0d1f0d08000a000040 0,
  .lost .black (.line 1) []
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf0c001fbf1f8f1fbf1fbf1f971fbf1fbf0c011fbb1f8f01001f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1fbf1fbf1f3d00400c001f0d1f0d1f0d1f0d1f0d 6,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff00290fff0eff03ff0eff0fff0fff0fff0fff0029002803ff057f0fff0fff0fff0fff0fff0fff002003ff0f7d0f7d0f7d0f7d0e7d057d1000057d 1,
  .win .black (.node 36 50 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f391f1500400a001f391fbf1fbf1f8e1f8f1f8f003f1f8e1fbf1fbf1fbf1fbf1fbb00011f8f1f951fbb1fbf1fbf1fbf08001fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 58,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d0040003c1f3d1f3d1f3d1fbf1fbf1fbf0c000a011fbf1fbf1fbf1fbf01001fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .lost .white (.line 3) []
    0x0f7d0e7d0f7d0f7d0f7d0f7d0f7d0f7d10000fff00200fff0fff0fff0fff0fff0031017f02fe0fff0fff0fff0fff0fff003001ff02ff03fe0fff0fff0fff0fff03ff04ff04ff0fff0fff0fff0fff0fff03ff0eff05ff05ff0fff0fff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff037d0f7d0f7d0f7d057d057d0f7d0f7d 55,
  .win .black (.node 62 60 none (.line 1) (.line 0) [])
    0x1f0d0c000001003d00401f3d1f3d1f3d1fbf1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f9701001f8f0a001f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 59,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1fbf0a001fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb0a011f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8e0c001fbf1fbf1fbf1fbf1fbf08001fbf00401fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 24,
  .lost .white (.line 2) [(2012, (.node 39 31 none (.line 3) (.line 2) [])), (2012, (.node 39 31 none (.line 3) (.line 2) []))]
    0x037d0f7d0f7d057d057d0f7d0f7d0f7d03ff0eff05ff05ff0fff0fff0fff0fff03ff047f04ff0fff0fff0fff0fff0fff0020017f02ff03ff03ff03ff03ff03ff003101ff02ff0fff03ff03ff03ff03ff1000002904ff0fff0fff0fff0fff0fff0fff0eff002005ff0fff0fff0fff0fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 23,
  .win .black (.node 42 24 none (.line 7) (.line 3) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0800003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb000100401fbf1fbf1fbf1fbf0c000c010c01003f1fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1f3d1f3d1f3d1f3d1f151f3d1f3d1f0d 32,
  .lost .black (.line 5) []
    0x1f3d1f3d1f3d1f3d1f151f391f0d00381fbf1fbf1fbf1fbf1fbb1f970c0100401f8f1f8f1f8f1f8f1f8f1f8f08001f8f1fbf1fbf1fbf1fbf1fbb1f951f8f0a001fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 48,
  .lost .white (.knight 50) []
    0x0f7d0f7d0f7d0e7d057d0028057d100003ff03ff03ff03ff03ff000403ff03ff0fff0fff0fff0eff05ff000405ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .white (.node 49 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d0500100003ff03ff03ff03ff03ff03ff00300f810fff0fff0fff0fff0fff0eff05ff00400fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .white (.node 9 13 none (.line 0) (.line 2) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff057f00040fff0fff0fff03ff03ff0f81000100010001002003ff0e7d057d1000057d0e7d0f7d0f7d0f7d 5,
  .win .white (.node 21 5 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff00280fff0fff05ff0fff0fff05ff00040030002905ff0fff0fff0fff0eff057f0001057f0eff0fff0fff0fff037d037d0f0110000f7d0f7d0f7d0f7d 4,
  .lost .white (.line 3) [(3836, (.node 42 60 none (.line 4) (.line 0) []))]
    0x037d037d037d10000f7d0f7d0f7d0f7d0fff0eff05ff003000010eff0fff0fff0fff00040eff0fff0eff00200fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f151f391f3d1f391fbf1fbf1fbf1fbf1fbb1f970c001f971f8f1f8f1f8f1f8f1f8f1f8f0c0000401fbf1fbf1fbf1fbf0c000c010c011f951fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1f3d1f151f3d1f3d1f3d1f3d1f0d1f3d 40,
  .win .white (.node 23 14 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff002003ff057e0eff0fff0fff0fff0fff03ff0f8100310031003100300fff0fff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .win .black (.node 16 2 none (.line 5) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb08001fbf1fbf1fbf1fbb1f97004000011fbb1f3d1f3d1f3d0c000c01003d1f0d1f0d 10,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0020003100310eff05ff0fff0fff0fff0eff00291000057f0eff0fff0fff0fff0fff03fe002003ff03ff03ff03ff0f7d0e7d057d037d057d0e7d0f7d0f7d 20,
  .win .black (.node 5 14 none (.line 4) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1fbf003a1f971fbf1fbf1fbf1fbf0c0100401f971fbb1fbf1fbf1fbf1fbf0c00003f1f8f1f8e1fbf1fbf1fbf1fbf1f151f0d08001f391f3d1f3d1f3d1f3d 22,
  .win .white (.node 15 13 none (.line 1) (.line 4) [])
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff00200fff0fff0fff0eff057f03ff002900310fff0fff0fff002000010f8103ff003103ff03ff03ff0e7d057d037d10000e7d0f7d0f7d0f7d 4,
  .win .white (.node 10 24 none (.line 6) (.line 1) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d037d0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0fff0fff0fff0fff0fff0eff057f03ff0fff0fff0fff0fff00280fff10000f810fff0fff0fff0fff0fff0eff000103ff0fff0fff0fff0fff0fff00200eff03ff0f7d0f7d0f7d0f7d00280f7d0f7d037d 25,
  .win .white (.node 29 15 none (.line 5) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff002805ff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff100000010eff0fff0fff0fff0fff0fff0f81003100300fff0fff0fff0fff0fff037d057d0e7d0f7d0f7d0f7d0f7d0f7d 23,
  .lost .white (.line 2) [(196, (.node 18 4 none (.line 5) (.line 0) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff00040eff0fff0eff00200fff0fff0fff0eff057f003000010eff0fff0fff037d037d037d10000f7d0f7d0f7d0f7d 4,
  .win .black (.node 9 10 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbb1f971fbf1fbf1fbf1fbb1f970c011f971fbb1fbf1fbf0a001fbf0040003f08001f8f1f3d1f3d1f3d1f391f151f0d1f151f39 11,
  .win .white (.node 9 8 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff002800300fff0fff0fff0fff0fff0fff0fff00300f810f7d0f7d0f7d0f7d0f7d0f7d00281000 0,
  .win .black (.node 2 5 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb0a001fbf1fbf1fbf003a1f971f8f0a011fbb1fbf1fbf1fbf1f3d0040003d0001000108001f0d1f0d 6,
  .lost .white (.line 7) []
    0x10000028057d0e7d0f7d0f7d0f7d0f7d03ff002800200fff0fff0fff0fff0fff05ff03ff05fe0eff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 4) [(64, (.node 18 9 none (.line 7) (.line 2) [])), (512, (.node 18 9 none (.line 7) (.line 0) [])), (593, (.node 18 9 none (.line 7) (.line 4) []))]
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0eff002802ff017e0eff03ff03ff03ff03ff02ff002003ff017f03ff03ff03ff02ff01ff03ff000102ff0f7d0f7d0f7d057d0e7d017d027d1000 0,
  .win .black (.node 52 54 none (.line 0) (.line 7) [])
    0x00401f0d1f151f391f3d1f3d1f3d1f3d1f8f003f000108000c010c010c010c001f951f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8e1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 63,
  .win .black (.node 58 40 none (.line 7) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d08001f391f3d1fbf1fbf1fbf1fbf1fbf1fbb00010c001fbf1fbf1fbf1fbf1fbf1fbf0040003f1fbf1fbf1fbf1fbf1fbf003a1f951f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1f961fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f0d 41,
  .win .black (.node 0 1 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1fbf1f961f931f8b1f8a1f931fbf1fbf0c000c010c011f871f871f931f3d1f3d1f3d1f3d00400c01003d0c00 3,
  .lost .black (.line 3) []
    0x1f1500401f151f391f3d1f3d1f3d1f3d1f8f0c001f8f1f8e1fbf1fbf1fbf1fbf0a0001001f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .win .black (.node 62 60 none (.line 1) (.line 0) [])
    0x1f0d0c000001003d00401f3d1f3d1f3d1fbf1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f9701001f8f0a011f971fbf1fbf1f971fbf1fbf0a001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .lost .black (.line 1) [(4015, (.node 54 55 none (.line 0) (.line 3) [])), (4020, (.node 54 55 none (.line 0) (.line 3) [])), (4029, (.node 54 55 none (.line 0) (.line 3) [])), (4029, (.node 54 55 none (.line 0) (.line 3) [])), (4028, (.node 54 55 none (.line 0) (.line 3) [])), (4028, (.node 54 55 none (.line 0) (.line 3) [])), (4027, (.node 54 55 none (.line 0) (.line 3) [])), (4027, (.node 54 55 none (.line 0) (.line 3) [])), (4026, (.node 54 55 none (.line 0) (.line 3) [])), (4026, (.node 54 55 none (.line 0) (.line 3) [])), (4025, (.node 54 55 none (.line 0) (.line 3) [])), (4025, (.node 54 55 none (.line 0) (.line 3) [])), (4024, (.node 54 55 none (.line 0) (.line 3) [])), (4024, (.node 54 55 none (.line 0) (.line 3) [])), (4023, (.node 54 55 none (.line 0) (.line 3) [])), (4023, (.node 54 55 none (.line 0) (.line 3) [])), (4021, (.node 54 55 none (.line 0) (.line 3) [])), (4021, (.node 54 55 none (.line 0) (.line 3) [])), (4012, (.node 54 55 none (.line 0) (.line 3) [])), (4012, (.node 54 55 none (.line 0) (.line 3) [])), (4003, (.node 54 55 none (.line 0) (.line 3) [])), (4003, (.node 54 55 none (.line 0) (.line 3) [])), (3994, (.node 54 55 none (.line 0) (.line 3) [])), (3994, (.node 54 55 none (.line 0) (.line 3) [])), (3985, (.node 54 55 none (.line 0) (.line 3) [])), (3985, (.node 54 55 none (.line 0) (.line 3) [])), (3976, (.node 54 55 none (.line 0) (.line 3) [])), (3976, (.node 54 55 none (.line 0) (.line 3) [])), (24501, (.node 54 55 none (.line 0) (.line 3) [])), (20405, (.node 54 55 none (.line 0) (.line 3) [])), (16309, (.node 54 55 none (.line 0) (.line 3) [])), (12213, (.node 54 55 none (.line 0) (.line 3) [])), (24503, (.node 54 55 none (.line 0) (.line 3) [])), (20407, (.node 54 55 none (.line 0) (.line 3) [])), (16311, (.node 54 55 none (.line 0) (.line 3) [])), (12215, (.node 54 55 none (.line 0) (.line 3) []))]
    0x00400c001f3d1f3d1f3d1f3d1f3d1f3d003f0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0a000a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 8 11 none (.line 0) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f9701001f8e1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1f8f1f8f1f8f1f8f003f0001000108001f3d1f3d1f391f1500401f151f391f3d 3,
  .win .black (.node 19 12 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbb0a001f8f08001fbb1fbf1fbf0a001fbf0040003f1f8f1f8f1f8f1f8f1f3d1f391f151f0d1f151f391f3d1f3d 13,
  .win .white (.node 15 55 none (.line 2) (.line 5) [])
    0x037d10000e7d0f7d0f7d0f7d0f7d0f7d0f81003100300fff0fff0fff0fff0fff000105ff0eff0fff0fff0fff0fff0fff00010eff05fe0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff037d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .win .black (.node 35 32 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1f97003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f9700401f8f1f8f1f8f1f8f080000010001003f1fbf1fbf1fbf1fbf1fbf1fbb1f950c001fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 40,
  .win .black (.node 1 25 none (.line 2) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1f961fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf1fbf1fbf0800003f1f8f1fbf1fbf1fbf1fbf1fbb1f95000100401fbf1fbf1fbf1fbf1f971fbb00011fbb1f3d1f3d1f3d1f151f3d1f3d08001f3d 16,
  .lost .black (.line 7) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf0a011f8f1fbb1fbf1fbf1fbf1fbf1fbb00401f8f0a001f8f1f8f1f8f1f8f1f8f0c0108001f8f1f3d1f3d1f3d1f3d1f391f151f0d1f15 18,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbb1fbf1fbf1fbf1fbf1fbf1fbf0a000a0100401f0d1f0d1f0d1f0d1f0d1f0d1f0d0c00 8,
  .win .white (.node 18 17 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff00280eff03ff0e800fff0fff0fff0fff0eff00290031100003ff03ff03ff03ff03ff00200f8103ff0fff0fff0fff0fff0eff05ff03ff05ff0f7d0f7d0f7d0f7d057d0e7d037d0e7d 24,
  .win .black (.node 58 51 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f391f151f0d08001f391f3d1fbf1fbf1fbf0c00003f1f8f1f8f1f8f1fbf1fbf1fbb0c0100401f951fbb1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1f971fbf1fbf1fbf0c001fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 43,
  .lost .black (.line 4) []
    0x1f3d1f0d1f0d1f3d1f3d1f3d1f151f3d1fbf1f8f1f8f1fbf1fbf1f971fbf1f971fbf1f8f1f8f1fbf1f971fbf1f971fbf1fbb1f8f1f8b1f971fbf1f971fbf1fbf1f971f8b1f871fbb1f971fbf1fbf1fbf1f8b0a001f8f1f8708001fbf1fbf1fbf1f851f8f0a010a010c011f8f1f8f1f8f1f391f051f0900401f391f3d1f3d1f3d 4,
  .win .white (.node 49 52 none (.line 0) (.line 3) [])
    0x0f7d0e7d057d1000057d0e7d0f7d0f7d03ff03ff03ff0f8100010001002003ff0fff000405ff03ff05ff0eff0fff0fff0fff05ff0eff03fe0eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .lost .white (.line 3) [(2572, (.node 32 40 none (.line 2) (.line 3) [])), (2572, (.node 32 40 none (.line 2) (.line 3) []))]
    0x0f7d0f7d0f7d0f7d0f7d047d047d10000fff0fff0fff0fff0fff0020007f003103ff03ff03ff03ff03ff02ff017f003103ff03ff03ff03ff03ff00ff00ff00300fff0fff0fff0fff05ff04ff04ff03ff0fff0fff0fff05ff05ff05ff0eff03ff0fff0fff05ff0fff05ff0fff0fff03ff0f7d057d057d057d0f7d0f7d0f7d037d 56,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00280fff0fff0fff0fff0fff05ff0eff0fff000405ff0fff0fff0fff0eff057f1000057f0eff037d037d037d037d037d0020037d037d 10,
  .win .black (.node 17 1 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbb1fbf1fbf1fbf1fbf1fbb1f97000100161f3d1f3d1f3d1f0c1f0d1f0d003d0040 0,
  .lost .black (.line 2) []
    0x1f0d1f391f151f3d1f3d1f3d1f3d1f3d1f8f1f9701001fbf1fbf1fbf1fbf1fbf0c001f8f1f8e1fbf1fbf1fbf1fbf1fbf00401f951fbb1fbf1fbf1fbf1fbf1fbf1fbf003a1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 39,
  .win .white (.node 54 55 none (.line 0) (.line 2) [])
    0x037d047d047d0f7d0f7d0f7d0f7d0f7d0f81002002ff03fe0fff0fff0fff0fff003101ff02ff03ff03ff03ff03ff03ff100004ff04ff0fff0fff0fff0fff0fff0fff0eff002005ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 39,
  .win .black (.node 19 46 none (.line 4) (.line 1) [])
    0x1f391f0d1f391f151f3d1f3d1f3d1f3d1f971f8f1f9701001fbf1fbf1fbf1fbf0040003f1f8e1fbf1fbf1fbf1fbf1fbf1f951f8f00011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb00011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf08001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d 47,
  .lost .black (.line 0) [(512, (.node 2 1 none (.line 1) (.line 5) [])), (72, (.node 2 1 none (.line 1) (.line 0) [])), (72, (.node 2 1 none (.line 1) (.line 0) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1f971fbb1fbb1f8b1f931fbf1fbf1fbf1fbb1f930a001f871fbb1f0d1f0d1f0d1f0d1f0d080000010040 0,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d100000310030037d0fff0fff0fff0eff04ff01ff01ff04ff0fff0fff0fff05ff002802ff02ff04ff0fff0fff05ff0fff0fff000403ff0fff0fff05ff0fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 59,
  .win .black (.node 58 59 none (.line 0) (.line 1) [])
    0x1f3d1f3d00400c01003d0c001f0d1f0d1fbf1fbb1f911f851f851f911fbb1fbf1fbf1f9710001f8b1f8b1f931f971fbf1f971fbf1fbf1f8f1f8f1fbf1f971f971fbf1fbf1fbf1f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f0d1f3d1f3d1f3d 61,
  .lost .white (.line 1) []
    0x0f7d0f7d1000003100300f7d0f7d0f7d00300fff0f8000290fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 61,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff00290eff03ff0eff0fff0fff0fff0fff0eff002903ff05000f7d0f7d0f7d0f7d037c037d00301000 0,
  .win .black (.node 15 6 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8e1fbb0a001fbf1fbf1fbf1fbf08001f8f0a011fbb1fbf1fbf1fbf1fbf1f0d003d00401f3d0a001f3d1f3d1f3d 5,
  .win .white (.node 62 63 none (.line 0) (.line 2) [])
    0x0f01003000300f7d0f7d0f7d0f7d0f7d100005800eff0fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .white (.node 48 49 none (.line 0) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d057d0fff0fff00040fff0fff10000f8100200fff0fff0fff0fff0eff05ff003005ff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 50,
  .lost .white (.knight 50) []
    0x0f7d0f7d0f7d0e7d057d00200f7d100003ff03ff03ff03ff03ff000403ff03800fff0fff0fff0eff05ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 56,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f0c001fbf1fbf1fbf1fbf1fbb1f971f8f00801f0d1f0d1f0d1f0d1f0d1f0d0c000040 0,
  .win .black (.node 31 7 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf000108001fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbb1fbf1fbf1fbf1fbf1fbf003d00401f3d1f3d1f3d1f3d1f3d1f3d 6,
  .win .black (.node 49 40 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d0a001f391f0d1fbf1fbf1fbf1fbf1fbf1fbb08001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf0c000c011fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d 32,
  .lost .black (.line 3) []
    0x1f1500401f151f391f3d1f3d1f3d1f3d1f8f0c001f8f1f8f1f8f1f8f1f8f1f8f1f9501001f951fbb1fbf1fbf1fbf1fbf01001fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .win .white (.node 32 56 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d00040f7d0f7d10000f010fff0fff0fff0fff0fff0eff002900010fff0fff0fff0fff0fff00280eff00010fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 57,
  .win .white (.node 54 14 none (.line 3) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff00200fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff05fe0fff0fff0fff0eff00010eff05ff0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff10000f8100300fff0fff0fff0fff0fff057d037d057d0e7d0f7d0f7d0f7d0f7d 15,
  .win .white (.node 34 2 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff00300fff0fff0fff0fff05ff0fff0fff00010fff0fff0fff0fff0fff05ff0eff00010eff00200fff0fff0fff0eff057f000100290eff0f7d0f7d0f7d0f7d037c0f0110000f7d 1,
  .lost .white (.line 1) [(4003, (.node 60 62 none (.line 0) (.line 1) [])), (4003, (.node 60 62 none (.line 0) (.line 1) []))]
    0x1000003100010030037d037d037d037d04ff003101ff00ff04ff0eff0fff0fff04ff002002ff00ff04ff05ff0fff0fff0fff0fff03ff03ff0fff05ff05ff0fff0fff0fff03ff03ff0fff05ff05ff05ff0fff0fff03ff03ff0fff0fff05ff05ff0fff0fff03ff03ff0fff0fff0fff05ff0f7d0f7d037d037d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 3) []
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d00300031002100300fff0fff0fff0fff03fe05ff0eff00280fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .black (.node 19 5 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1f971fbf1fbf1f971fbb0c011fbb08001fbf1fbf1fbf003a1f970c0100011fbb1fbf1fbf1fbf1f3d0040003d1f0d1f0d1f0d1f0d1f0d 6,
  .win .black (.node 26 25 none (.line 1) (.line 4) [])
    0x1f3d1f3d1f151f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f971fbf1fbf1fbf0c000c010800003f1f8f1fbf1fbf1fbf1fbf1fbb1f950c0100401fbf1fbf1fbf1fbf1f971fbb1f8f003a1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d 16,
  .lost .black (.line 1) [(967, (.node 6 7 none (.line 0) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf0a001fbf1fbf1fbf1fbf0c011fbf0a011fbf1fbf1fbf1fbf1fbf0c010a011fbf1fbf1fbf1fbf1fbf1fbf08011fbb1fbf1fbf1fbf1fbf1fbf00400c001f0d1f0d1f0d1f0d1f0d1f0d 7,
  .lost .black (.line 2) []
    0x1f0d1f391f151f3d1f3d1f3d1f3d1f3d1f8f1f9701001fbf1fbf1fbf1fbf1fbf0c001f8e1fbf1fbf1fbf1fbf1fbf1fbf00401f951fbb1fbf1fbf1fbf1fbf1fbf1fbf003a1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 39,
  .win .white (.node 19 1 none (.line 7) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff00280fff0fff03ff0fff0fff0fff0fff0fff00200eff03ff0eff0fff0fff0fff0fff0eff0001002110000f7d0f7d0f7d0f7d0f7d00280f01037d 8,
  .win .white (.node 27 48 none (.line 6) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d047d037d0fff0fff0fff0fff0fff0eff00300f810fff0fff0fff0fff03fe02ff000100310fff0fff0fff0fff0fff0001003110000fff0fff0fff0fff002005ff0eff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0f7d057d057d0f7d0f7d0f7d0f7d0f7d 32,
  .win .black (.node 38 14 none (.line 3) (.line 2) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f151fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf08001fbf1fbf1f971fbf1fbf1fbf010000011fbb1f971fbf1fbf1fbf1fbf1f9700011f971fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8e1fbf1fbf1fbf1f1500401f151f391f3d1f3d1f3d1f3d 6,
  .win .black (.node 19 46 none (.line 4) (.line 1) [])
    0x1f391f0d1f391f151f3d1f3d1f3d1f3d1f971f8f1f971fbb1fbf1fbf1fbf1fbf0040003f1f8e1fbf1fbf1fbf1fbf1fbf1f951f8f00011fbb1fbf1fbf1fbf1fbf01001f8f1fbb00011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf08001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f151f3d 47,
  .win .white (.node 61 46 none .knight (.knight 46) [])
    0x10000031000400310031003100300f7d0f800f800fff0fff0fff0fff0fff0fff0fff0f810fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .white (.line 1) [(3616, (.node 8 56 none (.line 2) (.line 1) [])), (3616, (.node 8 56 none (.line 2) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d100000300fff0fff0fff0fff0fff0eff002903ff0fff0fff0fff0fff0fff00200eff03ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00300f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 57,
  .win .white (.node 28 55 none (.line 4) (.line 3) [])
    0x1000057d0e7d0f7d0f7d0f7d0f7d0f7d0f8103ff03fe0fff0fff0fff0fff0fff004000010eff0fff0fff0fff0fff0fff0fff0eff00010fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 63,
  .win .white (.node 49 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d10000fff0fff0fff0fff0fff000200300f810fff0fff0fff0fff0fff0eff002803ff0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 2) []
    0x037d0f7d0f7d0f7d057d0f7d0f7d0f7d03ff0fff0fff05ff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff057f0eff0fff0fff0fff0fff0fff002003ff03ff03ff03ff03ff03ff03ff100000280eff0fff0fff0fff0fff0fff0fff0eff003100300fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 23,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf0a001fbf1fbf1fbf1fbf003e0a010a011fbf1fbf1f3d1f3d1f3d1f3d00400c001f3d1f3d 3,
  .win .black (.node 4 13 none (.line 4) (.line 6) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb0c001fbb1f971fbf1fbf1fbf1fbb1f970c011f971fbb1fbf1fbf1fbf1f8f0c01003f1f8f1f8f1f8f1f8f1f8f003800401f0d08001f391f3d1f3d1f3d 6,
  .win .black (.node 42 56 none (.line 6) (.line 2) [])
    0x1f0d1f0d1f0d1f0d1f0d1f0d1f0d003d1fbf1fbf1fbf1fbf1fbf1fbb000100401fbf1fbf1fbf1fbf1fbf08001fbb1fbf1fbf1fbf1fbf1fbf0a001fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .black (.node 16 8 none (.line 3) (.line 6) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbf1fbf1fbf1fbf1fbf1fbb1f9708001fbf1fbf1fbf1fbf1fbf1f8e0c01003f1f3d1f3d1f3d1f3d1f3d003800401f0d 1,
  .lost .black (.line 7) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf10001fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb00401f8f1f3d1f3d1f3d1f3d1f3d0c000c010800 9,
  .win .white (.node 56 60 none (.line 0) (.line 1) [])
    0x1000003100310f01000100010001003004ff0031003000ff04ff0eff0fff0fff04ff02ff0eff02ff04ff05ff0fff0fff0fff03ff0fff03ff0fff05ff05ff0fff0fff03ff0fff03ff0fff0fff05ff05ff0fff03ff0fff03ff0fff0fff0fff05ff0fff03ff0fff03ff0fff0fff0fff0fff0f7d037d0f7d037d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 21 5 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff05ff000400300eff05ff0fff0fff0fff0eff057f0001057f0e800fff0fff0fff037d037d0f0110000f7d0f7d0f7d0f7d 4,
  .lost .white (.line 4) []
    0x0f7d0f7d0f7d0f7d0e7d057d037d057d0fff0fff0fff0fff0fff0030002003ff0fff0fff0fff0fff0eff05ff003110000fff0fff0fff0fff05ff0eff03ff0e800fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05fe0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 40,
  .win .black (.node 41 48 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d0c001f3d00401fbf1fbf1fbf1fbf1fbf1fbf0c00003f1fbf1fbf1fbf1fbf1fbf1fbb08001f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 5 4 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff00200fff0fff0fff0eff002803ff057f0eff0fff0fff037d037d00300f0110000f7d0f7d0f7d 3,
  .lost .white (.line 6) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff05ff0fff0fff05ff0eff00300eff05ff0fff0fff0fff0eff057f0031057f0eff0fff03ff03ff03ff0031002003ff03ff03ff0f7d0f7d0e001000037d057d0e7d0f7d 4,
  .win .black (.node 21 13 none (.line 3) (.line 6) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f9708001f971fbb1fbf1fbf1fbf1f8f0c01003f1f8f1f8f1f8f1f8f1f8f003800401f0d0a001f391f3d1f3d1f3d 6,
  .win .white (.node 52 60 none (.line 2) (.line 0) [])
    0x037d037d037d0f0110000f7d0f7d0f7d0fff0eff05ff003000280eff0fff0fff0fff05ff0eff03fe00200fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .win .white (.node 24 42 none (.line 4) (.line 1) [])
    0x0f7d0f7d0f7d057d0e7d037d0e7d057d0fff0fff0fff0e80057f03ff057f0eff0fff0fff0fff0fff10000f8103ff03ff0fff0fff0fff0eff0031003000010eff0fff0fff0fff05ff0eff0fff0eff00200fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 43,
  .win .black (.node 49 40 none (.line 7) (.line 2) [])
    0x1f3d1f3d1f3d1f3d1f3d1f151f391f0d1fbf1fbf1fbf1fbf1fbf1fbb08001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf01001f9500401fbf1fbf1fbf1fbf1fbf0c001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 32,
  .lost .black (.knight 13) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb1f970a001f971fbb1fbf1fbf1fbf1fbf0c0001001f8e1fbf1fbf1fbf1fbf00401f151f0d1f151f391f3d1f3d1f3d 7,
  .lost .black (.line 1) [(967, (.node 6 7 none (.line 0) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf0a001fbf1fbf1fbf1fbf1fbf0c010a011fbf1fbf1fbf1fbf1fbf1fbf08011fbb1fbf1fbf1fbf1fbf1fbf00400c001f0d1f0d1f0d1f0d1f0d1f0d 7,
  .win .white (.node 46 6 none (.line 3) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0eff00010eff05fe0fff0fff0fff0fff00280001057f0eff0fff0fff0fff0fff10000f01037d037d037d037d037d037d 7,
  .win .white (.node 13 4 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff00300fff0fff0fff0eff002003ff057f0eff0fff0fff0f7d0f7d00300f0110000f7d0f7d0f7d 3,
  .lost .white (.line 1) [(204, (.node 2 3 none (.line 0) (.line 1) [])), (204, (.node 2 3 none (.line 0) (.line 1) [])), (20684, (.node 2 3 none (.line 0) (.line 1) [])), (16588, (.node 2 3 none (.line 0) (.line 1) [])), (12492, (.node 2 3 none (.line 0) (.line 1) [])), (8396, (.node 2 3 none (.line 0) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff03fe0fff0fff0fff0fff05ff0fff03ff03ff0fff05ff0fff0fff002004ff02ff02ff04ff05ff0fff0fff0eff0eff017f017f047f0eff0f7d0f7d0f7d100000310020037d037d 4,
  .win .black (.node 41 50 none (.line 4) (.line 1) [])
    0x1f3d1f3d1f3d1f391f151f0d1f151f391fbf1fbf0a001fbf0040003f1f8f1f8f1fbf1fbf1fbf1fbb1f951f8f08001fbb1fbf1fbf1fbf1f971fbb1f8f1fbb0a001fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d 51,
  .win .black (.node 5 4 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1f971fbb1f8f1fbb0a011fbf1fbf1fbf1fbb1f971f8f0a011fbb1fbf1fbf1f0d1f0d0c00003d00401f3d1f3d0100 3,
  .lost .black (.line 0) [(3708, (.node 50 57 none (.line 6) (.line 0) [])), (3708, (.node 50 57 none (.line 6) (.line 0) []))]
    0x1f0d1f0d1f0d1f3d1f0d1f0d0c0000401fbf1fbf1fbf1fbf1fbb08000c011f951fbf1fbf1fbf1fbf1f971fbb0c011fbb1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .lost .white (.line 3) []
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff00300fff0031100003ff03ff03ff03ff03ff03ff003100300f7d0f7d0f7d0f7d0f7d0e7d0020037d 16,
  .win .black (.node 44 62 none (.line 4) (.line 1) [])
    0x0040003d1f0d1f0d1f0d1f0d1f0d1f0d1f951fbf00011fbb1fbf1fbf1fbf1fbf1fbb1fbf0a0108001fbf1fbf1fbf1fbf1fbf1fbf1fbf0a000a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .black (.node 31 7 none (.line 3) (.line 0) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf0c000a001fbf1fbf1fbf1fbf00011fbb08011fbf1fbf1fbf1fbf1fbf00010a011fbb1fbf1fbf1fbf1fbf1fbf003d00401f3d1f3d1f3d1f3d1f3d1f3d 6,
  .win .black (.node 53 44 none (.line 7) (.line 2) [])
    0x1f3d1f151f391f0d1f391f151f3d1f3d1fbf1fbb08001f8f1f971fbb1fbf1fbf1f8f1f8f1f8f003f1f8f1f8f1f8f1f8f1fbf1fbb1f9500400a001fbb1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1f971fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 36,
  .win .black (.node 33 32 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb001600401f8f1f8f1f8f1f8f1f8f1f8f0c00003f1fbf1fbf1fbf1fbf1fbf1fbb1f950c001fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 40,
  .lost .white (.line 2) [(391, (.node 23 7 none (.line 3) (.line 0) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff00290fff0fff0fff00280fff0fff00290fff0fff0fff0fff0030002900290fff0fff0fff0fff0fff000100290eff0fff0fff0fff0fff0fff10000f7d0f7d0f7d0f7d0f7d0f7d0f7d 7,
  .lost .white (.line 6) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff003100280fff0fff0fff0fff0fff0fff10000fff00400fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 15,
  .win .black (.node 33 32 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d0a001f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf0a011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb080100401f8f1f8f1f8f1f8f1f8f1f8f0c00003f1fbf1fbf1fbf1fbf1fbf1fbb0c011f8f1fbf1fbf1fbf1fbf1fbf1f970c001f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1f3d1f3d1f3d1f151f3d1f3d1f3d1f0d 40,
  .lost .black (.line 6) [(463, (.node 22 23 none (.line 0) (.line 2) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f8a1fbb1fbb1f971fbf1fbf1fbf1fbf1f870c001f931fbb1fbf1fbf1fbf1fbf000f08001f8b1f8f1f8f1f8f1f8f1f8f00400c011f811f8b1f8f1f8f1f8f1f8f1f391f011f111f151f3d1f3d1f3d1f3d 15,
  .lost .black (.line 7) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c001fbb1f971fbf1fbf1fbf1fbb00400c011f971fbb1f3d01001f0d1f0d0c0108001f0d1f0d 11,
  .win .white (.node 45 54 none (.line 4) (.line 1) [])
    0x057d037d00400e7d0f7d0f7d0f7d0f7d10000f8103ff03ff03ff03ff03ff03ff05ff03ff00200eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03fe0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 55,
  .win .white (.node 62 46 none (.line 3) (.line 4) [])
    0x0e7d00200e7d057d0f7d0f7d0f7d0f7d057f0001057f0eff0fff0fff0fff0fff03ff0f81003103ff03ff03ff03ff03ff05ff003110000eff0fff0fff0fff0fff0eff003100290fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 37,
  .lost .white (.line 2) []
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff057f03fe0fff0fff0fff03fe03ff03ff03ff00300fff0fff0fff0fff0fff0eff002910000f7d0f7d0f7d0f7d0f7d00280e000f7d 8,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d10000030037d037d0fff00300031003105ff03ff00280eff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03fe0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 59,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d00300f7d05ff0fff0fff0fff0fff0fff00310fff0fff05ff0fff0fff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00310fff0fff0fff0fff05ff0fff0fff00310fff0fff0fff0fff0fff05ff0eff00310eff0fff0fff0fff0fff0eff057f0031057f0f7d0f7d0f7d0f7d0f7d037c00201000 0,
  .win .black (.node 46 62 none (.line 2) (.line 0) [])
    0x1f0d003d00401f3d1f3d1f3d1f3d1f3d0a0000011f95003a1fbf1fbf1fbf1fbf1fbb08001fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f961fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 13 12 none (.line 1) (.line 4) [])
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1fbf1fbf0c000800003f0c011f8f1f8f1f8f1f3d1f391f151f0d004000381f3d1f3d 3,
  .win .white (.node 25 24 none (.line 1) (.line 2) [])
    0x0f7d057d057d0f7d0f7d0f7d0f7d037d0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0eff03ff0fff0fff0fff0fff05ff04ff003003ff03ff03ff03ff03ff03ff00ff00300f8103ff03ff03ff03ff03ff02ff0031003103ff03ff03ff03ff03ff00ff003100310f7d0f7d0f7d0f7d057d047d047d1000 0,
  .lost .white (.line 3) [(3704, (.node 48 56 none (.line 2) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d10000fff0fff0fff0fff0fff0eff002900300fff0fff0fff0fff0fff0029000203ff0fff0fff0fff0fff00290fff0fff03ff0fff0fff0fff00280fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 56,
  .win .black (.node 30 23 none (.line 5) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf0a011fbf1fbf1fbf1fbf1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8f08001fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f00401f951fbb1fbf1fbf1fbf1fbf1fbf1f3d00381f151f3d1f3d1f3d1f3d1f3d 15,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f9700401f971f3d1f3d1f3d1f0c1f0d1f0d08000c00 9,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf0c001fbf1f8f1fbf1fbf1fbf1f970a000c011fbf1f8f1fbf1fbf1f971fbf1fbf08011fbb1f8f1fbb1f971fbf1fbf1fbf1fbb0a011f8f1f971fbb1fbf1fbf1f3d1f3d00400c001f0d1f0d1f0d1f0d 5,
  .win .white (.node 22 6 none (.line 3) (.line 1) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff05ff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff00280fff05ff0fff0fff0fff03ff00290fff05ff0fff0fff0fff0eff00300eff05ff0fff0fff0fff0fff057f0001057f0eff0fff0fff0fff0fff10000f01003100300f7d0f7d0f7d0f7d 7,
  .win .white (.node 50 59 none (.line 4) (.line 1) [])
    0x0f7d0f7d0f7d10000f01037d037d037d0fff0fff0e80002903fe00200eff0fff0fff0fff00290eff0fff0eff05ff0fff0fff00280fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 60,
  .win .black (.node 49 57 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d00400c01003d1f0d1fbf1fbf1fbf0c001f911f850c001f911fbf1fbf1fbf1f970a001f8b1f8b1f931fbf1fbf1f971fbf1fbf1f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1f8f1f8f1fbf1f971fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f0d1f0d1f3d 59,
  .win .black (.node 31 23 none (.line 3) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f151f151f3d1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f0c001f971f971fbf1fbf1fbf1fbf0c000c011f931fbf1fbf1fbf1fbf1fbf003f0c011f8b1f8f1f8f1f8f1f8f1f8f0c010c011f8b1f8f1f8e1fbf1fbf1fbf00401f111f111f3d1f3d1f3d1f3d1f3d 7,
  .win .white (.node 45 54 none (.line 4) (.line 6) [])
    0x057d037d057d0e7d0f7d0f7d0f7d0f7d03800f8103ff03ff03ff03ff03ff03ff1000003100280eff0fff0fff0fff0fff0eff00310eff05ff0fff0fff0fff0fff0fff00200fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 47,
  .win .black (.node 17 16 none (.line 1) (.line 3) [])
    0x1f3d1f3d0a001f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a01003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb0a0100401fbf1fbf1fbf1fbf1fbf1f8e0c00003f1fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1f3d1f3d1f3d1f3d1f3d1f151f391f0d 24,
  .win .white (.node 59 42 none .knight (.knight 42) [])
    0x0f7d0f7d0f7d00300004003110000f7d0fff003000310031003100310fff0fff0fff0fff0fff0fff0fff0f810fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 57,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff00280fff0fff0fff0fff0fff0fff00290fff0fff05ff0fff0fff0fff002903ff0eff05ff0fff0fff0fff0eff002803ff057f0eff0fff0f7d0f7d0f7d10000020037d037d037d 4,
  .win .black (.node 40 50 none .knight (.knight 50) [])
    0x1f3d1f3d1f3d1f3d1f3d10001f3d00401fbf1fbf1fbf1fbf1fbf003f1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .white (.node 9 1 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff002800300fff0fff0fff0fff0fff05ff0eff00210eff0fff0fff0fff0fff0eff057f0030057f0f7d0f7d0f7d0f7d037c037d0f011000 0,
  .win .black (.node 54 62 none (.line 2) (.line 0) [])
    0x1f0d003d00401f3d1f3d1f3d1f3d1f3d1f950c000a011fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb0a001fbf1fbf1fbf1fbf1fbf1f8f01001fbf1fbf1fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 56 57 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d0040003d08001fbf1fbf1fbf1fbf003a1f941f8f1f951fbf1fbf1fbf1fbf1fbf01001f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 58,
  .win .black (.node 1 49 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f391f150c001f151f8f1f8f1f8f1f8f1f8f1f8f003f00401fbf1fbf1fbf1fbf1fbb1f9500011f951fbf1fbf1fbf1fbf1f971fbb00011fbb1fbf1fbf1fbf1f971fbf1fbf00011fbf1fbf1fbf1f971fbf1fbf1fbf00011fbf1fbf1f971fbf1fbf1fbf1fbf00011fbf1f151f3d1f3d1f3d1f3d1f3d08001f3d 48,
  .lost .black (.line 1) []
    0x1f3d1f3d1f151f3d1f3d1f3d1f3d1f0d1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f9701001f8f1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1fbf1fbf1fbf1fbf0a001fbf004008001fbf1fbf1fbf1fbf1fbf1fbb1f951f8f1f3d1f3d1f3d1f3d1f3d1f151f391f0d 17,
  .win .white (.node 23 14 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff002003ff057e0eff0fff0fff0fff0fff03ff0f8100310031003100300fff0fff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .win .black (.node 44 51 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f391f1500401f151f391f3d1f8f1f8f1f8f1f8f003f1f8f1f8f1f8f1fbf1fbf1fbb08000c011f951fbb1fbf1fbf1fbf1f971fbb0c011fbb1f971fbf1fbf1f961fbf1fbf0c011fbf1fbf1f971fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .win .white (.node 25 41 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d0f7d057d0e7d037d0e7d0fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff0eff0040000105ff0fff0fff0fff0fff0fff0eff00200eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 40,
  .win .black (.node 15 29 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf003a003f1f971fbf1fbf1fbf1fbf004000011f931fbf1fbf1fbf1fbf1fbf0a001f871f8b1f8f1f8f1f8f1f8f1f8f08001f051f091f0d1f0d1f0d1f0d1f0d 23,
  .lost .white (.line 1) []
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff00280fff0fff0fff0fff057f03ff00290eff0fff0fff0fff0fff1000002003ff03ff03ff03ff03ff03ff05ff0fff05ff0eff0fff0fff0fff0fff0eff0fff002805ff0fff0fff0fff0fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 31,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff00300fff05ff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff00311000057f0eff0fff0fff0fff0fff0030002003ff03ff03ff03ff03ff03ff057d037d057d0e7d0f7d0f7d0f7d0f7d 22,
  .win .black (.node 13 6 none (.line 5) (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf00400a0008001fbb1fbf1fbf1fbf1fbf1f0d003d0c0108001f3d1f3d1f3d1f3d 15,
  .win .black (.node 1 10 none (.line 4) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb0c010c001f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f3d1f3d1f3d00381f151f0d08001f39 11,
  .win .black (.node 11 3 none (.line 3) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1f8e1fbf1fbf1fbf1fbf1f971f921f8b1f8b08001fbf1fbf1fbf1fbb1f930c001f871fbf1fbb1f0d1f0d1f0d1f0d003d0c0100401f3d 1,
  .lost .black (.line 3) [(1530, (.node 15 23 none (.line 2) (.line 3) [])), (1530, (.node 15 23 none (.line 2) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf003a1f971f971fbf1fbf1fbf1fbf00401f931f931fbf1fbf1fbf1fbf1fbf0c010c011f8b1f8f1f8f1f8f1f8f1f8f0c0008001fbb1fbf1fbf1fbf1fbf1fbf1f0d1f111f391f3d1f3d1f3d1f3d1f3d 31,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a010a001fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1f3d1f3d1f3d1f3d0c000c010c010040 0,
  .win .white (.node 35 50 none .knight (.knight 50) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f0010000fff0fff0fff0fff0fff0f8100290f800fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .white (.node 2 11 none (.line 4) (.line 1) [])
    0x0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff00300eff03ff0eff05ff0fff0fff0fff0eff057f03ff057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff0f7d0f7d0e7d0031003000200e7d0f7d 12,
  .win .black (.node 36 63 none (.line 4) (.line 0) [])
    0x003d00401f3d1f3d1f3d1f3d1f3d1f3d1f8f00011fbb1fbf1fbf1fbf1fbf1fbf1f8f0a0000011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf08001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .black (.node 51 44 none (.line 5) (.line 1) [])
    0x1f3d1f151f391f3d1f391f151f3d1f3d1fbf1fbb0c010c0008001fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8f1f8f1fbf003a1f951f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 45,
  .win .black (.node 38 39 none (.line 0) (.line 2) [])
    0x1f0d1f3d1f3d1f151f3d1f3d1f3d1f3d1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f9701001fbf1fbf1fbf1fbf1fbf003f0c001f8f1f8f1f8f1f8f1f8f1f8f00401f951fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1f971fbf1fbf1fbf1fbf1f3d0c001f3d1f3d1f151f3d1f3d1f3d 31,
  .win .black (.node 28 29 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f151f3d1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1fbf1fbf0c010040003f08001f8f1f8f1f8f1f8f0c010a011f8f1f951fbb1fbf1fbf1fbf08001fbb1f8f1fbb1f971fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f151f3d1f3d 30,
  .lost .black (.line 6) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003e0a001fbf1fbf1fbf1fbf1fbf1f3d00400c010c010c001f3d1f3d1f3d 6,
  .lost .black (.line 6) []
    0x1f0d08001f0c1f3d1f3d1f3d1f3d1f3d00401f8e0a011fbb1fbf1fbf1fbf1fbf1fbb0c010c0108001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .lost .black (.line 2) [(3574, (.node 63 55 none (.line 3) (.line 2) []))]
    0x0c001f011f011f0d1f0d1f0d1f0d1f0d0c011f951f8b1f8f1f8f1f8f1f8f1f8f0c011f811f831f8f1f8f1f8f1f8f1f8f00400c011f931f971fbf1fbf1fbf1fbf1fbf0c011f971f971f971fbf1fbf1fbf1fbf0c001fbf1f971f971f971fbf1fbf1fbf1fbf1fbf1fbf1f971f971f971fbf1f3d1f3d1f3d1f3d1f3d1f151f151f15 39,
  .win .white (.node 51 41 none .knight (.knight 41) [])
    0x0f7d0f7d0f7d0f7d057d00280f7d10000fff0fff0fff0fff0004057f0030057f03ff03ff03ff03ff03ff03ff0f8103ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0f7d057d0f7d0f7d0f7d0f7d037d0f7d 56,
  .win .black (.node 0 1 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1f961f971fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971f931f8b1f8a1f931fbf1fbf0c000c010c011f871f871f931f3d1f3d1f3d1f3d00400c01003d0c00 3,
  .lost .white (.line 3) []
    0x0f7d0e7d00280f7d0f7d0f7d0f7d0f7d1000002900280fff0fff0fff0fff0fff003003ff03ff03ff03ff03ff03fe0fff03ff05ff0eff0fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff037d0f7d0f7d0f7d0f7d057d0f7d0f7d 55,
  .lost .white (.line 2) []
    0x0030017d027c0f7d0f7d0f7d0f7d0f7d003101ff02ff03ff03ff03ff03ff03ff1000003104ff0fff0fff0fff0fff0fff0fff003105ff05ff0fff0fff0fff0fff0fff00310fff05ff05ff0fff0fff0fff0fff00310fff0fff05ff05ff0fff0fff0fff00300fff0fff0fff05ff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d057d 47,
  .lost .white (.line 3) []
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff00280fff0fff0fff0fff0fff0028047f100003ff03ff03ff03ff03ff02ff017f003103ff03ff03ff03ff03ff02ff01ff00300f7d0f7d0f7d0f7d0f7d047d047d037d 24,
  .win .black (.node 42 40 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f1500381f3d1fbf1fbf1fbf1fbf1fbf1fbb1f9700401f8f1f8f1f8f1f8f1f8f08000001003f1fbf1fbf1fbf1fbf1fbf1fbb1f950c011fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d 48,
  .win .black (.node 43 34 none (.line 7) (.line 0) [])
    0x1f3d1f3d1f151f3d1f3d1f0d1f3d1f3d1fbf1fbf1fbf1f971fbb1f8f1fbb08001fbf1fbf1fbf1fbb08001f8f0a010c011f8f1f8f1f8f1f8f1f8f003f00400c011fbf1fbf1fbf1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1f3d1f151f3d1f3d1f3d1f0d1f3d1f3d 33,
  .win .black (.node 6 13 none (.line 6) (.line 0) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f0a001f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1fbf1fbf1fbf1f8f1f8f003f00401fbf1fbf1fbf1fbf1f3908000c000c011f391f3d1f3d1f3d 12,
  .win .white (.node 43 59 none (.line 2) (.line 0) [])
    0x037d037d037d037d0f0110000f7d0f7d0fff0fff0eff05ff000105ff003100300fff0fff05ff0eff00300eff05ff0fff0fff05ff0fff0fff00310fff0fff05ff05ff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .lost .white (.knight 13) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff003100300fff0fff0fff0fff0fff0fff003100310fff0fff0fff0fff0fff0fff0031003100040fff0fff0fff0fff0fff10000f7d0f7d0f7d0f7d0f7d0f7d0f7d 7,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0e7d057d037d057d0fff0fff0fff0fff0fff0004003010000fff0fff0fff0fff0eff002903ff05ff0fff0fff0fff0fff00280eff03ff0eff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .lost .white (.line 4) [(64, (.node 18 9 none (.line 7) (.line 2) [])), (512, (.node 18 9 none (.line 7) (.line 0) [])), (593, (.node 18 9 none (.line 7) (.line 4) []))]
    0x0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff02fe05ff0fff0fff0fff0eff002802ff017f0eff03ff03ff03ff03ff02ff002003ff017f03ff03ff03ff02ff01ff03ff000102ff0f7d0f7d0f7d057d0e7d017d027d1000 0,
  .win .black (.node 30 54 none (.line 2) (.line 7) [])
    0x00401f0d1f1501001f3d1f3d1f3d1f3d1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f9500011f951fbb1fbf1fbf1fbf1fbf1fbb00011fbb1f971fbf1fbf1fbf1fbf1fbf08001fbf1fbf1f971fbf1fbf1fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 63,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff0002002810000fff0fff0fff0fff0fff03fe03ff00200f7d0f7d0f7d0f7d0f7d0e7d057d037d 16,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf003a1f971f8f1f971fbb1fbf1fbf1f3d1f3d0040080010001f3d1f3d1f3d 5,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d00040fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff1000057f0eff0fff0fff0fff0fff0fff002003ff03ff03ff03ff03ff03ff03ff03ff00280eff0fff0fff0fff0fff0fff037d0e7d0f7d0f7d0f7d0f7d0f7d0f7d 31,
  .win .white (.node 51 60 none (.line 4) (.line 1) [])
    0x0f7d0f7d10000f01037d037d037d037d0fff0eff002903ff00200eff0fff0fff0fff0028002803ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d 61,
  .win .white (.node 47 38 none (.line 7) (.line 2) [])
    0x0f7d037d0f7d0f7d057d0f7d0f7d0f7d0eff03ff0eff05ff0fff0fff0fff0fff002003ff057f0eff0fff0fff0fff0fff03ff0f8100300fff0fff0fff0fff0fff05ff100000310eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff00300fff0fff0fff05ff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d 30,
  .win .black (.node 45 9 none (.line 7) (.line 3) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00011fbb1fbf003a1fbf1fbf1fbf1fbf1fbb000100401f971fbf1fbf1fbf1fbf1fbf0c00003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d1f15 17,
  .lost .black (.line 1) [(1503, (.node 30 31 none (.line 0) (.line 2) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003e1fbf0a001fbf1fbf1fbf1fbf1fbf00400c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 31,
  .win .white (.node 27 0 none (.line 7) (.line 1) [])
    0x057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff00300fff0fff0fff0fff0fff00010eff00310fff0fff0fff0fff0fff0e80000100310f7d0f7d0f7d0f7d0f7d0f7d10000f01 1,
  .win .black (.node 53 61 none (.line 2) (.line 0) [])
    0x1f0d1f0d003d00401f3d1f3d01001f3d1fbb1f950c001f951fbb1fbf1fbf1fbf1f9701001f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 60,
  .lost .black (.line 2) [(2585, (.node 48 40 none (.line 3) (.line 2) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f111f111f0d1f8f1f8f1f8f1f8f1f8f1f8b1f870c001fbf1fbf1fbf1fbf0c000c010c000c011fbf1fbf1fbf1fbf1fbf1fbb0c0100401fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d 32,
  .win .white (.node 42 50 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0e7d00310030057d0e7d0fff0fff0fff0fff10000f8103ff03ff0fff0fff0fff0eff00310030003100300fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 51,
  .win .white (.node 34 16 none (.line 7) (.line 3) [])
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff003000200eff0fff0fff0fff0fff0fff0fff0eff0001100003ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff002803ff0f7d0f7d0f7d0f7d0f7d0f7d0e7d037d 24,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f151f3d1f3d1f3d1f0d1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f0c001fbf1fbf1fbf1fbf01001fbb0a0100401fbf1fbf1fbf1fbf1fbf0a011fbb1fbf1f3d1f3d1f3d1f3d0a001f3d1f3d1f3d 16,
  .win .white (.node 45 47 none (.line 0) (.line 2) [])
    0x037d0e7d0f7d0f7d0f7d0f7d0f7d0f7d03ff00280eff0fff0fff0fff0fff0fff0f810001002003ff03ff03ff03ff03ff100005ff00280fff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d 39,
  .win .black (.node 46 60 none (.line 6) (.line 1) [])
    0x1f3d1f3d0040003d1f0d1f0d1f0d1f0d1fbf1fbb00011f8f0a001fbb1fbf1fbf1fbf08001fbb1f8f1fbb1fbf1fbf1fbf1f970c001fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 61,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0e7d057d037d057d0fff0fff0fff003000310031002003ff0fff0fff0fff0fff0eff05ff100005ff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff05ff0fff0fff00280fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 41,
  .win .black (.node 21 7 none (.line 5) (.line 0) [])
    0x1f0d1f0d1f3d1f3d1f3d1f3d1f3d1f151f8f1f8f1fbf1fbf1fbf1fbf1f971fbf1f8f1f8f1fbf1fbf1fbf1f971fbf1fbf1f8f1f8f1fbf1fbf1f971fbf1fbf1fbf1f8f1f8f1fbf1f971fbf1fbf1fbf1fbf1f8b1f8b08001fbf1fbf1fbf1fbf1fbf1f8700010012003a1fbf1fbf1fbf1fbf003d0c0100401f3d1f3d1f3d1f3d1f3d 5,
  .win .white (.node 20 4 none (.line 3) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff00280fff0fff0fff0fff0fff05ff002900300eff0fff0fff0fff0fff0eff057f000100200eff0fff0fff0f7d0f7d10000f01037d037d037d037d 5,
  .win .white (.node 40 24 none (.line 3) (.line 2) [])
    0x0f7d057d0f7d057d0f7d0f7d0f7d037d0fff0fff05ff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff05ff0eff00300fff0fff0fff0fff05ff0eff047f00010fff0fff0fff0fff0fff04ff00300f8103ff03ff03ff03ff03ff02ff0031003103ff03ff03ff03ff03ff00ff003100310f7d0f7d0f7d0f7d057d047d047d1000 0,
  .lost .white (.knight 50) []
    0x0f7d0f7d0f7d0e7d057d037d057d100003ff03ff03ff03ff03ff0004003103800fff0fff0fff0eff05ff03ff00310eff0fff0fff0fff05ff0eff03ff003005ff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 56,
  .win .black (.node 1 0 none (.line 1) (.line 3) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1f971fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1f970c011fbf1fbf1fbf1fbf1fbf1fbf1fbb1f9700401f3d1f3d1f3d0c000c010c010c00003d 8,
  .win .black (.node 53 54 none (.line 0) (.line 3) [])
    0x1f1500400a001f391f3d1f3d1f3d1f3d1f8f003f0c001f8f1f8f1f8f1f8f1f8f1f9501001f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .black (.node 30 51 none (.line 6) (.line 3) [])
    0x1f3d1f3d1f391f1500401f151f391f3d1f8f1f8f1f8f1f8f003f1f8f1f8f1f8f1fbf1fbf010000011f8f1f951fbb1fbf1fbf1fbf00011fbb1f8e1fbb1f971fbf1fbf08001fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 59,
  .lost .black (.knight 17) [(1122, (.node 9 1 none (.line 3) (.line 0) [])), (1115, (.node 9 1 none (.line 3) (.line 0) [])), (1120, (.node 9 1 none (.line 3) (.line 0) [])), (1090, (.node 9 1 none (.line 3) (.line 0) [])), (1106, (.node 10 1 none (.line 7) (.line 0) [])), (1106, (.node 10 1 none (.line 7) (.line 0) [])), (1107, (.node 10 1 none (.line 7) (.line 0) [])), (1108, (.node 10 1 none (.line 7) (.line 0) [])), (1108, (.node 10 1 none (.line 7) (.line 0) [])), (1109, (.node 10 1 none (.line 7) (.line 0) [])), (1109, (.node 10 1 none (.line 7) (.line 0) [])), (1110, (.node 10 1 none (.line 7) (.line 0) [])), (1110, (.node 10 1 none (.line 7) (.line 0) [])), (1111, (.node 10 1 none (.line 7) (.line 0) [])), (1111, (.node 10 1 none (.line 7) (.line 0) [])), (1113, (.node 10 1 none (.line 7) (.line 0) [])), (1113, (.node 10 1 none (.line 7) (.line 0) [])), (1121, (.node 10 1 none (.line 7) (.line 0) [])), (1121, (.node 10 1 none (.line 7) (.line 0) [])), (1129, (.node 10 1 none (.line 7) (.line 0) [])), (1129, (.node 10 1 none (.line 7) (.line 0) [])), (1137, (.node 10 1 none (.line 7) (.line 0) [])), (1137, (.node 10 1 none (.line 7) (.line 0) [])), (1145, (.node 10 1 none (.line 7) (.line 0) [])), (1145, (.node 10 1 none (.line 7) (.line 0) [])), (1104, (.node 10 1 none (.line 7) (.line 0) [])), (1104, (.node 10 1 none (.line 7) (.line 0) [])), (1114, (.node 9 1 none (.line 3) (.line 0) [])), (1114, (.node 10 1 none (.line 7) (.line 0) [])), (1123, (.node 9 1 none (.line 3) (.line 0) [])), (1123, (.node 10 1 none (.line 7) (.line 0) [])), (1132, (.node 9 1 none (.line 3) (.line 0) [])), (1132, (.node 10 1 none (.line 7) (.line 0) [])), (1141, (.node 9 1 none (.line 3) (.line 0) [])), (1141, (.node 10 1 none (.line 7) (.line 0) [])), (1150, (.node 9 1 none (.line 3) (.line 0) [])), (1150, (.node 10 1 none (.line 7) (.line 0) [])), (1112, (.node 9 1 none (.line 3) (.line 0) [])), (1112, (.node 10 1 none (.line 7) (.line 0) [])), (1096, (.node 9 1 none (.line 3) (.line 0) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb01001fbb1fbf1fbf1fbf1fbf1fbb08000c001f971f0d1f0d1f0d1f0d1f0d1f0d003d0040 0,
  .win .white (.node 47 38 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d0eff0fff0eff05ff0fff0fff0fff0fff0020003000310eff0fff0fff0fff0fff03ff0f8110000fff0fff0fff0fff0fff05ff03ff05ff0eff00300fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0f7d037d0f7d0f7d0f7d057d0f7d0f7d 37,
  .win .black (.node 21 23 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf003a1f971fbf1fbf1fbf1fbf1fbf00401f971fbb1fbf1fbf1fbf1fbf1fbf003f000108000c001fbf1fbf1fbf1fbf1f8f1f951fbb1fbf1fbf1fbf1fbf1fbf1f0d1f391f151f3d1f3d1f3d1f3d1f3d 31,
  .win .black (.node 9 8 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbb008000401f8f1f8f1f8f1f8f1f8f1f8f0c00003f1f3d1f3d1f3d1f3d1f3d1f391f151f0d 16,
  .lost .black (.line 1) [(139, (.node 1 2 none (.line 0) (.line 1) [])), (139, (.node 1 2 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8e1f8f1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f8f1fbf1fbf1fbf1fbf0a000a001f8b1f8b1f931fbf1fbf1fbf1fbb1fbb1f871f871f931f3d1f3d1f3d1f3d00400c010c001f0d 3,
  .lost .white (.line 3) []
    0x0f7d0e00057d0f7d0f7d0f7d0f7d0f7d1000057f0eff0fff0fff0fff0fff0fff002000310031003100300fff0fff0fff03ff05ff0eff0fff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff037d0f7d0f7d0f7d0f7d057d0f7d0f7d 55,
  .win .black (.node 40 33 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f08001f8f1f8f1f8f1f8f1f8f1f8f003f1f8f1fbf1fbf1fbf1fbf1fbb1f9500400a001fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1f971fbf1fbf0a001fbf1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d 25,
  .win .white (.node 57 50 none (.line 5) (.line 1) [])
    0x0f7d0f7d0f7d0e7d057d037d00200e7d0fff00040fff0fff10000f8103ff03ff0fff0fff0fff0eff002803ff05ff0eff0fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 51,
  .win .black (.node 7 14 none (.line 6) (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00801fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf00401f8f0a001fbb1fbf1fbf1fbf1fbf1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f08001f0d1f151f391f3d1f3d1f3d1f3d 23,
  .win .black (.node 9 8 none (.line 1) (.line 2) [])
    0x1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb1f8e1fbf1fbf1fbf1fbf1fbf1fbb1f971f8f1f8f1f8f1f8f1f8f1f8f1f8f0c00003f1f3d1f3d1f3d1f3d1f3d010000140040 0,
  .win .white (.node 31 23 none (.line 3) (.line 2) [])
    0x037d0f7d0f7d0f7d0f7d057d057d0f7d03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0eff05ff05ff0fff0fff0fff0fff0020047f04ff0fff0fff0fff0fff0fff0f81017f02ff03ff03ff03ff03ff03ff003101ff02ff03ff03ff03ff03ff03ff10000f7d00310031003100300f7d0f7d 7,
  .win .white (.node 49 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d10000fff0fff0fff0fff0fff000200300f810fff0fff0fff0fff0fff0eff002803ff0fff0fff0fff0fff0fff0fff0eff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03fe0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .win .white (.node 27 48 none (.line 6) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d047d037d0fff0fff0fff0fff0fff0eff00300f810fff0fff0fff03fe03ff02ff000100310fff0fff0fff0fff0fff0001003110000fff0fff0fff0fff002005ff0eff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0f7d057d057d0f7d0f7d0f7d0f7d0f7d 32,
  .win .white (.node 38 11 none (.line 7) (.line 1) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff05ff0fff0fff00010eff0fff0eff05ff0fff0fff0fff0eff00010030057f0eff0fff0fff0fff0fff10000f8103ff03ff03ff0f7d0f7d0e00057d037d057d0e7d0f7d 12,
  .win .black (.node 3 1 none (.line 1) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08000c010c011fbb1fbf1fbf1fbf1fbf1fbb0a01004000161f0d1f0d1f0d1f0d0c000001003d1f0d 9,
  .win .black (.node 3 7 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a000a001fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf003d0001000100010c001f0d1f0d1f0d 15,
  .win .white (.node 61 59 none (.line 1) (.line 0) [])
    0x037d037d002000010f0110000f7d0f7d0fff0fff000405ff03ff05ff0e800fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0f7d0f7d0f7d0f7d037d0f7d0f7d0f7d 58,
  .win .white (.node 49 40 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d057d0e7d037d0fff0fff0fff0fff0fff0eff002003ff0fff0fff0fff0fff0fff003000310f810fff0fff0fff0fff0fff0eff05ff10000fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff05ff0fff00310fff0fff0fff0fff05ff0fff0fff00300fff0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d 32,
  .win .white (.node 47 54 none (.line 6) (.line 7) [])
    0x10000f000f7d0f7d0f7d0f7d0f7d0f7d00310f810fff0fff0fff0fff0fff0fff002800300fff0fff0fff0fff0fff0fff00310fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 60 53 none (.line 5) (.line 7) [])
    0x0f7d10000031002800300f7d0f7d0f7d0f800fff0f810fff0fff0fff0fff0fff0fff0fff00200fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .lost .white (.line 6) [(967, (.node 21 14 none (.line 5) (.line 1) [])), (911, (.node 21 14 none (.line 5) (.line 6) [])), (911, (.node 21 14 none (.line 5) (.line 6) []))]
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d057d0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0eff057e02ff057f0eff0fff0fff0fff057f0030002002ff03ff03ff03ff03ff0eff000103ff01ff02ff03ff03ff03ff1000027d017d0e7d057d0f7d0f7d0f7d 7,
  .lost .white (.line 1) [(3948, (.node 60 61 none (.line 0) (.line 1) []))]
    0x1000003100310030037d037d037d037d0fff00ff01fe00ff04ff0eff0fff0fff002002ff0eff03ff04ff05ff0fff0fff0fff03ff0fff03ff0fff05ff05ff0fff0fff03ff0fff03ff0fff0fff05ff05ff0fff03ff0fff03ff0fff0fff0fff05ff0fff03ff0fff03ff0fff0fff0fff0fff0f7d037d0f7d037d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 14 15 none (.line 0) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f0a001fbb1fbf1fbf1fbf1fbf1fbf003f0c001f8f1f8f1f8f1f8f1f8f1f8f00401f1510001f3d1f3d1f3d1f3d1f3d 7,
  .win .black (.node 54 46 none (.line 3) (.line 4) [])
    0x1f391f0d1f391f151f3d1f3d1f3d1f3d1f9708001f971fbb1fbf1fbf1fbf1fbf1f8f003f0c011f8f0a001fbf1fbf1fbf1f950c0100401fbb1fbf1fbf1fbf1fbf1fbb0c001fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 37,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1f971fbb0c011fbb1fbf1fbf1fbf1fbf1fbb0c010c010c001fbb1fbf1fbf1f3d1f3d00400c001f0d1f0d1f0d1f0d 5,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d10000030037d037d0fff0fff0fff0e80058003ff05ff00040fff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 59,
  .lost .white (.line 2) [(3078, (.node 56 48 none (.line 3) (.line 2) [])), (3078, (.node 56 48 none (.line 3) (.line 2) []))]
    0x0f7d0f7d0f7d0f7d0f7d0004017d002003ff03ff03ff03ff03ff02ff01ff00310fff0fff0fff0fff0fff04ff04ff10000fff0fff0fff0fff05ff05ff0e800fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .black (.node 37 5 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf00011fbf1fbf1f971fbf1fbf0a001fbb00011fbb1f971fbf1fbf1fbf003a0a0100011f971fbb1fbf1fbf1fbf1f3d0040003d1f0d1f0d1f0d1f0d1f0d 6,
  .win .black (.node 49 57 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d0040003d1f0d1fbf1fbf1fbf0c000c011f950c001f951fbf1fbf1fbf1fbf1f971fbb0c011fbb1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d0c000c010c010c010c001fbf1fbf1fbf1fbf1fbf0c001fbf00401fbf1fbf1fbf1fbf1fbf1fbf003a1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .win .white (.node 43 16 none (.line 7) (.line 2) [])
    0x0f7d057d057d0f7d0f7d0f7d0f7d037d0fff0fff05ff05ff0fff0fff0fff03ff0fff0fff0fff05ff00200fff0fff03ff0fff0fff0fff0fff05ff00010eff03ff0fff0fff0fff0fff0fff04ff000103ff0fff0fff0fff0fff002802ff017f0f8103ff03ff03ff03ff03ff002901ff00310f7d0f7d0f7d0f7d0f7d047d047d1000 0,
  .lost .white (.line 2) [(3113, (.node 56 48 none (.line 3) (.line 2) [])), (3113, (.node 56 48 none (.line 3) (.line 2) []))]
    0x0f7d0f7d0f7d0f7d0f7d0004017d002003ff03ff03ff03ff03ff02ff01ff00310fff0fff0fff0fff0fff04ff0eff10000fff0fff0fff0fff05ff05ff0e800fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff057d057d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf003a1f971fbf1fbf1fbf1fbf1fbf00401f971fbb1fbf1fbf1fbf1fbf1fbf08001f8e1fbf1fbf1fbf1fbf1fbf1fbf0c011f951fbb1fbf1fbf1fbf1fbf1fbf0c011fbb1f971fbf1fbf1fbf1fbf1fbf0c001f3d1f3d1f151f3d1f3d1f3d1f3d 39,
  .win .white (.node 2 5 none (.line 0) (.line 1) [])
    0x0f7d037d037d0f7d0f7d0f7d0f7d0f7d0fff03ff03ff0fff0fff0fff0fff05ff0fff03ff03ff0fff0fff0fff05ff05ff0fff03ff03ff0fff0fff05ff05ff0fff0fff03ff03ff0fff05ff05ff0fff0fff04ff02ff02ff04ff05ff0fff0fff0fff0480017f01ff047f0eff0fff0fff0fff100000010f01000100010020037d037d 7,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf0c001fbf1fbf1fbf1fbf1f971fbf1fbf0c011fbf1fbf1fbf1f971fbf1fbf1fbf0c011fbf1fbf1f971fbf1fbf1fbf0c000c011fbb1f971fbf1fbf1fbf1fbf1fbf0c011f971fbb1fbf1fbf1fbf1fbf00400c001f0d1f0d1f0d1f0d1f0d1f0d 7,
  .lost .black (.line 3) []
    0x1f3d0c001f3d1f3d1f3d1f3d1f3d1f3d1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf00400a001fbb1fbf1fbf1fbf1fbf1fbf0c001f8e1fbf1fbf1fbf1fbf1fbf1fbf1f8f1f951fbb1fbf1fbf1fbf1fbf1fbf1f0d1f391f151f3d1f3d1f3d1f3d1f3d 31,
  .lost .white (.line 2) [(3085, (.node 56 48 none (.line 3) (.line 2) [])), (3085, (.node 56 48 none (.line 3) (.line 2) []))]
    0x0f7d0f7d0f7d0f7d0f7d0004017d002003ff03ff03ff03ff03ff02ff01ff00310fff0fff0fff0fff0fff04ff04ff10000fff0fff0fff0fff05ff05ff0e800fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d057d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .lost .white (.line 2) [(3092, (.node 56 48 none (.line 3) (.line 2) [])), (3092, (.node 56 48 none (.line 3) (.line 2) []))]
    0x0f7d0f7d0f7d0f7d0f7d0004017d002003ff03ff03ff03ff03ff02ff01ff00310fff0fff0fff0fff0fff04ff04ff10000fff0fff0fff0fff05ff05ff0e800fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff057d057d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .black (.node 60 50 none .knight (.knight 50) [])
    0x1f3d0c000c0101000c010c010c0100401fbf1fbf1fbf1fbf1fbf003f003e003e1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 56,
  .win .black (.node 15 6 none (.line 7) (.line 0) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbb1f8f01001f971fbf1fbf1fbf1fbf08001f8f1f971fbb1fbf1fbf1fbf1fbf1f0d003d00401f3d0a001f3d1f3d1f3d 5,
  .win .black (.node 13 12 none (.line 1) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb0c001fbb1f971fbf1fbf1fbf1fbb1f970c011f971fbb1fbf1fbf1f8f1f8f0800003f0c011f8f1f8f1f8f1f3d1f391f151f0d004000381f3d1f3d 3,
  .lost .black (.knight 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf08000c011fbf1fbf1fbf1fbf1fbf1f971fbb0a0100401fbf1fbf1fbf1fbf1fbb1f971fbf1f971f3d1f3d1f3d1f3d1f3d0a0001001f0d 16,
  .win .white (.node 28 10 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff00200eff03fe0eff05ff0fff0fff0fff0eff000103ff057f0eff0fff0fff0fff0fff03fe0f8103ff03ff0f7d0f7d0f7d0004057d1000057d0e7d 2,
  .lost .white (.line 2) [(3123, (.node 56 48 none (.line 3) (.line 2) [])), (3123, (.node 56 48 none (.line 3) (.line 2) []))]
    0x0f7d0f7d0f7d0f7d0f7d0004017d002003ff03ff03ff03ff0fff02ff01ff00310fff0fff0fff0fff0fff04ff04ff10000fff0fff0fff0fff05ff05ff0e800fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff057d057d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .lost .white (.line 2) [(3124, (.node 56 48 none (.line 3) (.line 2) [])), (3124, (.node 56 48 none (.line 3) (.line 2) []))]
    0x0f7d0f7d0f7d0f7d0f7d0004017d002003ff03ff03ff0fff03ff02ff01ff00310fff0fff0fff0fff0fff04ff04ff10000fff0fff0fff0fff05ff05ff0e800fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff057d057d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .lost .white (.line 2) [(3126, (.node 56 48 none (.line 3) (.line 2) [])), (3126, (.node 56 48 none (.line 3) (.line 2) []))]
    0x0f7d0f7d0f7d0f7d0f7d0004017d002003ff0fff03ff03ff03ff02ff01ff00310fff0fff0fff0fff0fff04ff04ff10000fff0fff0fff0fff05ff05ff0e800fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff057d057d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .win .black (.node 40 48 none (.line 2) (.line 7) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3900401f0d1fbf1fbf1fbf1fbf0a001f8f0c01003f1fbf1fbf1fbf1fbf1fbf1fbb1f9508001fbf1fbf1fbf1fbf1fbf1f971fbb0c011fbf1fbf1fbf1fbf1f971fbf1fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1f3d1f151f3d1f3d1f3d1f3d1f3d1f3d 57,
  .win .black (.node 2 9 none (.line 6) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf00801fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf003f003e1f3d1f3d1f3d1f3d0c000a000c010040 0,
  .lost .black (.line 1) [(3828, (.node 58 59 none (.line 0) (.line 1) [])), (3828, (.node 58 59 none (.line 0) (.line 1) [])), (24308, (.node 58 59 none (.line 0) (.line 1) [])), (20212, (.node 58 59 none (.line 0) (.line 1) [])), (16116, (.node 58 59 none (.line 0) (.line 1) [])), (12020, (.node 58 59 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d00400c010c001f0d1f0d1fbf1fbf1fbb1fbb1f851f851f911fbb1fbf1fbf1f970a001f8b01001f931f971fbf1f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 60,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d00801fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf00401f971fbb1fbf1fbf1fbf1fbf1fbf08001f8f1f8f1f8f1f8f1f8f1f8f1f8f0c001f951fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 39,
  .lost .black (.line 3) [(1530, (.node 15 23 none (.line 2) (.line 3) [])), (1530, (.node 15 23 none (.line 2) (.line 3) []))]
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf0a001f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf00401f931fbb1fbf1fbf1fbf1fbf1fbf0c010c001fbb1fbf1fbf1fbf1fbf1fbf08001f851f8b1f8f1f8f1f8f1f8f1f8f1f0d1f111f111f3d1f3d1f3d1f3d1f3d 31,
  .win .white (.node 5 12 none (.line 6) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0e800fff0eff00200fff0fff0fff0eff057f100000290eff0fff0fff03ff03ff03ff0f8103ff03ff03ff03ff0f7d0e7d0020037d057d0e7d0f7d0f7d 20,
  .lost .white (.line 4) []
    0x0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff0028057f0eff0fff0fff0fff0fff0fff0020002103ff03ff03ff03ff03ff03ff003110000eff0fff0fff0fff0fff0fff00300e7d0f7d0f7d0f7d0f7d0f7d0f7d 14,
  .win .black (.node 42 41 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f151f391f0d1f391fbf1fbf1fbf1fbf1fbb1f971f8f1f971f8f1f8f1f8f1f8f1f8f0800003f00401fbf1fbf1fbf1fbf1fbb10001f8e1f951fbf1fbf1fbf1fbf1fbf1fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 40,
  .lost .black (.line 4) []
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f8e1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f1f970c000c010c010c010c010c0108001f8f1f3d1f3d1f3d1f3d1f391f151f0d0040 0,
  .win .white (.node 27 9 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff0fff0fff002000040fff0eff0fff0fff0fff0fff0eff000103fe057f03ff03ff03ff03ff03ff03ff0f8110000f7d0f7d0f7d0f7d0e7d057d037d057d 8,
  .win .black (.node 50 59 none (.line 4) (.line 1) [])
    0x1f3d1f3d00400c01003d1f0d1f0d1f0d1fbf1fbb1f911f841f8508001fbb1fbf1fbf08001fbb1fbb1f8b1f931f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1f971f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 61,
  .win .black (.node 41 57 none (.line 2) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d0040003d1f0d1fbf1fbf1fbf1fbf1fbb1f9500011f951fbf1fbf1fbf1fbf0c011fbb08001fbb1fbf1fbf1fbf1f970c001fbf0c001fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 58,
  .win .black (.node 15 31 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d1fbf0c001fbf1f971fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf00401f971fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f00010a001fbb1fbf1fbf1fbf1fbf1fbf08001fbb1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 39,
  .win .white (.node 13 4 none (.line 7) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff00300fff0fff0fff0eff002003ff057f0eff0fff0fff0f7d0f7d00300f0110000f7d0f7d0f7d 3,
  .win .black (.node 14 9 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f961f8f1f971f8f08000001000100010001003f00401f3d1f3d1f3d1f3d1f391f150c001f15 8,
  .win .black (.node 2 9 none (.line 6) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf003f003e1f3d1f3d1f3d1f3d0c000a000c010040 0,
  .lost .black (.line 0) []
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f00800c010c010c010c001fbf1fbf0c0000401f3d1f3d1f3d1f3d1f3d1f3d 6,
  .win .white (.node 5 61 none (.line 2) (.line 0) [])
    0x037d037d0f0110000f7d0f7d0f7d0f7d0eff05ff000100290eff0fff0fff0fff05ff0eff00010eff00200fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0f7d0f7d00300f7d0f7d0f7d0f7d0f7d 60,
  .lost .white (.line 2) []
    0x0f7d0f7d057d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0eff0fff0fff0fff0fff0fff0fff0eff057f03fe0fff0fff03fe03ff03ff03ff03ff00300fff0fff0fff0fff0fff0eff002910000f7d0f7d0f7d0f7d0f7d00280e000f7d 8,
  .lost .white (.knight 41) []
    0x0f7d0f7d0f7d0f7d057d100003000e7d0fff0fff0fff0fff0030003103ff057f03ff03ff03ff03ff03ff03ff000403ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0f7d057d0f7d0f7d0f7d0f7d037d0f7d 58,
  .win .black (.node 21 5 none (.line 3) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf0a000c001fbf1fbf1fbf1fbf1fbf1fbf0a0100011fbf1fbf1fbf1fbf1fbf00400c01003d1f3d1f3d1f3d1f3d1f3d 7,
  .lost .white (.line 2) []
    0x0f7d0f7d037d0f7d0f7d0f7d057d0f7d0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0eff002803ff057f0eff0fff0fff0fff03ff03ff002003ff03ff03ff03ff03ff0eff05ff100005ff0eff0fff0fff0fff05ff0eff0fff0eff05ff0fff0fff0fff0f7d0f7d00280f7d0f7d057d0f7d0f7d 21,
  .win .black (.node 29 47 none (.line 4) (.line 3) [])
    0x1f3d00380a001f3d1f3d1f3d1f3d1f3d00400a011fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f00011fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb08001fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f151f3d1f3d 55,
  .win .black (.node 62 38 none (.line 3) (.line 1) [])
    0x1f3d08001f3d1f3d1f151f3d1f3d1f3d1fbb00011fbb1f971fbf1fbf1fbf1fbf1f9700011f971fbb1fbf1fbf1fbf1fbf0040003f1f8f1f8f1f8e1fbf1fbf1fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf01001f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d 39,
  .win .black (.node 17 23 none (.line 0) (.line 2) [])
    0x1f0d1f3d1f3d1f3d1f3d1f151f3d1f3d1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1f971fbb1fbf1fbf1fbf1fbf1fbf003f000100010001000100010c001f8f00400a011fbb1fbf1fbf1fbf1fbf1fbf1f3d1f3908001f3d1f3d1f3d1f3d1f3d 15,
  .win .white (.node 58 61 none (.line 0) (.line 1) [])
    0x0f7d10000f01000100010020003100300e8005ff03ff05ff0eff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 62,
  .win .white (.node 22 14 none (.line 3) (.line 2) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0eff03ff0eff0fff00280fff0fff0fff057f002000280fff0fff0fff0fff0fff03ff0f81002903ff03ff03ff03ff03ff057d1000057d0e7d0f7d0f7d0f7d0f7d 6,
  .win .white (.node 49 57 none (.line 2) (.line 1) [])
    0x0f7d0f7d0f7d0f7d100000310f01037d0fff00300031003104ff0180003004ff0fff0fff0fff05ff0eff0eff02ff04ff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff05ff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 59,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d10000030037d037d0fff00300031003105ff03ff05ff0eff0fff0fff0fff05ff000403ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 59,
  .lost .white (.line 3) [(969, (.node 7 15 none (.line 2) (.line 3) [])), (969, (.node 7 15 none (.line 2) (.line 3) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d057d057d0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff00300fff05ff05ff0fff0fff0fff0fff003105ff05ff0fff0fff0fff0fff1000003104ff0fff0fff0fff0fff0fff0031017f02ff03ff03ff03ff0fff03ff003000280e7d0f7d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 5 2 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbb1fbf1fbf1fbf1fbf1fbb1f970c010040003a1f0d1f0d080000010001003d0c011f0d 9,
  .win .white (.node 44 47 none (.line 0) (.line 3) [])
    0x0f7d0e00057d0f7d0f7d0f7d0f7d0f7d1000057f0eff0fff0fff0fff0fff0fff0f8100010001002003ff03ff03ff03ff003005ff0eff0fff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d 55,
  .win .white (.node 43 46 none (.line 0) (.line 1) [])
    0x0e7d037d0e7d057d0f7d0f7d0f7d0f7d057f03ff057f0eff0fff0fff0fff0fff10000f8100010001002003ff03ff03ff05ff03ff05fe0eff0fff0fff0fff0fff000403ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 47,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0eff00300eff05ff0fff0fff0fff0fff057f0031057f0eff0fff0fff0fff0fff1000002003ff03ff03ff03ff03ff03ff05ff0fff05ff0eff0fff0fff0fff0fff0eff0fff002805ff0fff0fff0fff0fff0f7d0f7d0f7d0f7d057d0f7d0f7d0f7d 31,
  .lost .white (.line 2) [(399, (.node 23 14 none (.line 7) (.line 2) []))]
    0x037d037d0f7d0f7d0f7d057d0f7d0f7d03ff03ff0fff0fff05ff0fff0fff0fff03ff03ff0fff05ff0fff0fff0fff0fff03ff02ff05ff0fff0fff0fff0fff0fff02ff017f0eff0fff0fff0fff0fff0fff0020003100200eff0fff0fff0fff0fff1000058102fe0fff0fff0fff0fff0fff057d0e7d057d0e7d0f7d0f7d0f7d0f7d 15,
  .win .white (.node 38 62 none (.line 2) (.line 1) [])
    0x10000f01037d037d037d037d037d037d05ff000100290eff0fff0fff0fff0fff0eff00010eff00280fff0fff0fff0fff0fff003000280fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .lost .black (.line 5) []
    0x1f0d004000381f3d1f3d1f3d1f3d1f3d08000c011f8f1f8f1f8f1f8f1f8f1f8f0c011f951fbb1fbf1fbf1fbf1fbf1fbf0c011fbb1f971fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f151f3d 62,
  .lost .black (.line 1) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1f971f971fbf1fbf0c011fbf1fbf1f971fbf1fbf1f971fbb0c011fbb1f971fbf1fbf1fbf003a1f970c011f971fbb1fbf1fbf1f3d1f3d004008001f0d1f0d1f0d1f0d 5,
  .win .black (.node 56 14 none (.line 5) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d08001fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbf1fbf1fbf00011fbf1fbf1fbf1fbb1fbf1fbb00011fbf1fbf1fbf1fbf1f970c0000011fbb1fbf1fbf1fbf1fbf0040003f1f8e1fbf1fbf1fbf1fbf1fbf1f151f0d1f151f391f3d1f3d1f3d1f3d 15,
  .lost .black (.line 4) []
    0x1f3d1f3d1f3d1f3d1f0c1f0d0a001f0d1fbf1fbf1fbf1fbf1fbb01000c0100401fbf1fbf1fbf1fbf1fbf1fbb0c011fbb1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .lost .black (.line 2) []
    0x1f151f3d1f3d1f3d1f3d1f0d1f3d1f3d1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbb1f971f8f1f971fbb1f8f1f8f1f8f1f8f1f8f08000c001fbf1fbf1fbf1fbf1fbb1f9500400c011fbb1f3d1f3d1f3d1f1500381f3d1f391f15 10,
  .win .white (.node 59 63 none (.line 0) (.line 2) [])
    0x0f01000100010001002000300f7d0f7d100005ff0eff0fff0fff0fff0fff0fff0fff0e8005fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .lost .white (.line 2) []
    0x0f7d0f7d0f7d0f7d0004057d037d057d03ff03ff03ff03ff03ff03ff002003ff0fff0fff0fff0fff0eff05ff100005ff0fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff05ff0fff0fff00280fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff057d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 41,
  .win .black (.node 36 63 none (.line 4) (.line 0) [])
    0x003d00401f3d1f3d1f3d1f3d1f3d1f3d1f8f00011fbb0c001fbf1fbf1fbf1fbf1f8f1fbb00011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf08001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf0a001fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .black (.node 29 38 none (.line 4) (.line 3) [])
    0x1f3d0a001f3d1f3d1f151f3d1f3d1f3d1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1f9700401f971fbb1fbf1fbf1fbf1fbf1f8f003f0c010c001fbf1fbf1fbf1fbf1f951f8f08001fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1f3d1f0d1f3d1f3d1f3d1f151f3d1f3d 46,
  .win .black (.node 5 4 none (.line 1) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c011fbf1fbf1fbf1f971f971fbf1fbf0c011fbf1fbf1f971fbf1fbf1f971fbb0c011fbb1f971fbf1fbf1fbf1fbb1f970c011f97003a1fbf1fbf1f0d1f0d0800003d00401f3d1f3d1f3d 3,
  .lost .black (.line 2) []
    0x1f0d1f3d1f3d0a001f3d1f3d1f3d1f3d1f8f0c000a011fbf1fbf1fbf1fbf1fbf1f8f08011fbb1fbf1fbf1fbf1fbf1fbf0c000c011f8f1f8f1f8f1f8f1f8f1f8f00400c011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f151f3d1f3d1f3d 31,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb1fbb00801f931fbf1fbf1fbf1fbb1f921f861f871f931f0d1f0d1f0d1f0d1f0d08000c010040 0,
  .lost .white (.line 2) []
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d037d0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff05fe0fff0fff03ff0fff0fff0fff0fff05ff05ff0eff03ff0fff0fff0fff0fff0fff04ff047f03ff03ff03ff03ff03ff03ff02ff017f00200fff0fff0fff0fff000402ff01ff00310f7d0f7d0f7d0f7d0f7d047d047d1000 0,
  .win .black (.node 58 56 none (.line 1) (.line 2) [])
    0x1f3d1f3d1f3d0c000c0108000001003d1fbf1fbf1fbf1fbf1fbf1fbb1f9500401fbf1fbf1fbf1fbf0c000c011fbb1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff057f0030057f0eff0fff0fff0fff0fff1000003003ff03ff03ff03ff03ff03ff05ff003100300eff0fff0fff0fff0fff0e7d037d0e7d0f7d0f7d0f7d0f7d0f7d 23,
  .win .black (.node 24 32 none (.line 2) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf003a1fbf1fbf1fbf1fbf1fbf1fbf1fbb001600401f8f1f8f1f8f1f8f1f8f1f8f1f8f003f1fbf1fbf1fbf1fbf1fbf1fbb1f950c001fbf1fbf1fbf1fbf1fbf1f971fbb0c001fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1f3d1f3d1f3d1f151f3d1f3d1f3d1f3d 40,
  .lost .black (.line 4) []
    0x1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbb0a001fbf1fbf1fbf1fbf1fbf1f8f0a010c001fbf1fbf1fbf1fbf1fbf08001f8f0c011f8f1f8f1f8f1f8f1f8f1f0d00401f391f3d1f3d1f3d1f3d1f3d 6,
  .win .white (.node 8 14 none (.line 0) (.line 6) [])
    0x0f7d037d0f7d0f7d0f7d0f7d0f7d057d0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0fff002803ff057f0eff0fff0fff0fff0fff03ff0f810001000100010001000100201000037d057d0e7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 22 23 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0e800fff0fff0fff0fff0fff0fff1000057e0eff0fff0fff0fff0fff0fff0f81003003ff03fe0fff0fff0fff0fff03ff05ff00040fff0fff0fff0fff0fff037d0e7d057d0f7d0f7d0f7d0f7d0f7d 31,
  .win .white (.node 10 9 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff002803ff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0eff002803ff100003ff03ff03ff03ff03ff00200f8103ff0f7d0f7d0f7d0f7d0e7d057d037d057d 16,
  .win .black (.node 13 12 none (.line 1) (.line 4) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb1f970a001f971fbb1fbf1fbf1fbf0c000800003f08011f8f1f8f1f8f1f3d1f391f151f0d00401f391f3d1f3d 3,
  .win .black (.node 7 6 none (.line 1) (.line 5) [])
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb0c010c001fbf1fbf1fbf1f970c0100401fbb1fbf1fbf1fbf1fbf0800003d0c010c001f3d1f3d1f3d1f3d 13,
  .win .white (.node 61 63 none (.line 0) (.line 2) [])
    0x0f0100010030037d037d037d037d037d100000290eff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff002900290fff0fff0fff0fff0fff0fff0fff002800280fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 55,
  .win .white (.node 50 49 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d002800200f7d0f7d0fff0fff0fff0fff0fff00300f810fff0fff0fff0fff0fff0fff003110000f800fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 41,
  .win .white (.node 9 33 none (.line 2) (.line 0) [])
    0x0f7d0f7d0f7d057d0f7d0f7d037d0f7d0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff0fff0eff057f03ff057f03ff03ff03ff03ff03ff03ff0f8110000fff0fff0fff0fff000405fe000105ff0fff0fff0fff0fff0fff0eff00010eff0fff0fff0fff0fff0fff0fff00200fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 32,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d10000030037d037d0fff00300031003105ff03ff05ff00040fff0fff0fff05ff0eff03ff0eff05ff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 59,
  .lost .black (.line 1) [(3779, (.node 58 59 none (.line 0) (.line 1) [])), (3779, (.node 58 59 none (.line 0) (.line 1) []))]
    0x1f3d1f3d1f3d00400c010c001f0d1f0d1fbf1fbf1fbb1f911f851f851f911fbb1fbf1fbf1f970a001f8b01001f931f971fbf1f971fbf1fbf1f8f1fbf1fbf1f971f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 60,
  .win .white (.node 50 49 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d100003ff03ff03ff03ff03ff00200f8103ff0fff0fff0fff0fff0eff002903ff05ff0fff0fff0fff0fff00290eff03ff0eff0fff0fff0fff00290fff0fff03ff0fff0fff0fff00290fff0fff0fff03fe0fff0fff00290fff0fff0fff0fff0fff0fff00280f7d0f7d0f7d0f7d0f7d0f7d0f7d 56,
  .lost .white (.line 0) [(2608, (.node 57 56 none (.line 1) (.line 2) []))]
    0x037d037d037d037d027d007d0030050103ff03ff03ff03ff03ff02ff003010000fff0fff0fff0fff0eff002800ff05ff0fff0fff0fff0fff0fff04ff02ff0eff0fff0fff0fff0fff05ff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0f7d057d0f7d0f7d0f7d0f7d037d0f7d 48,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d037d0f7d0f7d0f7d0f7d0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff05ff05ff0fff0fff03ff0fff0fff05ff0fff0fff05ff0eff03ff002805ff0fff0fff0fff0004057f03ff057f0eff0fff0fff037d037d037d002010000f7d0f7d0f7d 3,
  .win .black (.node 0 1 none (.line 0) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1f961f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f971fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971f931f8b1f8a1f931fbf1fbf0c000c010c011f871f871f931f3d1f3d1f3d1f3d00400c01003d0c00 3,
  .win .white (.node 49 48 none (.line 1) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d10000fff0fff0fff0fff03fe002900300f810fff0fff0fff0fff00290eff002803ff0fff0fff0fff00280fff0fff0eff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d 56,
  .lost .white (.knight 18) []
    0x057d0f7d0f7d0f7d0f7d037d0f7d0f7d0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff05ff0eff03ff0eff05ff0fff0fff0fff0eff057f03ff057f0eff03ff03ff03ff03ff03ff000403ff03800fff0fff0fff0eff05ff03ff003110000f7d0f7d0f7d057d0e7d037d0030057d 8,
  .lost .white (.line 1) []
    0x1000003100300f7d0f7d0f7d0f7d0f7d0fff00290fff0fff0fff0fff0fff0fff0fff002900290fff0fff0fff0fff0fff0fff0fff002900280fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 63,
  .win .black (.node 63 62 none (.line 1) (.line 0) [])
    0x0800003d00401f3d1f3d1f3d1f3d1f3d1f951f8f1f9501000c001fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .white (.node 56 49 none (.line 5) (.line 4) [])
    0x0f7d0f7d0f7d0f7d0e7d057d037d00200fff0fff0fff0fff0fff00300f8103ff0fff0fff0fff0fff0eff0004003110000fff0fff0fff0fff0fff0eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0f7d0f7d0f7d0f7d0f7d0f7d037d0f7d 40,
  .win .white (.node 54 55 none (.line 0) (.line 2) [])
    0x037d047d047d0f7d0f7d0f7d0f7d0f7d0f81002002ff03ff03ff03fe0fff0fff003101ff02ff03ff03ff03ff03ff03ff100004ff04ff0fff0fff0fff0fff0fff0fff0eff002005ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d057d0f7d 39,
  .win .white (.node 22 23 none (.line 0) (.line 3) [])
    0x0f7d0f7d0f7d0f7d0f7d057d0f7d0f7d0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff05ff0fff0fff0fff0fff0fff1000057f00280fff0fff0fff0fff0fff0f81003003ff03fe0fff0fff0fff0fff03ff05ff00040fff0fff0fff0fff0fff037d0e7d057d0f7d0f7d0f7d0f7d0f7d 31,
  .win .white (.node 39 31 none (.line 3) (.line 2) [])
    0x037d0f7d0f7d0f7d057d0f7d0f7d0f7d03ff0fff0fff05ff0fff0fff0fff0fff03ff0eff05ff0fff0fff0fff0fff0fff0030057f00040fff0fff0fff0fff0fff0f8103ff03ff03ff03ff03ff03ff03ff100005ff0eff0fff0fff0fff0fff0fff0fff0eff003100300fff0fff0fff0fff0f7d0f7d0f7d057d0f7d0f7d0f7d0f7d 23,
  .lost .white (.line 0) []
    0x0f7d0f7d0f7d0f7d0e7d057d037d057d0fff0fff0fff0fff0fff0004003010000fff0fff0fff0fff0eff002903ff05ff0fff0fff0fff0fff00280eff03ff0eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03fe0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .lost .white (.line 3) []
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0eff0fff0fff0fff0fff0fff0fff0002002810000fff0fff0fff0fff03fe03ff03ff00200f7d0f7d0f7d0f7d0f7d0e7d057d037d 16,
  .win .black (.node 27 54 none (.line 4) (.line 3) [])
    0x1f1500401f151f391f3d1f3d1f3d1f3d1f8f003f1f8f1f8f1f8f1f8f1f8f1f8f1f95100000011fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb00011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf08001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 62,
  .lost .black (.line 2) []
    0x1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f0a001fbb1fbf1f8f1f8f1f8f1f8f08001f8f1f8f1f8f1f3d1f3d1f391f1500401f3d0c010c00 3,
  .lost .white (.line 0) [(3755, (.node 59 58 none (.line 1) (.line 0) []))]
    0x0f7d0f7d003000310030003110000f7d0fff0fff0eff04ff0030003100310eff0fff0fff05ff0eff0fff02ff04ff05ff0fff05ff0fff0fff0fff03ff0fff05ff05ff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 57,
  .lost .white (.line 6) [(4022, (.node 52 54 none (.line 0) (.line 3) [])), (4086, (.node 52 54 none (.line 0) (.line 7) []))]
    0x057d037d00280e7d0f7d0f7d0f7d0f7d03ff10000001002003fe0fff0fff0fff05ff038005ff0eff0fff0fff0fff0fff0eff0fff0eff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d057d 54,
  .win .black (.node 55 62 none (.line 6) (.line 0) [])
    0x1f0d003d00401f3d1f3d1f3d1f3d1f3d08000c011f951fbb1fbf1fbf1fbf1fbf1fbb0c011fbb1f971fbf1fbf1fbf1fbf1fbf0c001fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 61,
  .win .black (.node 31 47 none (.line 2) (.line 3) [])
    0x1f3d1f3908001f3d1f3d1f3d1f3d1f3d00400a011fbb1fbf1fbf1fbf1fbf1fbf003f1fbf1fbf1fbf1fbf1fbf1fbf1fbf00011f950a001fbf1fbf1fbf1fbf1fbf0c001fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f151f3d1f3d 55,
  .win .black (.node 55 47 none (.line 3) (.line 2) [])
    0x1f0d1f391f151f3d1f3d1f3d1f3d1f3d0c001f971fbb1fbf1fbf1fbf1fbf1fbf003f1f8f1f8f1f8f1f8f1f8f1f8f1f8f00400a011fbb1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf0a010a001fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d0a001f3d1f3d1f3d 39,
  .lost .black (.line 0) []
    0x0c0000401f3d1f3d1f3d1f3d1f3d1f3d0c011f941fbb1fbf1fbf1fbf1fbf1fbf08001fbb0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .lost .black (.line 0) []
    0x0c0000401f3d1f3d1f3d1f3d1f3d1f3d0c011f951fbb1fbf1fbf1fbf1fbf1fbf08001fbb0c011fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001f961fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 62,
  .win .white (.node 28 60 none (.line 2) (.line 1) [])
    0x1000003100310f01037d037d037d037d04ff00310030000104ff0eff0fff0fff04ff02ff0eff000104ff05ff0fff0fff0fff03ff0fff00010fff05ff05ff0fff0fff03ff0fff00300fff0fff05ff05ff0fff03ff0fff03ff0fff0fff0fff05ff0fff03ff0fff03ff0fff0fff0fff0fff0f7d037d0f7d037d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 62 59 none (.line 1) (.line 0) [])
    0x037d0030000100010f0110000f7d0f7d0fff0fff0eff05ff003105ff003100300fff0fff05ff0eff00300eff05ff0fff0fff05ff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .lost .white (.line 1) [(3582, (.node 61 63 none (.line 0) (.line 2) []))]
    0x0f0110000020037d037d037d037d037d0eff000202ff05ff0eff0fff0fff0fff0fff0e8003ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 62,
  .lost .black (.line 3) []
    0x1f3d1f390c001f3d1f3d1f3d1f3d1f3d00401f971fbb1fbf1fbf1fbf1fbf1fbf08001f8f1f8f1f8f1f8f1f8f1f8f1f8f1f8f0a011fbb1fbf1fbf1fbf1fbf1fbf1f8f1fbb0a011fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf0a001fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f0d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 55,
  .lost .white (.line 1) []
    0x0f7d0f7d0f7d0f7d0f7d10000030037d0fff0fff0fff0030003105ff003105ff0fff0fff0fff0fff05ff0eff00310eff0fff0fff0fff05ff0fff0fff00310fff0fff0fff05ff0fff0fff0fff00310fff0fff05ff0fff0fff0fff0fff00300fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 58,
  .win .black (.node 36 46 none .knight (.knight 46) [])
    0x0040003c1f3d1f3d1f3d1f3d1f3d1f3d003e0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf003f0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 59 53 none .knight (.knight 53) [])
    0x1000057d037d057d00040f7d0f7d0f7d038000310f8103ff03ff03ff03ff03ff0eff003103ff05ff0eff0fff0fff0fff05ff003003ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff0fff0fff05ff0f7d0f7d037d0f7d0f7d0f7d0f7d0f7d 63,
  .win .white (.node 7 5 none (.line 1) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff0fff05ff04ff02fe0eff0eff05ff0fff0fff0eff047f017f017e0031003100300fff003000010f01003110000f7d0f7d0f7d 3,
  .win .white (.node 27 17 none .knight (.knight 17) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0fff00290f810fff0fff0fff0fff0fff0fff0fff00290f800f7d0f7d0f7d0f7d0f7d0f7d0f001000 0,
  .lost .white (.line 4) []
    0x0f7d0f7d0f7d0f7d002000310020037d0fff0fff0fff0fff0eff0029002810000fff0fff0fff0fff05ff0eff0fff0eff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 48,
  .win .black (.node 33 49 none (.line 2) (.line 0) [])
    0x1f3d1f3d1f3d1f3d1f391f151f0d1f151fbf1fbf1fbf1fbf1fbf1f8e003f00401fbf1fbf1fbf1fbf1fbb1f9500011f951fbf1fbf1fbf1fbf1f97010008001fbb1fbf1fbf1fbf1f971fbf1fbf1f8e1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d 48,
  .lost .black (.line 1) [(4020, (.node 61 62 none (.line 0) (.line 1) []))]
    0x00400c010c001f0d1f0d1f0d1f0d1f0d1f910c011f851f941fbb1fbf1fbf1fbf1f9308001f8b1f921fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 63,
  .win .white (.node 38 54 none (.line 2) (.line 3) [])
    0x057d1000057d0e7d0f7d0f7d0f7d0f7d03ff0f8103ff03ff03ff03ff03ff03ff0040000105fe0eff0fff0fff0fff0fff0eff00200eff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0f7d037d0f7d0f7d0f7d0f7d0f7d0f7d 62,
  .lost .white (.line 1) [(967, (.node 21 7 none (.line 5) (.line 3) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0eff002000280fff0fff0fff0fff0fff000100290fff0fff0fff0fff0fff100000300f7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .black (.node 45 61 none (.line 2) (.line 0) [])
    0x1f0d1f0d003d00401f3d1f3d1f3d1f3d1fbb1f9500011f95003a1fbf1fbf1fbf1f971fbb080001001f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 60,
  .win .black (.node 40 49 none (.line 4) (.line 1) [])
    0x1f3d1f3d1f3d1f3d1f390a001f0d1f151fbf1fbf1fbf1fbf0c010040003f1f8f1fbf1fbf1fbf1fbf0c011f951f8f08001fbf1fbf1fbf1fbf0c001fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1f3d1f3d1f3d1f3d1f3d1f3d1f0d1f3d 50,
  .win .black (.node 11 9 none (.line 1) (.line 3) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1fbf1fbb1f9700401f971f8f1f8f1f8f1f8f08000001003f1f8f1f3d1f3d1f3d1f3d1f391f151f0d0a00 17,
  .win .white (.node 27 10 none .knight (.knight 10) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff00280fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0fff00040fff0fff0fff0fff0fff0fff0fff0fff00290fff0fff0fff0fff0fff0fff0fff0f8100290f800f7d0f7d0f7d0f7d0f7d0f7d0f001000 0,
  .win .black (.node 23 22 none (.line 1) (.line 5) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbb0c001fbb1fbf1fbf1fbf1fbf1fbf1f970c0100401fbb1fbf1fbf1fbf1fbf0800003f0c011f8f0a001fbf1fbf1fbf1f951f8f1f951fbb1fbf1fbf1fbf1fbf1f391f0d1f391f151f3d1f3d1f3d1f3d 29,
  .lost .black (.line 0) []
    0x1f3d1f3d0c00080000401f3d1f3d1f3d1fbf1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb0c011fbf1fbf1f971fbf1fbf1f8f1fbf0c011f971fbf1fbf1fbf1fbf1f8f1fbf0c001fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 59,
  .lost .black (.line 0) []
    0x1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb0a001f8f00161fbb0c001fbf1fbf1f0d1f0d0c0000401f3d1f3d1f3d1f3d 4,
  .lost .white (.line 6) [(911, (.node 22 14 none (.line 3) (.line 6) [])), (911, (.node 22 14 none (.line 3) (.line 6) []))]
    0x0f7d0f7d037d0f7d0f7d0f7d0f7d057d0fff0fff03ff0fff0fff0fff05ff0fff0fff0fff03ff0fff0fff05ff0fff0fff0fff0eff03ff0eff05ff0fff0fff0fff0eff017e02ff057f0eff0fff0fff0fff057f0020002802ff03ff03ff03ff03ff0eff002103ff01ff02ff03ff03ff03ff1000027d017d0e7d057d0f7d0f7d0f7d 7,
  .win .black (.node 5 7 none (.line 0) (.line 3) [])
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0a001fbf1fbf1fbf1fbf1fbf1fbf0a011fbf1fbf1fbf0a001fbf1fbf0a011fbf1fbf1fbf1fbf1fbf1fbb0a011fbf1fbf1fbf1fbf1fbf00400a011fbb1fbf1fbf1fbf1fbf1fbf003d00010c001f0d1f0d1f0d1f0d1f0d 15,
  .win .white (.node 34 33 none (.line 1) (.line 5) [])
    0x0f7d0f7d0f7d057d0f7d0f7d037d0f7d0fff0fff0fff0fff05ff0eff03ff0e800fff0fff0fff0fff0004057f03ff100003ff03ff03ff03ff03ff00200f8103ff0fff0fff0fff0fff0eff05ff03ff05ff0fff0fff0fff0fff05ff0eff03ff0eff0fff0fff0fff05ff0fff0fff03ff0fff0f7d0f7d057d0f7d0f7d0f7d037d0f7d 40,
  .win .white (.node 12 4 none (.line 3) (.line 0) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05ff05ff0fff0fff0fff0fff0fff05ff0fff0fff05ff000403fe0eff05ff00280fff0fff0eff057f0030057f0fff0fff0fff037d037d037d0f0110000f7d0f7d0f7d 3,
  .win .white (.node 42 24 none (.line 7) (.line 2) [])
    0x0f7d0f7d0f7d057d0f7d0f7d0f7d037d0fff0fff0fff0fff05ff0fff0fff03ff0fff0fff0fff0fff0fff00200eff03ff0fff0fff0fff0fff0fff0eff000103ff03ff03ff03ff03ff03ff03ff03ff0f810fff0fff0fff0fff0fff0eff002810000fff0fff0fff0fff0fff0fff0eff0fff0f7d0f7d0f7d0f7d0f7d0f7d00300f7d 16,
  .win .black (.node 40 33 none (.line 5) (.line 2) [])
    0x1f3d1f3d1f3d1f151f3d1f3d1f0d1f3d1fbf1fbf1fbf1fbf1f971fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbb1f971f8f08001f8f1f8f1f8f1f8f1f8f1f8f003f0c001fbf1fbf1fbf1fbf1fbb1f9500401f951fbf1fbf1fbf1fbf1f971fbb1fbf1fbb1fbf1fbf1fbf1f971fbf1fbf0a001fbf1f3d1f3d1f151f3d1f3d1f3d1f3d1f3d 25,
  .lost .black (.knight 53) []
    0x1f391f151f0d1f1500401f3d1f3d1f3d1f8f1f8f01000c000c010c001fbf1fbf1fbb1f951f8f1f951fbb1fbf1fbf1fbf1f971fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1f971f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 59,
  .lost .black (.line 3) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf0c001fbf1fbf1fbf1fbf1f961fbb1fbf0c011fbf1fbf1fbf1fbf1fbb0c0100401f971fbf1fbf1fbf1fbf1fbf0c000c001f8f1fbf1fbf1fbf1fbf1fbb1f951f8f1f951f3d1f3d1f3d1f3d1f151f391f0d1f39 25,
  .win .black (.node 51 54 none (.line 0) (.line 7) [])
    0x00401f0d1f151f391f3d1f3d1f3d1f3d1f8f003f0001000108001f8f1f8f1f8f1f9510001f951fbb1fbf1fbf1fbf1fbf1fbb1fbf1fbb1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f15 63,
  .win .black (.node 40 58 none (.line 4) (.line 1) [])
    0x1f3d1f3d1f3d00400c01003d1f0c1f3d1fbf1fbf1fbb0c010c010c0000011fbb1fbf1fbf1f971f931f8b1fbb1fbb08001fbf1f971f971fbf1f8f1fbf1fbf1fbf1f971f971fbf1fbf1f8f1fbf1fbf1fbf1f971fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f3d1f3d1f3d1f3d1f0d1f3d1f3d1f3d 60,
  .win .black (.node 1 0 none (.line 1) (.line 3) [])
    0x1f151f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f9710001fbb1fbf1fbf1fbf1fbf1fbf1fbf1f931f9300401f8f1f8f1f8f1f8f1f8f1f8b1f870c011f0d1f0d1f0d1f0d1f0d1f090800003d 16,
  .lost .black (.knight 22) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf1fbf01001fbf1fbf1fbf1fbf1fbf1fbf1fbf0c010c010c010c001fbf1fbf1fbf00400c010c010c010c001f3d1f3d1f3d 7,
  .win .white (.node 49 48 none (.line 1) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0e7d057d037d03ff03ff03ff03ff03ff03ff00300f810fff0fff0fff0fff0fff0004058010000fff0fff0fff0fff0fff0fff0e800fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 40,
  .lost .white (.line 6) []
    0x0f7d0f7d0030003100310020037d037d0fff0fff0fff0eff1000003105ff0eff0fff0fff0fff00300eff03ff0eff05ff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0f7d0f7d0f7d0f7d0f7d037d0f7d0f7d 51,
  .lost .black (.line 0) []
    0x1f3d1f3d1f3d1f3d1f3d1f3d1f3d1f151f971fbf1fbf1fbf1fbf1fbf1f971fbf1fbf1f971fbb1fbf1fbb1f971fbf1fbf1fbf1fbb1f970c000c011fbb1fbf1fbf1f8f1f8f1f8f0c0000401fbf1fbf1fbf1fbf1fbb1f951f8f1fbf1fbb1fbf1fbf1fbf1f971fbb1f8f08001fbf1fbf1fbf1f151f3d1f3d1f0d1f3d1f3d1f3d1f3d 27,
  .lost .white (.line 4) [(64, (.node 40 0 none (.line 3) (.line 1) []))]
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d037d0fff0fff0fff0fff0fff0fff0fff03ff0fff0fff0fff0fff0fff0fff0fff00300fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff0fff0fff0fff00010fff0fff0fff0fff002800280eff00010fff0fff0fff0fff0fff0fff002900010f7d0f7d0f7d0f7d0f7d0f7d0f7d1000 0,
  .win .black (.node 45 44 none (.line 1) (.line 0) [])
    0x1f3d1f151f391f0d1f391f151f3d1f3d1fbf1fbb1f971f8f1f971fbb1fbf1fbf1f8f1f8f0800003f00401fbf0a001fbf1fbf1fbb0a001f8f1f951fbb1fbf1fbf1fbf1fbf1fbb1f8f1fbb1f971fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1f971fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1f971f3d1f3d1f3d1f0d1f3d1f3d1f3d1f3d 43,
  .win .white (.node 29 15 none (.line 5) (.line 2) [])
    0x0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff05fe0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff03fe0eff00200fff0fff0fff0fff0fff03ff00010eff0fff0fff0fff0fff0fff0f8100310031003100300fff0fff0fff1000057d0e7d0f7d0f7d0f7d0f7d0f7d 7,
  .win .white (.node 60 59 none (.line 1) (.line 2) [])
    0x037d037d037d00300f01037d037d037d0fff0fff00200fff100000290eff0fff0fff0fff0fff0eff0fff0eff00200fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f7d0f7d0f7d0f7d0f7d0f7d0f7d0f7d 51,
  .win .white (.node 10 8 none (.line 1) (.line 3) [])
    0x0f7d057d0f7d0f7d0f7d0f7d0f7d0f7d0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0fff05ff00280fff0fff0fff0fff0fff0fff0fff05ff00290fff0fff0fff0fff0fff0fff0fff05ff0fff0fff0fff0fff0fff0fff0fff0eff057f10000fff0fff0fff0fff0030002000010f810f7d0f7d0f7d0f7d0f7d0e7d057d037d 16,
  .lost .black (.line 1) [(4020, (.node 61 62 none (.line 0) (.line 1) []))]
    0x00400c010c001f0d1f0d1f0d1f0d1f0d1f910c011f851f951fbb1fbf1fbf1fbf1f9308001f8b1f921f961fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1f3d1f3d1f0d1f3d1f3d1f3d1f3d1f3d 63,
  .lost .black (.line 4) []
    0x1f3d1f0d1f3d1f3d1f3d1f3d1f3d1f3d1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbf1f8f1fbf1fbf1fbf1fbf1fbf1fbf1fbb1f8f1fbb1fbf1fbf1fbf1fbf1fbf1f971f8f0a001fbb01001fbf1fbf1fbf1f8f08001f8f1f8f1f8f1f8f1f8f1f8f1f151f0d00401f391f3d1f3d1f3d1f3d 5]

theorem lib5_ok : lib5.all Entry.ok = true := by decide +kernel

end Chess.Box
