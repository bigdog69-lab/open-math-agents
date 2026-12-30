import Series

namespace FermionOffset.Pt27s29

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 85 1 29342813113834066795298816

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 78 1 9435810321575964758698,
   unpack 73 1 2245782809674912331398,
   unpack 68 1 272029178177427957279,
   unpack 71 1 399480314067149927121,
   unpack 64 1 17994758425141446294,
   unpack 57 1 129213072974477300,
   unpack 67 1 19376181546494382770,
   unpack 61 1 2051955179845752224,
   unpack 56 1 72025603373533396,
   unpack 53 1 8505365336423558,
   unpack 65 1 1780570287844197711,
   unpack 56 1 799766186595529,
   unpack 53 1 7363892987343751,
   unpack 50 1 988558883443267,
   unpack 45 1 5906274725601,
   unpack 61 1 300086468141994462,
   unpack 52 1 3404081905786495,
   unpack 50 1 1043096909199233,
   unpack 48 1 233743865782631,
   unpack 43 1 8231353367457,
   unpack 42 1 4381746287979,
   unpack 60 1 250800778030974276,
   unpack 53 1 764385406588040,
   unpack 49 1 128206590204742,
   unpack 42 1 3485978346961,
   unpack 43 1 1754028268267,
   unpack 39 1 450479623978,
   unpack 38 1 57691880152,
   unpack 56 1 8070109102411332,
   unpack 48 1 224821428988177,
   unpack 43 1 2024584889018,
   unpack 44 1 14714024143563,
   unpack 40 1 127017975048,
   unpack 39 1 429055691945,
   unpack 33 1 1202406387,
   unpack 33 1 7424643313,
   unpack 55 1 3965051603201744,
   unpack 48 1 41525696806806,
   unpack 45 1 4429038489469,
   unpack 41 1 1904496272542,
   unpack 39 1 25993160280,
   unpack 36 1 56290740424,
   unpack 33 1 197706195,
   unpack 29 1 425817996,
   unpack 29 1 31042649,
   unpack 53 1 1772208580597371,
   unpack 45 1 34863635508575,
   unpack 42 1 370426906655,
   unpack 41 1 1773273315078,
   unpack 37 1 20603311134,
   unpack 35 1 31292015767,
   unpack 29 1 76057733,
   unpack 30 1 849109557,
   unpack 25 1 29732835,
   unpack 26 1 55358791,
   unpack 51 1 205836869654577,
   unpack 45 1 33271738349920,
   unpack 42 1 881663831399,
   unpack 39 1 507433528654,
   unpack 36 1 3197744308,
   unpack 33 1 7749147002,
   unpack 30 1 105990112,
   unpack 26 1 66337931,
   unpack 25 1 1019123,
   unpack 20 1 977335,
   unpack 23 1 1420903,
   unpack 50 1 246458471901193,
   unpack 44 1 16943896537124,
   unpack 41 1 253055051568,
   unpack 38 1 272627586044,
   unpack 35 1 5114969314,
   unpack 32 1 4037664892,
   unpack 28 1 64711394,
   unpack 27 1 104475559,
   unpack 19 1 26480,
   unpack 23 1 7000285,
   unpack 18 1 45438,
   unpack 20 1 971957,
   unpack 49 1 79575823604366,
   unpack 44 1 14953407832136,
   unpack 41 1 534940530093,
   unpack 38 1 208202071810,
   unpack 34 1 1245930569,
   unpack 31 1 1770801544,
   unpack 27 1 12020550,
   unpack 24 1 15620482,
   unpack 23 1 905015,
   unpack 12 1 3430,
   unpack 20 1 73537,
   unpack 16 1 65102,
   unpack 18 1 37348,
   unpack 48 1 20496281178695,
   unpack 44 1 13525080826898,
   unpack 40 1 215648002025,
   unpack 37 1 110987343889,
   unpack 33 1 428768824,
   unpack 30 1 937520541,
   unpack 23 1 88395,
   unpack 24 1 16775529,
   unpack 17 1 98982,
   unpack 20 1 979241,
   unpack 12 1 4045,
   unpack 19 1 403707,
   unpack 14 1 12454,
   unpack 17 1 108715,
   unpack 48 1 49019178703240,
   unpack 43 1 7544146419611,
   unpack 39 1 79189318481,
   unpack 36 1 60834182757,
   unpack 32 1 69073785,
   unpack 29 1 440025891,
   unpack 25 1 1075134,
   unpack 22 1 3245524,
   unpack 21 1 169474,
   unpack 18 1 38319,
   unpack 19 1 86956,
   unpack 15 1 26916,
   unpack 17 1 14226,
   unpack 10 1 231,
   unpack 16 1 5864,
   unpack 48 1 68858961318849,
   unpack 43 1 6624052226413,
   unpack 38 1 35022098407,
   unpack 35 1 33570580485,
   unpack 31 1 139744638,
   unpack 28 1 213590313,
   unpack 24 1 40619,
   unpack 23 1 6930890,
   unpack 20 1 875391,
   unpack 20 1 882859,
   unpack 16 1 63861,
   unpack 18 1 226818,
   unpack 14 1 12762,
   unpack 16 1 65347,
   unpack 9 1 9,
   unpack 16 1 49957,
   unpack 47 1 177858850209,
   unpack 42 1 3818697285963,
   unpack 37 1 15077621532,
   unpack 34 1 16754192581,
   unpack 30 1 206646894,
   unpack 26 1 52162770,
   unpack 24 1 2215395,
   unpack 21 1 1854210,
   unpack 21 1 468474,
   unpack 18 1 208604,
   unpack 18 1 21539,
   unpack 16 1 54222,
   unpack 16 1 5098,
   unpack 14 1 16345,
   unpack 16 1 16221,
   unpack 10 1 846,
   unpack 15 1 3882,
   unpack 47 1 4871214956712,
   unpack 42 1 3431890096143,
   unpack 36 1 5715025617,
   unpack 34 1 13326568933,
   unpack 29 1 485420051,
   unpack 27 1 132686381,
   unpack 24 1 14330345,
   unpack 23 1 6417460,
   unpack 20 1 225156,
   unpack 20 1 936411,
   unpack 8 1 209,
   unpack 18 1 220016,
   unpack 14 1 13065,
   unpack 16 1 58216,
   unpack 12 1 3533,
   unpack 15 1 27647,
   unpack 13 1 874,
   unpack 15 1 24603,
   unpack 47 1 181131219434,
   unpack 41 1 2066810125259,
   unpack 36 1 6009113440,
   unpack 32 1 3848502726,
   unpack 28 1 221600769,
   unpack 27 1 100774077,
   unpack 23 1 97157,
   unpack 21 1 223439,
   unpack 22 1 976149,
   unpack 19 1 503007,
   unpack 18 1 3649,
   unpack 17 1 128332,
   unpack 16 1 8782,
   unpack 15 1 27687,
   unpack 15 1 5726,
   unpack 9 1 509,
   unpack 15 1 4244,
   unpack 14 1 12391,
   unpack 15 1 4716,
   unpack 48 1 70021771248884,
   unpack 41 1 1915489431208,
   unpack 36 1 143806841,
   unpack 28 1 26098774,
   unpack 29 1 66880574,
   unpack 26 1 50483542,
   unpack 22 1 809389,
   unpack 21 1 1706999,
   unpack 19 1 237,
   unpack 20 1 925040,
   unpack 17 1 9699,
   unpack 18 1 229458,
   unpack 15 1 7907,
   unpack 17 1 99426,
   unpack 15 1 5495,
   unpack 15 1 30169,
   unpack 15 1 6436,
   unpack 15 1 31169,
   unpack 15 1 8015,
   unpack 16 1 53147,
   unpack 48 1 68548529683347,
   unpack 41 1 1814834997310,
   unpack 37 1 18762670417,
   unpack 29 1 413957823,
   unpack 31 1 485693644,
   unpack 24 1 13940502,
   unpack 23 1 1925282,
   unpack 22 1 3434704,
   unpack 20 1 1000535,
   unpack 20 1 973078,
   unpack 18 1 22184,
   unpack 18 1 211031,
   unpack 17 1 20697,
   unpack 16 1 63396,
   unpack 17 1 23386,
   unpack 16 1 50979,
   unpack 16 1 11607,
   unpack 16 1 52165,
   unpack 13 1 153,
   unpack 15 1 27181,
   unpack 15 1 2706,
   unpack 47 1 4951771620822,
   unpack 41 1 1818601406989,
   unpack 38 1 41647063946,
   unpack 34 1 13498266906,
   unpack 32 1 884263210,
   unpack 28 1 210155689,
   unpack 24 1 3640303,
   unpack 20 1 973899,
   unpack 21 1 2073738,
   unpack 20 1 908263,
   unpack 19 1 56374,
   unpack 19 1 402968,
   unpack 17 1 18839,
   unpack 17 1 102395,
   unpack 17 1 9255,
   unpack 17 1 101515,
   unpack 12 1 202,
   unpack 16 1 64228,
   unpack 14 1 3379,
   unpack 13 1 591,
   unpack 16 1 65338,
   unpack 16 1 60672,
   unpack 48 1 61237652800094,
   unpack 41 1 2089784422519,
   unpack 39 1 68029066763,
   unpack 35 1 33793137826,
   unpack 33 1 1259994982,
   unpack 29 1 471233789,
   unpack 24 1 2232839,
   unpack 23 1 1792703,
   unpack 19 1 439048,
   unpack 17 1 16636,
   unpack 19 1 35559,
   unpack 20 1 803247,
   unpack 18 1 46742,
   unpack 14 1 15339,
   unpack 18 1 31731,
   unpack 18 1 213475,
   unpack 16 1 52354,
   unpack 17 1 116194,
   unpack 18 1 27592,
   unpack 16 1 58299,
   unpack 18 1 257618,
   unpack 18 1 226726,
   unpack 20 1 176811,
   unpack 49 1 32491791297019,
   unpack 43 1 6719961471798,
   unpack 40 1 169099546425,
   unpack 37 1 108101294815,
   unpack 34 1 2543039072,
   unpack 30 1 877131984,
   unpack 23 1 7046076,
   unpack 22 1 3776813,
   unpack 23 1 1543576,
   unpack 12 1 160,
   unpack 19 1 447888,
   unpack 21 1 1917971,
   unpack 21 1 424957,
   unpack 19 1 461964,
   unpack 20 1 191135,
   unpack 20 1 992216,
   unpack 20 1 260045,
   unpack 19 1 405431,
   unpack 20 1 185126,
   unpack 20 1 938388,
   unpack 19 1 95318,
   unpack 20 1 880002,
   unpack 19 1 105384,
   unpack 23 1 1846919,
   unpack 51 1 309934046522006,
   unpack 44 1 17028530092262,
   unpack 41 1 482083936844,
   unpack 38 1 219800304967,
   unpack 35 1 5815394807,
   unpack 31 1 2042725503,
   unpack 27 1 12585799,
   unpack 24 1 14706868,
   unpack 25 1 7010457,
   unpack 24 1 14871663,
   unpack 23 1 1727646,
   unpack 23 1 8027512,
   unpack 24 1 3495841,
   unpack 24 1 12620513,
   unpack 23 1 374941,
   unpack 23 1 8314945,
   unpack 24 1 4047377,
   unpack 23 1 8138974,
   unpack 23 1 678533,
   unpack 23 1 7886110,
   unpack 23 1 15520,
   unpack 24 1 13683498,
   unpack 23 1 439606,
   unpack 25 1 26083246,
   unpack 27 1 28052072,
   unpack 53 1 1113703147012418,
   unpack 47 1 107249687694230,
   unpack 42 1 236375532663,
   unpack 39 1 510494826528,
   unpack 37 1 32342570161,
   unpack 34 1 13228011157,
   unpack 31 1 314661981,
   unpack 28 1 223298752,
   unpack 27 1 13650861,
   unpack 27 1 116528329,
   unpack 26 1 7074768,
   unpack 26 1 55474236,
   unpack 26 1 5325197,
   unpack 26 1 63537993,
   unpack 26 1 4838372,
   unpack 26 1 59252564,
   unpack 26 1 8566304,
   unpack 26 1 65800141,
   unpack 27 1 31243876,
   unpack 26 1 59761114,
   unpack 25 1 5495373,
   unpack 26 1 15211120,
   unpack 28 1 204442379,
   unpack 29 1 99000264,
   unpack 31 1 1743450819,
   unpack 31 1 275949416,
   unpack 56 1 7377892524111268,
   unpack 49 1 482921992162425,
   unpack 45 1 2230029903355,
   unpack 42 1 3594453761637,
   unpack 40 1 253492796760,
   unpack 37 1 128840219285,
   unpack 36 1 11819600400,
   unpack 35 1 28926738775,
   unpack 34 1 456652341,
   unpack 34 1 13788297317,
   unpack 33 1 1170905076,
   unpack 32 1 4155884157,
   unpack 32 1 629111421,
   unpack 32 1 3453581672,
   unpack 32 1 935974583,
   unpack 32 1 3320435583,
   unpack 32 1 1029056617,
   unpack 31 1 2058827728,
   unpack 31 1 204956851,
   unpack 31 1 1911358186,
   unpack 31 1 38102347,
   unpack 32 1 3789985465,
   unpack 33 1 2092912153,
   unpack 32 1 3810555835,
   unpack 34 1 180340271,
   unpack 34 1 14754946225,
   unpack 38 1 272694267419]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 29 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 29 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 29 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 29 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 29 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 29 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 29 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 29 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 29 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 29 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 29 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 29 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 29 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 29 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 29 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 29 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 29 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 29 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 29 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 29 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 29 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 29 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 29 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 29 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 29 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 29 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 29 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 29 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 29 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s29

namespace FermionOffset.Pt27s30

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 91 1 2237940039285380274899124224

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 85 1 4400465252403327826096123,
   unpack 79 1 12283791147839106512586,
   unpack 75 1 31925440827395296585628,
   unpack 77 1 8542047602395268808038,
   unpack 71 1 2097277111329679550009,
   unpack 61 1 1946093479905103220,
   unpack 74 1 2848744415759970073283,
   unpack 68 1 236455405998070704942,
   unpack 63 1 9086497471303317063,
   unpack 60 1 1100632862009095779,
   unpack 72 1 1050650045742766852327,
   unpack 64 1 3914310836039006309,
   unpack 58 1 44395282250545058,
   unpack 52 1 653947548526196,
   unpack 54 1 2350467246034501,
   unpack 68 1 20403519057281758068,
   unpack 60 1 946660640353914211,
   unpack 58 1 220512632382663266,
   unpack 55 1 29859674010723448,
   unpack 50 1 945690874154588,
   unpack 49 1 551423091746599,
   unpack 66 1 6646447367737643275,
   unpack 60 1 132077714735316780,
   unpack 56 1 14479921176104066,
   unpack 50 1 228449395275647,
   unpack 50 1 261672664713343,
   unpack 46 1 54439548568860,
   unpack 44 1 1390322656974,
   unpack 62 1 981523790238098704,
   unpack 56 1 57505438998319228,
   unpack 50 1 125636704071241,
   unpack 50 1 919632793297521,
   unpack 47 1 6804314890112,
   unpack 45 1 27196517280624,
   unpack 42 1 1046082285379,
   unpack 38 1 216556640432,
   unpack 62 1 1108959864195815701,
   unpack 55 1 6874027560592667,
   unpack 52 1 1105271641686525,
   unpack 47 1 134371398225759,
   unpack 46 1 12395822407717,
   unpack 42 1 4164156125901,
   unpack 40 1 131561257446,
   unpack 35 1 31752776126,
   unpack 35 1 6443937448,
   unpack 59 1 105114951047702059,
   unpack 53 1 6761139956892800,
   unpack 49 1 61678270719702,
   unpack 47 1 125956823979893,
   unpack 44 1 3911285370479,
   unpack 42 1 3383357799964,
   unpack 37 1 8511381416,
   unpack 36 1 55234816769,
   unpack 30 1 1060836734,
   unpack 32 1 3352924561,
   unpack 58 1 65224738876704038,
   unpack 52 1 3830408121052381,
   unpack 48 1 15043472083166,
   unpack 46 1 54721530546633,
   unpack 43 1 1765937495365,
   unpack 39 1 539446980573,
   unpack 37 1 23409147271,
   unpack 32 1 3875903326,
   unpack 32 1 860589531,
   unpack 27 1 130303619,
   unpack 29 1 109498607,
   unpack 56 1 12666807623473704,
   unpack 51 1 2057752765152014,
   unpack 48 1 67503012371438,
   unpack 45 1 28381137872287,
   unpack 42 1 1089707441525,
   unpack 38 1 264199063958,
   unpack 35 1 1027947588,
   unpack 32 1 3388366023,
   unpack 30 1 162784278,
   unpack 29 1 439648388,
   unpack 25 1 26877211,
   unpack 27 1 110408874,
   unpack 56 1 8091872545841157,
   unpack 51 1 1725900359871528,
   unpack 47 1 15945042011014,
   unpack 44 1 14012581452100,
   unpack 41 1 447309379318,
   unpack 37 1 117349894175,
   unpack 35 1 8001264035,
   unpack 28 1 20585059,
   unpack 30 1 99768202,
   unpack 26 1 10587865,
   unpack 27 1 27927568,
   unpack 23 1 8039669,
   unpack 25 1 4779699,
   unpack 55 1 5464906513135312,
   unpack 50 1 992508657397317,
   unpack 46 1 4701456386382,
   unpack 43 1 8230588127313,
   unpack 40 1 267212088251,
   unpack 37 1 111074830514,
   unpack 32 1 916260220,
   unpack 31 1 1903282059,
   unpack 26 1 12108646,
   unpack 27 1 126874422,
   unpack 24 1 16602174,
   unpack 26 1 51009842,
   unpack 20 1 826479,
   unpack 24 1 14889644,
   unpack 54 1 595996986096893,
   unpack 50 1 869282454847983,
   unpack 45 1 28143176764,
   unpack 43 1 6696390287407,
   unpack 39 1 100852739047,
   unpack 35 1 30941420917,
   unpack 33 1 1632707555,
   unpack 27 1 102399671,
   unpack 28 1 12211619,
   unpack 23 1 496334,
   unpack 25 1 4077609,
   unpack 22 1 3974708,
   unpack 24 1 2406307,
   unpack 21 1 1920740,
   unpack 23 1 1353902,
   unpack 54 1 987672820956332,
   unpack 49 1 493452903521869,
   unpack 44 1 300958044426,
   unpack 42 1 3629821474987,
   unpack 37 1 9415223485,
   unpack 35 1 27181024582,
   unpack 31 1 405450969,
   unpack 30 1 837982815,
   unpack 26 1 60389037,
   unpack 27 1 103769233,
   unpack 24 1 13849484,
   unpack 25 1 26194815,
   unpack 21 1 1622850,
   unpack 23 1 7702051,
   unpack 19 1 500049,
   unpack 22 1 3695377,
   unpack 54 1 882873605283864,
   unpack 48 1 273650883823302,
   unpack 43 1 503097861768,
   unpack 41 1 1774261364992,
   unpack 36 1 14080807346,
   unpack 33 1 7133962196,
   unpack 31 1 63675307,
   unpack 24 1 3064003,
   unpack 28 1 63284401,
   unpack 22 1 991116,
   unpack 25 1 7627872,
   unpack 21 1 1817714,
   unpack 23 1 1420060,
   unpack 20 1 950118,
   unpack 22 1 636581,
   unpack 17 1 5200,
   unpack 21 1 65319,
   unpack 54 1 3869401813581306,
   unpack 48 1 236442303249460,
   unpack 43 1 2105451440421,
   unpack 39 1 516154449317,
   unpack 35 1 31993602193,
   unpack 34 1 13773265782,
   unpack 29 1 518812608,
   unpack 29 1 448003388,
   unpack 26 1 12415658,
   unpack 26 1 57912502,
   unpack 22 1 3866689,
   unpack 24 1 14302005,
   unpack 22 1 3364171,
   unpack 22 1 4135336,
   unpack 16 1 62237,
   unpack 22 1 3230732,
   unpack 19 1 21384,
   unpack 21 1 1786505,
   unpack 54 1 4354210439102358,
   unpack 48 1 224390855658172,
   unpack 43 1 1109035625541,
   unpack 37 1 16906296191,
   unpack 33 1 1107391827,
   unpack 33 1 6809980926,
   unpack 29 1 11463027,
   unpack 28 1 52873712,
   unpack 28 1 63004224,
   unpack 20 1 793817,
   unpack 24 1 1398501,
   unpack 22 1 3834901,
   unpack 22 1 901493,
   unpack 21 1 1632877,
   unpack 21 1 234031,
   unpack 19 1 494923,
   unpack 21 1 251610,
   unpack 20 1 810069,
   unpack 21 1 285738,
   unpack 53 1 439006701181693,
   unpack 48 1 216225342521543,
   unpack 43 1 392293548730,
   unpack 39 1 132298359160,
   unpack 35 1 2465380925,
   unpack 33 1 7816550212,
   unpack 29 1 441636509,
   unpack 25 1 30723871,
   unpack 25 1 4002172,
   unpack 25 1 28898947,
   unpack 22 1 243026,
   unpack 24 1 13132963,
   unpack 19 1 411968,
   unpack 22 1 3790190,
   unpack 21 1 183996,
   unpack 21 1 1629452,
   unpack 20 1 160935,
   unpack 21 1 1820698,
   unpack 19 1 95204,
   unpack 21 1 1787318,
   unpack 54 1 4139852770201481,
   unpack 47 1 130155546183914,
   unpack 43 1 32749855923,
   unpack 37 1 12072195049,
   unpack 37 1 15091845385,
   unpack 32 1 3228250350,
   unpack 31 1 363088636,
   unpack 27 1 27813710,
   unpack 26 1 63623752,
   unpack 25 1 27295546,
   unpack 25 1 3803774,
   unpack 24 1 13602768,
   unpack 23 1 1484281,
   unpack 23 1 6329961,
   unpack 23 1 705381,
   unpack 22 1 3845741,
   unpack 22 1 985144,
   unpack 22 1 3227871,
   unpack 22 1 726338,
   unpack 19 1 499794,
   unpack 19 1 443901,
   unpack 54 1 2932317821854980,
   unpack 47 1 117807426558064,
   unpack 44 1 3236909678771,
   unpack 39 1 548320766163,
   unpack 38 1 41090142874,
   unpack 33 1 7298982739,
   unpack 32 1 971526810,
   unpack 28 1 229443530,
   unpack 28 1 253021271,
   unpack 25 1 31745280,
   unpack 26 1 7031798,
   unpack 25 1 32984334,
   unpack 24 1 2823732,
   unpack 24 1 14469146,
   unpack 25 1 7688588,
   unpack 24 1 13914292,
   unpack 23 1 1450036,
   unpack 23 1 8124790,
   unpack 23 1 430329,
   unpack 22 1 3284899,
   unpack 23 1 7181995,
   unpack 23 1 8330196,
   unpack 55 1 8250777525388406,
   unpack 47 1 125787402861885,
   unpack 45 1 6980197432270,
   unpack 41 1 1985084818364,
   unpack 39 1 116133283992,
   unpack 30 1 964089174,
   unpack 31 1 199071554,
   unpack 30 1 807873505,
   unpack 28 1 203254562,
   unpack 26 1 11672196,
   unpack 27 1 18632505,
   unpack 26 1 62289810,
   unpack 25 1 3607447,
   unpack 25 1 31345706,
   unpack 26 1 13673026,
   unpack 25 1 31777581,
   unpack 25 1 5995053,
   unpack 25 1 29899972,
   unpack 25 1 1118314,
   unpack 25 1 28805287,
   unpack 22 1 3160585,
   unpack 25 1 29291696,
   unpack 27 1 32545119,
   unpack 56 1 17198720974941159,
   unpack 48 1 267390982668092,
   unpack 46 1 13532133756538,
   unpack 42 1 4265659723703,
   unpack 39 1 4260255744,
   unpack 33 1 378873071,
   unpack 30 1 1038739555,
   unpack 31 1 1975528961,
   unpack 28 1 5952511,
   unpack 27 1 14216955,
   unpack 28 1 55761377,
   unpack 28 1 228445204,
   unpack 27 1 13250006,
   unpack 27 1 125503558,
   unpack 27 1 1222568,
   unpack 27 1 127413495,
   unpack 27 1 11150843,
   unpack 27 1 124215710,
   unpack 27 1 9480332,
   unpack 27 1 129363576,
   unpack 27 1 16251738,
   unpack 27 1 130833453,
   unpack 28 1 55047545,
   unpack 25 1 5941771,
   unpack 57 1 29524666788972676,
   unpack 50 1 983068003624894,
   unpack 47 1 19818178442281,
   unpack 43 1 8716156664832,
   unpack 41 1 441120108852,
   unpack 35 1 31384644939,
   unpack 30 1 89118358,
   unpack 32 1 3835840194,
   unpack 31 1 247772332,
   unpack 30 1 904994323,
   unpack 30 1 92282619,
   unpack 30 1 1072955514,
   unpack 30 1 51210880,
   unpack 30 1 1013174089,
   unpack 30 1 41710350,
   unpack 30 1 1024135384,
   unpack 30 1 62756124,
   unpack 30 1 1035134782,
   unpack 30 1 71013694,
   unpack 30 1 1010086637,
   unpack 30 1 82605053,
   unpack 31 1 1688510932,
   unpack 21 1 1984231,
   unpack 31 1 2013095780,
   unpack 33 1 1616680298,
   unpack 59 1 142685440094419509,
   unpack 53 1 7352029838036016,
   unpack 49 1 13152447316635,
   unpack 45 1 29676027374865,
   unpack 43 1 825313149466,
   unpack 38 1 262758538074,
   unpack 36 1 6339917817,
   unpack 28 1 3696234,
   unpack 33 1 835082340,
   unpack 33 1 7016897093,
   unpack 32 1 29814161,
   unpack 33 1 6461923936,
   unpack 32 1 145252652,
   unpack 33 1 6462666318,
   unpack 33 1 2133587868,
   unpack 32 1 4261402357,
   unpack 32 1 96436858,
   unpack 33 1 6443019255,
   unpack 33 1 1970396222,
   unpack 33 1 6562070942,
   unpack 32 1 637122108,
   unpack 32 1 3942139991,
   unpack 33 1 1093496076,
   unpack 34 1 3049434807,
   unpack 29 1 32863069,
   unpack 38 1 61601646552,
   unpack 61 1 480561661446523065,
   unpack 56 1 65870189177826274,
   unpack 53 1 1482804187563746,
   unpack 47 1 137454951028333,
   unpack 47 1 32706913504657,
   unpack 44 1 14217448188004,
   unpack 42 1 538282015484,
   unpack 41 1 1844023498138,
   unpack 41 1 542581700880,
   unpack 40 1 898250508256,
   unpack 39 1 74339846597,
   unpack 38 1 252691635527,
   unpack 38 1 53524689916,
   unpack 38 1 207607157129,
   unpack 37 1 1888254124,
   unpack 37 1 131779723816,
   unpack 37 1 11741508871,
   unpack 37 1 115290169525,
   unpack 36 1 839689873,
   unpack 37 1 105283636091,
   unpack 37 1 17698913718,
   unpack 38 1 253858272655,
   unpack 39 1 124080370127,
   unpack 40 1 913316009482,
   unpack 39 1 66191811737,
   unpack 40 1 96116297702,
   unpack 47 1 24633494110415]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 30 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 30 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 30 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 30 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 30 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 30 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 30 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 30 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 30 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 30 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 30 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 30 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 30 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 30 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 30 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 30 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 30 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 30 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 30 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 30 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 30 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 30 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 30 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 30 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 30 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 30 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 30 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 30 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 30 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s30

namespace FermionOffset.Pt27s31

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 85 1 29342813113834066795298816

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 79 1 135273872067138006784562,
   unpack 73 1 735257853746532774353,
   unpack 68 1 290498838738202200895,
   unpack 70 1 155401140639294511741,
   unpack 65 1 29647037751016079349,
   unpack 54 1 16744238324024816,
   unpack 67 1 19320916795052420484,
   unpack 61 1 1813072030301236155,
   unpack 56 1 64305543965911748,
   unpack 54 1 13538568988727441,
   unpack 65 1 4431409858067949683,
   unpack 56 1 7961895104284040,
   unpack 54 1 3985266500695519,
   unpack 50 1 199266229243761,
   unpack 48 1 36011499150067,
   unpack 62 1 1051802418164278296,
   unpack 52 1 1020969188505435,
   unpack 48 1 258388344713901,
   unpack 48 1 221504129126041,
   unpack 43 1 185066056771,
   unpack 42 1 3683910515169,
   unpack 60 1 255123364548744382,
   unpack 53 1 172864171603337,
   unpack 49 1 55191658535684,
   unpack 45 1 5679386946935,
   unpack 43 1 2168376925236,
   unpack 37 1 18109961428,
   unpack 36 1 6580979785,
   unpack 54 1 1226551762054000,
   unpack 50 1 858472247266470,
   unpack 44 1 15435663505991,
   unpack 41 1 1760091383531,
   unpack 40 1 268208709356,
   unpack 35 1 26667071169,
   unpack 34 1 1722561631,
   unpack 28 1 234448024,
   unpack 54 1 2745753517199302,
   unpack 48 1 34270998250272,
   unpack 44 1 2992193723984,
   unpack 37 1 121908807621,
   unpack 38 1 38470153018,
   unpack 35 1 26665147769,
   unpack 33 1 2026440553,
   unpack 28 1 227763361,
   unpack 27 1 19204867,
   unpack 49 1 6664720972316,
   unpack 46 1 56225443522999,
   unpack 42 1 75816892674,
   unpack 39 1 537456004845,
   unpack 36 1 1845663543,
   unpack 34 1 13585354802,
   unpack 31 1 245181293,
   unpack 27 1 131077268,
   unpack 25 1 1360794,
   unpack 23 1 7389450,
   unpack 50 1 168271768365344,
   unpack 46 1 53933320239877,
   unpack 42 1 950202131179,
   unpack 39 1 433370738324,
   unpack 35 1 6460830129,
   unpack 33 1 6620540801,
   unpack 30 1 164797746,
   unpack 16 1 58138,
   unpack 26 1 16044138,
   unpack 21 1 334996,
   unpack 21 1 24656,
   unpack 50 1 130950567907359,
   unpack 45 1 26953494007673,
   unpack 41 1 531324416643,
   unpack 38 1 228907578883,
   unpack 33 1 1657509776,
   unpack 32 1 3752630634,
   unpack 27 1 23617661,
   unpack 26 1 57090352,
   unpack 23 1 1078716,
   unpack 22 1 3212133,
   unpack 19 1 492454,
   unpack 20 1 954233,
   unpack 50 1 243421287367341,
   unpack 44 1 15112160776836,
   unpack 40 1 226431447488,
   unpack 37 1 117976473235,
   unpack 33 1 1329868734,
   unpack 31 1 1836470538,
   unpack 28 1 64327140,
   unpack 24 1 15202205,
   unpack 24 1 4153073,
   unpack 21 1 415895,
   unpack 20 1 67685,
   unpack 18 1 3016,
   unpack 19 1 87856,
   unpack 49 1 67958631574768,
   unpack 44 1 13221659547784,
   unpack 39 1 30095340319,
   unpack 36 1 66561916857,
   unpack 32 1 825547442,
   unpack 31 1 1648742773,
   unpack 26 1 15190360,
   unpack 25 1 27106290,
   unpack 20 1 194323,
   unpack 21 1 1688690,
   unpack 19 1 517806,
   unpack 19 1 435577,
   unpack 17 1 122649,
   unpack 17 1 125607,
   unpack 49 1 127869695494618,
   unpack 43 1 7144972543977,
   unpack 39 1 81574231458,
   unpack 35 1 34254021637,
   unpack 32 1 850875567,
   unpack 29 1 519055392,
   unpack 27 1 33408931,
   unpack 20 1 905040,
   unpack 22 1 224146,
   unpack 20 1 177889,
   unpack 19 1 105619,
   unpack 18 1 43645,
   unpack 17 1 15771,
   unpack 15 1 3359,
   unpack 15 1 7793,
   unpack 48 1 66589836311755,
   unpack 42 1 4198896225449,
   unpack 38 1 15442706122,
   unpack 35 1 28470643035,
   unpack 30 1 54162625,
   unpack 29 1 489058653,
   unpack 21 1 253167,
   unpack 24 1 12991064,
   unpack 18 1 241804,
   unpack 19 1 443203,
   unpack 19 1 395335,
   unpack 18 1 215837,
   unpack 17 1 116652,
   unpack 16 1 64095,
   unpack 15 1 27772,
   unpack 14 1 15091,
   unpack 47 1 16118318305309,
   unpack 42 1 3572281809553,
   unpack 38 1 53722593382,
   unpack 34 1 14408842123,
   unpack 31 1 453342425,
   unpack 28 1 239946370,
   unpack 24 1 791919,
   unpack 21 1 1765310,
   unpack 21 1 356949,
   unpack 19 1 112767,
   unpack 17 1 2168,
   unpack 17 1 22016,
   unpack 16 1 7787,
   unpack 14 1 2462,
   unpack 12 1 3879,
   unpack 14 1 13259,
   unpack 13 1 6344,
   unpack 47 1 24582789924362,
   unpack 41 1 1973933752986,
   unpack 37 1 17090958607,
   unpack 32 1 4214583726,
   unpack 30 1 196366046,
   unpack 28 1 226181401,
   unpack 24 1 14347257,
   unpack 23 1 6982528,
   unpack 18 1 236355,
   unpack 19 1 397065,
   unpack 16 1 64234,
   unpack 15 1 26580,
   unpack 16 1 51016,
   unpack 15 1 31192,
   unpack 14 1 12724,
   unpack 14 1 14800,
   unpack 14 1 12760,
   unpack 12 1 3817,
   unpack 47 1 31629443705015,
   unpack 41 1 1796106639604,
   unpack 36 1 11072132953,
   unpack 31 1 90878482,
   unpack 30 1 252512951,
   unpack 27 1 101662554,
   unpack 21 1 78083,
   unpack 21 1 1814173,
   unpack 21 1 520966,
   unpack 17 1 10309,
   unpack 15 1 3673,
   unpack 15 1 5354,
   unpack 15 1 4148,
   unpack 13 1 6454,
   unpack 14 1 2758,
   unpack 14 1 13756,
   unpack 13 1 1850,
   unpack 12 1 3401,
   unpack 14 1 1363,
   unpack 45 1 759432526202,
   unpack 41 1 1787543120416,
   unpack 35 1 7236396903,
   unpack 31 1 196405186,
   unpack 28 1 48121372,
   unpack 26 1 55400140,
   unpack 22 1 351798,
   unpack 21 1 1637967,
   unpack 18 1 65226,
   unpack 14 1 13422,
   unpack 17 1 29031,
   unpack 16 1 61022,
   unpack 16 1 14928,
   unpack 16 1 55638,
   unpack 15 1 2792,
   unpack 15 1 30615,
   unpack 15 1 5866,
   unpack 14 1 12429,
   unpack 15 1 6415,
   unpack 13 1 7504,
   unpack 44 1 1070056343828,
   unpack 40 1 1088123753382,
   unpack 36 1 14314118497,
   unpack 30 1 74087730,
   unpack 26 1 15209581,
   unpack 26 1 61976068,
   unpack 24 1 3459617,
   unpack 21 1 402836,
   unpack 18 1 30779,
   unpack 18 1 235332,
   unpack 18 1 35619,
   unpack 18 1 245407,
   unpack 17 1 2906,
   unpack 17 1 130654,
   unpack 17 1 10051,
   unpack 17 1 108000,
   unpack 17 1 27724,
   unpack 16 1 56999,
   unpack 16 1 8739,
   unpack 15 1 29654,
   unpack 15 1 5300,
   unpack 45 1 1103122409872,
   unpack 40 1 998445970972,
   unpack 36 1 6439690130,
   unpack 31 1 1633177090,
   unpack 27 1 6010831,
   unpack 27 1 121419277,
   unpack 25 1 6537528,
   unpack 19 1 126944,
   unpack 19 1 494084,
   unpack 15 1 28225,
   unpack 19 1 19321,
   unpack 19 1 488373,
   unpack 19 1 122576,
   unpack 19 1 398420,
   unpack 19 1 111435,
   unpack 19 1 401565,
   unpack 18 1 12321,
   unpack 18 1 238903,
   unpack 18 1 22174,
   unpack 18 1 239736,
   unpack 18 1 44232,
   unpack 16 1 60251,
   unpack 46 1 14959299067722,
   unpack 41 1 1726989578405,
   unpack 37 1 29926781784,
   unpack 32 1 4004688501,
   unpack 30 1 230870788,
   unpack 28 1 220695624,
   unpack 25 1 5329010,
   unpack 22 1 3278008,
   unpack 19 1 519577,
   unpack 19 1 14438,
   unpack 20 1 38164,
   unpack 20 1 992322,
   unpack 19 1 46,
   unpack 20 1 812660,
   unpack 20 1 178764,
   unpack 20 1 861847,
   unpack 20 1 226272,
   unpack 20 1 828385,
   unpack 20 1 197851,
   unpack 20 1 882416,
   unpack 20 1 243064,
   unpack 18 1 241393,
   unpack 21 1 388802,
   unpack 46 1 3676092125489,
   unpack 41 1 1961636179233,
   unpack 38 1 66113795957,
   unpack 34 1 16292784506,
   unpack 31 1 78892608,
   unpack 29 1 431871396,
   unpack 27 1 33480364,
   unpack 25 1 27083779,
   unpack 22 1 3256675,
   unpack 21 1 21026,
   unpack 22 1 735669,
   unpack 22 1 3414464,
   unpack 21 1 188344,
   unpack 21 1 1907800,
   unpack 21 1 106268,
   unpack 21 1 2056957,
   unpack 21 1 92074,
   unpack 21 1 1900955,
   unpack 21 1 106664,
   unpack 22 1 3160332,
   unpack 22 1 1039574,
   unpack 21 1 1717329,
   unpack 18 1 238941,
   unpack 23 1 7919817,
   unpack 46 1 7961765487879,
   unpack 42 1 3402181739872,
   unpack 39 1 100331044280,
   unpack 36 1 59099558294,
   unpack 33 1 1033223986,
   unpack 30 1 971366356,
   unpack 28 1 6335207,
   unpack 27 1 112047052,
   unpack 19 1 36782,
   unpack 23 1 993876,
   unpack 24 1 3048701,
   unpack 24 1 14907791,
   unpack 24 1 3648381,
   unpack 24 1 12745415,
   unpack 24 1 3577392,
   unpack 24 1 13426525,
   unpack 24 1 3408627,
   unpack 24 1 13122413,
   unpack 24 1 4121188,
   unpack 24 1 13369020,
   unpack 24 1 1472496,
   unpack 24 1 13296795,
   unpack 24 1 13787509,
   unpack 25 1 7528917,
   unpack 26 1 7803221,
   unpack 50 1 152694221883355,
   unpack 43 1 6806071844282,
   unpack 40 1 91007291982,
   unpack 38 1 219195537225,
   unpack 35 1 6731747907,
   unpack 32 1 3690903823,
   unpack 30 1 102272757,
   unpack 29 1 409666158,
   unpack 25 1 3968644,
   unpack 26 1 15788399,
   unpack 24 1 704104,
   unpack 25 1 29129627,
   unpack 25 1 6474612,
   unpack 24 1 15130768,
   unpack 24 1 491244,
   unpack 25 1 25722598,
   unpack 25 1 6807641,
   unpack 24 1 16552012,
   unpack 24 1 2179024,
   unpack 24 1 14290182,
   unpack 26 1 13232696,
   unpack 26 1 59340098,
   unpack 26 1 58443216,
   unpack 29 1 1061670,
   unpack 31 1 1624058424,
   unpack 32 1 1059578328,
   unpack 54 1 2807347905253066,
   unpack 42 1 3996718377067,
   unpack 44 1 3791620731329,
   unpack 41 1 1671929907324,
   unpack 39 1 123334501648,
   unpack 36 1 52355148493,
   unpack 34 1 2492118534,
   unpack 32 1 4043317103,
   unpack 32 1 608837624,
   unpack 32 1 3271871243,
   unpack 31 1 261504220,
   unpack 31 1 1622644739,
   unpack 30 1 144808104,
   unpack 30 1 901247931,
   unpack 30 1 178423591,
   unpack 30 1 895519037,
   unpack 30 1 180555956,
   unpack 30 1 925092923,
   unpack 30 1 182282647,
   unpack 29 1 508768072,
   unpack 29 1 64812352,
   unpack 29 1 520978112,
   unpack 27 1 115642893,
   unpack 31 1 104935763,
   unpack 31 1 2129062437,
   unpack 33 1 7488574978,
   unpack 35 1 3794667363]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 31 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 31 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 31 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 31 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 31 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 31 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 31 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 31 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 31 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 31 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 31 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 31 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 31 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 31 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 31 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 31 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 31 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 31 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 31 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 31 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 31 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 31 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 31 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 31 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 31 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 31 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 31 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 31 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 31 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s31

namespace FermionOffset.Pt27s32

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 88 1 254742504910672534362390528

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 82 1 973044896937305527064797,
   unpack 77 1 32134125347527205461185,
   unpack 71 1 2321374906940571202541,
   unpack 74 1 3251756413023430553193,
   unpack 67 1 143128606972222069675,
   unpack 62 1 684053530791039417,
   unpack 70 1 84554538169736777288,
   unpack 64 1 18215838045455476311,
   unpack 58 1 239394691750545809,
   unpack 56 1 67779618514934122,
   unpack 69 1 131688716816552684519,
   unpack 60 1 257226014125271513,
   unpack 58 1 56645524091396556,
   unpack 54 1 2899687720782629,
   unpack 52 1 1093031065478808,
   unpack 64 1 2710001364741710124,
   unpack 54 1 15545516840835436,
   unpack 48 1 62283355336961,
   unpack 50 1 1085050881911024,
   unpack 47 1 16500507944476,
   unpack 44 1 17507805065266,
   unpack 63 1 1224894389566113661,
   unpack 57 1 24954811994639013,
   unpack 53 1 1906232141534266,
   unpack 49 1 139714062272598,
   unpack 46 1 13645718292093,
   unpack 41 1 94723446670,
   unpack 38 1 59935168561,
   unpack 57 1 9035787199973562,
   unpack 53 1 7050575397317153,
   unpack 48 1 214003878221957,
   unpack 34 1 14762593711,
   unpack 42 1 950467451713,
   unpack 38 1 7774791965,
   unpack 36 1 11451171039,
   unpack 32 1 676040906,
   unpack 57 1 25700524267937718,
   unpack 45 1 28159726681373,
   unpack 44 1 13210634518559,
   unpack 39 1 452965461098,
   unpack 40 1 247452081001,
   unpack 35 1 7065584344,
   unpack 35 1 3212276715,
   unpack 31 1 348200035,
   unpack 30 1 42311388,
   unpack 52 1 451708531804401,
   unpack 48 1 256081063509538,
   unpack 44 1 369867234891,
   unpack 41 1 1713905774075,
   unpack 38 1 68491970264,
   unpack 36 1 61758664450,
   unpack 34 1 3440222883,
   unpack 30 1 844204713,
   unpack 29 1 119775267,
   unpack 27 1 103804425,
   unpack 54 1 2227864809628621,
   unpack 49 1 429462373636462,
   unpack 43 1 1093572744464,
   unpack 41 1 2065862454311,
   unpack 33 1 1747811688,
   unpack 36 1 59134443835,
   unpack 33 1 2087703453,
   unpack 27 1 115015203,
   unpack 28 1 6812180,
   unpack 25 1 7305752,
   unpack 24 1 662840,
   unpack 53 1 551511456081254,
   unpack 48 1 229615673767509,
   unpack 44 1 3996575832336,
   unpack 41 1 1684114599123,
   unpack 35 1 5904000038,
   unpack 35 1 34244466825,
   unpack 29 1 469574102,
   unpack 29 1 469686715,
   unpack 25 1 704665,
   unpack 24 1 13680746,
   unpack 22 1 3425497,
   unpack 22 1 3919296,
   unpack 52 1 528493834806825,
   unpack 47 1 135359345214346,
   unpack 43 1 1202418693348,
   unpack 40 1 861035713615,
   unpack 36 1 3667636444,
   unpack 35 1 26871380615,
   unpack 30 1 90652185,
   unpack 27 1 128289827,
   unpack 27 1 33034840,
   unpack 24 1 3426632,
   unpack 22 1 549618,
   unpack 20 1 23529,
   unpack 20 1 113469,
   unpack 52 1 815194199496988,
   unpack 47 1 107227848724064,
   unpack 42 1 920845636732,
   unpack 39 1 463635016680,
   unpack 35 1 2314739701,
   unpack 34 1 14645905900,
   unpack 28 1 44802378,
   unpack 28 1 216645628,
   unpack 23 1 1412298,
   unpack 23 1 6495084,
   unpack 21 1 2013195,
   unpack 20 1 899186,
   unpack 18 1 204918,
   unpack 18 1 201527,
   unpack 52 1 1075006875823126,
   unpack 45 1 34942204310926,
   unpack 41 1 95597691058,
   unpack 38 1 267378091301,
   unpack 35 1 1872172744,
   unpack 33 1 7666510186,
   unpack 29 1 52062225,
   unpack 26 1 51236414,
   unpack 25 1 4182515,
   unpack 23 1 2006646,
   unpack 20 1 234717,
   unpack 18 1 29739,
   unpack 19 1 130075,
   unpack 18 1 57335,
   unpack 17 1 28195,
   unpack 51 1 503188165689058,
   unpack 45 1 29332367665738,
   unpack 41 1 75195499875,
   unpack 38 1 233765711935,
   unpack 35 1 6126374850,
   unpack 33 1 6505773527,
   unpack 24 1 15982710,
   unpack 27 1 103662521,
   unpack 21 1 1817574,
   unpack 21 1 1873671,
   unpack 21 1 1734536,
   unpack 20 1 854657,
   unpack 18 1 257104,
   unpack 17 1 126398,
   unpack 14 1 15843,
   unpack 16 1 53094,
   unpack 50 1 199172478696554,
   unpack 44 1 16533910875263,
   unpack 41 1 303408326445,
   unpack 37 1 122901217816,
   unpack 35 1 8214730271,
   unpack 32 1 3332325871,
   unpack 24 1 1869150,
   unpack 25 1 29235460,
   unpack 23 1 380484,
   unpack 22 1 1022759,
   unpack 19 1 119035,
   unpack 16 1 49627,
   unpack 15 1 2262,
   unpack 17 1 32077,
   unpack 15 1 3342,
   unpack 15 1 26327,
   unpack 12 1 4,
   unpack 50 1 264711188106624,
   unpack 43 1 7475983223670,
   unpack 40 1 146358222766,
   unpack 36 1 55398274195,
   unpack 34 1 3798024912,
   unpack 31 1 1788668866,
   unpack 26 1 54459891,
   unpack 26 1 56245903,
   unpack 19 1 125846,
   unpack 20 1 1006264,
   unpack 19 1 488394,
   unpack 17 1 119690,
   unpack 18 1 202056,
   unpack 17 1 99940,
   unpack 15 1 7365,
   unpack 14 1 15576,
   unpack 11 1 160,
   unpack 15 1 4349,
   unpack 49 1 26351896981127,
   unpack 42 1 3551928586617,
   unpack 39 1 130173783358,
   unpack 34 1 16091588608,
   unpack 33 1 1711489155,
   unpack 29 1 468193923,
   unpack 25 1 19344,
   unpack 23 1 7770990,
   unpack 22 1 22853,
   unpack 20 1 66256,
   unpack 19 1 30075,
   unpack 18 1 227096,
   unpack 18 1 24500,
   unpack 18 1 197939,
   unpack 18 1 41544,
   unpack 17 1 119949,
   unpack 17 1 10875,
   unpack 16 1 50848,
   unpack 17 1 21875,
   unpack 49 1 138553822079810,
   unpack 43 1 7640617902742,
   unpack 37 1 27387352995,
   unpack 35 1 27327388188,
   unpack 33 1 1439719404,
   unpack 26 1 56524498,
   unpack 26 1 14500616,
   unpack 22 1 825537,
   unpack 22 1 115326,
   unpack 20 1 128230,
   unpack 21 1 450341,
   unpack 20 1 907508,
   unpack 20 1 231131,
   unpack 20 1 793424,
   unpack 19 1 46266,
   unpack 19 1 461776,
   unpack 19 1 112407,
   unpack 18 1 261197,
   unpack 18 1 42837,
   unpack 18 1 199680,
   unpack 48 1 45108422601475,
   unpack 43 1 8752690969182,
   unpack 38 1 66137636902,
   unpack 35 1 26710737958,
   unpack 33 1 2028438863,
   unpack 25 1 27322589,
   unpack 26 1 8180964,
   unpack 22 1 3482328,
   unpack 22 1 3310726,
   unpack 21 1 1887191,
   unpack 22 1 995310,
   unpack 21 1 1810757,
   unpack 21 1 504103,
   unpack 21 1 1629138,
   unpack 20 1 9315,
   unpack 20 1 967268,
   unpack 20 1 150744,
   unpack 20 1 883577,
   unpack 20 1 226831,
   unpack 20 1 805484,
   unpack 19 1 1103,
   unpack 47 1 3012920979884,
   unpack 43 1 7490020507821,
   unpack 39 1 89641648176,
   unpack 35 1 26910845601,
   unpack 32 1 420999439,
   unpack 29 1 500837912,
   unpack 24 1 2364532,
   unpack 24 1 14714734,
   unpack 21 1 1678579,
   unpack 18 1 240081,
   unpack 22 1 176447,
   unpack 22 1 3415689,
   unpack 21 1 91673,
   unpack 21 1 2088642,
   unpack 22 1 1047936,
   unpack 21 1 1991955,
   unpack 21 1 218889,
   unpack 21 1 1911293,
   unpack 21 1 194956,
   unpack 21 1 1654543,
   unpack 21 1 280883,
   unpack 21 1 1929438,
   unpack 48 1 1041556024129,
   unpack 43 1 7659326446550,
   unpack 40 1 194531113816,
   unpack 37 1 103187185507,
   unpack 32 1 228275369,
   unpack 29 1 59369520,
   unpack 23 1 1458358,
   unpack 26 1 56132599,
   unpack 22 1 3212305,
   unpack 20 1 990016,
   unpack 23 1 1522642,
   unpack 23 1 6364071,
   unpack 22 1 431506,
   unpack 22 1 3809573,
   unpack 22 1 244083,
   unpack 22 1 3698049,
   unpack 22 1 611503,
   unpack 22 1 3733837,
   unpack 22 1 671050,
   unpack 22 1 3364267,
   unpack 22 1 618592,
   unpack 22 1 3318176,
   unpack 22 1 844088,
   unpack 50 1 160269665046012,
   unpack 44 1 14715427802775,
   unpack 41 1 458375328004,
   unpack 37 1 136658222571,
   unpack 33 1 1466252170,
   unpack 31 1 422622442,
   unpack 26 1 5633106,
   unpack 27 1 123255651,
   unpack 20 1 1024152,
   unpack 19 1 76601,
   unpack 24 1 3840387,
   unpack 23 1 8182747,
   unpack 23 1 644038,
   unpack 23 1 7740688,
   unpack 23 1 584252,
   unpack 23 1 7710793,
   unpack 23 1 644473,
   unpack 23 1 7788245,
   unpack 23 1 849668,
   unpack 23 1 7593468,
   unpack 23 1 380309,
   unpack 23 1 8094503,
   unpack 23 1 1617998,
   unpack 22 1 4110734,
   unpack 52 1 678915034843620,
   unpack 45 1 29318111517059,
   unpack 42 1 1091861902114,
   unpack 38 1 237460375344,
   unpack 34 1 3355499788,
   unpack 32 1 3624992702,
   unpack 31 1 403328257,
   unpack 29 1 534776111,
   unpack 26 1 4248482,
   unpack 24 1 3152348,
   unpack 24 1 1203644,
   unpack 25 1 27685501,
   unpack 25 1 1064236,
   unpack 25 1 30254624,
   unpack 25 1 5686218,
   unpack 25 1 28162128,
   unpack 25 1 3434807,
   unpack 25 1 29722364,
   unpack 25 1 4138283,
   unpack 25 1 27039141,
   unpack 24 1 839484,
   unpack 26 1 50587504,
   unpack 27 1 25478523,
   unpack 25 1 31373943,
   unpack 24 1 15743204,
   unpack 55 1 7990195218139698,
   unpack 48 1 238443774236718,
   unpack 44 1 1186835922178,
   unpack 41 1 1952096481550,
   unpack 38 1 68107261409,
   unpack 36 1 61572900863,
   unpack 35 1 7455558584,
   unpack 33 1 6575174767,
   unpack 29 1 89183406,
   unpack 28 1 33615451,
   unpack 28 1 227950919,
   unpack 26 1 300007,
   unpack 27 1 20061611,
   unpack 25 1 27437866,
   unpack 25 1 28370200,
   unpack 26 1 13208205,
   unpack 26 1 15989670,
   unpack 26 1 51203596,
   unpack 25 1 33265204,
   unpack 26 1 16358570,
   unpack 27 1 103201689,
   unpack 28 1 233740924,
   unpack 29 1 2458003,
   unpack 30 1 837002008,
   unpack 29 1 21645164,
   unpack 33 1 7029213738,
   unpack 58 1 32061947675129638,
   unpack 51 1 1790161819830846,
   unpack 47 1 4372941848613,
   unpack 44 1 16140910202213,
   unpack 42 1 888498793252,
   unpack 40 1 863014326937,
   unpack 38 1 56903986695,
   unpack 35 1 29440291061,
   unpack 32 1 836605135,
   unpack 32 1 3998498432,
   unpack 33 1 2048163727,
   unpack 33 1 6480442390,
   unpack 32 1 134771033,
   unpack 33 1 6515174155,
   unpack 32 1 322659388,
   unpack 32 1 4141497466,
   unpack 33 1 2056279033,
   unpack 33 1 6674864285,
   unpack 32 1 280054888,
   unpack 32 1 3425893064,
   unpack 32 1 247051118,
   unpack 33 1 7131605533,
   unpack 33 1 460340967,
   unpack 34 1 13625747149,
   unpack 34 1 1709486367,
   unpack 35 1 32263211505,
   unpack 39 1 45852146770]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 32 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 32 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 32 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 32 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 32 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 32 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 32 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 32 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 32 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 32 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 32 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 32 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 32 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 32 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 32 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 32 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 32 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 32 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 32 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 32 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 32 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 32 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 32 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 32 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 32 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 32 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 32 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 32 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 32 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s32

namespace FermionOffset.Pt27s33

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 91 1 2237940039285380274899124224

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 85 1 5609232809334084716722890,
   unpack 80 1 182208168878116024475466,
   unpack 75 1 28744677844893146137494,
   unpack 77 1 2987186752756480183690,
   unpack 70 1 976003083286734405876,
   unpack 66 1 13927498652952141403,
   unpack 74 1 4172619330457646290299,
   unpack 68 1 263993045995300845848,
   unpack 60 1 1007636495234824339,
   unpack 59 1 511873694805932429,
   unpack 72 1 731921687099339397780,
   unpack 64 1 3351647431535973391,
   unpack 61 1 203066342783207778,
   unpack 57 1 13730591668265955,
   unpack 55 1 6854782529533410,
   unpack 66 1 4931330614298980600,
   unpack 60 1 1123421623087074441,
   unpack 54 1 17979513588998040,
   unpack 53 1 7586941356153197,
   unpack 50 1 149174320091233,
   unpack 47 1 113082728475790,
   unpack 66 1 4186702912836431241,
   unpack 60 1 139560020209329663,
   unpack 56 1 11338735254618556,
   unpack 52 1 977938495344857,
   unpack 49 1 77879897635685,
   unpack 44 1 830342901728,
   unpack 39 1 37352944621,
   unpack 61 1 429406048048736302,
   unpack 56 1 65314339041081822,
   unpack 51 1 1824581435016288,
   unpack 42 1 909998281186,
   unpack 45 1 4302375541647,
   unpack 42 1 758949056302,
   unpack 39 1 54992608512,
   unpack 31 1 1744993325,
   unpack 60 1 128340041890492103,
   unpack 53 1 8122663239099954,
   unpack 49 1 461092642427822,
   unpack 45 1 31187383906568,
   unpack 42 1 432415979432,
   unpack 39 1 82410297169,
   unpack 38 1 18104661080,
   unpack 35 1 2373506248,
   unpack 34 1 2387428440,
   unpack 57 1 7568715827647425,
   unpack 51 1 2081160378589509,
   unpack 47 1 23308944900338,
   unpack 45 1 26871845818128,
   unpack 37 1 125604410136,
   unpack 40 1 875447499820,
   unpack 36 1 12047283665,
   unpack 33 1 7891395845,
   unpack 31 1 35203591,
   unpack 31 1 1717103702,
   unpack 57 1 14715429462773273,
   unpack 52 1 3504522339389736,
   unpack 46 1 11284800916288,
   unpack 44 1 15141209523056,
   unpack 38 1 3904720945,
   unpack 39 1 498294414999,
   unpack 36 1 15571820087,
   unpack 31 1 1867461983,
   unpack 32 1 818995875,
   unpack 26 1 8165566,
   unpack 28 1 54185520,
   unpack 56 1 9050310677421478,
   unpack 51 1 1881536289919450,
   unpack 46 1 2657860833969,
   unpack 43 1 7372206235408,
   unpack 39 1 30630918873,
   unpack 39 1 419336016549,
   unpack 33 1 1202555150,
   unpack 32 1 4205755035,
   unpack 29 1 54024315,
   unpack 28 1 222608622,
   unpack 24 1 13493907,
   unpack 24 1 14569666,
   unpack 55 1 4937574352401863,
   unpack 50 1 1089089624571237,
   unpack 46 1 9832285285926,
   unpack 42 1 3477733144477,
   unpack 40 1 236431690030,
   unpack 37 1 136242267275,
   unpack 33 1 530810003,
   unpack 30 1 923936414,
   unpack 30 1 245220638,
   unpack 26 1 13213934,
   unpack 25 1 7349725,
   unpack 24 1 2659059,
   unpack 24 1 4162840,
   unpack 55 1 8899015099195705,
   unpack 50 1 877783542966974,
   unpack 45 1 5299379551458,
   unpack 42 1 3481387642790,
   unpack 39 1 58138880187,
   unpack 37 1 116309304016,
   unpack 30 1 152301687,
   unpack 31 1 1741265448,
   unpack 26 1 1590545,
   unpack 26 1 54573294,
   unpack 25 1 25536767,
   unpack 22 1 3358589,
   unpack 21 1 124458,
   unpack 21 1 1794491,
   unpack 54 1 959224521486809,
   unpack 48 1 261865937575148,
   unpack 44 1 655930049092,
   unpack 41 1 2142906294840,
   unpack 39 1 104606009770,
   unpack 36 1 61325119185,
   unpack 32 1 862749556,
   unpack 29 1 458028428,
   unpack 28 1 45358718,
   unpack 25 1 5613542,
   unpack 21 1 317213,
   unpack 21 1 252876,
   unpack 22 1 157956,
   unpack 19 1 69164,
   unpack 21 1 517531,
   unpack 53 1 34011764703908,
   unpack 47 1 118982918455590,
   unpack 44 1 2648894144678,
   unpack 41 1 1867180778625,
   unpack 38 1 27231841356,
   unpack 36 1 52904141616,
   unpack 29 1 92899072,
   unpack 30 1 865736211,
   unpack 22 1 109466,
   unpack 25 1 25619740,
   unpack 24 1 13801162,
   unpack 23 1 6300933,
   unpack 18 1 21456,
   unpack 20 1 830304,
   unpack 18 1 8570,
   unpack 19 1 492038,
   unpack 53 1 1728657991334678,
   unpack 46 1 68187635743380,
   unpack 44 1 4188720093301,
   unpack 40 1 984101536309,
   unpack 38 1 51593761883,
   unpack 34 1 15705011562,
   unpack 30 1 18671049,
   unpack 28 1 215479974,
   unpack 27 1 28874323,
   unpack 24 1 1004629,
   unpack 21 1 125642,
   unpack 20 1 1010174,
   unpack 20 1 43086,
   unpack 18 1 18273,
   unpack 19 1 6076,
   unpack 15 1 4684,
   unpack 18 1 4373,
   unpack 52 1 101367990528272,
   unpack 46 1 58216012280566,
   unpack 43 1 1529262838088,
   unpack 40 1 848535941808,
   unpack 37 1 17060333667,
   unpack 33 1 7888614707,
   unpack 24 1 14941575,
   unpack 28 1 257114209,
   unpack 21 1 1808357,
   unpack 22 1 4158659,
   unpack 21 1 1801427,
   unpack 22 1 3950606,
   unpack 19 1 417890,
   unpack 19 1 514923,
   unpack 19 1 98083,
   unpack 19 1 474453,
   unpack 13 1 7297,
   unpack 18 1 221836,
   unpack 53 1 2171684563037786,
   unpack 45 1 27115944339487,
   unpack 42 1 288113046484,
   unpack 39 1 499323600695,
   unpack 37 1 33442075183,
   unpack 32 1 3230664060,
   unpack 28 1 20599266,
   unpack 26 1 53499649,
   unpack 25 1 1637368,
   unpack 23 1 445703,
   unpack 23 1 1042839,
   unpack 22 1 3548214,
   unpack 21 1 252952,
   unpack 20 1 960678,
   unpack 21 1 435241,
   unpack 20 1 810510,
   unpack 20 1 140278,
   unpack 19 1 441615,
   unpack 19 1 78971,
   unpack 52 1 592766733258022,
   unpack 44 1 15304542313184,
   unpack 42 1 1046973051370,
   unpack 39 1 486624414653,
   unpack 36 1 16526100942,
   unpack 32 1 3899413355,
   unpack 28 1 240375260,
   unpack 27 1 114744892,
   unpack 22 1 3258423,
   unpack 23 1 7929936,
   unpack 24 1 3512294,
   unpack 23 1 7638455,
   unpack 22 1 588382,
   unpack 22 1 3766703,
   unpack 22 1 818754,
   unpack 22 1 3172878,
   unpack 21 1 366826,
   unpack 21 1 1785662,
   unpack 21 1 325042,
   unpack 20 1 1041349,
   unpack 51 1 6197043485567,
   unpack 45 1 29746825094767,
   unpack 41 1 251139304463,
   unpack 39 1 433962876305,
   unpack 35 1 2238781572,
   unpack 32 1 3848029285,
   unpack 28 1 16951963,
   unpack 26 1 65006946,
   unpack 22 1 763684,
   unpack 24 1 14131312,
   unpack 25 1 6132853,
   unpack 24 1 15272099,
   unpack 24 1 4052433,
   unpack 23 1 7961657,
   unpack 23 1 988870,
   unpack 23 1 6664225,
   unpack 22 1 83852,
   unpack 22 1 3742093,
   unpack 22 1 555101,
   unpack 22 1 3650081,
   unpack 22 1 428984,
   unpack 51 1 215066131974920,
   unpack 46 1 58651680894382,
   unpack 42 1 1021561997434,
   unpack 38 1 274423663323,
   unpack 35 1 6177321057,
   unpack 32 1 3610189573,
   unpack 29 1 24512859,
   unpack 26 1 52983787,
   unpack 24 1 3750200,
   unpack 24 1 16750588,
   unpack 25 1 3936240,
   unpack 25 1 25199909,
   unpack 24 1 1993899,
   unpack 24 1 14061992,
   unpack 24 1 3622712,
   unpack 23 1 8085065,
   unpack 23 1 1028081,
   unpack 23 1 6941534,
   unpack 23 1 1789890,
   unpack 22 1 4129935,
   unpack 22 1 1040338,
   unpack 23 1 7706626,
   unpack 52 1 781871946537704,
   unpack 47 1 112147158383287,
   unpack 43 1 1605953981872,
   unpack 39 1 470316783180,
   unpack 34 1 145251505,
   unpack 32 1 4100423802,
   unpack 29 1 42435980,
   unpack 27 1 124048084,
   unpack 24 1 1399808,
   unpack 24 1 13540048,
   unpack 24 1 996953,
   unpack 24 1 13940059,
   unpack 23 1 44470,
   unpack 23 1 7746181,
   unpack 23 1 1334964,
   unpack 23 1 6428576,
   unpack 22 1 246837,
   unpack 22 1 3527860,
   unpack 21 1 35021,
   unpack 22 1 3212779,
   unpack 21 1 68757,
   unpack 22 1 50803,
   unpack 21 1 80120,
   unpack 53 1 1961799061999980,
   unpack 48 1 219567121164252,
   unpack 44 1 2588638645863,
   unpack 40 1 935198561623,
   unpack 36 1 9288675906,
   unpack 33 1 6788629220,
   unpack 31 1 377122368,
   unpack 30 1 896459287,
   unpack 27 1 25841475,
   unpack 23 1 6564368,
   unpack 25 1 3893743,
   unpack 24 1 16582202,
   unpack 24 1 804988,
   unpack 24 1 16519901,
   unpack 24 1 3336710,
   unpack 23 1 8114316,
   unpack 23 1 1452446,
   unpack 22 1 3638955,
   unpack 20 1 14495,
   unpack 22 1 859614,
   unpack 18 1 209441,
   unpack 21 1 1969348,
   unpack 24 1 15698581,
   unpack 25 1 7571517,
   unpack 55 1 4791001633596243,
   unpack 49 1 545795759609746,
   unpack 46 1 16246632366178,
   unpack 42 1 3436278186667,
   unpack 38 1 65848086529,
   unpack 36 1 53678512275,
   unpack 34 1 1002786783,
   unpack 33 1 7021000071,
   unpack 30 1 178242636,
   unpack 23 1 1914923,
   unpack 23 1 2022823,
   unpack 26 1 50658355,
   unpack 27 1 23152204,
   unpack 27 1 108638225,
   unpack 26 1 10084009,
   unpack 25 1 32188534,
   unpack 26 1 16322803,
   unpack 26 1 52683400,
   unpack 25 1 6551179,
   unpack 24 1 271994,
   unpack 26 1 54992105,
   unpack 26 1 52982189,
   unpack 28 1 46997783,
   unpack 28 1 242101633,
   unpack 29 1 80383998,
   unpack 58 1 12732911641562746,
   unpack 52 1 3788964055727856,
   unpack 48 1 29504891147621,
   unpack 45 1 26393932728075,
   unpack 40 1 235053903873,
   unpack 39 1 492505885230,
   unpack 37 1 8075313545,
   unpack 35 1 30334145745,
   unpack 32 1 922550868,
   unpack 30 1 1014625802,
   unpack 24 1 14952603,
   unpack 29 1 32443515,
   unpack 28 1 206862544,
   unpack 27 1 117512451,
   unpack 27 1 968042,
   unpack 21 1 1673174,
   unpack 27 1 121600004,
   unpack 25 1 4956316,
   unpack 27 1 21839575,
   unpack 27 1 112708915,
   unpack 27 1 107639672,
   unpack 28 1 50609615,
   unpack 30 1 36426356,
   unpack 31 1 1946667210,
   unpack 31 1 149202145,
   unpack 34 1 1605404690,
   unpack 61 1 172630347468486768,
   unpack 54 1 16938046971901912,
   unpack 51 1 374159275523929,
   unpack 47 1 134131234654216,
   unpack 44 1 3094855660339,
   unpack 42 1 4176868335694,
   unpack 40 1 211763626717,
   unpack 37 1 121096424825,
   unpack 34 1 2621667023,
   unpack 34 1 14065532591,
   unpack 35 1 5452465920,
   unpack 35 1 30194856061,
   unpack 35 1 5275383428,
   unpack 35 1 28060253254,
   unpack 35 1 6237404111,
   unpack 35 1 28653840517,
   unpack 35 1 5500043891,
   unpack 35 1 28507543067,
   unpack 35 1 6244551944,
   unpack 35 1 28816543191,
   unpack 35 1 4473023817,
   unpack 35 1 29070803648,
   unpack 35 1 8177467358,
   unpack 35 1 25962117536,
   unpack 33 1 1960616737,
   unpack 34 1 15774402156,
   unpack 37 1 109109254818]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 33 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 33 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 33 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 33 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 33 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 33 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 33 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 33 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 33 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 33 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 33 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 33 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 33 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 33 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 33 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 33 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 33 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 33 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 33 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 33 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 33 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 33 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 33 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 33 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 33 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 33 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 33 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 33 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 33 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s33

namespace FermionOffset.Pt27s34

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 91 1 2237940039285380274899124224

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 85 1 6072319889258867712883309,
   unpack 80 1 177525520062062570474109,
   unpack 74 1 17586034701214720913811,
   unpack 78 1 70496457248269371127683,
   unpack 69 1 533807017293028454937,
   unpack 67 1 36302706428991285091,
   unpack 74 1 4257437696044050631111,
   unpack 68 1 270696952197345049410,
   unpack 57 1 21891271958809984,
   unpack 59 1 481931719986774829,
   unpack 72 1 858191727829591455760,
   unpack 64 1 495300958054923854,
   unpack 61 1 207917982757779086,
   unpack 57 1 21352321982132659,
   unpack 55 1 8391248513290826,
   unpack 67 1 26726817976735199123,
   unpack 62 1 3766542222102145738,
   unpack 55 1 7719539712788773,
   unpack 50 1 938414715557208,
   unpack 51 1 419774015641205,
   unpack 45 1 29774210121508,
   unpack 66 1 9373038814760964935,
   unpack 60 1 195568701588253825,
   unpack 56 1 17327785220784217,
   unpack 51 1 141557003283483,
   unpack 48 1 11763911619945,
   unpack 44 1 1208310950861,
   unpack 41 1 323505011959,
   unpack 61 1 429268017264865352,
   unpack 56 1 61161099294493662,
   unpack 51 1 1732711869052474,
   unpack 44 1 3941059108331,
   unpack 45 1 8019916974754,
   unpack 41 1 233354233272,
   unpack 39 1 96959484201,
   unpack 36 1 53939033569,
   unpack 60 1 261714936627112339,
   unpack 53 1 7511887635040276,
   unpack 48 1 262249795250057,
   unpack 45 1 29266617354630,
   unpack 41 1 129123610031,
   unpack 35 1 30352812938,
   unpack 38 1 43416020913,
   unpack 33 1 870408431,
   unpack 34 1 2542057478,
   unpack 58 1 45092183234588543,
   unpack 52 1 3701196169464129,
   unpack 46 1 3334214486733,
   unpack 45 1 27264340642173,
   unpack 40 1 963524888130,
   unpack 40 1 900650016338,
   unpack 36 1 11648933141,
   unpack 34 1 14392750383,
   unpack 31 1 456166519,
   unpack 31 1 1720417613,
   unpack 57 1 28320795308872206,
   unpack 51 1 2140512389235855,
   unpack 46 1 1111341321428,
   unpack 43 1 6969782108491,
   unpack 40 1 181534465031,
   unpack 39 1 432923487736,
   unpack 36 1 9758714548,
   unpack 30 1 873396804,
   unpack 31 1 90259441,
   unpack 25 1 30989493,
   unpack 28 1 41521555,
   unpack 55 1 6403834296543892,
   unpack 50 1 995305253376197,
   unpack 46 1 15477080852685,
   unpack 42 1 4074330111426,
   unpack 40 1 266696009632,
   unpack 38 1 224611062260,
   unpack 35 1 7899767630,
   unpack 31 1 1977891050,
   unpack 29 1 80920918,
   unpack 28 1 225087272,
   unpack 22 1 4192079,
   unpack 24 1 15880397,
   unpack 55 1 3776907717088117,
   unpack 50 1 890564800161873,
   unpack 45 1 3380088926835,
   unpack 42 1 3338360537851,
   unpack 40 1 260109282764,
   unpack 37 1 108610942652,
   unpack 34 1 2979540588,
   unpack 28 1 257135920,
   unpack 29 1 88140681,
   unpack 23 1 1802394,
   unpack 25 1 4855946,
   unpack 24 1 1840585,
   unpack 23 1 262289,
   unpack 54 1 1780604627826570,
   unpack 49 1 510407796308730,
   unpack 44 1 1757141634937,
   unpack 42 1 3386503269938,
   unpack 39 1 84328388130,
   unpack 36 1 67251249812,
   unpack 33 1 2069860406,
   unpack 30 1 908431216,
   unpack 26 1 3563105,
   unpack 26 1 57827173,
   unpack 25 1 26018541,
   unpack 23 1 7817260,
   unpack 22 1 3385035,
   unpack 22 1 3593360,
   unpack 54 1 4045735470473426,
   unpack 48 1 216984003239353,
   unpack 44 1 3281729348621,
   unpack 41 1 1909780130104,
   unpack 39 1 113062648011,
   unpack 36 1 52967983710,
   unpack 33 1 1922970267,
   unpack 28 1 255768530,
   unpack 27 1 13070724,
   unpack 23 1 417606,
   unpack 21 1 62734,
   unpack 21 1 361937,
   unpack 21 1 92514,
   unpack 20 1 820627,
   unpack 20 1 235523,
   unpack 53 1 777261450017960,
   unpack 46 1 57166007610348,
   unpack 43 1 550089884091,
   unpack 41 1 1784397705669,
   unpack 38 1 36300584343,
   unpack 35 1 30045521721,
   unpack 32 1 845140098,
   unpack 29 1 443596299,
   unpack 23 1 324475,
   unpack 24 1 15378047,
   unpack 23 1 7061307,
   unpack 22 1 4119625,
   unpack 20 1 905376,
   unpack 21 1 1812401,
   unpack 17 1 127248,
   unpack 19 1 511467,
   unpack 53 1 1818757100899093,
   unpack 46 1 53850768554822,
   unpack 43 1 1143137107859,
   unpack 40 1 1006798431254,
   unpack 38 1 60223989665,
   unpack 34 1 13017395376,
   unpack 32 1 983989043,
   unpack 26 1 54939187,
   unpack 26 1 15132799,
   unpack 21 1 279962,
   unpack 22 1 461963,
   unpack 21 1 1910548,
   unpack 20 1 158002,
   unpack 20 1 843169,
   unpack 20 1 260285,
   unpack 18 1 240869,
   unpack 19 1 95411,
   unpack 51 1 37714349570276,
   unpack 45 1 31191663693682,
   unpack 43 1 1981821741307,
   unpack 40 1 895939642476,
   unpack 37 1 26235449824,
   unpack 33 1 7112828671,
   unpack 30 1 124061174,
   unpack 26 1 66928339,
   unpack 22 1 697884,
   unpack 23 1 6815589,
   unpack 22 1 656461,
   unpack 22 1 3670457,
   unpack 19 1 99520,
   unpack 21 1 1588194,
   unpack 19 1 104867,
   unpack 20 1 796902,
   unpack 17 1 12743,
   unpack 18 1 254761,
   unpack 52 1 776159471548069,
   unpack 40 1 901886214423,
   unpack 42 1 426517736691,
   unpack 39 1 472868859157,
   unpack 36 1 5962643916,
   unpack 32 1 3340730577,
   unpack 30 1 243613774,
   unpack 25 1 5847603,
   unpack 25 1 8141635,
   unpack 22 1 965095,
   unpack 23 1 970341,
   unpack 21 1 2019778,
   unpack 21 1 417032,
   unpack 20 1 893420,
   unpack 20 1 135633,
   unpack 19 1 443487,
   unpack 19 1 78803,
   unpack 18 1 261231,
   unpack 18 1 41245,
   unpack 52 1 584345442351961,
   unpack 40 1 200909549381,
   unpack 41 1 293513852477,
   unpack 39 1 414867565963,
   unpack 35 1 6198986213,
   unpack 32 1 4043935826,
   unpack 28 1 23010313,
   unpack 26 1 56316532,
   unpack 23 1 7166058,
   unpack 23 1 7678912,
   unpack 23 1 697382,
   unpack 23 1 6390928,
   unpack 21 1 245369,
   unpack 21 1 1785830,
   unpack 20 1 22396,
   unpack 20 1 860182,
   unpack 17 1 22853,
   unpack 18 1 232525,
   unpack 19 1 99105,
   unpack 19 1 423903,
   unpack 51 1 102990084127907,
   unpack 45 1 26849105831746,
   unpack 40 1 196342188289,
   unpack 38 1 236840428398,
   unpack 34 1 1021221411,
   unpack 32 1 4121653782,
   unpack 30 1 198982003,
   unpack 26 1 52843651,
   unpack 24 1 1517161,
   unpack 24 1 12642157,
   unpack 25 1 7324295,
   unpack 24 1 13934598,
   unpack 23 1 826501,
   unpack 23 1 6432492,
   unpack 22 1 558542,
   unpack 21 1 1963278,
   unpack 20 1 98758,
   unpack 18 1 251459,
   unpack 16 1 59880,
   unpack 19 1 507718,
   unpack 20 1 64428,
   unpack 51 1 240230860709850,
   unpack 46 1 55778024275665,
   unpack 41 1 285401162804,
   unpack 38 1 242131113306,
   unpack 35 1 5806296517,
   unpack 33 1 7115617236,
   unpack 31 1 522996118,
   unpack 26 1 64989320,
   unpack 24 1 1240169,
   unpack 24 1 13513306,
   unpack 25 1 4434393,
   unpack 24 1 16348845,
   unpack 24 1 3722035,
   unpack 23 1 7230218,
   unpack 22 1 63030,
   unpack 21 1 2038931,
   unpack 19 1 110537,
   unpack 20 1 150832,
   unpack 21 1 1625234,
   unpack 21 1 409509,
   unpack 21 1 2047710,
   unpack 19 1 500942,
   unpack 53 1 2111937762549232,
   unpack 47 1 114257684361190,
   unpack 42 1 193454876562,
   unpack 39 1 485906364899,
   unpack 36 1 16449056201,
   unpack 34 1 14021873584,
   unpack 31 1 220377107,
   unpack 28 1 211986957,
   unpack 23 1 6499194,
   unpack 23 1 6877659,
   unpack 25 1 7228297,
   unpack 24 1 13862015,
   unpack 23 1 1040972,
   unpack 23 1 6319921,
   unpack 22 1 963023,
   unpack 19 1 415872,
   unpack 20 1 845964,
   unpack 21 1 499656,
   unpack 21 1 2054500,
   unpack 21 1 163603,
   unpack 20 1 821203,
   unpack 23 1 459577,
   unpack 21 1 418367,
   unpack 53 1 285319123842167,
   unpack 48 1 241426527261847,
   unpack 44 1 3663141983545,
   unpack 40 1 1007509960339,
   unpack 37 1 10143380809,
   unpack 35 1 31961356830,
   unpack 33 1 1312293165,
   unpack 30 1 854669381,
   unpack 25 1 995571,
   unpack 24 1 15613036,
   unpack 24 1 3686640,
   unpack 22 1 973132,
   unpack 22 1 247453,
   unpack 23 1 7747376,
   unpack 22 1 130887,
   unpack 21 1 1660038,
   unpack 20 1 136604,
   unpack 21 1 1577464,
   unpack 20 1 902657,
   unpack 22 1 1043326,
   unpack 23 1 1925563,
   unpack 24 1 14199342,
   unpack 25 1 29036921,
   unpack 27 1 28908715,
   unpack 55 1 224988207820253,
   unpack 50 1 924950347655577,
   unpack 46 1 9525763641453,
   unpack 42 1 3876296947179,
   unpack 39 1 14703289181,
   unpack 38 1 208597120319,
   unpack 35 1 133195321,
   unpack 32 1 3947333094,
   unpack 29 1 59152568,
   unpack 25 1 33346679,
   unpack 25 1 32504335,
   unpack 26 1 11389243,
   unpack 24 1 3399024,
   unpack 25 1 32476979,
   unpack 25 1 6370077,
   unpack 15 1 4296,
   unpack 23 1 1716985,
   unpack 25 1 28110613,
   unpack 24 1 1789139,
   unpack 24 1 3701186,
   unpack 22 1 325843,
   unpack 26 1 66425717,
   unpack 26 1 11047573,
   unpack 28 1 36345620,
   unpack 30 1 845476611,
   unpack 59 1 144050038279749694,
   unpack 53 1 7395458077274598,
   unpack 49 1 113479998207494,
   unpack 45 1 28890789022428,
   unpack 42 1 817827637707,
   unpack 40 1 932064214986,
   unpack 38 1 58563826599,
   unpack 34 1 14783215171,
   unpack 27 1 9253721,
   unpack 27 1 129487138,
   unpack 26 1 7914521,
   unpack 28 1 10268256,
   unpack 27 1 132438605,
   unpack 27 1 123777912,
   unpack 27 1 14357671,
   unpack 26 1 14269718,
   unpack 27 1 118401023,
   unpack 25 1 27166797,
   unpack 28 1 62207379,
   unpack 26 1 59777020,
   unpack 28 1 230471021,
   unpack 29 1 54681724,
   unpack 28 1 44759875,
   unpack 31 1 1697981129,
   unpack 32 1 766113523,
   unpack 34 1 15714928818,
   unpack 61 1 216410140833844005,
   unpack 56 1 57550092946402178,
   unpack 51 1 128045282417801,
   unpack 48 1 216338738371752,
   unpack 44 1 941847039427,
   unpack 42 1 4033451523832,
   unpack 40 1 209175590103,
   unpack 36 1 60330131024,
   unpack 33 1 340525984,
   unpack 33 1 7996206517,
   unpack 34 1 1216578983,
   unpack 34 1 16421166982,
   unpack 34 1 2172462580,
   unpack 34 1 14425380238,
   unpack 34 1 2478903450,
   unpack 34 1 15008880647,
   unpack 34 1 2081141766,
   unpack 34 1 15082484324,
   unpack 34 1 2207825702,
   unpack 34 1 14681425753,
   unpack 34 1 3390818126,
   unpack 34 1 12965018621,
   unpack 34 1 4112795356,
   unpack 34 1 15454461794,
   unpack 34 1 3072185893,
   unpack 36 1 10245885931,
   unpack 39 1 505109733908]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 34 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 34 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 34 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 34 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 34 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 34 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 34 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 34 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 34 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 34 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 34 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 34 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 34 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 34 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 34 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 34 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 34 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 34 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 34 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 34 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 34 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 34 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 34 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 34 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 34 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 34 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 34 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 34 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 34 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s34

namespace FermionOffset.Pt27s35

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 91 1 2237940039285380274899124224

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 85 1 5961851598648954214406846,
   unpack 80 1 169355962594523626887329,
   unpack 74 1 16627499088886463366382,
   unpack 78 1 67346996566133073905689,
   unpack 68 1 248453902213622448372,
   unpack 67 1 27731354613467540062,
   unpack 74 1 4680867722583431318839,
   unpack 68 1 267525977814851623252,
   unpack 60 1 247387921734620558,
   unpack 59 1 465461320766507042,
   unpack 72 1 869898312537191414931,
   unpack 64 1 1375145012209389491,
   unpack 61 1 94278737081244307,
   unpack 57 1 20227742200567720,
   unpack 54 1 1109016031438940,
   unpack 66 1 4550726642745920402,
   unpack 62 1 3942921913058299945,
   unpack 55 1 6403624582875006,
   unpack 51 1 84488884092913,
   unpack 51 1 526278355219750,
   unpack 45 1 7608534973345,
   unpack 66 1 12341066463998351024,
   unpack 59 1 71384479950259470,
   unpack 55 1 6035932102606476,
   unpack 51 1 320956627656715,
   unpack 48 1 37714523839052,
   unpack 44 1 1524153742005,
   unpack 41 1 152562498163,
   unpack 61 1 362553462354115356,
   unpack 55 1 33182833457099336,
   unpack 51 1 1700826562428819,
   unpack 46 1 66892246055848,
   unpack 43 1 2141734665310,
   unpack 40 1 903958333995,
   unpack 37 1 14203693487,
   unpack 37 1 106017519904,
   unpack 60 1 156402142754218416,
   unpack 52 1 3550425675301066,
   unpack 48 1 34852107550517,
   unpack 44 1 1767654032560,
   unpack 42 1 81127706095,
   unpack 38 1 257532640538,
   unpack 38 1 63430676097,
   unpack 34 1 14398045993,
   unpack 33 1 67461246,
   unpack 58 1 62487451225732373,
   unpack 52 1 4067586963079270,
   unpack 46 1 13970850041970,
   unpack 44 1 13621989110398,
   unpack 40 1 239675193486,
   unpack 40 1 841790616876,
   unpack 36 1 8846145678,
   unpack 34 1 15683429640,
   unpack 30 1 29778039,
   unpack 30 1 851658997,
   unpack 57 1 34380619328303100,
   unpack 51 1 2091803450987700,
   unpack 45 1 5411953959625,
   unpack 41 1 2127885593167,
   unpack 41 1 537737931566,
   unpack 38 1 248673841636,
   unpack 36 1 12078913846,
   unpack 32 1 3781978347,
   unpack 30 1 23448284,
   unpack 25 1 31421637,
   unpack 27 1 21356634,
   unpack 55 1 5681645385036038,
   unpack 50 1 944449339427809,
   unpack 44 1 2580915684995,
   unpack 42 1 3598130225657,
   unpack 39 1 13406159559,
   unpack 37 1 130674049263,
   unpack 34 1 508195110,
   unpack 32 1 3440597569,
   unpack 28 1 62446352,
   unpack 28 1 201715198,
   unpack 24 1 13266253,
   unpack 24 1 13906052,
   unpack 55 1 7321350420743230,
   unpack 49 1 469074061066291,
   unpack 45 1 8631881987277,
   unpack 41 1 2095434120747,
   unpack 39 1 35845112355,
   unpack 36 1 63117911562,
   unpack 34 1 3612685592,
   unpack 30 1 944522949,
   unpack 28 1 14573316,
   unpack 22 1 460027,
   unpack 25 1 6411046,
   unpack 23 1 1303646,
   unpack 23 1 1451625,
   unpack 54 1 3229733109797333,
   unpack 48 1 252629187700081,
   unpack 44 1 4097546390483,
   unpack 42 1 3323754814557,
   unpack 39 1 129188358814,
   unpack 36 1 62261705242,
   unpack 32 1 197048793,
   unpack 30 1 994128647,
   unpack 21 1 263054,
   unpack 26 1 53058554,
   unpack 22 1 4115367,
   unpack 23 1 6794915,
   unpack 18 1 46306,
   unpack 21 1 2042453,
   unpack 54 1 3963221676358544,
   unpack 47 1 108209585338293,
   unpack 43 1 180975181261,
   unpack 41 1 1802261183123,
   unpack 38 1 6462084977,
   unpack 35 1 34033656506,
   unpack 32 1 3104292,
   unpack 29 1 416684081,
   unpack 27 1 32894078,
   unpack 20 1 166922,
   unpack 23 1 186538,
   unpack 18 1 223218,
   unpack 22 1 1019022,
   unpack 19 1 482666,
   unpack 20 1 101051,
   unpack 53 1 2127868880729113,
   unpack 45 1 35086049685402,
   unpack 43 1 1363761180450,
   unpack 41 1 1652165935542,
   unpack 38 1 60609037879,
   unpack 35 1 29002443360,
   unpack 32 1 972732520,
   unpack 29 1 435946509,
   unpack 23 1 7806133,
   unpack 25 1 25754718,
   unpack 19 1 483251,
   unpack 22 1 3951009,
   unpack 18 1 7185,
   unpack 21 1 1576445,
   unpack 17 1 1650,
   unpack 19 1 444979,
   unpack 52 1 427640848393508,
   unpack 45 1 28660746932208,
   unpack 43 1 1494758230499,
   unpack 40 1 900059162968,
   unpack 37 1 9660464294,
   unpack 34 1 13572996016,
   unpack 31 1 56290325,
   unpack 27 1 107076053,
   unpack 25 1 4004872,
   unpack 21 1 2087512,
   unpack 23 1 1299212,
   unpack 21 1 1677771,
   unpack 21 1 511434,
   unpack 19 1 479401,
   unpack 19 1 13737,
   unpack 17 1 110586,
   unpack 18 1 44515,
   unpack 52 1 726449641391575,
   unpack 44 1 14847884734486,
   unpack 42 1 70163200037,
   unpack 40 1 852085810755,
   unpack 37 1 33162658907,
   unpack 33 1 7908592147,
   unpack 30 1 181204116,
   unpack 27 1 117865111,
   unpack 23 1 7256813,
   unpack 24 1 13420689,
   unpack 21 1 107516,
   unpack 22 1 3378797,
   unpack 19 1 115950,
   unpack 20 1 879882,
   unpack 18 1 16058,
   unpack 19 1 448501,
   unpack 15 1 2540,
   unpack 18 1 209570,
   unpack 52 1 806071682531246,
   unpack 43 1 7403536369067,
   unpack 42 1 854367585101,
   unpack 39 1 483847312446,
   unpack 36 1 11306268541,
   unpack 32 1 4178389801,
   unpack 29 1 68698379,
   unpack 24 1 2888539,
   unpack 24 1 665227,
   unpack 19 1 458920,
   unpack 23 1 1387560,
   unpack 20 1 1027711,
   unpack 20 1 11657,
   unpack 19 1 432899,
   unpack 19 1 54284,
   unpack 17 1 118031,
   unpack 18 1 59945,
   unpack 17 1 122589,
   unpack 18 1 63569,
   unpack 51 1 199256651818715,
   unpack 44 1 15054276100923,
   unpack 41 1 526606314198,
   unpack 38 1 271459724972,
   unpack 34 1 55162813,
   unpack 32 1 4186484289,
   unpack 26 1 13252278,
   unpack 26 1 55883056,
   unpack 22 1 3724386,
   unpack 24 1 13025980,
   unpack 23 1 1765416,
   unpack 22 1 3681805,
   unpack 21 1 510663,
   unpack 20 1 912843,
   unpack 19 1 13888,
   unpack 19 1 405603,
   unpack 14 1 15428,
   unpack 16 1 53373,
   unpack 17 1 1583,
   unpack 18 1 217157,
   unpack 51 1 362197792579052,
   unpack 45 1 27423321435457,
   unpack 40 1 157076115814,
   unpack 38 1 216593752189,
   unpack 33 1 136728109,
   unpack 32 1 3895312331,
   unpack 29 1 92497258,
   unpack 26 1 56914756,
   unpack 24 1 3161050,
   unpack 23 1 8356761,
   unpack 24 1 3468672,
   unpack 23 1 6935625,
   unpack 22 1 623008,
   unpack 21 1 1764009,
   unpack 20 1 74992,
   unpack 19 1 415293,
   unpack 16 1 12025,
   unpack 18 1 1416,
   unpack 18 1 254272,
   unpack 15 1 737,
   unpack 18 1 10543,
   unpack 51 1 124369877489196,
   unpack 45 1 33628777039005,
   unpack 41 1 249692976604,
   unpack 38 1 223956316289,
   unpack 34 1 980588296,
   unpack 33 1 7116191549,
   unpack 30 1 137329221,
   unpack 27 1 110552654,
   unpack 22 1 3842387,
   unpack 23 1 6469310,
   unpack 24 1 3553574,
   unpack 23 1 7769805,
   unpack 22 1 507059,
   unpack 21 1 1966374,
   unpack 21 1 514852,
   unpack 19 1 507300,
   unpack 15 1 6540,
   unpack 19 1 83792,
   unpack 20 1 794203,
   unpack 20 1 178366,
   unpack 21 1 1589649,
   unpack 20 1 164571,
   unpack 52 1 497797566187182,
   unpack 47 1 106267922008483,
   unpack 42 1 69950505025,
   unpack 39 1 450263872464,
   unpack 36 1 9156814734,
   unpack 34 1 15607025898,
   unpack 32 1 1048508241,
   unpack 28 1 208445679,
   unpack 24 1 16313194,
   unpack 23 1 367416,
   unpack 22 1 129522,
   unpack 22 1 4043678,
   unpack 22 1 978396,
   unpack 21 1 1849628,
   unpack 20 1 131948,
   unpack 17 1 114699,
   unpack 19 1 114286,
   unpack 19 1 418307,
   unpack 18 1 229846,
   unpack 18 1 63952,
   unpack 20 1 71733,
   unpack 21 1 511980,
   unpack 22 1 3270313,
   unpack 53 1 1380107724703939,
   unpack 48 1 228890973432362,
   unpack 44 1 2658852037848,
   unpack 40 1 1058656254031,
   unpack 38 1 38787007507,
   unpack 36 1 56484977745,
   unpack 33 1 1023406862,
   unpack 29 1 515779204,
   unpack 26 1 5979619,
   unpack 24 1 13537829,
   unpack 24 1 15004059,
   unpack 23 1 89552,
   unpack 22 1 688481,
   unpack 23 1 7045627,
   unpack 20 1 66486,
   unpack 21 1 143942,
   unpack 18 1 32174,
   unpack 22 1 3211568,
   unpack 18 1 24234,
   unpack 22 1 1044668,
   unpack 20 1 78371,
   unpack 23 1 7245712,
   unpack 21 1 1949438,
   unpack 23 1 1811883,
   unpack 55 1 1012419655174591,
   unpack 50 1 960363364886125,
   unpack 46 1 7876237166183,
   unpack 43 1 6820070018339,
   unpack 40 1 165842256046,
   unpack 38 1 216916161195,
   unpack 35 1 7257036866,
   unpack 31 1 1692607469,
   unpack 28 1 50634002,
   unpack 27 1 110199874,
   unpack 22 1 4096569,
   unpack 26 1 12220470,
   unpack 23 1 7762683,
   unpack 25 1 27380799,
   unpack 24 1 3096812,
   unpack 23 1 898411,
   unpack 22 1 3712329,
   unpack 24 1 13883672,
   unpack 24 1 3701157,
   unpack 24 1 3744731,
   unpack 24 1 14606935,
   unpack 25 1 31003971,
   unpack 26 1 7531131,
   unpack 27 1 31365075,
   unpack 29 1 480972936,
   unpack 58 1 38389140534972606,
   unpack 53 1 7392450548530058,
   unpack 49 1 119028777634295,
   unpack 45 1 30385818940185,
   unpack 42 1 666082247121,
   unpack 40 1 835011356962,
   unpack 36 1 2962785603,
   unpack 32 1 3746914049,
   unpack 26 1 54679514,
   unpack 27 1 116291904,
   unpack 29 1 124037862,
   unpack 27 1 8388892,
   unpack 27 1 124791721,
   unpack 26 1 54740513,
   unpack 27 1 29308295,
   unpack 19 1 9323,
   unpack 26 1 58054597,
   unpack 23 1 863360,
   unpack 27 1 30573389,
   unpack 26 1 64245503,
   unpack 27 1 103943718,
   unpack 28 1 31573307,
   unpack 27 1 125193805,
   unpack 29 1 468350128,
   unpack 32 1 647097578,
   unpack 33 1 8485786217,
   unpack 61 1 421178984236851165,
   unpack 56 1 54220758905495952,
   unpack 51 1 185839612209973,
   unpack 47 1 127915059728988,
   unpack 44 1 2009543540005,
   unpack 41 1 2136797228495,
   unpack 38 1 5398559699,
   unpack 35 1 29472704482,
   unpack 33 1 575792523,
   unpack 33 1 6750447839,
   unpack 33 1 370363868,
   unpack 34 1 13296961606,
   unpack 33 1 668821637,
   unpack 33 1 7584079703,
   unpack 33 1 799288959,
   unpack 33 1 8008693670,
   unpack 33 1 711314396,
   unpack 33 1 7795467748,
   unpack 33 1 634738603,
   unpack 33 1 7912817966,
   unpack 33 1 1322923898,
   unpack 33 1 6688586941,
   unpack 33 1 1236911420,
   unpack 34 1 12942674264,
   unpack 32 1 3464746072,
   unpack 36 1 14234374472,
   unpack 38 1 223966161129]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 35 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 35 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 35 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 35 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 35 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 35 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 35 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 35 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 35 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 35 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 35 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 35 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 35 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 35 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 35 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 35 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 35 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 35 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 35 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 35 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 35 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 35 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 35 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 35 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 35 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 35 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 35 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 35 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 35 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s35

namespace FermionOffset.Pt27s36

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 91 1 2237940039285380274899124224

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 85 1 5172808003888208331611221,
   unpack 80 1 153058207528274801023868,
   unpack 74 1 16534304114706389387297,
   unpack 78 1 69215399594961879325676,
   unpack 66 1 15889925811431129376,
   unpack 67 1 22529052824302372565,
   unpack 73 1 657113342184121910333,
   unpack 68 1 265268673195107690685,
   unpack 60 1 2198779905664452,
   unpack 58 1 255527346397937355,
   unpack 72 1 960790556694546955756,
   unpack 64 1 2572536173664573182,
   unpack 61 1 71973145854373863,
   unpack 57 1 25922918796701135,
   unpack 54 1 3151353365245712,
   unpack 66 1 5279735666460161987,
   unpack 62 1 4060221293747499362,
   unpack 55 1 3577523875230067,
   unpack 52 1 3589023391847,
   unpack 50 1 111118820928974,
   unpack 44 1 2605910985199,
   unpack 66 1 14884158046525608482,
   unpack 58 1 22471487311695471,
   unpack 54 1 1202379372481563,
   unpack 51 1 521718090780236,
   unpack 48 1 53961214953207,
   unpack 44 1 2501916026242,
   unpack 42 1 992006803775,
   unpack 61 1 159321520567124019,
   unpack 55 1 30268509290475174,
   unpack 51 1 1776264340662821,
   unpack 47 1 130672007631024,
   unpack 43 1 6963124024717,
   unpack 42 1 3442716070400,
   unpack 34 1 14056427761,
   unpack 37 1 124387528654,
   unpack 60 1 151077295807400202,
   unpack 53 1 7745016886732944,
   unpack 49 1 7391923894614,
   unpack 46 1 16292380185388,
   unpack 43 1 1669611110764,
   unpack 40 1 878435825622,
   unpack 37 1 12497305876,
   unpack 35 1 29596197455,
   unpack 33 1 1217509959,
   unpack 57 1 7897406573612277,
   unpack 53 1 6765882681261808,
   unpack 46 1 16058921950089,
   unpack 41 1 1968774315197,
   unpack 41 1 275277647094,
   unpack 39 1 505519624064,
   unpack 36 1 8371319817,
   unpack 34 1 15457083984,
   unpack 30 1 95652429,
   unpack 29 1 456049105,
   unpack 57 1 18440555371038550,
   unpack 51 1 2248206917698665,
   unpack 44 1 3992023539965,
   unpack 41 1 212271173100,
   unpack 41 1 464270956432,
   unpack 37 1 126738617346,
   unpack 36 1 16738318736,
   unpack 32 1 4063932411,
   unpack 30 1 241904956,
   unpack 27 1 105197575,
   unpack 26 1 11965482,
   unpack 55 1 4911230270467094,
   unpack 50 1 1011593603630239,
   unpack 42 1 960155406541,
   unpack 41 1 1880382194524,
   unpack 39 1 19703648342,
   unpack 37 1 108766378159,
   unpack 34 1 2100203217,
   unpack 32 1 3485299135,
   unpack 26 1 16084863,
   unpack 27 1 118843046,
   unpack 23 1 7459304,
   unpack 24 1 16086241,
   unpack 55 1 7642248924262008,
   unpack 49 1 422919763072303,
   unpack 44 1 3147244582137,
   unpack 41 1 1983818291056,
   unpack 39 1 61175528416,
   unpack 36 1 54954487931,
   unpack 34 1 3796413224,
   unpack 30 1 943428592,
   unpack 28 1 43035229,
   unpack 19 1 81991,
   unpack 25 1 5834609,
   unpack 22 1 874089,
   unpack 23 1 1052748,
   unpack 54 1 3737896660242061,
   unpack 47 1 130711934254915,
   unpack 43 1 1428790546304,
   unpack 41 1 2016894089105,
   unpack 38 1 22825371481,
   unpack 36 1 55712933990,
   unpack 32 1 95596509,
   unpack 30 1 949450407,
   unpack 24 1 13530993,
   unpack 26 1 50785519,
   unpack 20 1 63457,
   unpack 23 1 7215525,
   unpack 20 1 84961,
   unpack 21 1 2022973,
   unpack 53 1 177461518532804,
   unpack 45 1 30602249682075,
   unpack 43 1 556813141361,
   unpack 40 1 1078683822225,
   unpack 38 1 37766653794,
   unpack 35 1 29862324105,
   unpack 32 1 92087925,
   unpack 28 1 254903230,
   unpack 26 1 6997911,
   unpack 22 1 3669648,
   unpack 24 1 3914468,
   unpack 21 1 1770312,
   unpack 22 1 1026096,
   unpack 20 1 791370,
   unpack 20 1 206636,
   unpack 52 1 160969807701,
   unpack 44 1 17147715583602,
   unpack 43 1 1287162007275,
   unpack 40 1 1019525982851,
   unpack 37 1 8834783591,
   unpack 35 1 27509609705,
   unpack 32 1 1060663325,
   unpack 29 1 412277647,
   unpack 24 1 13215984,
   unpack 25 1 26192528,
   unpack 22 1 1034033,
   unpack 22 1 3935666,
   unpack 20 1 157391,
   unpack 20 1 952019,
   unpack 18 1 64472,
   unpack 18 1 212142,
   unpack 52 1 676827705864968,
   unpack 45 1 27413787610682,
   unpack 43 1 1728854034746,
   unpack 40 1 883597155594,
   unpack 37 1 19251908648,
   unpack 34 1 14435374766,
   unpack 31 1 98814955,
   unpack 26 1 63357243,
   unpack 25 1 4989652,
   unpack 22 1 3981286,
   unpack 23 1 1581674,
   unpack 20 1 1045084,
   unpack 21 1 370980,
   unpack 19 1 442868,
   unpack 19 1 88576,
   unpack 17 1 106097,
   unpack 17 1 2138,
   unpack 51 1 222266166398595,
   unpack 45 1 28212119127604,
   unpack 42 1 573687667779,
   unpack 39 1 523094175327,
   unpack 36 1 8630502400,
   unpack 33 1 8144211718,
   unpack 30 1 220999581,
   unpack 27 1 109279283,
   unpack 23 1 6533707,
   unpack 24 1 13448458,
   unpack 21 1 437030,
   unpack 21 1 1994126,
   unpack 19 1 88537,
   unpack 19 1 448626,
   unpack 17 1 25191,
   unpack 18 1 203470,
   unpack 15 1 25037,
   unpack 16 1 61377,
   unpack 51 1 213219322409039,
   unpack 44 1 17148323522989,
   unpack 41 1 37747022678,
   unpack 39 1 448535075799,
   unpack 36 1 15434469425,
   unpack 33 1 6615749672,
   unpack 29 1 40671107,
   unpack 23 1 76415,
   unpack 24 1 2595357,
   unpack 22 1 3763981,
   unpack 22 1 174214,
   unpack 20 1 955190,
   unpack 20 1 161068,
   unpack 17 1 104749,
   unpack 18 1 56243,
   unpack 13 1 7421,
   unpack 16 1 39,
   unpack 16 1 10494,
   unpack 15 1 1782,
   unpack 51 1 367841681144887,
   unpack 44 1 16594922681293,
   unpack 41 1 426588241045,
   unpack 38 1 249729333670,
   unpack 34 1 154913637,
   unpack 32 1 3758612432,
   unpack 25 1 1027738,
   unpack 25 1 29844743,
   unpack 22 1 933692,
   unpack 24 1 13650771,
   unpack 22 1 192827,
   unpack 22 1 3289511,
   unpack 20 1 150162,
   unpack 19 1 446575,
   unpack 17 1 1993,
   unpack 17 1 98769,
   unpack 17 1 105023,
   unpack 10 1 772,
   unpack 14 1 1012,
   unpack 17 1 101079,
   unpack 51 1 463026155805292,
   unpack 45 1 27292120312968,
   unpack 40 1 16362977768,
   unpack 37 1 127100989206,
   unpack 34 1 3540252108,
   unpack 32 1 3377879918,
   unpack 28 1 39041603,
   unpack 26 1 51158634,
   unpack 23 1 1131424,
   unpack 23 1 8243614,
   unpack 23 1 1500084,
   unpack 22 1 3379445,
   unpack 21 1 434146,
   unpack 19 1 485436,
   unpack 18 1 22423,
   unpack 17 1 101673,
   unpack 13 1 6801,
   unpack 17 1 29025,
   unpack 17 1 110151,
   unpack 17 1 30667,
   unpack 13 1 514,
   unpack 51 1 26231313479837,
   unpack 45 1 34451055586498,
   unpack 41 1 349864114976,
   unpack 37 1 121428370566,
   unpack 34 1 1316019061,
   unpack 32 1 3976355112,
   unpack 29 1 65059710,
   unpack 27 1 103218196,
   unpack 23 1 7179261,
   unpack 22 1 3410468,
   unpack 22 1 763807,
   unpack 22 1 3226009,
   unpack 20 1 26228,
   unpack 19 1 496705,
   unpack 18 1 11726,
   unpack 18 1 223869,
   unpack 17 1 17132,
   unpack 16 1 50871,
   unpack 17 1 101790,
   unpack 18 1 49452,
   unpack 19 1 440900,
   unpack 19 1 19149,
   unpack 52 1 812460405848402,
   unpack 46 1 68767181708921,
   unpack 42 1 553252730621,
   unpack 38 1 273101961640,
   unpack 36 1 10552901712,
   unpack 34 1 13587030219,
   unpack 31 1 341381592,
   unpack 28 1 236701623,
   unpack 21 1 269354,
   unpack 23 1 1448753,
   unpack 21 1 2057327,
   unpack 22 1 3266009,
   unpack 22 1 784630,
   unpack 21 1 1876800,
   unpack 20 1 79150,
   unpack 20 1 963350,
   unpack 21 1 493148,
   unpack 21 1 1637127,
   unpack 20 1 141303,
   unpack 20 1 951228,
   unpack 21 1 327863,
   unpack 20 1 1038167,
   unpack 18 1 248705,
   unpack 53 1 1851558899843249,
   unpack 48 1 231578040482440,
   unpack 44 1 3734680434702,
   unpack 40 1 1072043884889,
   unpack 38 1 45336910000,
   unpack 35 1 32557305363,
   unpack 32 1 418054269,
   unpack 29 1 430637693,
   unpack 26 1 10598108,
   unpack 23 1 7555034,
   unpack 24 1 15082378,
   unpack 22 1 380146,
   unpack 22 1 715890,
   unpack 22 1 3737558,
   unpack 19 1 57371,
   unpack 20 1 141376,
   unpack 19 1 31412,
   unpack 21 1 1668830,
   unpack 20 1 259247,
   unpack 19 1 39636,
   unpack 21 1 1572969,
   unpack 22 1 3469167,
   unpack 22 1 228744,
   unpack 22 1 3523966,
   unpack 55 1 230176870494667,
   unpack 50 1 1016300914414713,
   unpack 46 1 12870110504353,
   unpack 42 1 4141805688542,
   unpack 40 1 260664570131,
   unpack 37 1 113746033428,
   unpack 33 1 1190355619,
   unpack 29 1 447031831,
   unpack 25 1 5320700,
   unpack 27 1 101585155,
   unpack 24 1 107674,
   unpack 25 1 4686368,
   unpack 23 1 7073903,
   unpack 24 1 14789194,
   unpack 23 1 2060606,
   unpack 22 1 831943,
   unpack 15 1 28660,
   unpack 22 1 4098610,
   unpack 23 1 1550777,
   unpack 22 1 647001,
   unpack 23 1 7014474,
   unpack 24 1 12781052,
   unpack 25 1 5939838,
   unpack 25 1 8350608,
   unpack 27 1 113398161,
   unpack 58 1 49435636543374520,
   unpack 53 1 7182217582015766,
   unpack 48 1 19935865085381,
   unpack 44 1 16616466206585,
   unpack 41 1 136939334785,
   unpack 39 1 419249895103,
   unpack 35 1 8024504873,
   unpack 30 1 1051655261,
   unpack 27 1 113656928,
   unpack 28 1 240914494,
   unpack 28 1 14189514,
   unpack 26 1 3777368,
   unpack 26 1 58642677,
   unpack 26 1 53808299,
   unpack 26 1 11461726,
   unpack 24 1 15458742,
   unpack 23 1 661355,
   unpack 23 1 7768928,
   unpack 26 1 14484494,
   unpack 25 1 30737138,
   unpack 26 1 16574526,
   unpack 26 1 10186251,
   unpack 27 1 112638123,
   unpack 22 1 183617,
   unpack 30 1 127036720,
   unpack 29 1 27256021,
   unpack 60 1 103124758820641114,
   unpack 55 1 31913882724525710,
   unpack 51 1 517383825804546,
   unpack 46 1 69059201094574,
   unpack 43 1 755231912646,
   unpack 41 1 1673441718929,
   unpack 37 1 7668937460,
   unpack 35 1 28657507939,
   unpack 33 1 537474600,
   unpack 33 1 7106405863,
   unpack 33 1 1725567646,
   unpack 33 1 6843077825,
   unpack 32 1 126060504,
   unpack 32 1 4120879685,
   unpack 32 1 188674397,
   unpack 32 1 4157912509,
   unpack 32 1 77544225,
   unpack 33 1 6496625407,
   unpack 32 1 178034056,
   unpack 32 1 4181524642,
   unpack 32 1 414634593,
   unpack 32 1 3606935969,
   unpack 32 1 506653968,
   unpack 32 1 3833875364,
   unpack 34 1 14675564144,
   unpack 37 1 25878799810,
   unpack 38 1 270175075732]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 36 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 36 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 36 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 36 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 36 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 36 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 36 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 36 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 36 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 36 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 36 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 36 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 36 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 36 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 36 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 36 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 36 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 36 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 36 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 36 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 36 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 36 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 36 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 36 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 36 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 36 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 36 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 36 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 36 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s36

namespace FermionOffset.Pt27s37

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 95 1 29807040628566084398385987584

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 89 1 154372627374403916312658507,
   unpack 83 1 267946553379084877744577,
   unpack 77 1 150148969844480499572731,
   unpack 81 1 447855026983931482384900,
   unpack 71 1 395788708585704536338,
   unpack 70 1 102150410527845450156,
   unpack 76 1 4033458104761527104260,
   unpack 71 1 2267478992427803813692,
   unpack 65 1 6241507942372284412,
   unpack 60 1 1129274472320869142,
   unpack 75 1 5820226552285745765531,
   unpack 67 1 28024055379396786794,
   unpack 65 1 8787295647593533598,
   unpack 60 1 211898925179767363,
   unpack 57 1 27038111034721121,
   unpack 70 1 282606952104150468131,
   unpack 65 1 35733030204869203959,
   unpack 59 1 25060168958921939,
   unpack 56 1 11914263606128350,
   unpack 53 1 1127450132015722,
   unpack 49 1 516628354226871,
   unpack 69 1 104021833293893277255,
   unpack 60 1 96589961470715782,
   unpack 57 1 27637849288729901,
   unpack 53 1 873739739141806,
   unpack 51 1 363583305170729,
   unpack 47 1 21472010740798,
   unpack 45 1 2597128263592,
   unpack 65 1 3061650729495965044,
   unpack 58 1 276247065195903779,
   unpack 54 1 17509834106895725,
   unpack 51 1 2235935075197976,
   unpack 48 1 243122657939492,
   unpack 46 1 61937805487523,
   unpack 42 1 3644655822280,
   unpack 41 1 1874282342357,
   unpack 63 1 922432345928799036,
   unpack 57 1 131710930808467061,
   unpack 53 1 789221081916792,
   unpack 49 1 20175149217817,
   unpack 46 1 11722181699074,
   unpack 44 1 13360578083234,
   unpack 39 1 101441099377,
   unpack 39 1 418346595189,
   unpack 36 1 12689677078,
   unpack 61 1 190289033558311361,
   unpack 56 1 69352653972257416,
   unpack 48 1 34183988965116,
   unpack 44 1 1883068167006,
   unpack 44 1 2633415752500,
   unpack 42 1 4351115681810,
   unpack 38 1 44922950163,
   unpack 38 1 206181266144,
   unpack 29 1 27292325,
   unpack 33 1 6536021670,
   unpack 61 1 534916374450040172,
   unpack 55 1 31922432132559881,
   unpack 47 1 25667589713875,
   unpack 46 1 16383961389168,
   unpack 44 1 2465723175071,
   unpack 40 1 937018034886,
   unpack 38 1 12989772222,
   unpack 36 1 51838753274,
   unpack 32 1 576678391,
   unpack 30 1 891436963,
   unpack 29 1 47274088,
   unpack 59 1 139375818729955636,
   unpack 54 1 14077659525303634,
   unpack 44 1 14426272845940,
   unpack 44 1 14783592278365,
   unpack 43 1 2110256030265,
   unpack 40 1 837161654425,
   unpack 37 1 23788417022,
   unpack 35 1 29272302878,
   unpack 30 1 921120849,
   unpack 30 1 1053617592,
   unpack 27 1 103393020,
   unpack 28 1 222539096,
   unpack 58 1 37660483843210332,
   unpack 52 1 3535850122871669,
   unpack 47 1 32138203232362,
   unpack 44 1 15891566034660,
   unpack 42 1 525963235013,
   unpack 38 1 272230984730,
   unpack 37 1 25775038756,
   unpack 33 1 7154996688,
   unpack 31 1 232108581,
   unpack 27 1 33532997,
   unpack 28 1 30170424,
   unpack 23 1 6301093,
   unpack 26 1 6597644,
   unpack 57 1 25602177591740964,
   unpack 50 1 977628826299465,
   unpack 46 1 1189201338088,
   unpack 44 1 15945781981740,
   unpack 41 1 167482127459,
   unpack 39 1 442187426306,
   unpack 36 1 13747512616,
   unpack 33 1 7883044630,
   unpack 26 1 66430098,
   unpack 29 1 406332418,
   unpack 26 1 16738822,
   unpack 26 1 64343995,
   unpack 24 1 3286132,
   unpack 24 1 16185090,
   unpack 57 1 31702933256416851,
   unpack 47 1 135779844666523,
   unpack 47 1 25849379199864,
   unpack 43 1 8714452701107,
   unpack 41 1 286725964038,
   unpack 38 1 242259715892,
   unpack 36 1 14260427738,
   unpack 31 1 1953925130,
   unpack 30 1 243385371,
   unpack 24 1 16289307,
   unpack 27 1 25265377,
   unpack 25 1 25435578,
   unpack 25 1 7756175,
   unpack 22 1 3192746,
   unpack 23 1 1944205,
   unpack 56 1 14714603499366496,
   unpack 48 1 220607273579824,
   unpack 46 1 5351433974164,
   unpack 43 1 8217804411914,
   unpack 40 1 65608027831,
   unpack 38 1 224083355783,
   unpack 35 1 6860333421,
   unpack 32 1 3277346812,
   unpack 24 1 16675515,
   unpack 28 1 207795992,
   unpack 25 1 4420969,
   unpack 25 1 32829854,
   unpack 23 1 1273732,
   unpack 23 1 6948673,
   unpack 20 1 15337,
   unpack 20 1 908546,
   unpack 55 1 3227987151271386,
   unpack 48 1 253467192608286,
   unpack 46 1 13419645536988,
   unpack 43 1 7010210351721,
   unpack 40 1 171312320476,
   unpack 37 1 118519455786,
   unpack 34 1 317150266,
   unpack 29 1 438709093,
   unpack 28 1 1847450,
   unpack 24 1 15425738,
   unpack 26 1 9081374,
   unpack 24 1 13261857,
   unpack 24 1 3440593,
   unpack 21 1 1840968,
   unpack 21 1 28052,
   unpack 17 1 121704,
   unpack 20 1 234542,
   unpack 54 1 2833683809284813,
   unpack 48 1 276979925104355,
   unpack 45 1 4119003862053,
   unpack 42 1 4201511507626,
   unpack 39 1 42573872059,
   unpack 37 1 104050621006,
   unpack 33 1 768666825,
   unpack 30 1 810452775,
   unpack 25 1 2033724,
   unpack 27 1 102375582,
   unpack 25 1 7856922,
   unpack 25 1 25274518,
   unpack 22 1 1047769,
   unpack 22 1 3336004,
   unpack 18 1 40811,
   unpack 20 1 839359,
   unpack 17 1 129502,
   unpack 18 1 200212,
   unpack 54 1 2952276490478215,
   unpack 48 1 261025568087328,
   unpack 45 1 8420226768112,
   unpack 42 1 3521771287426,
   unpack 39 1 118710019127,
   unpack 36 1 54525536860,
   unpack 33 1 2146382783,
   unpack 27 1 17374478,
   unpack 27 1 2127567,
   unpack 25 1 33393636,
   unpack 26 1 14560834,
   unpack 24 1 12816306,
   unpack 23 1 1402225,
   unpack 20 1 808000,
   unpack 20 1 103236,
   unpack 18 1 52942,
   unpack 19 1 66150,
   unpack 19 1 118025,
   unpack 18 1 14684,
   unpack 54 1 4237644978686068,
   unpack 48 1 244155226203266,
   unpack 44 1 2548328234379,
   unpack 41 1 1854026129836,
   unpack 38 1 58686173827,
   unpack 35 1 29351442102,
   unpack 31 1 387928213,
   unpack 27 1 130290700,
   unpack 27 1 32549035,
   unpack 27 1 107615931,
   unpack 26 1 16056281,
   unpack 25 1 25976974,
   unpack 23 1 1724675,
   unpack 22 1 3153053,
   unpack 19 1 129583,
   unpack 20 1 806886,
   unpack 19 1 400023,
   unpack 19 1 440356,
   unpack 19 1 33912,
   unpack 20 1 847351,
   unpack 54 1 3839923456820796,
   unpack 48 1 252777581532683,
   unpack 44 1 3729112481895,
   unpack 40 1 963406886780,
   unpack 37 1 15818165300,
   unpack 35 1 25895192642,
   unpack 31 1 398613989,
   unpack 29 1 412050044,
   unpack 26 1 4168877,
   unpack 26 1 57353259,
   unpack 25 1 1319027,
   unpack 24 1 14119927,
   unpack 23 1 1819547,
   unpack 21 1 1740814,
   unpack 20 1 208279,
   unpack 20 1 793824,
   unpack 19 1 32630,
   unpack 19 1 447401,
   unpack 17 1 22147,
   unpack 18 1 30660,
   unpack 19 1 105305,
   unpack 54 1 1682660754675490,
   unpack 49 1 454112625062375,
   unpack 44 1 2158255006406,
   unpack 40 1 1036076891954,
   unpack 38 1 62298173193,
   unpack 35 1 29122831343,
   unpack 32 1 748431947,
   unpack 30 1 869171720,
   unpack 23 1 7181999,
   unpack 24 1 12751680,
   unpack 24 1 300497,
   unpack 24 1 14475842,
   unpack 23 1 673169,
   unpack 22 1 4102373,
   unpack 22 1 1023153,
   unpack 21 1 1947448,
   unpack 21 1 457598,
   unpack 20 1 972812,
   unpack 19 1 68227,
   unpack 15 1 2731,
   unpack 21 1 1818862,
   unpack 21 1 438136,
   unpack 55 1 4340240052603940,
   unpack 50 1 899686284244512,
   unpack 45 1 2041863366675,
   unpack 42 1 3459999566624,
   unpack 39 1 87575455573,
   unpack 36 1 63610097675,
   unpack 34 1 3928827499,
   unpack 31 1 2033558269,
   unpack 25 1 1771667,
   unpack 26 1 11752953,
   unpack 24 1 3462457,
   unpack 25 1 27994735,
   unpack 25 1 3758135,
   unpack 25 1 27165220,
   unpack 24 1 730807,
   unpack 24 1 15936460,
   unpack 24 1 745128,
   unpack 24 1 16230958,
   unpack 24 1 2101692,
   unpack 24 1 14711923,
   unpack 24 1 315435,
   unpack 24 1 14259708,
   unpack 23 1 1565367,
   unpack 56 1 1757120566134315,
   unpack 51 1 2153626711949743,
   unpack 47 1 18720454597310,
   unpack 43 1 8597812841984,
   unpack 41 1 544390545645,
   unpack 38 1 213807681439,
   unpack 35 1 7756482846,
   unpack 32 1 3501043221,
   unpack 28 1 61111639,
   unpack 26 1 64181988,
   unpack 25 1 32418690,
   unpack 25 1 1725907,
   unpack 24 1 3299951,
   unpack 25 1 26230638,
   unpack 22 1 301464,
   unpack 22 1 502667,
   unpack 20 1 250875,
   unpack 23 1 7177791,
   unpack 22 1 786974,
   unpack 22 1 880226,
   unpack 23 1 7027907,
   unpack 24 1 12896632,
   unpack 25 1 7095802,
   unpack 25 1 29925956,
   unpack 59 1 121482392146903836,
   unpack 54 1 13629983362027201,
   unpack 49 1 87361626645045,
   unpack 45 1 28705691442734,
   unpack 42 1 780532619634,
   unpack 39 1 479796929780,
   unpack 36 1 16823151968,
   unpack 32 1 3452891591,
   unpack 29 1 582760,
   unpack 30 1 857171933,
   unpack 26 1 16236699,
   unpack 27 1 14186159,
   unpack 25 1 5616503,
   unpack 27 1 111320818,
   unpack 26 1 12851660,
   unpack 25 1 29658873,
   unpack 25 1 1343774,
   unpack 26 1 57241418,
   unpack 26 1 11208229,
   unpack 25 1 26648957,
   unpack 25 1 5626861,
   unpack 26 1 62045099,
   unpack 27 1 23376231,
   unpack 28 1 67030852,
   unpack 29 1 436426705,
   unpack 61 1 344383286685322318,
   unpack 56 1 57838256704806078,
   unpack 51 1 320910132961371,
   unpack 46 1 66255749336793,
   unpack 43 1 352008077813,
   unpack 41 1 1857472693934,
   unpack 37 1 2122633776,
   unpack 34 1 14504759769,
   unpack 32 1 1017557818,
   unpack 31 1 1930751518,
   unpack 30 1 220394007,
   unpack 26 1 8360606,
   unpack 27 1 22042377,
   unpack 29 1 428757836,
   unpack 29 1 103845659,
   unpack 28 1 259619140,
   unpack 28 1 23861109,
   unpack 28 1 241798269,
   unpack 29 1 120009082,
   unpack 29 1 441113072,
   unpack 29 1 121840311,
   unpack 23 1 611444,
   unpack 28 1 241707107,
   unpack 30 1 875486271,
   unpack 33 1 1675847525,
   unpack 31 1 416064067,
   unpack 63 1 803952312038183628,
   unpack 58 1 238177891775330786,
   unpack 53 1 866565718063618,
   unpack 49 1 450295089582222,
   unpack 46 1 13551466768994,
   unpack 43 1 8349039095747,
   unpack 41 1 524820380831,
   unpack 38 1 251347488716,
   unpack 36 1 2369603441,
   unpack 36 1 55778360686,
   unpack 36 1 12829895596,
   unpack 35 1 32722289154,
   unpack 35 1 5580603896,
   unpack 35 1 28155579733,
   unpack 35 1 5674809221,
   unpack 35 1 29266807300,
   unpack 35 1 5118026564,
   unpack 35 1 29237568900,
   unpack 35 1 5558283556,
   unpack 35 1 28242626563,
   unpack 35 1 8057100570,
   unpack 34 1 16893560669,
   unpack 35 1 4827875553,
   unpack 36 1 58203927055,
   unpack 35 1 4227700540,
   unpack 38 1 40843942892,
   unpack 40 1 978386480838]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 37 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 37 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 37 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 37 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 37 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 37 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 37 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 37 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 37 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 37 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 37 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 37 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 37 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 37 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 37 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 37 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 37 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 37 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 37 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 37 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 37 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 37 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 37 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 37 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 37 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 37 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 37 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 37 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 37 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s37

namespace FermionOffset.Pt27s38

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 98 1 258456325028528675187087900672

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 92 1 748806957392875292241968859,
   unpack 87 1 33171817581086284127795598,
   unpack 81 1 1960602227152759112372990,
   unpack 84 1 2607734130787250704344352,
   unpack 75 1 2864461807569580079320,
   unpack 73 1 383811052692918484191,
   unpack 79 1 54486469776233436882077,
   unpack 75 1 28542236278122427661461,
   unpack 69 1 89342267071129822978,
   unpack 62 1 4241624967091352202,
   unpack 78 1 34430481676071753962533,
   unpack 68 1 31218639212553520276,
   unpack 68 1 70755074109223989412,
   unpack 63 1 1931733481171762446,
   unpack 60 1 260030856672501155,
   unpack 73 1 1388300718470880153860,
   unpack 69 1 468756639781171799975,
   unpack 63 1 1071510706320403908,
   unpack 59 1 92114744932840151,
   unpack 56 1 15256354307638819,
   unpack 54 1 14981960513192241,
   unpack 72 1 695427755675499374950,
   unpack 64 1 15555852629695885056,
   unpack 59 1 1947649342946390,
   unpack 56 1 7085185063683579,
   unpack 54 1 2424623404764847,
   unpack 48 1 13871390512909,
   unpack 49 1 92203942705674,
   unpack 69 1 54806775012984499710,
   unpack 63 1 7292723468259450643,
   unpack 58 1 239324883803471231,
   unpack 55 1 32226948588465368,
   unpack 52 1 4001553188634201,
   unpack 50 1 989069059479446,
   unpack 46 1 67204658023238,
   unpack 45 1 27282105720576,
   unpack 66 1 7861929164559845921,
   unpack 61 1 1983413308799289399,
   unpack 56 1 1280120154828968,
   unpack 53 1 1609971439078855,
   unpack 49 1 64206575643304,
   unpack 47 1 115335184652744,
   unpack 41 1 2126115635180,
   unpack 42 1 3600396416105,
   unpack 37 1 413246298,
   unpack 65 1 5235912949664128632,
   unpack 60 1 936531092508273024,
   unpack 52 1 3782427215565280,
   unpack 45 1 8741281578067,
   unpack 46 1 1022519822506,
   unpack 46 1 54987115473213,
   unpack 41 1 1805095289061,
   unpack 41 1 1731476765860,
   unpack 37 1 112858386383,
   unpack 36 1 62083151077,
   unpack 64 1 1158197536182253597,
   unpack 58 1 249135817051146224,
   unpack 52 1 405981743195303,
   unpack 50 1 258716926504537,
   unpack 47 1 10379980143706,
   unpack 42 1 3890052538483,
   unpack 41 1 158973856036,
   unpack 39 1 420328493489,
   unpack 35 1 2794141961,
   unpack 34 1 13070596520,
   unpack 32 1 27840806,
   unpack 62 1 557629244238231659,
   unpack 57 1 114422798988750660,
   unpack 50 1 860410176744366,
   unpack 48 1 222979438167137,
   unpack 45 1 3120139882676,
   unpack 43 1 7128629936785,
   unpack 40 1 219931847858,
   unpack 38 1 259862280628,
   unpack 33 1 7551200544,
   unpack 34 1 14624994442,
   unpack 30 1 924985803,
   unpack 31 1 1915323638,
   unpack 62 1 1112293402136613410,
   unpack 55 1 28369091222658781,
   unpack 50 1 238355868402767,
   unpack 47 1 124290333305280,
   unpack 45 1 3999223124786,
   unpack 41 1 2014968663831,
   unpack 40 1 146184376701,
   unpack 36 1 60671513891,
   unpack 35 1 6365939036,
   unpack 26 1 4934011,
   unpack 31 1 72896637,
   unpack 26 1 56705139,
   unpack 29 1 9779729,
   unpack 60 1 176832025846511692,
   unpack 53 1 7534094205803806,
   unpack 50 1 229273307967079,
   unpack 47 1 124279185572697,
   unpack 44 1 1844675713032,
   unpack 42 1 3429585697087,
   unpack 39 1 69945391618,
   unpack 36 1 68140631592,
   unpack 32 1 470707483,
   unpack 32 1 3785962685,
   unpack 29 1 79671674,
   unpack 29 1 514764522,
   unpack 27 1 5099721,
   unpack 27 1 128708194,
   unpack 60 1 139278615990460573,
   unpack 51 1 1764591023915300,
   unpack 50 1 131958351987973,
   unpack 46 1 66691874288264,
   unpack 44 1 2716302245324,
   unpack 41 1 1903357504530,
   unpack 39 1 83119685250,
   unpack 34 1 16471185667,
   unpack 34 1 3578743769,
   unpack 29 1 411912369,
   unpack 30 1 170748536,
   unpack 28 1 214754851,
   unpack 28 1 55037151,
   unpack 24 1 14233933,
   unpack 25 1 989245,
   unpack 59 1 125455323345456508,
   unpack 52 1 3453877166257910,
   unpack 49 1 21743424942103,
   unpack 46 1 64288609472420,
   unpack 43 1 393539296391,
   unpack 41 1 1815010891819,
   unpack 38 1 34381808239,
   unpack 35 1 28959014759,
   unpack 32 1 819679670,
   unpack 31 1 1689277591,
   unpack 28 1 49143553,
   unpack 28 1 255519739,
   unpack 26 1 11707498,
   unpack 26 1 51004151,
   unpack 23 1 513395,
   unpack 20 1 258713,
   unpack 58 1 25052680920297775,
   unpack 52 1 3653236084036678,
   unpack 49 1 94254815504993,
   unpack 46 1 54616120888620,
   unpack 43 1 1278266628810,
   unpack 40 1 1009607931926,
   unpack 38 1 64691074456,
   unpack 34 1 13172324888,
   unpack 32 1 124703242,
   unpack 26 1 57324084,
   unpack 29 1 94317706,
   unpack 26 1 66227986,
   unpack 26 1 7312945,
   unpack 23 1 8149648,
   unpack 23 1 1148245,
   unpack 19 1 415269,
   unpack 22 1 827343,
   unpack 57 1 23330074960595259,
   unpack 52 1 3666166653679364,
   unpack 48 1 24597562457664,
   unpack 45 1 31423878417259,
   unpack 42 1 194160926775,
   unpack 40 1 867356146769,
   unpack 37 1 33262221493,
   unpack 34 1 13325671162,
   unpack 31 1 225277242,
   unpack 29 1 485330076,
   unpack 28 1 60555253,
   unpack 27 1 123003081,
   unpack 24 1 1126686,
   unpack 24 1 14375608,
   unpack 21 1 2051044,
   unpack 21 1 2093017,
   unpack 19 1 67958,
   unpack 22 1 3515467,
   unpack 57 1 30668522361874712,
   unpack 52 1 3484759733738137,
   unpack 48 1 67366975097607,
   unpack 44 1 17059977020793,
   unpack 42 1 965273279216,
   unpack 39 1 457450354028,
   unpack 36 1 14351013641,
   unpack 33 1 6661285519,
   unpack 31 1 122151486,
   unpack 29 1 423001370,
   unpack 29 1 122124917,
   unpack 27 1 109586805,
   unpack 26 1 13406197,
   unpack 23 1 7773558,
   unpack 21 1 170138,
   unpack 19 1 59309,
   unpack 21 1 163120,
   unpack 19 1 438471,
   unpack 22 1 368741,
   unpack 57 1 32554478059016336,
   unpack 52 1 3405211319678390,
   unpack 47 1 16659539327721,
   unpack 44 1 13683595528186,
   unpack 41 1 381557483148,
   unpack 38 1 239873489670,
   unpack 35 1 7525951593,
   unpack 32 1 3781189125,
   unpack 31 1 334047629,
   unpack 29 1 518185740,
   unpack 28 1 11118088,
   unpack 27 1 132603644,
   unpack 26 1 14787726,
   unpack 25 1 25846991,
   unpack 20 1 95913,
   unpack 24 1 13149334,
   unpack 23 1 1864207,
   unpack 24 1 13559709,
   unpack 24 1 3630603,
   unpack 23 1 8287424,
   unpack 57 1 17112613001314815,
   unpack 52 1 3555688011490862,
   unpack 47 1 24296371133090,
   unpack 43 1 8133825212991,
   unpack 41 1 469665709741,
   unpack 37 1 136970866283,
   unpack 34 1 1248703493,
   unpack 32 1 3442304888,
   unpack 30 1 210330298,
   unpack 28 1 216982424,
   unpack 27 1 6135083,
   unpack 26 1 61681701,
   unpack 26 1 16308195,
   unpack 23 1 8327260,
   unpack 23 1 228043,
   unpack 22 1 4147512,
   unpack 23 1 979974,
   unpack 23 1 6891527,
   unpack 22 1 6156,
   unpack 23 1 6638456,
   unpack 23 1 1479048,
   unpack 58 1 71090804057121632,
   unpack 52 1 4124120116621117,
   unpack 47 1 13595533150898,
   unpack 44 1 13827371973412,
   unpack 41 1 287925856277,
   unpack 38 1 216055818768,
   unpack 35 1 6329175756,
   unpack 33 1 6592539885,
   unpack 29 1 56601909,
   unpack 25 1 27015547,
   unpack 25 1 4827972,
   unpack 26 1 65401703,
   unpack 26 1 9881667,
   unpack 25 1 33022362,
   unpack 24 1 786995,
   unpack 25 1 25192100,
   unpack 24 1 2276842,
   unpack 24 1 15593026,
   unpack 24 1 3177604,
   unpack 23 1 7052969,
   unpack 23 1 303096,
   unpack 24 1 14757451,
   unpack 58 1 3322006342173911,
   unpack 53 1 8109201438016588,
   unpack 48 1 7002082973955,
   unpack 45 1 28378480454781,
   unpack 42 1 767245530519,
   unpack 38 1 248753923436,
   unpack 36 1 9249975320,
   unpack 34 1 15029129539,
   unpack 31 1 423606961,
   unpack 28 1 55623534,
   unpack 25 1 5359793,
   unpack 28 1 220717418,
   unpack 28 1 39389526,
   unpack 28 1 210304219,
   unpack 27 1 13235732,
   unpack 27 1 118431369,
   unpack 27 1 20707135,
   unpack 27 1 108341984,
   unpack 26 1 1739304,
   unpack 26 1 61893867,
   unpack 26 1 9249914,
   unpack 25 1 30261685,
   unpack 25 1 5848435,
   unpack 60 1 136423940272081085,
   unpack 55 1 28701414052130777,
   unpack 50 1 120727068743548,
   unpack 46 1 60506847586328,
   unpack 43 1 1985359087101,
   unpack 39 1 508529820169,
   unpack 37 1 4129974450,
   unpack 35 1 27626781099,
   unpack 32 1 691412381,
   unpack 29 1 411899599,
   unpack 29 1 411342797,
   unpack 28 1 62851387,
   unpack 26 1 5923604,
   unpack 28 1 205371202,
   unpack 24 1 1259072,
   unpack 24 1 2695799,
   unpack 22 1 702249,
   unpack 25 1 30592090,
   unpack 24 1 3137398,
   unpack 25 1 3217222,
   unpack 26 1 57415626,
   unpack 26 1 56317226,
   unpack 27 1 29241467,
   unpack 21 1 255206,
   unpack 62 1 627412006148664589,
   unpack 57 1 111386326050956544,
   unpack 52 1 941688591725535,
   unpack 47 1 108567695849631,
   unpack 44 1 4265449587124,
   unpack 41 1 1873359870756,
   unpack 39 1 84940230328,
   unpack 32 1 4110743685,
   unpack 32 1 528515167,
   unpack 32 1 3427407723,
   unpack 31 1 298649055,
   unpack 26 1 16503756,
   unpack 29 1 21822926,
   unpack 30 1 967251437,
   unpack 30 1 216441469,
   unpack 30 1 872426457,
   unpack 30 1 245602061,
   unpack 30 1 869670190,
   unpack 30 1 206005378,
   unpack 30 1 836428345,
   unpack 30 1 213501712,
   unpack 30 1 815440777,
   unpack 30 1 253317099,
   unpack 30 1 836655647,
   unpack 30 1 994407240,
   unpack 64 1 2630351550447162072,
   unpack 59 1 437136362159308825,
   unpack 53 1 773820289563204,
   unpack 48 1 232526323142347,
   unpack 45 1 2081128121210,
   unpack 43 1 8060993467647,
   unpack 41 1 514363650404,
   unpack 36 1 60404432644,
   unpack 32 1 1030706016,
   unpack 33 1 8138085944,
   unpack 33 1 1019801233,
   unpack 30 1 42450964,
   unpack 29 1 519979251,
   unpack 29 1 455633864,
   unpack 28 1 36766888,
   unpack 28 1 224029257,
   unpack 29 1 127834503,
   unpack 29 1 407453424,
   unpack 28 1 43697005,
   unpack 24 1 1369948,
   unpack 29 1 44669874,
   unpack 30 1 928191950,
   unpack 30 1 893629357,
   unpack 31 1 2039035269,
   unpack 34 1 2950632416,
   unpack 32 1 3811046352,
   unpack 66 1 16610699064055363621,
   unpack 60 1 1112916114968863044,
   unpack 56 1 16751682669560275,
   unpack 51 1 2225487339335802,
   unpack 48 1 41045602806280,
   unpack 46 1 60557498064268,
   unpack 44 1 3104850155246,
   unpack 42 1 3569016386556,
   unpack 40 1 131280685024,
   unpack 39 1 458348888459,
   unpack 38 1 16040293709,
   unpack 38 1 225007187572,
   unpack 38 1 65173005975,
   unpack 37 1 135167639688,
   unpack 37 1 1810113383,
   unpack 38 1 207290738681,
   unpack 38 1 65475757058,
   unpack 38 1 208858041890,
   unpack 37 1 1578749190,
   unpack 37 1 127005644853,
   unpack 37 1 18615042804,
   unpack 37 1 125685944389,
   unpack 38 1 43370355921,
   unpack 39 1 459737757259,
   unpack 39 1 46549097386,
   unpack 38 1 269119506384,
   unpack 41 1 1790737497879]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 38 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 38 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 38 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 38 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 38 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 38 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 38 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 38 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 38 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 38 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 38 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 38 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 38 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 38 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 38 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 38 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 38 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 38 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 38 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 38 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 38 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 38 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 38 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 38 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 38 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 38 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 38 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 38 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 38 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s38

namespace FermionOffset.Pt27s39

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 101 1 2267650600228229401496703205376

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 95 1 991199492816106501567386663,
   unpack 90 1 164165039721745812201320747,
   unpack 84 1 17598395302932722085321314,
   unpack 87 1 15445249524644840546493068,
   unpack 79 1 134617171720120373419261,
   unpack 77 1 33309656668456775336657,
   unpack 82 1 711033020877111197960018,
   unpack 78 1 239559833649299038704334,
   unpack 73 1 1845097657148228724785,
   unpack 66 1 56967455911725489712,
   unpack 81 1 141912910404571329609787,
   unpack 72 1 3684870716870005959891,
   unpack 71 1 512040139814596929075,
   unpack 66 1 15889432086333832363,
   unpack 62 1 219476777146326433,
   unpack 77 1 37569006248486659203611,
   unpack 72 1 3904047313453400056104,
   unpack 66 1 8920954252424006845,
   unpack 61 1 334526078986613447,
   unpack 57 1 10238125077371258,
   unpack 58 1 222076736279960655,
   unpack 75 1 4870729468052714008878,
   unpack 68 1 292933899798645880347,
   unpack 63 1 960573411490227909,
   unpack 59 1 44046494534492754,
   unpack 57 1 19006720733922582,
   unpack 53 1 7519968455190413,
   unpack 52 1 306291623337158,
   unpack 73 1 1889753542358301023041,
   unpack 66 1 71287651085440886969,
   unpack 61 1 2176492373515014025,
   unpack 59 1 454103805096844431,
   unpack 56 1 55267649109125010,
   unpack 54 1 13855844152318679,
   unpack 50 1 934181288774598,
   unpack 48 1 232686080744728,
   unpack 70 1 130323164372099631058,
   unpack 64 1 15277166705415118121,
   unpack 60 1 155235998398326029,
   unpack 56 1 3113524404531299,
   unpack 53 1 1818477479385639,
   unpack 50 1 949019934774961,
   unpack 44 1 16749125281710,
   unpack 45 1 29563783498423,
   unpack 40 1 175997064928,
   unpack 68 1 15733871274200732566,
   unpack 63 1 8030585236241553943,
   unpack 56 1 59534781604534024,
   unpack 48 1 216154950869930,
   unpack 50 1 202880528755706,
   unpack 49 1 434793500037335,
   unpack 44 1 14669099736189,
   unpack 44 1 13745491082073,
   unpack 40 1 1026057784022,
   unpack 40 1 854173688892,
   unpack 68 1 69664252816554406305,
   unpack 61 1 2038726196204011375,
   unpack 55 1 2827589689798240,
   unpack 53 1 2026822777187699,
   unpack 50 1 80562293118901,
   unpack 43 1 7506602079503,
   unpack 44 1 927130870063,
   unpack 41 1 1938552460599,
   unpack 39 1 119123437486,
   unpack 37 1 108850146079,
   unpack 37 1 34291909048,
   unpack 66 1 13887769012423569557,
   unpack 60 1 911148514093079856,
   unpack 53 1 7252745434848698,
   unpack 51 1 1798523878579671,
   unpack 48 1 46537311685705,
   unpack 46 1 54402681084910,
   unpack 43 1 2099440333273,
   unpack 41 1 2154836306552,
   unpack 36 1 58130527167,
   unpack 37 1 136755582439,
   unpack 33 1 7330560463,
   unpack 35 1 26907259638,
   unpack 65 1 4893571898531171251,
   unpack 57 1 139627796280118405,
   unpack 53 1 1295311913804826,
   unpack 50 1 916021145293030,
   unpack 48 1 39264104009299,
   unpack 44 1 14219555668469,
   unpack 43 1 749060773826,
   unpack 39 1 451776038726,
   unpack 38 1 11989264797,
   unpack 27 1 128677532,
   unpack 35 1 5345679667,
   unpack 28 1 247183599,
   unpack 33 1 1749059748,
   unpack 63 1 589068997291698602,
   unpack 56 1 58847284515609773,
   unpack 53 1 1948982821832683,
   unpack 50 1 1052370557240909,
   unpack 47 1 30025121007432,
   unpack 45 1 28559682447131,
   unpack 42 1 764507454466,
   unpack 40 1 879062171454,
   unpack 36 1 10159219526,
   unpack 36 1 52663671324,
   unpack 32 1 403607546,
   unpack 33 1 6555580887,
   unpack 31 1 454556303,
   unpack 30 1 984703412,
   unpack 63 1 1172225236519634600,
   unpack 55 1 28507629207089636,
   unpack 53 1 517488360090429,
   unpack 49 1 521785387395153,
   unpack 47 1 23547824560302,
   unpack 44 1 15975733705803,
   unpack 42 1 749871954346,
   unpack 38 1 233466912907,
   unpack 37 1 19570368007,
   unpack 32 1 4194607898,
   unpack 33 1 1167000575,
   unpack 31 1 1969224009,
   unpack 31 1 461411725,
   unpack 28 1 238161859,
   unpack 28 1 58951327,
   unpack 62 1 919257103473371413,
   unpack 55 1 33407937164131857,
   unpack 53 1 2093149923227512,
   unpack 49 1 514723349884374,
   unpack 46 1 1146469376507,
   unpack 44 1 14902423736532,
   unpack 41 1 257161509665,
   unpack 38 1 256361688977,
   unpack 36 1 16888446904,
   unpack 34 1 13564305386,
   unpack 31 1 183267373,
   unpack 31 1 1913275965,
   unpack 29 1 61228266,
   unpack 28 1 240796830,
   unpack 26 1 12175084,
   unpack 24 1 13459753,
   unpack 61 1 216164718900389682,
   unpack 55 1 34141135387949165,
   unpack 52 1 546204036753524,
   unpack 49 1 426473336330312,
   unpack 46 1 7711363796789,
   unpack 43 1 8537530250134,
   unpack 40 1 3952568731,
   unpack 38 1 208699281139,
   unpack 36 1 15923095880,
   unpack 31 1 1955159085,
   unpack 32 1 998370569,
   unpack 29 1 524526017,
   unpack 29 1 128456500,
   unpack 26 1 64426777,
   unpack 23 1 482279,
   unpack 25 1 29441599,
   unpack 26 1 16413452,
   unpack 60 1 224422271191300304,
   unpack 55 1 32896577131237802,
   unpack 51 1 38766117783565,
   unpack 48 1 242593240993630,
   unpack 45 1 356289775759,
   unpack 43 1 7332872249902,
   unpack 39 1 2323307957,
   unpack 37 1 128142119517,
   unpack 35 1 6519280591,
   unpack 32 1 3609395771,
   unpack 31 1 364782611,
   unpack 30 1 847645222,
   unpack 28 1 47603476,
   unpack 27 1 101032923,
   unpack 25 1 26352238,
   unpack 26 1 53738255,
   unpack 21 1 51580,
   unpack 25 1 31985733,
   unpack 59 1 9877130404031544,
   unpack 55 1 29486881264932995,
   unpack 51 1 433480068734413,
   unpack 47 1 130528402656071,
   unpack 45 1 6178658457370,
   unpack 42 1 3867832372314,
   unpack 39 1 101264976048,
   unpack 37 1 110732354803,
   unpack 34 1 147480165,
   unpack 32 1 3930564211,
   unpack 31 1 71914254,
   unpack 30 1 902122787,
   unpack 29 1 105513758,
   unpack 26 1 66932562,
   unpack 26 1 4873298,
   unpack 26 1 56794755,
   unpack 26 1 12974061,
   unpack 26 1 53861613,
   unpack 26 1 14013780,
   unpack 60 1 270459543619357067,
   unpack 55 1 28076143926096661,
   unpack 50 1 22805783005436,
   unpack 47 1 110531935177380,
   unpack 44 1 1172789239685,
   unpack 41 1 2152482918339,
   unpack 38 1 29726980096,
   unpack 36 1 59032149656,
   unpack 34 1 1803763031,
   unpack 32 1 3436404484,
   unpack 31 1 348303267,
   unpack 30 1 980080374,
   unpack 29 1 132566495,
   unpack 28 1 223368380,
   unpack 25 1 58171,
   unpack 27 1 120360247,
   unpack 26 1 7047965,
   unpack 27 1 110009048,
   unpack 27 1 33224417,
   unpack 27 1 101013537,
   unpack 60 1 143867446063427380,
   unpack 55 1 29916954099150988,
   unpack 50 1 89805089470978,
   unpack 47 1 114771256709377,
   unpack 44 1 1085653122350,
   unpack 41 1 1844649605404,
   unpack 38 1 45778780417,
   unpack 36 1 52550077415,
   unpack 32 1 162499726,
   unpack 31 1 1630633845,
   unpack 30 1 259805522,
   unpack 29 1 529709320,
   unpack 28 1 12954662,
   unpack 27 1 110606755,
   unpack 26 1 6774676,
   unpack 25 1 29296247,
   unpack 25 1 4513187,
   unpack 25 1 29018936,
   unpack 25 1 8293338,
   unpack 24 1 13168197,
   unpack 26 1 12752026,
   unpack 60 1 83947693732152550,
   unpack 56 1 54087862543211908,
   unpack 51 1 409878638280687,
   unpack 48 1 212633105178814,
   unpack 45 1 7513816828966,
   unpack 41 1 1877334007222,
   unpack 38 1 15236046678,
   unpack 36 1 54321514214,
   unpack 32 1 103580433,
   unpack 26 1 51401185,
   unpack 28 1 9191486,
   unpack 29 1 525935955,
   unpack 29 1 67477465,
   unpack 29 1 422618124,
   unpack 27 1 7966266,
   unpack 27 1 118897781,
   unpack 27 1 26728613,
   unpack 27 1 105113057,
   unpack 24 1 1137847,
   unpack 25 1 25817019,
   unpack 25 1 29241378,
   unpack 25 1 27214066,
   unpack 61 1 202103101328157049,
   unpack 57 1 111153018774731735,
   unpack 52 1 561562080924590,
   unpack 49 1 435669748075273,
   unpack 45 1 4588837668849,
   unpack 41 1 1816625786347,
   unpack 39 1 60673099389,
   unpack 37 1 117188450630,
   unpack 34 1 2659345517,
   unpack 30 1 827004975,
   unpack 29 1 431454821,
   unpack 30 1 992844276,
   unpack 31 1 451114301,
   unpack 30 1 1004928576,
   unpack 29 1 22768629,
   unpack 29 1 531327156,
   unpack 29 1 62175344,
   unpack 28 1 264029269,
   unpack 28 1 50620556,
   unpack 27 1 132392748,
   unpack 24 1 13414538,
   unpack 28 1 63582560,
   unpack 28 1 259050138,
   unpack 63 1 1507138848128105353,
   unpack 58 1 257623554126790767,
   unpack 53 1 1234735902654349,
   unpack 50 1 846152026933879,
   unpack 45 1 1897396276342,
   unpack 40 1 998516472350,
   unpack 41 1 471040681727,
   unpack 37 1 122481257542,
   unpack 35 1 915022822,
   unpack 29 1 421483763,
   unpack 31 1 1620154810,
   unpack 29 1 24910004,
   unpack 30 1 245064944,
   unpack 30 1 981741408,
   unpack 28 1 33113638,
   unpack 27 1 108039829,
   unpack 27 1 16070798,
   unpack 28 1 251576351,
   unpack 25 1 27451393,
   unpack 27 1 1621337,
   unpack 28 1 235151457,
   unpack 29 1 454091338,
   unpack 29 1 111888494,
   unpack 31 1 462918128,
   unpack 65 1 4445391533319736292,
   unpack 60 1 893074809141108955,
   unpack 54 1 715193294868095,
   unpack 49 1 478753713256490,
   unpack 46 1 601959962412,
   unpack 43 1 8187314401315,
   unpack 42 1 887291914400,
   unpack 38 1 209062298759,
   unpack 36 1 1837494250,
   unpack 34 1 13735474331,
   unpack 34 1 2439042419,
   unpack 31 1 2135823142,
   unpack 33 1 1817506500,
   unpack 33 1 6997431649,
   unpack 33 1 1383704025,
   unpack 33 1 6952581753,
   unpack 33 1 1781579101,
   unpack 33 1 6920400276,
   unpack 33 1 1676270982,
   unpack 33 1 6962260807,
   unpack 33 1 1821623176,
   unpack 32 1 4126787644,
   unpack 33 1 1900360166,
   unpack 33 1 7989608262,
   unpack 33 1 1869941954,
   unpack 67 1 28023215587900582663,
   unpack 61 1 1999427119506704100,
   unpack 56 1 11967411591779566,
   unpack 51 1 1820108288851005,
   unpack 48 1 65090999557730,
   unpack 46 1 63266009125615,
   unpack 43 1 702340869846,
   unpack 41 1 1915317330186,
   unpack 39 1 25807754587,
   unpack 38 1 218844691195,
   unpack 37 1 29479699831,
   unpack 34 1 13669409033,
   unpack 33 1 8243017794,
   unpack 33 1 885302069,
   unpack 32 1 4003518022,
   unpack 32 1 3489542740,
   unpack 32 1 161811740,
   unpack 32 1 3436284864,
   unpack 30 1 1038244096,
   unpack 33 1 1296692584,
   unpack 33 1 6486497521,
   unpack 33 1 7718399150,
   unpack 35 1 1586709626,
   unpack 37 1 128504487287,
   unpack 38 1 62398552157,
   unpack 38 1 233106049282,
   unpack 69 1 139821970746235531029,
   unpack 63 1 6975764464691595397,
   unpack 58 1 40562409492739770,
   unpack 55 1 28236076349016982,
   unpack 51 1 332051858766434,
   unpack 49 1 446796517094076,
   unpack 47 1 28069041498379,
   unpack 45 1 30558442051598,
   unpack 43 1 1072916101351,
   unpack 42 1 3487849319508,
   unpack 41 1 422521717358,
   unpack 40 1 991827496496,
   unpack 40 1 161863686750,
   unpack 40 1 927973554076,
   unpack 40 1 166642018479,
   unpack 40 1 960689465278,
   unpack 40 1 115781211533,
   unpack 40 1 979057593112,
   unpack 40 1 151063424866,
   unpack 40 1 901374674650,
   unpack 40 1 217760365555,
   unpack 40 1 984478415806,
   unpack 41 1 299050198158,
   unpack 42 1 3681173025372,
   unpack 42 1 484487695592,
   unpack 42 1 3620643267624,
   unpack 41 1 2036365071091]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 39 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 39 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 39 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 39 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 39 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 39 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 39 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 39 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 39 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 39 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 39 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 39 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 39 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 39 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 39 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 39 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 39 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 39 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 39 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 39 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 39 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 39 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 39 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 39 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 39 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 39 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 39 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 39 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 39 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s39

namespace FermionOffset.Pt27s40

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 98 1 258456325028528675187087900672

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 92 1 543533451679343251747889110,
   unpack 87 1 31071682790268437766058297,
   unpack 81 1 2015133448781669839632708,
   unpack 84 1 3591251688240966635854389,
   unpack 76 1 16005864155470834582704,
   unpack 73 1 145243788964768554197,
   unpack 78 1 12213077340195177836204,
   unpack 74 1 17374297501661965928619,
   unpack 69 1 6688981845693913663,
   unpack 62 1 3514484568265461882,
   unpack 78 1 56422357403155700351852,
   unpack 70 1 893791084124818006525,
   unpack 67 1 13987002524614457094,
   unpack 62 1 880104530903871718,
   unpack 59 1 135224234447376933,
   unpack 73 1 47284536139547002745,
   unpack 69 1 458348607371086731934,
   unpack 63 1 2167657896538575250,
   unpack 56 1 62366565119108493,
   unpack 54 1 13920985531697393,
   unpack 54 1 17515402414769942,
   unpack 72 1 964232916814202477890,
   unpack 65 1 34551347553849441278,
   unpack 60 1 150395167468859747,
   unpack 56 1 14593881056473218,
   unpack 53 1 503862177361388,
   unpack 50 1 1016519700101154,
   unpack 49 1 115438134322498,
   unpack 69 1 32894059742270971930,
   unpack 63 1 8689434103277954773,
   unpack 58 1 220805794801937233,
   unpack 55 1 31078634842225025,
   unpack 52 1 3552016590559706,
   unpack 50 1 1000378561459419,
   unpack 46 1 61103958493812,
   unpack 44 1 16329639855539,
   unpack 67 1 24864573948882856978,
   unpack 60 1 1033162943248953301,
   unpack 56 1 538077125144523,
   unpack 53 1 1870691974738687,
   unpack 50 1 268852418312899,
   unpack 46 1 69149389510639,
   unpack 42 1 963853167412,
   unpack 41 1 2084082311715,
   unpack 37 1 25533429843,
   unpack 65 1 5495930286582909900,
   unpack 59 1 574681549495717633,
   unpack 53 1 6958948509547555,
   unpack 47 1 136886013801231,
   unpack 47 1 33701083480640,
   unpack 45 1 30110982273319,
   unpack 34 1 2706088098,
   unpack 40 1 953953093761,
   unpack 37 1 105313403372,
   unpack 36 1 62844272911,
   unpack 64 1 1739965300797739192,
   unpack 57 1 133125574613111578,
   unpack 52 1 922242333365457,
   unpack 49 1 105986426865929,
   unpack 47 1 29849002358494,
   unpack 40 1 182657044940,
   unpack 41 1 262211921096,
   unpack 37 1 117378232802,
   unpack 36 1 10984320705,
   unpack 33 1 6821614980,
   unpack 34 1 4272540065,
   unpack 62 1 598389765525473491,
   unpack 56 1 60136377350265840,
   unpack 49 1 431338021462443,
   unpack 47 1 125783519064100,
   unpack 44 1 1883720634183,
   unpack 42 1 3575125864474,
   unpack 39 1 35217185445,
   unpack 38 1 223988297225,
   unpack 32 1 547947180,
   unpack 34 1 14805685592,
   unpack 28 1 38764315,
   unpack 31 1 1941544030,
   unpack 62 1 1118373052493229072,
   unpack 53 1 6897954181797975,
   unpack 50 1 161263433705718,
   unpack 46 1 60159591958774,
   unpack 44 1 1882807253361,
   unpack 40 1 1058214476810,
   unpack 40 1 260616884649,
   unpack 36 1 53684639053,
   unpack 35 1 5193607034,
   unpack 30 1 970041655,
   unpack 32 1 1060119926,
   unpack 27 1 124318096,
   unpack 29 1 104072450,
   unpack 60 1 275614305614078628,
   unpack 52 1 3613333677285705,
   unpack 49 1 48891370183284,
   unpack 47 1 106405580282771,
   unpack 43 1 959930100734,
   unpack 41 1 1993244269087,
   unpack 38 1 13634658239,
   unpack 36 1 62774280050,
   unpack 33 1 917845748,
   unpack 32 1 3659442467,
   unpack 29 1 26887371,
   unpack 29 1 437049360,
   unpack 27 1 26342396,
   unpack 26 1 56906750,
   unpack 59 1 20670431142030815,
   unpack 52 1 3507283060354464,
   unpack 50 1 252211853879055,
   unpack 46 1 54979440060870,
   unpack 43 1 615018594966,
   unpack 41 1 1684573191716,
   unpack 38 1 16688338242,
   unpack 35 1 27111987314,
   unpack 34 1 4228487446,
   unpack 29 1 495858007,
   unpack 30 1 260390169,
   unpack 27 1 129724455,
   unpack 26 1 60376,
   unpack 25 1 25434035,
   unpack 23 1 1664495,
   unpack 58 1 60582789907620105,
   unpack 52 1 4072433011610304,
   unpack 49 1 104341918418678,
   unpack 46 1 55632634283809,
   unpack 43 1 1917757503528,
   unpack 40 1 1070229792471,
   unpack 37 1 89611826,
   unpack 35 1 27878201294,
   unpack 32 1 492231839,
   unpack 30 1 909372017,
   unpack 28 1 53640993,
   unpack 27 1 114705867,
   unpack 25 1 6919788,
   unpack 24 1 14584692,
   unpack 21 1 217402,
   unpack 22 1 3460355,
   unpack 57 1 18440510613136154,
   unpack 52 1 3940764967298693,
   unpack 48 1 601473064538,
   unpack 45 1 30208569536362,
   unpack 42 1 69639087855,
   unpack 40 1 903504929585,
   unpack 37 1 21702733881,
   unpack 34 1 15422007021,
   unpack 32 1 655360899,
   unpack 28 1 258536476,
   unpack 28 1 44152393,
   unpack 25 1 32258289,
   unpack 24 1 431640,
   unpack 23 1 6333577,
   unpack 21 1 478965,
   unpack 21 1 1682110,
   unpack 22 1 435608,
   unpack 56 1 8244850689626614,
   unpack 52 1 3595354413247218,
   unpack 48 1 42861163200772,
   unpack 44 1 17437723909277,
   unpack 42 1 819636802350,
   unpack 39 1 526717542058,
   unpack 36 1 6959124447,
   unpack 34 1 14164917547,
   unpack 31 1 27180150,
   unpack 28 1 258638998,
   unpack 27 1 2682711,
   unpack 26 1 54526304,
   unpack 24 1 3869518,
   unpack 23 1 8335676,
   unpack 20 1 1044996,
   unpack 22 1 4134782,
   unpack 18 1 216387,
   unpack 22 1 3334530,
   unpack 56 1 8673549479221038,
   unpack 51 1 2109186707830469,
   unpack 47 1 9075762054210,
   unpack 44 1 14338603173823,
   unpack 41 1 141094652828,
   unpack 39 1 417363421599,
   unpack 36 1 15270591176,
   unpack 33 1 8136217765,
   unpack 31 1 349009474,
   unpack 28 1 260196214,
   unpack 27 1 2663990,
   unpack 26 1 50406413,
   unpack 25 1 6840817,
   unpack 23 1 6298356,
   unpack 23 1 1603748,
   unpack 22 1 3661381,
   unpack 22 1 485795,
   unpack 22 1 3223401,
   unpack 22 1 699932,
   unpack 56 1 9297808059689122,
   unpack 51 1 1972600329174321,
   unpack 47 1 20235294664062,
   unpack 43 1 8693910197879,
   unpack 41 1 438799072177,
   unpack 38 1 227673168940,
   unpack 35 1 4071609179,
   unpack 33 1 6447874600,
   unpack 30 1 114597439,
   unpack 28 1 213843475,
   unpack 27 1 31806781,
   unpack 26 1 59684108,
   unpack 24 1 3793100,
   unpack 24 1 14536681,
   unpack 20 1 7931,
   unpack 23 1 6408054,
   unpack 21 1 234306,
   unpack 22 1 3724385,
   unpack 21 1 479936,
   unpack 22 1 3216698,
   unpack 56 1 5563335503705492,
   unpack 51 1 2123734802529473,
   unpack 47 1 17165048619215,
   unpack 44 1 13775682189471,
   unpack 41 1 438658056403,
   unpack 37 1 136685301221,
   unpack 35 1 6679107800,
   unpack 32 1 3508388581,
   unpack 29 1 105640655,
   unpack 25 1 31601601,
   unpack 26 1 4455363,
   unpack 26 1 52559162,
   unpack 25 1 5806531,
   unpack 24 1 13498642,
   unpack 23 1 1966766,
   unpack 22 1 3481406,
   unpack 21 1 174725,
   unpack 20 1 820881,
   unpack 18 1 42233,
   unpack 19 1 46329,
   unpack 20 1 184818,
   unpack 57 1 32956453669869656,
   unpack 52 1 3946450716146898,
   unpack 48 1 55193338864368,
   unpack 44 1 16459543123248,
   unpack 41 1 264849699460,
   unpack 37 1 124089311072,
   unpack 35 1 6418855348,
   unpack 32 1 4285236299,
   unpack 27 1 7551413,
   unpack 26 1 52755400,
   unpack 25 1 2605533,
   unpack 26 1 59983702,
   unpack 26 1 16523676,
   unpack 25 1 31991583,
   unpack 24 1 1615382,
   unpack 24 1 13395401,
   unpack 24 1 3918255,
   unpack 23 1 7337306,
   unpack 21 1 477534,
   unpack 20 1 967036,
   unpack 22 1 3678744,
   unpack 22 1 466479,
   unpack 58 1 33254811639492405,
   unpack 53 1 8077484780613207,
   unpack 49 1 99755818703866,
   unpack 45 1 31091996310977,
   unpack 41 1 107175231039,
   unpack 36 1 52307634969,
   unpack 36 1 11631469368,
   unpack 33 1 8020751193,
   unpack 30 1 20392799,
   unpack 27 1 24510389,
   unpack 25 1 26730641,
   unpack 26 1 51229458,
   unpack 26 1 355323,
   unpack 26 1 56704129,
   unpack 25 1 7599648,
   unpack 25 1 26928984,
   unpack 25 1 7431203,
   unpack 24 1 13029878,
   unpack 23 1 924012,
   unpack 22 1 3165787,
   unpack 22 1 144889,
   unpack 22 1 849580,
   unpack 25 1 27725165,
   unpack 60 1 157720098544659127,
   unpack 54 1 17373696222229433,
   unpack 50 1 223206495157125,
   unpack 46 1 54210611807001,
   unpack 41 1 265390000207,
   unpack 37 1 119805047490,
   unpack 37 1 17643913391,
   unpack 34 1 12904621109,
   unpack 32 1 992630118,
   unpack 29 1 437382394,
   unpack 27 1 118972232,
   unpack 24 1 13480030,
   unpack 26 1 10595919,
   unpack 27 1 104946982,
   unpack 25 1 178979,
   unpack 25 1 30236286,
   unpack 25 1 3238933,
   unpack 25 1 31289056,
   unpack 25 1 6202201,
   unpack 24 1 13189032,
   unpack 24 1 3075833,
   unpack 26 1 52837180,
   unpack 26 1 14275686,
   unpack 26 1 13978369,
   unpack 62 1 975612934954369670,
   unpack 56 1 56376231174475245,
   unpack 51 1 478257168499872,
   unpack 46 1 54813263614731,
   unpack 42 1 207304124609,
   unpack 40 1 847007194074,
   unpack 38 1 15070558759,
   unpack 34 1 14040323255,
   unpack 34 1 3734426652,
   unpack 31 1 1683737834,
   unpack 30 1 191464168,
   unpack 28 1 217481225,
   unpack 28 1 8848668,
   unpack 29 1 437162071,
   unpack 29 1 82397452,
   unpack 29 1 433571940,
   unpack 29 1 111387708,
   unpack 29 1 425529376,
   unpack 29 1 97985857,
   unpack 29 1 437411157,
   unpack 29 1 124073854,
   unpack 28 1 241528628,
   unpack 29 1 93038946,
   unpack 29 1 509126566,
   unpack 30 1 162873307,
   unpack 63 1 675435562226806876,
   unpack 57 1 127340865355251111,
   unpack 52 1 497234261646485,
   unpack 47 1 133901691036719,
   unpack 45 1 7910260087439,
   unpack 42 1 3979847384756,
   unpack 40 1 153779562988,
   unpack 38 1 216867108282,
   unpack 36 1 1979563861,
   unpack 35 1 26797156972,
   unpack 33 1 422889321,
   unpack 31 1 1759050133,
   unpack 30 1 907579982,
   unpack 30 1 105657655,
   unpack 29 1 439985986,
   unpack 28 1 229276935,
   unpack 29 1 92899864,
   unpack 28 1 265275561,
   unpack 28 1 220527371,
   unpack 30 1 263251390,
   unpack 29 1 426447552,
   unpack 30 1 856239839,
   unpack 32 1 930627271,
   unpack 33 1 7213135596,
   unpack 33 1 246028044,
   unpack 34 1 15292454994,
   unpack 65 1 7540693537888952352,
   unpack 59 1 456602523502474159,
   unpack 55 1 7970224639010309,
   unpack 51 1 1895600064913410,
   unpack 47 1 9896051989947,
   unpack 45 1 31674998891134,
   unpack 43 1 1291291126392,
   unpack 41 1 1825847776060,
   unpack 39 1 34908870314,
   unpack 38 1 223565413830,
   unpack 37 1 27266613717,
   unpack 36 1 61019952909,
   unpack 36 1 11024301657,
   unpack 36 1 56849588068,
   unpack 36 1 10920234458,
   unpack 36 1 58995824360,
   unpack 36 1 8965883996,
   unpack 36 1 59726055952,
   unpack 36 1 10360554169,
   unpack 36 1 55880791965,
   unpack 36 1 13629094275,
   unpack 36 1 61226653250,
   unpack 37 1 25627486281,
   unpack 37 1 125562834528,
   unpack 37 1 9896767217,
   unpack 37 1 113015464662,
   unpack 37 1 13924588042]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 40 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 40 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 40 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 40 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 40 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 40 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 40 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 40 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 40 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 40 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 40 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 40 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 40 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 40 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 40 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 40 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 40 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 40 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 40 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 40 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 40 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 40 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 40 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 40 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 40 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 40 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 40 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 40 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 40 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s40

namespace FermionOffset.Pt27s41

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 104 1 20141204801825835211973625643008

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 99 1 104301347170937808797457399926,
   unpack 93 1 252204656059908341655267642,
   unpack 88 1 237623557607991719360913052,
   unpack 90 1 169977458899934417091836431,
   unpack 82 1 188950789175096101903006,
   unpack 80 1 126444491134791324311573,
   unpack 85 1 5627115515378254480496238,
   unpack 81 1 1941767217183974438483982,
   unpack 76 1 9516498025919182293381,
   unpack 71 1 1825536293061560030683,
   unpack 84 1 1511822269344131103417993,
   unpack 77 1 128479042341888121407430,
   unpack 74 1 4051752565680411010882,
   unpack 67 1 20537100473879568959,
   unpack 65 1 4960780921278196277,
   unpack 80 1 56988072561083984957847,
   unpack 75 1 36518385939219661374934,
   unpack 69 1 24643200273491577581,
   unpack 65 1 33956802850879794972,
   unpack 61 1 2226123729446113443,
   unpack 61 1 2032491359499874022,
   unpack 78 1 16122693674138255030935,
   unpack 72 1 4325274299418901990637,
   unpack 67 1 27967505713382375538,
   unpack 62 1 594316201728123984,
   unpack 60 1 186931212568885603,
   unpack 57 1 130104956943582173,
   unpack 55 1 4934952390989463,
   unpack 76 1 12819771714148399221056,
   unpack 70 1 1006015984914697290906,
   unpack 64 1 17299167782941482099,
   unpack 62 1 3603621308386100262,
   unpack 58 1 235361756419800572,
   unpack 57 1 111676938541373386,
   unpack 52 1 4079270959060009,
   unpack 51 1 1782335292650251,
   unpack 74 1 2740009622799016145151,
   unpack 67 1 117309784268791020820,
   unpack 63 1 2031935042263110670,
   unpack 59 1 72091746691353033,
   unpack 57 1 35120264077034258,
   unpack 52 1 4351880057535810,
   unpack 50 1 62260808583073,
   unpack 47 1 124747901190485,
   unpack 45 1 1085519434165,
   unpack 72 1 747367938464094255724,
   unpack 66 1 62780132402626723150,
   unpack 59 1 561487941076783193,
   unpack 55 1 31542148211937681,
   unpack 53 1 1195857095146290,
   unpack 52 1 3404186381697701,
   unpack 46 1 9567280856466,
   unpack 47 1 114425412439234,
   unpack 43 1 7373933784659,
   unpack 43 1 7924156594877,
   unpack 71 1 568580577176114942775,
   unpack 64 1 14066113093848548928,
   unpack 59 1 137509286139864054,
   unpack 55 1 6596604512087437,
   unpack 53 1 1470502801494925,
   unpack 45 1 31788978412718,
   unpack 48 1 60541719457098,
   unpack 44 1 13733151117660,
   unpack 43 1 1674027671052,
   unpack 39 1 499570501005,
   unpack 40 1 60989904077,
   unpack 69 1 116065990592420235934,
   unpack 62 1 4364769373772186626,
   unpack 55 1 6289417177787510,
   unpack 53 1 7829301665607889,
   unpack 50 1 58382912015292,
   unpack 48 1 258361638132403,
   unpack 46 1 13327976915286,
   unpack 44 1 17223930178237,
   unpack 40 1 209714669070,
   unpack 41 1 1661778688278,
   unpack 36 1 1828870465,
   unpack 38 1 217134953273,
   unpack 68 1 23233875210652793791,
   unpack 57 1 135620109981573926,
   unpack 57 1 24026733200842858,
   unpack 52 1 3423296951278413,
   unpack 50 1 101881978890379,
   unpack 47 1 114972227664076,
   unpack 46 1 10987588542816,
   unpack 42 1 4378855930759,
   unpack 41 1 32891336287,
   unpack 37 1 133698853450,
   unpack 38 1 44612988310,
   unpack 34 1 16713569906,
   unpack 35 1 4332440618,
   unpack 67 1 36615994589882222355,
   unpack 56 1 65053364168138325,
   unpack 56 1 14512254451529846,
   unpack 53 1 7151811884388459,
   unpack 49 1 61152618870811,
   unpack 48 1 214026833716362,
   unpack 45 1 7758575687507,
   unpack 43 1 7071154004059,
   unpack 40 1 274305700545,
   unpack 38 1 258456447696,
   unpack 36 1 10908145765,
   unpack 35 1 30805191986,
   unpack 33 1 1133927811,
   unpack 32 1 3947673194,
   unpack 66 1 14995682394520988810,
   unpack 58 1 246528206968672089,
   unpack 56 1 8548524237865169,
   unpack 52 1 3580035943335731,
   unpack 50 1 272087936760706,
   unpack 47 1 118276864193823,
   unpack 45 1 7675398553086,
   unpack 41 1 2138095217995,
   unpack 40 1 231180727906,
   unpack 36 1 57412029207,
   unpack 36 1 13483326833,
   unpack 34 1 13347642224,
   unpack 33 1 1724822079,
   unpack 31 1 1820264511,
   unpack 29 1 1103998,
   unpack 64 1 4371466740255253573,
   unpack 59 1 480944294925116315,
   unpack 55 1 3674024467657614,
   unpack 52 1 3803184445636279,
   unpack 49 1 85616246810997,
   unpack 47 1 113485691980560,
   unpack 44 1 2694208252732,
   unpack 41 1 2094394049040,
   unpack 38 1 20595118322,
   unpack 36 1 63776458843,
   unpack 34 1 1761844530,
   unpack 33 1 7963231498,
   unpack 31 1 158401499,
   unpack 31 1 1646548897,
   unpack 28 1 37035782,
   unpack 29 1 458237136,
   unpack 63 1 567016674678587860,
   unpack 59 1 466527114819256397,
   unpack 55 1 7658599579652653,
   unpack 51 1 2084499263813064,
   unpack 49 1 111285042589824,
   unpack 46 1 65212248756521,
   unpack 44 1 4253697395278,
   unpack 41 1 1730685800661,
   unpack 38 1 23687161647,
   unpack 34 1 15858903765,
   unpack 34 1 1153874264,
   unpack 31 1 2083040670,
   unpack 32 1 1052400736,
   unpack 29 1 409469471,
   unpack 29 1 101053787,
   unpack 26 1 58630552,
   unpack 29 1 120056445,
   unpack 63 1 2258172392220027472,
   unpack 58 1 277643059286371695,
   unpack 54 1 1107410965196660,
   unpack 51 1 1805086492656746,
   unpack 48 1 24625194298180,
   unpack 46 1 57024255685929,
   unpack 43 1 1487476211847,
   unpack 40 1 1035277693148,
   unpack 38 1 59944780266,
   unpack 35 1 27955064791,
   unpack 33 1 325151391,
   unpack 32 1 4039973359,
   unpack 29 1 28121620,
   unpack 30 1 1004650061,
   unpack 27 1 109446996,
   unpack 29 1 475924065,
   unpack 24 1 15756619,
   unpack 28 1 248948801,
   unpack 62 1 338146539879370821,
   unpack 58 1 250020314496981393,
   unpack 54 1 3752357411501667,
   unpack 50 1 1039977019338463,
   unpack 48 1 55204820519401,
   unpack 45 1 31175031348256,
   unpack 42 1 315225661569,
   unpack 40 1 867877232251,
   unpack 37 1 17095803928,
   unpack 34 1 15879536812,
   unpack 34 1 3961047584,
   unpack 32 1 3305759377,
   unpack 31 1 231668426,
   unpack 29 1 429182414,
   unpack 29 1 104272503,
   unpack 28 1 226413363,
   unpack 28 1 1827150,
   unpack 27 1 131195326,
   unpack 28 1 54926811,
   unpack 62 1 276003146629888981,
   unpack 58 1 252902326506361628,
   unpack 54 1 4483886200658522,
   unpack 50 1 950839000928015,
   unpack 47 1 8327936843923,
   unpack 44 1 17171089751558,
   unpack 42 1 921321455231,
   unpack 39 1 437040612222,
   unpack 36 1 15027223394,
   unpack 34 1 14419401720,
   unpack 33 1 1981796967,
   unpack 33 1 6610969875,
   unpack 30 1 109340183,
   unpack 31 1 1624897878,
   unpack 25 1 731369,
   unpack 29 1 426750159,
   unpack 24 1 705952,
   unpack 28 1 253048810,
   unpack 23 1 260529,
   unpack 28 1 204006579,
   unpack 62 1 308429972614484817,
   unpack 58 1 264574465067388597,
   unpack 54 1 3174798215034912,
   unpack 50 1 1049731126373807,
   unpack 47 1 13699273124190,
   unpack 44 1 14862327218039,
   unpack 41 1 62185152587,
   unpack 38 1 252894591917,
   unpack 32 1 155001491,
   unpack 32 1 4278317610,
   unpack 33 1 1596380476,
   unpack 32 1 4136423827,
   unpack 32 1 1047996016,
   unpack 31 1 1677524211,
   unpack 29 1 39165733,
   unpack 29 1 448172321,
   unpack 28 1 23017401,
   unpack 26 1 58891955,
   unpack 19 1 441644,
   unpack 26 1 12990722,
   unpack 25 1 4296077,
   unpack 63 1 2208574986471952151,
   unpack 59 1 448997728202020118,
   unpack 55 1 8357085461008805,
   unpack 51 1 1918405593395644,
   unpack 47 1 3377878633820,
   unpack 44 1 15072066113671,
   unpack 42 1 961989660714,
   unpack 39 1 465983185909,
   unpack 34 1 3381599567,
   unpack 30 1 219004029,
   unpack 32 1 580260879,
   unpack 33 1 6780463696,
   unpack 32 1 410889700,
   unpack 32 1 3433992859,
   unpack 31 1 466174306,
   unpack 30 1 978992702,
   unpack 30 1 165212714,
   unpack 29 1 509082647,
   unpack 27 1 30242580,
   unpack 25 1 27672337,
   unpack 29 1 409580276,
   unpack 29 1 108593026,
   unpack 64 1 3935418475687314109,
   unpack 60 1 885071185462674559,
   unpack 55 1 911282050998353,
   unpack 52 1 3434881534820403,
   unpack 48 1 51846063332278,
   unpack 44 1 15336513720398,
   unpack 43 1 1790342177241,
   unpack 40 1 840769782555,
   unpack 37 1 23704887583,
   unpack 34 1 4055553364,
   unpack 31 1 2082309589,
   unpack 32 1 3818872009,
   unpack 33 1 2053579319,
   unpack 32 1 3831896529,
   unpack 31 1 395042758,
   unpack 30 1 1066891724,
   unpack 30 1 19655290,
   unpack 30 1 900484744,
   unpack 29 1 133647318,
   unpack 26 1 59935914,
   unpack 29 1 74994937,
   unpack 29 1 451612785,
   unpack 31 1 1856135239,
   unpack 65 1 6347012362929429078,
   unpack 61 1 1850083979441474660,
   unpack 56 1 11908730201002818,
   unpack 52 1 3711470975315121,
   unpack 48 1 26200140072309,
   unpack 45 1 28097175293370,
   unpack 44 1 2839867809762,
   unpack 40 1 914826427138,
   unpack 39 1 130323057842,
   unpack 35 1 27282020146,
   unpack 29 1 512609524,
   unpack 28 1 41129639,
   unpack 33 1 1626706299,
   unpack 33 1 7532207683,
   unpack 32 1 299691473,
   unpack 32 1 3747793046,
   unpack 32 1 960273959,
   unpack 32 1 3451577483,
   unpack 31 1 149405729,
   unpack 31 1 1696324800,
   unpack 30 1 160645072,
   unpack 32 1 3288386686,
   unpack 32 1 1002445128,
   unpack 30 1 832149167,
   unpack 67 1 9103532678333891445,
   unpack 62 1 3716215359321765447,
   unpack 57 1 18373959017218802,
   unpack 52 1 3799502304046014,
   unpack 49 1 41018616869926,
   unpack 47 1 109133439248348,
   unpack 45 1 4920609163756,
   unpack 42 1 3560916496096,
   unpack 40 1 36832644561,
   unpack 38 1 214579991622,
   unpack 36 1 11781426718,
   unpack 33 1 6809540339,
   unpack 31 1 2013004712,
   unpack 33 1 8560419319,
   unpack 34 1 2431784790,
   unpack 34 1 13932646213,
   unpack 34 1 3844998757,
   unpack 33 1 8214300713,
   unpack 34 1 3651070386,
   unpack 34 1 13690030434,
   unpack 33 1 1377636082,
   unpack 33 1 6903880049,
   unpack 34 1 4067475341,
   unpack 34 1 16367245575,
   unpack 35 1 5879645488,
   unpack 69 1 121210255917501504979,
   unpack 63 1 7651413443595955379,
   unpack 58 1 473448220686436,
   unpack 54 1 17395327728147046,
   unpack 51 1 254743836259650,
   unpack 49 1 496097055504914,
   unpack 47 1 27010848393860,
   unpack 45 1 27629968733920,
   unpack 43 1 1404660173828,
   unpack 41 1 2061803049850,
   unpack 40 1 255637881900,
   unpack 38 1 215510028437,
   unpack 36 1 61504082714,
   unpack 37 1 28146417280,
   unpack 35 1 30103908227,
   unpack 35 1 26340415487,
   unpack 35 1 3362080968,
   unpack 34 1 13887916946,
   unpack 35 1 26051631828,
   unpack 35 1 4249127794,
   unpack 29 1 527110576,
   unpack 36 1 60229070331,
   unpack 37 1 30387594940,
   unpack 37 1 110599117850,
   unpack 36 1 64295295956,
   unpack 37 1 34179989361,
   unpack 71 1 477039892719714798927,
   unpack 65 1 27801256804431335450,
   unpack 60 1 9498316836866176,
   unpack 57 1 140821768400152605,
   unpack 54 1 1394556308719019,
   unpack 52 1 3501961430878821,
   unpack 49 1 15883843405013,
   unpack 47 1 132596608270333,
   unpack 46 1 17525897193645,
   unpack 44 1 15628071459136,
   unpack 43 1 1441578181427,
   unpack 42 1 3973385525906,
   unpack 42 1 700057433873,
   unpack 42 1 3575871751041,
   unpack 42 1 823702435920,
   unpack 42 1 3650565923735,
   unpack 42 1 683502079567,
   unpack 42 1 3726372351751,
   unpack 42 1 722536485638,
   unpack 42 1 3563548482052,
   unpack 42 1 912006279101,
   unpack 42 1 3748921560894,
   unpack 43 1 2098364141686,
   unpack 43 1 7174905826503,
   unpack 43 1 2174531923600,
   unpack 42 1 3552102541530,
   unpack 43 1 1223549219703]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 41 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 41 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 41 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 41 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 41 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 41 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 41 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 41 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 41 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 41 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 41 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 41 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 41 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 41 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 41 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 41 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 41 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 41 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 41 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 41 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 41 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 41 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 41 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 41 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 41 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 41 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 41 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 41 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 41 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s41

namespace FermionOffset.Pt27s42

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 104 1 20141204801825835211973625643008

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 99 1 96615114395915845613721629578,
   unpack 93 1 481796820348240687014219997,
   unpack 88 1 235241762850460737038626371,
   unpack 90 1 176749027944402910688936280,
   unpack 82 1 396060855699675298039787,
   unpack 80 1 153601397629470016929654,
   unpack 85 1 7664378812853574729052743,
   unpack 81 1 1900781077345492060338700,
   unpack 76 1 10005632346245300696107,
   unpack 70 1 1097924381369401968634,
   unpack 84 1 2592570127623610564358432,
   unpack 77 1 130665495025863303280752,
   unpack 73 1 146329362612141023088,
   unpack 67 1 31707866689730711218,
   unpack 64 1 94019759422376236,
   unpack 81 1 562631056472258814313820,
   unpack 76 1 56718592175407308000452,
   unpack 69 1 97147335817112063566,
   unpack 66 1 59880737381594890933,
   unpack 62 1 4331670299433479347,
   unpack 61 1 1975321328508573843,
   unpack 78 1 23956933645304161160384,
   unpack 72 1 4463361601053620788051,
   unpack 67 1 17369607937542624291,
   unpack 62 1 663781284993910570,
   unpack 60 1 216353723348862915,
   unpack 57 1 142868803625174864,
   unpack 55 1 4712757666712884,
   unpack 76 1 14524531201506290213000,
   unpack 70 1 1056464529551423534583,
   unpack 64 1 15858112051276967332,
   unpack 61 1 2069821351939127517,
   unpack 56 1 69065268324258944,
   unpack 56 1 69142494764783395,
   unpack 51 1 1845206249528290,
   unpack 51 1 1765232642303766,
   unpack 74 1 3104370738326861106557,
   unpack 66 1 72477939619286602094,
   unpack 61 1 86414093041036700,
   unpack 58 1 25544789511400276,
   unpack 56 1 871924572159404,
   unpack 51 1 2096157227685686,
   unpack 51 1 404870629363181,
   unpack 46 1 57399830655233,
   unpack 46 1 10944043734246,
   unpack 72 1 1114901165357095355166,
   unpack 66 1 56556680036736295735,
   unpack 59 1 542619181296700068,
   unpack 55 1 28545141153617369,
   unpack 53 1 586792737543883,
   unpack 51 1 1888674394525928,
   unpack 48 1 65921998403712,
   unpack 47 1 110336819747501,
   unpack 42 1 3399838097456,
   unpack 43 1 7784839684833,
   unpack 71 1 421358913059944478343,
   unpack 61 1 1989465608362288998,
   unpack 59 1 90204603038798301,
   unpack 55 1 6991005147019930,
   unpack 53 1 1676397754559205,
   unpack 48 1 67057204881097,
   unpack 48 1 46709175731188,
   unpack 42 1 3889235653763,
   unpack 43 1 457891144989,
   unpack 38 1 223499505331,
   unpack 40 1 121389093321,
   unpack 69 1 75000676367950014423,
   unpack 62 1 3557433849711739251,
   unpack 55 1 936361268227683,
   unpack 54 1 14898267265573411,
   unpack 45 1 30587016323045,
   unpack 49 1 451504036845622,
   unpack 45 1 2472757589448,
   unpack 45 1 26404584611240,
   unpack 40 1 29055617338,
   unpack 40 1 1036924200839,
   unpack 36 1 2914361742,
   unpack 37 1 123548482390,
   unpack 68 1 33409208739075899938,
   unpack 59 1 509929684007689604,
   unpack 57 1 18620587301645337,
   unpack 51 1 2000950725958786,
   unpack 50 1 140529230017975,
   unpack 47 1 106012666749713,
   unpack 46 1 12749274653941,
   unpack 42 1 4008493366478,
   unpack 41 1 68410673161,
   unpack 37 1 115835382422,
   unpack 37 1 216412774,
   unpack 34 1 13615201584,
   unpack 34 1 287636428,
   unpack 66 1 8700710245989205472,
   unpack 59 1 524043722364380247,
   unpack 56 1 16263620925928849,
   unpack 52 1 4433146319251440,
   unpack 49 1 99063264344245,
   unpack 47 1 128387715428162,
   unpack 44 1 508923890721,
   unpack 43 1 6766009073243,
   unpack 39 1 10252147094,
   unpack 38 1 230253697248,
   unpack 35 1 6195770613,
   unpack 35 1 26137772607,
   unpack 32 1 739170015,
   unpack 32 1 3581208705,
   unpack 65 1 78820000270065717,
   unpack 59 1 486673971219467752,
   unpack 56 1 15879282166067179,
   unpack 51 1 2112821685701950,
   unpack 49 1 61894474124827,
   unpack 46 1 67772193383720,
   unpack 44 1 1251449544539,
   unpack 41 1 1995366532161,
   unpack 39 1 8795978177,
   unpack 35 1 28745920602,
   unpack 35 1 2500298145,
   unpack 32 1 4021471576,
   unpack 32 1 232697797,
   unpack 29 1 535013765,
   unpack 30 1 195069274,
   unpack 63 1 157021561201545527,
   unpack 59 1 459616126011460195,
   unpack 55 1 7127757776257298,
   unpack 52 1 3531121571281579,
   unpack 49 1 108999092176320,
   unpack 47 1 106734115080519,
   unpack 44 1 3248785952799,
   unpack 41 1 2075880052737,
   unpack 38 1 19462363013,
   unpack 36 1 54231739959,
   unpack 33 1 656855738,
   unpack 33 1 6702246871,
   unpack 31 1 405820037,
   unpack 31 1 1688940098,
   unpack 27 1 16668389,
   unpack 29 1 448814291,
   unpack 63 1 2136752680421576553,
   unpack 58 1 280022672278158829,
   unpack 54 1 1065597414491608,
   unpack 51 1 1946553509364533,
   unpack 48 1 3375995113466,
   unpack 46 1 59860153450670,
   unpack 43 1 286925691836,
   unpack 41 1 1745643908933,
   unpack 38 1 43329256038,
   unpack 34 1 15332161827,
   unpack 33 1 81778241,
   unpack 31 1 1652321656,
   unpack 31 1 149250489,
   unpack 29 1 481418096,
   unpack 29 1 32803652,
   unpack 27 1 103617712,
   unpack 28 1 23074884,
   unpack 62 1 489297192399991514,
   unpack 58 1 256891223520869806,
   unpack 54 1 2926508423453007,
   unpack 50 1 1099682152967622,
   unpack 48 1 56378170985139,
   unpack 45 1 32256601608301,
   unpack 43 1 2029021440446,
   unpack 40 1 963570047064,
   unpack 37 1 15026943480,
   unpack 34 1 15902476769,
   unpack 32 1 659564921,
   unpack 32 1 3543976779,
   unpack 29 1 11339941,
   unpack 30 1 1017447151,
   unpack 24 1 15990542,
   unpack 29 1 437759548,
   unpack 22 1 3492916,
   unpack 28 1 217357432,
   unpack 62 1 437245518577434349,
   unpack 58 1 236099155642666406,
   unpack 54 1 4027627704254252,
   unpack 50 1 1002658900170742,
   unpack 48 1 64440076225409,
   unpack 45 1 28694272588560,
   unpack 42 1 371947296695,
   unpack 39 1 548246110403,
   unpack 37 1 31735377558,
   unpack 33 1 7185321395,
   unpack 33 1 1666059103,
   unpack 31 1 1634413955,
   unpack 31 1 419529110,
   unpack 29 1 506295753,
   unpack 29 1 105382477,
   unpack 27 1 124211518,
   unpack 28 1 34538463,
   unpack 25 1 31937949,
   unpack 27 1 18274189,
   unpack 62 1 647069452022200011,
   unpack 58 1 230178853144003744,
   unpack 54 1 3712768061560465,
   unpack 50 1 1036176355589834,
   unpack 47 1 6021929299859,
   unpack 45 1 26451445783556,
   unpack 42 1 805099088834,
   unpack 39 1 423409423021,
   unpack 35 1 5670714728,
   unpack 33 1 7145944956,
   unpack 31 1 148713234,
   unpack 32 1 3584149234,
   unpack 30 1 52009591,
   unpack 30 1 969336238,
   unpack 28 1 51563003,
   unpack 28 1 242666091,
   unpack 27 1 23779930,
   unpack 28 1 214995501,
   unpack 27 1 31428073,
   unpack 27 1 103587458,
   unpack 62 1 204000931155259062,
   unpack 58 1 241900277897775793,
   unpack 54 1 2964555798646656,
   unpack 50 1 1096797302948656,
   unpack 47 1 13524269767068,
   unpack 44 1 15120140670723,
   unpack 41 1 71444826730,
   unpack 38 1 228986787397,
   unpack 34 1 4017501212,
   unpack 29 1 500896758,
   unpack 32 1 311155415,
   unpack 32 1 3341991029,
   unpack 31 1 217699851,
   unpack 30 1 991626601,
   unpack 29 1 119716197,
   unpack 28 1 256923966,
   unpack 28 1 26701701,
   unpack 26 1 59971795,
   unpack 26 1 8612019,
   unpack 26 1 57682404,
   unpack 27 1 3334056,
   unpack 63 1 1324762219083656894,
   unpack 58 1 282121696067669538,
   unpack 54 1 2011868828935668,
   unpack 51 1 1730100519413818,
   unpack 47 1 12978059173607,
   unpack 44 1 15137721438091,
   unpack 41 1 115412953274,
   unpack 39 1 416419579592,
   unpack 34 1 1950511219,
   unpack 32 1 3601357663,
   unpack 30 1 147602998,
   unpack 32 1 3841144245,
   unpack 32 1 993985188,
   unpack 31 1 1972771962,
   unpack 30 1 186112778,
   unpack 30 1 826219650,
   unpack 29 1 55293688,
   unpack 29 1 408320216,
   unpack 27 1 21797059,
   unpack 26 1 16058235,
   unpack 28 1 205263302,
   unpack 26 1 3906087,
   unpack 65 1 8751347283531528418,
   unpack 59 1 518689632329676030,
   unpack 55 1 7894121694718971,
   unpack 51 1 1706160988865793,
   unpack 48 1 64477294806186,
   unpack 44 1 14955210653930,
   unpack 42 1 220767484503,
   unpack 38 1 250547525463,
   unpack 37 1 13665968902,
   unpack 33 1 119691717,
   unpack 31 1 346250548,
   unpack 32 1 3245829264,
   unpack 32 1 474941386,
   unpack 32 1 3350684467,
   unpack 31 1 367738803,
   unpack 30 1 1014750583,
   unpack 30 1 27597781,
   unpack 30 1 851099166,
   unpack 30 1 249976506,
   unpack 29 1 436507801,
   unpack 29 1 6154283,
   unpack 29 1 447506384,
   unpack 28 1 252123444,
   unpack 66 1 11425467093848056210,
   unpack 60 1 1043479354249839390,
   unpack 55 1 4364390455212874,
   unpack 51 1 1989492075631179,
   unpack 48 1 59214194506945,
   unpack 45 1 33911822827654,
   unpack 43 1 1226963422580,
   unpack 40 1 1053597623046,
   unpack 38 1 48582314247,
   unpack 35 1 33043647993,
   unpack 31 1 1961657767,
   unpack 32 1 3837414508,
   unpack 32 1 276130120,
   unpack 33 1 7026044152,
   unpack 32 1 228357191,
   unpack 32 1 3802315526,
   unpack 32 1 851850257,
   unpack 32 1 3383743546,
   unpack 32 1 956070497,
   unpack 31 1 1908690701,
   unpack 31 1 328919229,
   unpack 31 1 1851347689,
   unpack 32 1 909018696,
   unpack 32 1 3425297111,
   unpack 67 1 17154379701364362738,
   unpack 61 1 2165538853890041792,
   unpack 56 1 5360931820434381,
   unpack 52 1 4032695942955547,
   unpack 49 1 94562887986798,
   unpack 47 1 109778683041383,
   unpack 44 1 336824359032,
   unpack 42 1 3867772110524,
   unpack 40 1 188691469083,
   unpack 38 1 212737048216,
   unpack 35 1 2994621290,
   unpack 29 1 94986786,
   unpack 31 1 1964032206,
   unpack 31 1 2136832596,
   unpack 33 1 1688673039,
   unpack 33 1 6863022941,
   unpack 32 1 349406177,
   unpack 32 1 3222930483,
   unpack 33 1 2135564192,
   unpack 32 1 4068333471,
   unpack 31 1 424872035,
   unpack 30 1 931405911,
   unpack 31 1 494856800,
   unpack 33 1 7861439192,
   unpack 34 1 2467191094,
   unpack 68 1 53839737455157619070,
   unpack 63 1 7015759141416472730,
   unpack 58 1 38149471607633327,
   unpack 54 1 17073853043797400,
   unpack 51 1 250012735848449,
   unpack 49 1 427648011359602,
   unpack 46 1 5919392842,
   unpack 45 1 26941357868089,
   unpack 43 1 2174899851086,
   unpack 41 1 1696678419537,
   unpack 39 1 96717457394,
   unpack 37 1 108861690180,
   unpack 36 1 55095556378,
   unpack 35 1 972715572,
   unpack 34 1 14565188304,
   unpack 34 1 14232733345,
   unpack 34 1 580695287,
   unpack 29 1 121044052,
   unpack 34 1 14160167668,
   unpack 33 1 846920097,
   unpack 35 1 6827114847,
   unpack 36 1 53156141609,
   unpack 35 1 28343177142,
   unpack 37 1 11831429114,
   unpack 38 1 261390025782,
   unpack 39 1 124283710665,
   unpack 70 1 116957214123114262930,
   unpack 64 1 17034863552005817718,
   unpack 60 1 85834867362235054,
   unpack 57 1 126797007973484093,
   unpack 54 1 2799314518603682,
   unpack 51 1 1960459543537576,
   unpack 49 1 85022283651611,
   unpack 47 1 122764327093301,
   unpack 45 1 3578386676960,
   unpack 43 1 8528795605705,
   unpack 42 1 493327913958,
   unpack 42 1 3301354595171,
   unpack 41 1 26764922321,
   unpack 41 1 2011422908564,
   unpack 41 1 240434662265,
   unpack 41 1 1899706102938,
   unpack 41 1 123353117823,
   unpack 41 1 2045380768918,
   unpack 41 1 317916988503,
   unpack 41 1 1948952596404,
   unpack 41 1 142965130862,
   unpack 41 1 2139275556285,
   unpack 42 1 1083361252662,
   unpack 41 1 2113763517915,
   unpack 41 1 89296177340,
   unpack 41 1 1810077405535,
   unpack 42 1 376586552782]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 42 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 42 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 42 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 42 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 42 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 42 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 42 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 42 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 42 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 42 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 42 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 42 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 42 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 42 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 42 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 42 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 42 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 42 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 42 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 42 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 42 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 42 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 42 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 42 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 42 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 42 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 42 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 42 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 42 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s42

namespace FermionOffset.Pt27s43

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 104 1 20141204801825835211973625643008

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 99 1 97332052333663371619348178734,
   unpack 93 1 494095629667923846530270430,
   unpack 88 1 236078954729166519243401706,
   unpack 90 1 135209922984324549781213857,
   unpack 82 1 604426334053415006281369,
   unpack 80 1 151934380143586918782582,
   unpack 84 1 133290424316736664986734,
   unpack 80 1 1203261497241331666166838,
   unpack 76 1 10497011504018641283596,
   unpack 71 1 1851517462314669828482,
   unpack 84 1 3190108169862496594196858,
   unpack 77 1 136064377947814441026121,
   unpack 73 1 459899617188935489133,
   unpack 66 1 2354208354367466306,
   unpack 64 1 671286409271421701,
   unpack 81 1 568017539057089814800018,
   unpack 75 1 37120784869839753959349,
   unpack 69 1 118879991794035697723,
   unpack 66 1 63023661446435102582,
   unpack 63 1 7086754724313116295,
   unpack 61 1 1892577445861306768,
   unpack 78 1 33475689284215846138213,
   unpack 72 1 4495009050167437723879,
   unpack 67 1 17382973402538357889,
   unpack 62 1 823863205367838768,
   unpack 60 1 254131010065613557,
   unpack 57 1 138996900329037956,
   unpack 55 1 6224251946080861,
   unpack 76 1 15000223962830343379509,
   unpack 70 1 1041416435347701708006,
   unpack 64 1 16522014977477711727,
   unpack 61 1 1990795796780997136,
   unpack 56 1 62548471448408581,
   unpack 56 1 63597715173769740,
   unpack 50 1 956210578562568,
   unpack 51 1 1728746264499688,
   unpack 74 1 2899109688440583163565,
   unpack 66 1 58783732445133630910,
   unpack 61 1 435699654488347858,
   unpack 58 1 71543347760924126,
   unpack 56 1 5290121827571339,
   unpack 50 1 860943374229979,
   unpack 51 1 340257114381443,
   unpack 44 1 3866693102475,
   unpack 46 1 3783422088859,
   unpack 72 1 1078151466824507805351,
   unpack 65 1 32637344399577879410,
   unpack 59 1 542929106346658622,
   unpack 56 1 57681594403896266,
   unpack 52 1 92150162686054,
   unpack 51 1 1926637544087431,
   unpack 47 1 11112597910380,
   unpack 47 1 109486190425656,
   unpack 38 1 268645827478,
   unpack 43 1 7430338407662,
   unpack 71 1 536164356113479445538,
   unpack 62 1 1136243527723142106,
   unpack 59 1 98460815476049642,
   unpack 54 1 4139897553053521,
   unpack 52 1 320568458622046,
   unpack 43 1 1050060115981,
   unpack 48 1 59252868848489,
   unpack 43 1 7494665428909,
   unpack 43 1 733795780787,
   unpack 39 1 433736407301,
   unpack 40 1 245838835183,
   unpack 69 1 79317307178930068114,
   unpack 61 1 1763789089781761674,
   unpack 56 1 10245585530812569,
   unpack 54 1 15812485455152059,
   unpack 49 1 536775826075261,
   unpack 49 1 452163269777425,
   unpack 45 1 6256097476624,
   unpack 44 1 16577970372917,
   unpack 41 1 492397595249,
   unpack 40 1 913905358790,
   unpack 36 1 3276395474,
   unpack 36 1 64506732146,
   unpack 68 1 57207115933305860010,
   unpack 60 1 915665470631243773,
   unpack 57 1 18503535474985124,
   unpack 51 1 1823812448792387,
   unpack 50 1 196875596814409,
   unpack 46 1 65774160528437,
   unpack 46 1 15635655407119,
   unpack 42 1 3793445224831,
   unpack 41 1 231655193846,
   unpack 36 1 67084298368,
   unpack 37 1 22062672446,
   unpack 32 1 4187531979,
   unpack 34 1 4219342416,
   unpack 66 1 10526017643647997882,
   unpack 60 1 901396506354129875,
   unpack 55 1 144119560557251,
   unpack 53 1 6814579543403871,
   unpack 48 1 23352123649920,
   unpack 47 1 126873219933408,
   unpack 44 1 2216578401731,
   unpack 42 1 4306190971506,
   unpack 39 1 63842790674,
   unpack 37 1 134833297748,
   unpack 34 1 2785956645,
   unpack 34 1 14245173853,
   unpack 30 1 23791077,
   unpack 31 1 2106105000,
   unpack 65 1 6365398984448024965,
   unpack 59 1 515541041787981437,
   unpack 55 1 791508582074026,
   unpack 51 1 2117099518397501,
   unpack 49 1 95023626529439,
   unpack 46 1 65093076276144,
   unpack 44 1 2257063354353,
   unpack 41 1 1948959129571,
   unpack 39 1 71955869473,
   unpack 34 1 16253886246,
   unpack 35 1 6850633103,
   unpack 30 1 821078438,
   unpack 32 1 663628966,
   unpack 28 1 240880956,
   unpack 30 1 130782834,
   unpack 63 1 440042240769796720,
   unpack 59 1 460701112773527343,
   unpack 55 1 8797308531014734,
   unpack 51 1 2204197579702113,
   unpack 48 1 18015021761051,
   unpack 46 1 63332253108886,
   unpack 43 1 271943363815,
   unpack 41 1 1893500455287,
   unpack 38 1 58368389856,
   unpack 35 1 32960724227,
   unpack 32 1 858014082,
   unpack 32 1 3949823261,
   unpack 29 1 84382573,
   unpack 31 1 1662433444,
   unpack 23 1 7889452,
   unpack 29 1 491471451,
   unpack 63 1 1696365439095647381,
   unpack 58 1 268428876781394717,
   unpack 54 1 2723272971177287,
   unpack 51 1 1783278436245989,
   unpack 48 1 27608868686456,
   unpack 46 1 53875240915938,
   unpack 43 1 1096765211054,
   unpack 40 1 1054036924207,
   unpack 38 1 66572452589,
   unpack 33 1 8369142827,
   unpack 33 1 975444644,
   unpack 27 1 108989484,
   unpack 31 1 346793830,
   unpack 28 1 245179383,
   unpack 29 1 45369225,
   unpack 24 1 16688450,
   unpack 28 1 22792046,
   unpack 62 1 355586309428622902,
   unpack 58 1 243204297618473763,
   unpack 54 1 3673392529738858,
   unpack 50 1 1069098063348223,
   unpack 48 1 62355262522192,
   unpack 45 1 31151630496557,
   unpack 43 1 2115730857163,
   unpack 40 1 915102648860,
   unpack 37 1 27483262799,
   unpack 34 1 15469970302,
   unpack 30 1 36047882,
   unpack 31 1 2123980297,
   unpack 29 1 87429939,
   unpack 30 1 900667520,
   unpack 27 1 32608896,
   unpack 28 1 262310241,
   unpack 25 1 3135409,
   unpack 27 1 127513948,
   unpack 62 1 422068380702596927,
   unpack 58 1 230346512191670966,
   unpack 54 1 4315552044113144,
   unpack 50 1 1002658332818164,
   unpack 47 1 6616079429383,
   unpack 45 1 26917197119960,
   unpack 42 1 610282616796,
   unpack 39 1 487667745480,
   unpack 36 1 5999002523,
   unpack 32 1 3405263695,
   unpack 32 1 168123883,
   unpack 30 1 852249736,
   unpack 30 1 45436055,
   unpack 29 1 456831549,
   unpack 29 1 129651244,
   unpack 27 1 108771509,
   unpack 28 1 47164457,
   unpack 25 1 28181365,
   unpack 27 1 28596110,
   unpack 62 1 910019414397462293,
   unpack 58 1 228239757278775630,
   unpack 54 1 4476046209881540,
   unpack 50 1 977095434401382,
   unpack 47 1 21941756209821,
   unpack 44 1 15414544615187,
   unpack 41 1 88618535746,
   unpack 38 1 247751748899,
   unpack 34 1 2453365492,
   unpack 32 1 4241838378,
   unpack 30 1 145571439,
   unpack 31 1 2073438425,
   unpack 30 1 214365845,
   unpack 30 1 847482928,
   unpack 27 1 4516225,
   unpack 28 1 228389761,
   unpack 27 1 30462696,
   unpack 27 1 127113086,
   unpack 26 1 4016384,
   unpack 26 1 66265536,
   unpack 63 1 2169072826497744367,
   unpack 58 1 228713494208469895,
   unpack 54 1 3584461806800773,
   unpack 50 1 973583913560761,
   unpack 47 1 21670596552801,
   unpack 44 1 13496513691706,
   unpack 41 1 256200830515,
   unpack 37 1 116817001178,
   unpack 34 1 1295276849,
   unpack 26 1 60599890,
   unpack 32 1 857453879,
   unpack 31 1 1760916777,
   unpack 31 1 421003819,
   unpack 30 1 834419847,
   unpack 29 1 117393393,
   unpack 28 1 216878281,
   unpack 28 1 31017113,
   unpack 26 1 59091398,
   unpack 27 1 32930109,
   unpack 25 1 33189870,
   unpack 27 1 24622750,
   unpack 64 1 4610686412786972760,
   unpack 58 1 251164332016533882,
   unpack 54 1 2862845140268048,
   unpack 50 1 1001837147914744,
   unpack 47 1 20753980917345,
   unpack 44 1 14448140249645,
   unpack 41 1 355057184206,
   unpack 38 1 230915048534,
   unpack 33 1 187283339,
   unpack 33 1 6955035778,
   unpack 23 1 1138663,
   unpack 32 1 3438989924,
   unpack 31 1 319997431,
   unpack 31 1 1721946650,
   unpack 30 1 260725985,
   unpack 29 1 483577440,
   unpack 29 1 122593514,
   unpack 28 1 231701897,
   unpack 27 1 23897247,
   unpack 24 1 2561327,
   unpack 27 1 118895439,
   unpack 25 1 6519989,
   unpack 65 1 7400470552134143388,
   unpack 59 1 463226258050916533,
   unpack 54 1 1419857065402205,
   unpack 50 1 1015578113050477,
   unpack 47 1 10713143649272,
   unpack 44 1 15042122294942,
   unpack 42 1 837439999081,
   unpack 38 1 250001061680,
   unpack 36 1 1913452868,
   unpack 32 1 241252116,
   unpack 32 1 852904080,
   unpack 31 1 1742182576,
   unpack 32 1 857549241,
   unpack 31 1 1823176285,
   unpack 31 1 510970608,
   unpack 30 1 873157511,
   unpack 30 1 165591356,
   unpack 29 1 477942124,
   unpack 29 1 53642701,
   unpack 29 1 423093963,
   unpack 29 1 69640500,
   unpack 28 1 262120446,
   unpack 24 1 72658,
   unpack 66 1 13727990304953635882,
   unpack 60 1 894606647797297473,
   unpack 55 1 7461374609207052,
   unpack 51 1 1937893124893920,
   unpack 47 1 7027887517404,
   unpack 45 1 31873951271593,
   unpack 42 1 158230243783,
   unpack 40 1 1012584359367,
   unpack 37 1 9228370037,
   unpack 35 1 28584441731,
   unpack 31 1 384986833,
   unpack 32 1 3240268834,
   unpack 32 1 921906512,
   unpack 32 1 3778812511,
   unpack 32 1 924552390,
   unpack 31 1 1949404723,
   unpack 31 1 341308792,
   unpack 31 1 1641371336,
   unpack 30 1 2189821,
   unpack 30 1 899601288,
   unpack 29 1 18480803,
   unpack 29 1 494020959,
   unpack 30 1 24662934,
   unpack 31 1 1911235880,
   unpack 67 1 29114973198944082809,
   unpack 61 1 1753672900803062006,
   unpack 56 1 12381251800735574,
   unpack 52 1 4145676779165320,
   unpack 49 1 102954876366163,
   unpack 46 1 65782766918273,
   unpack 44 1 2207628414048,
   unpack 42 1 3688684963110,
   unpack 39 1 22609530260,
   unpack 37 1 134879442329,
   unpack 35 1 6923890559,
   unpack 31 1 1991170083,
   unpack 32 1 3545995141,
   unpack 30 1 1044617565,
   unpack 32 1 684313413,
   unpack 32 1 3595261748,
   unpack 31 1 89490036,
   unpack 30 1 997168630,
   unpack 31 1 392662991,
   unpack 31 1 1982655732,
   unpack 30 1 153747708,
   unpack 28 1 27327162,
   unpack 31 1 2039375862,
   unpack 26 1 55313627,
   unpack 33 1 432571288,
   unpack 67 1 8612152958517597223,
   unpack 62 1 3734009912035156083,
   unpack 58 1 66935392234554551,
   unpack 54 1 16537510588724488,
   unpack 51 1 251768972942218,
   unpack 48 1 258078400780344,
   unpack 46 1 7742728287550,
   unpack 44 1 16043263221806,
   unpack 42 1 580177677657,
   unpack 40 1 971226990729,
   unpack 38 1 10145901755,
   unpack 36 1 64988960678,
   unpack 34 1 14028458550,
   unpack 34 1 1260784561,
   unpack 32 1 120161286,
   unpack 34 1 16468437617,
   unpack 35 1 8484147312,
   unpack 34 1 12984877561,
   unpack 30 1 256478429,
   unpack 33 1 8219972111,
   unpack 35 1 5412117559,
   unpack 35 1 31784546653,
   unpack 33 1 6648031776,
   unpack 37 1 28669109527,
   unpack 38 1 219372291435,
   unpack 38 1 7045780296,
   unpack 70 1 250458690703985189470,
   unpack 64 1 14157765019624936626,
   unpack 60 1 234282379811040851,
   unpack 57 1 112476730201172552,
   unpack 54 1 3264100234886754,
   unpack 51 1 1866557995777058,
   unpack 48 1 13020030337223,
   unpack 46 1 70302689042919,
   unpack 45 1 7388735289633,
   unpack 43 1 7283299800707,
   unpack 42 1 1062682396294,
   unpack 41 1 1856766975627,
   unpack 41 1 406942783763,
   unpack 41 1 1712730325988,
   unpack 41 1 524872644086,
   unpack 40 1 1084300679289,
   unpack 41 1 546826393033,
   unpack 40 1 1097090290722,
   unpack 40 1 21719129679,
   unpack 40 1 1070924557021,
   unpack 40 1 41519151363,
   unpack 41 1 1664276320921,
   unpack 41 1 431386965669,
   unpack 41 1 1767690409810,
   unpack 41 1 422455569835,
   unpack 41 1 1801277671572,
   unpack 36 1 63310985665]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 43 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 43 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 43 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 43 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 43 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 43 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 43 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 43 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 43 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 43 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 43 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 43 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 43 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 43 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 43 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 43 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 43 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 43 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 43 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 43 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 43 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 43 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 43 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 43 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 43 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 43 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 43 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 43 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 43 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s43

namespace FermionOffset.Pt27s44

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 104 1 20141204801825835211973625643008

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 99 1 94760193935801766999363048334,
   unpack 93 1 740460772850202368010671532,
   unpack 88 1 234451280291608385727943964,
   unpack 90 1 112641426096410363592446141,
   unpack 82 1 860663614412439761486553,
   unpack 80 1 198104551164932265507347,
   unpack 84 1 651764969377075413977261,
   unpack 80 1 1188217615763072978714081,
   unpack 76 1 11261972187525609412156,
   unpack 71 1 1810397265051431925867,
   unpack 84 1 3724452784216459990517805,
   unpack 77 1 135966699328462619603287,
   unpack 73 1 797874133398912497210,
   unpack 61 1 157380761359025106,
   unpack 64 1 1321918035317597836,
   unpack 81 1 528528403674214747601905,
   unpack 75 1 36848765785531665745793,
   unpack 68 1 35409296359686638839,
   unpack 66 1 71272865585751832802,
   unpack 63 1 7454580849671136909,
   unpack 61 1 1928064397527765080,
   unpack 78 1 43684449180013091203868,
   unpack 72 1 4325533288326340876176,
   unpack 67 1 18426309273625720262,
   unpack 61 1 355624554930526107,
   unpack 59 1 3853836284750280,
   unpack 57 1 137374006238453224,
   unpack 55 1 6128727704243225,
   unpack 76 1 13514710942160175530971,
   unpack 70 1 1040552042053339853336,
   unpack 64 1 17552643970460011496,
   unpack 61 1 2088872896879158215,
   unpack 56 1 63064233368199181,
   unpack 56 1 61944103169299337,
   unpack 50 1 940497217309384,
   unpack 51 1 1707729354740914,
   unpack 74 1 2295551263046614896829,
   unpack 64 1 14953859976047109993,
   unpack 61 1 496645054903352686,
   unpack 57 1 14521180769027614,
   unpack 56 1 7162946262463355,
   unpack 50 1 32441439280497,
   unpack 51 1 284491816532784,
   unpack 46 1 5019036070262,
   unpack 47 1 34945852479536,
   unpack 71 1 193774740285984238325,
   unpack 65 1 32248412132701019068,
   unpack 60 1 876497615785574460,
   unpack 56 1 61007522359640946,
   unpack 51 1 368473286111832,
   unpack 51 1 1788595720629103,
   unpack 47 1 29884343748874,
   unpack 46 1 69987361542611,
   unpack 41 1 247696005723,
   unpack 43 1 6974456502730,
   unpack 70 1 13197075272688728322,
   unpack 62 1 393404949165065967,
   unpack 59 1 91989040121910309,
   unpack 53 1 274915966867913,
   unpack 52 1 813192290689939,
   unpack 46 1 16124498642163,
   unpack 47 1 3920597268658,
   unpack 43 1 6887341660657,
   unpack 43 1 1240588585280,
   unpack 39 1 470790614090,
   unpack 39 1 66379879638,
   unpack 68 1 19731214925016439308,
   unpack 61 1 1821415457999480528,
   unpack 56 1 472666348595244,
   unpack 54 1 14030455678809549,
   unpack 49 1 425823159018688,
   unpack 48 1 262824963575146,
   unpack 45 1 5301964738036,
   unpack 44 1 14623876630213,
   unpack 41 1 419923839832,
   unpack 39 1 500184865695,
   unpack 36 1 4412163141,
   unpack 35 1 31487418652,
   unpack 68 1 69664893176670005832,
   unpack 60 1 947608266228153029,
   unpack 57 1 16455813243323896,
   unpack 51 1 1922975754486141,
   unpack 49 1 27221311835148,
   unpack 46 1 63804187281263,
   unpack 45 1 1538950277892,
   unpack 42 1 3616232502153,
   unpack 41 1 416216793025,
   unpack 36 1 58420529711,
   unpack 36 1 6332452861,
   unpack 31 1 2109319216,
   unpack 33 1 1624678713,
   unpack 65 1 4234038541574834777,
   unpack 60 1 951754057937833276,
   unpack 55 1 2405492260917298,
   unpack 52 1 4307570981648238,
   unpack 48 1 23245912726019,
   unpack 47 1 114974674866082,
   unpack 44 1 2961066003555,
   unpack 42 1 3809992866572,
   unpack 39 1 87815520919,
   unpack 37 1 106468982805,
   unpack 34 1 3782823797,
   unpack 33 1 7547783017,
   unpack 29 1 3754531,
   unpack 31 1 1789833376,
   unpack 64 1 1874265778447102938,
   unpack 59 1 510928437294673957,
   unpack 55 1 3232827494871701,
   unpack 51 1 2042646073810125,
   unpack 49 1 110439266323438,
   unpack 46 1 62878951596449,
   unpack 44 1 3402653403084,
   unpack 41 1 1875816935653,
   unpack 39 1 124053368357,
   unpack 34 1 13795727454,
   unpack 34 1 2508707842,
   unpack 29 1 489616989,
   unpack 31 1 160276006,
   unpack 28 1 253151611,
   unpack 30 1 246845454,
   unpack 63 1 1215134369463830628,
   unpack 58 1 280887083390766980,
   unpack 54 1 952095448860609,
   unpack 51 1 1975003347081729,
   unpack 48 1 28463449901763,
   unpack 46 1 58023920878413,
   unpack 43 1 888196181994,
   unpack 41 1 1708912056312,
   unpack 37 1 3630229827,
   unpack 35 1 26821604473,
   unpack 31 1 87438621,
   unpack 32 1 3251392871,
   unpack 29 1 118631254,
   unpack 30 1 968810334,
   unpack 26 1 7923459,
   unpack 29 1 410009745,
   unpack 63 1 1753275425584888953,
   unpack 58 1 245326872375952830,
   unpack 54 1 3703884317405729,
   unpack 51 1 1689924247181346,
   unpack 48 1 45839508728490,
   unpack 45 1 32960004762286,
   unpack 43 1 1674523849899,
   unpack 40 1 953498921572,
   unpack 37 1 12538711704,
   unpack 32 1 4109293142,
   unpack 33 1 1946415182,
   unpack 28 1 216517815,
   unpack 30 1 56567938,
   unpack 28 1 256041105,
   unpack 29 1 115566980,
   unpack 26 1 52687176,
   unpack 28 1 65734952,
   unpack 62 1 142281909371771324,
   unpack 58 1 228745741590152843,
   unpack 54 1 4338703601648411,
   unpack 50 1 1010892197383651,
   unpack 47 1 3128230806284,
   unpack 45 1 29336412448865,
   unpack 42 1 269505201195,
   unpack 40 1 851351179168,
   unpack 36 1 1120482357,
   unpack 34 1 13880165804,
   unpack 22 1 3164929,
   unpack 31 1 1939778223,
   unpack 28 1 65695973,
   unpack 30 1 840192146,
   unpack 26 1 15253767,
   unpack 28 1 217240365,
   unpack 24 1 2063280,
   unpack 27 1 104390372,
   unpack 62 1 566654975732652715,
   unpack 57 1 141875856439873660,
   unpack 53 1 505272242104205,
   unpack 50 1 956531156653405,
   unpack 47 1 14682715498563,
   unpack 44 1 16490924590965,
   unpack 42 1 875826077547,
   unpack 39 1 435512778583,
   unpack 36 1 13766435619,
   unpack 30 1 830671420,
   unpack 32 1 852986488,
   unpack 29 1 509832113,
   unpack 30 1 182982277,
   unpack 29 1 430284655,
   unpack 28 1 50457889,
   unpack 26 1 55468441,
   unpack 27 1 13536481,
   unpack 24 1 13078492,
   unpack 26 1 12148118,
   unpack 62 1 954041210806946697,
   unpack 57 1 135539814513569741,
   unpack 53 1 797940969435650,
   unpack 50 1 909225019773375,
   unpack 47 1 30126497170768,
   unpack 44 1 14025886839447,
   unpack 41 1 381193334333,
   unpack 38 1 214336443336,
   unpack 32 1 122482774,
   unpack 32 1 3439653595,
   unpack 30 1 165091560,
   unpack 31 1 1766358168,
   unpack 29 1 18879067,
   unpack 29 1 512629858,
   unpack 27 1 24782413,
   unpack 28 1 201529386,
   unpack 26 1 4289740,
   unpack 26 1 66757722,
   unpack 26 1 9474765,
   unpack 26 1 56292469,
   unpack 63 1 1987674292079997911,
   unpack 57 1 135825064227148135,
   unpack 53 1 416224867995962,
   unpack 50 1 859128468280976,
   unpack 46 1 993123940947,
   unpack 43 1 7842234430319,
   unpack 41 1 502443708165,
   unpack 36 1 62666741600,
   unpack 34 1 3313853544,
   unpack 25 1 29225602,
   unpack 31 1 132001825,
   unpack 31 1 1627311117,
   unpack 30 1 57289990,
   unpack 29 1 515898125,
   unpack 28 1 18908581,
   unpack 27 1 126923680,
   unpack 28 1 53496505,
   unpack 26 1 51118067,
   unpack 26 1 14107921,
   unpack 22 1 3179733,
   unpack 26 1 4816190,
   unpack 63 1 27385508290836744,
   unpack 58 1 229761817271406235,
   unpack 53 1 545813449457243,
   unpack 50 1 851987292100009,
   unpack 46 1 5723642083894,
   unpack 43 1 8750514032777,
   unpack 40 1 14623987510,
   unpack 38 1 213549962425,
   unpack 34 1 2844238806,
   unpack 32 1 3779123749,
   unpack 30 1 250897400,
   unpack 31 1 2077219221,
   unpack 31 1 505971697,
   unpack 30 1 1056311595,
   unpack 29 1 55257634,
   unpack 29 1 413746058,
   unpack 28 1 48255429,
   unpack 27 1 127284460,
   unpack 26 1 15340697,
   unpack 26 1 10594157,
   unpack 27 1 109878298,
   unpack 26 1 12615336,
   unpack 65 1 7827825519012010976,
   unpack 58 1 281550387210398452,
   unpack 54 1 4380125255447866,
   unpack 49 1 544768291107789,
   unpack 47 1 30868177012664,
   unpack 44 1 13569502412436,
   unpack 41 1 26039856532,
   unpack 38 1 237367049074,
   unpack 36 1 4767582062,
   unpack 31 1 484374016,
   unpack 31 1 359019216,
   unpack 31 1 1699042495,
   unpack 31 1 98719705,
   unpack 31 1 1735452050,
   unpack 30 1 94755993,
   unpack 30 1 813534342,
   unpack 29 1 13039238,
   unpack 29 1 422064254,
   unpack 29 1 133219380,
   unpack 28 1 228114179,
   unpack 28 1 35186998,
   unpack 27 1 130646948,
   unpack 26 1 52532699,
   unpack 66 1 16891766070980509245,
   unpack 59 1 529518273361769653,
   unpack 54 1 3001675893577400,
   unpack 50 1 1045617865007959,
   unpack 47 1 7283350542978,
   unpack 45 1 27331049156683,
   unpack 42 1 197267323222,
   unpack 40 1 912927205130,
   unpack 37 1 730519586,
   unpack 35 1 25882331971,
   unpack 29 1 74291387,
   unpack 30 1 909761337,
   unpack 31 1 287876078,
   unpack 32 1 3251433872,
   unpack 31 1 233140920,
   unpack 31 1 1666429524,
   unpack 30 1 122960599,
   unpack 30 1 868232107,
   unpack 30 1 242013307,
   unpack 29 1 466043074,
   unpack 26 1 4020481,
   unpack 26 1 55343785,
   unpack 29 1 68790710,
   unpack 30 1 905375523,
   unpack 66 1 9351291870907361687,
   unpack 60 1 1047765445276031428,
   unpack 55 1 3472795778499064,
   unpack 52 1 3568207865143050,
   unpack 49 1 119867625220378,
   unpack 46 1 62771911934481,
   unpack 44 1 3269751385131,
   unpack 42 1 3567807952509,
   unpack 39 1 25981828435,
   unpack 37 1 126192508281,
   unpack 34 1 285472036,
   unpack 31 1 1979793455,
   unpack 32 1 3925818656,
   unpack 29 1 59286161,
   unpack 31 1 78992634,
   unpack 31 1 2097771336,
   unpack 31 1 419690856,
   unpack 29 1 534999245,
   unpack 30 1 218910721,
   unpack 31 1 1624862226,
   unpack 30 1 92091298,
   unpack 29 1 520252398,
   unpack 31 1 1680205319,
   unpack 31 1 526324005,
   unpack 31 1 280191203,
   unpack 67 1 35806030018789816297,
   unpack 61 1 2264164864310195162,
   unpack 57 1 4588595724299649,
   unpack 54 1 14918918532949375,
   unpack 51 1 463113602077041,
   unpack 48 1 254927611524544,
   unpack 46 1 10975176862592,
   unpack 44 1 14606363496717,
   unpack 42 1 735815987136,
   unpack 40 1 878320204781,
   unpack 38 1 58784370123,
   unpack 36 1 57803416436,
   unpack 31 1 2103559507,
   unpack 32 1 135932922,
   unpack 34 1 1633801889,
   unpack 35 1 28131664089,
   unpack 35 1 6907753447,
   unpack 34 1 15548269404,
   unpack 34 1 4272730358,
   unpack 34 1 16689901570,
   unpack 35 1 4090216838,
   unpack 35 1 30005187711,
   unpack 32 1 374272584,
   unpack 36 1 14058475975,
   unpack 37 1 109896537572,
   unpack 38 1 67657954185,
   unpack 69 1 119822351780513231439,
   unpack 63 1 8378166397320758851,
   unpack 60 1 227095917236083285,
   unpack 57 1 110804774814030688,
   unpack 53 1 292597387649887,
   unpack 51 1 1737317149555340,
   unpack 48 1 6764195305775,
   unpack 46 1 63791326619021,
   unpack 44 1 1528554969703,
   unpack 42 1 4368016239642,
   unpack 41 1 416758249912,
   unpack 40 1 988427029249,
   unpack 40 1 94707656714,
   unpack 40 1 955963593268,
   unpack 40 1 183934768963,
   unpack 40 1 904551740939,
   unpack 40 1 208258493906,
   unpack 40 1 884064089855,
   unpack 40 1 217901712039,
   unpack 40 1 867447025081,
   unpack 40 1 264008607951,
   unpack 40 1 838741640244,
   unpack 40 1 207786122778,
   unpack 40 1 930063825854,
   unpack 40 1 122471895521,
   unpack 40 1 1093176004957,
   unpack 40 1 122643156783]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 44 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 44 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 44 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 44 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 44 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 44 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 44 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 44 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 44 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 44 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 44 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 44 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 44 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 44 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 44 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 44 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 44 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 44 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 44 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 44 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 44 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 44 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 44 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 44 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 44 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 44 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 44 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 44 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 44 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s44

namespace FermionOffset.Pt27s45

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 104 1 20141204801825835211973625643008

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 99 1 98703391762743003326968795867,
   unpack 93 1 528399730814339539299819488,
   unpack 88 1 240707197781322175330559435,
   unpack 90 1 85690035819002456166848145,
   unpack 82 1 749951172378334263062313,
   unpack 80 1 185470133982943384135033,
   unpack 84 1 2030040366340428812777313,
   unpack 80 1 1149107121010042322645680,
   unpack 76 1 11154793897500461563097,
   unpack 71 1 1791283741379926952002,
   unpack 84 1 3775574930702503705272237,
   unpack 77 1 129212324477840481262283,
   unpack 73 1 666067553440113603313,
   unpack 63 1 9041174018393615615,
   unpack 64 1 1001697279657669302,
   unpack 81 1 528259045355484731926558,
   unpack 75 1 36352930009654805162333,
   unpack 68 1 48360131046908177105,
   unpack 66 1 72709976785640948707,
   unpack 63 1 7959936004444934871,
   unpack 61 1 1862359350622831097,
   unpack 78 1 52063088485655245490078,
   unpack 72 1 4207202300346687198429,
   unpack 67 1 21272191115191077790,
   unpack 62 1 1140782839571954980,
   unpack 59 1 6228170457938589,
   unpack 57 1 126009009395814110,
   unpack 55 1 7268499524194450,
   unpack 76 1 17358913707345341677445,
   unpack 70 1 967863976735208360302,
   unpack 64 1 18041180297671442451,
   unpack 61 1 1976688286155443744,
   unpack 56 1 62753808375605143,
   unpack 56 1 56282867755066559,
   unpack 49 1 478961342306217,
   unpack 50 1 1091399823970755,
   unpack 74 1 2684940003337258487702,
   unpack 63 1 2167042483525274292,
   unpack 61 1 436474542307321084,
   unpack 57 1 11905665625775423,
   unpack 56 1 10987303204788621,
   unpack 51 1 364840585478811,
   unpack 51 1 397597472279758,
   unpack 46 1 5741064136035,
   unpack 46 1 3818248235538,
   unpack 71 1 51101765340621322324,
   unpack 64 1 17416024856031602911,
   unpack 59 1 570128772738702888,
   unpack 56 1 71097457135844930,
   unpack 51 1 1924191083283704,
   unpack 51 1 1867490940435871,
   unpack 46 1 6161933027727,
   unpack 46 1 68366869736844,
   unpack 42 1 1095346119603,
   unpack 42 1 4248983831755,
   unpack 70 1 143912601870674473524,
   unpack 62 1 739281540557863476,
   unpack 59 1 103798647147799759,
   unpack 53 1 1794038479925926,
   unpack 52 1 1056579924360638,
   unpack 45 1 31152877830358,
   unpack 47 1 12309089684663,
   unpack 43 1 8453418290540,
   unpack 43 1 1840828069029,
   unpack 39 1 454819512285,
   unpack 39 1 131807719519,
   unpack 68 1 17618234762555624292,
   unpack 61 1 1858983017237511315,
   unpack 57 1 31421492327736895,
   unpack 54 1 14033469408808102,
   unpack 49 1 471515771731040,
   unpack 48 1 254106074316463,
   unpack 45 1 7168030613620,
   unpack 44 1 13918673714662,
   unpack 40 1 55362894160,
   unpack 39 1 452985164944,
   unpack 35 1 2576603994,
   unpack 35 1 28859016603,
   unpack 67 1 11303589487634674587,
   unpack 60 1 883195173461770068,
   unpack 57 1 20052507798470555,
   unpack 51 1 1948650947789070,
   unpack 49 1 46014161358700,
   unpack 46 1 61868651790947,
   unpack 45 1 3806749328843,
   unpack 42 1 3581813143317,
   unpack 40 1 56818976095,
   unpack 35 1 29355733385,
   unpack 36 1 13720421452,
   unpack 30 1 60514467,
   unpack 33 1 1338536012,
   unpack 65 1 4563575888297709432,
   unpack 60 1 920762617366304488,
   unpack 55 1 2060805394187287,
   unpack 52 1 4065747348284198,
   unpack 48 1 35823020302384,
   unpack 47 1 109084219544955,
   unpack 44 1 3510459801876,
   unpack 42 1 3550964421442,
   unpack 38 1 19035136001,
   unpack 36 1 65681527467,
   unpack 31 1 460491545,
   unpack 33 1 7320361142,
   unpack 29 1 118357798,
   unpack 31 1 1782377571,
   unpack 64 1 91768554726508848,
   unpack 59 1 531353835914882013,
   unpack 55 1 4426060897463438,
   unpack 51 1 1933535420446050,
   unpack 49 1 132304837210170,
   unpack 46 1 57507927803049,
   unpack 44 1 4201809956476,
   unpack 41 1 1716744987642,
   unpack 38 1 41317439254,
   unpack 32 1 3452437596,
   unpack 34 1 3857442347,
   unpack 28 1 20854943,
   unpack 31 1 128900445,
   unpack 27 1 113864870,
   unpack 29 1 4868612,
   unpack 63 1 1383890708319629642,
   unpack 59 1 445325262083905958,
   unpack 54 1 1468630759951440,
   unpack 51 1 1892813500476180,
   unpack 48 1 40736562434935,
   unpack 46 1 53995984733117,
   unpack 43 1 1409712068528,
   unpack 40 1 1047435154892,
   unpack 36 1 1610048,
   unpack 34 1 17138237687,
   unpack 28 1 245462504,
   unpack 31 1 2094966561,
   unpack 28 1 46470782,
   unpack 30 1 903276236,
   unpack 22 1 336137,
   unpack 28 1 250857858,
   unpack 62 1 362285333814657401,
   unpack 58 1 248223839133633848,
   unpack 54 1 4015006469023122,
   unpack 50 1 1101602204183624,
   unpack 48 1 59021654744019,
   unpack 45 1 31041615550517,
   unpack 43 1 2015472579126,
   unpack 40 1 867544770196,
   unpack 37 1 28244041480,
   unpack 31 1 2056241237,
   unpack 32 1 186382010,
   unpack 28 1 44075972,
   unpack 30 1 41968753,
   unpack 27 1 108902829,
   unpack 28 1 3195226,
   unpack 24 1 15187987,
   unpack 27 1 9108116,
   unpack 62 1 940931568495058744,
   unpack 58 1 218227687754088193,
   unpack 53 1 334076165728371,
   unpack 50 1 992389949590133,
   unpack 47 1 8817907442886,
   unpack 45 1 27236328599512,
   unpack 42 1 569817935501,
   unpack 39 1 506207259121,
   unpack 35 1 730031629,
   unpack 34 1 12979828482,
   unpack 29 1 451230586,
   unpack 31 1 1784374071,
   unpack 28 1 42068910,
   unpack 29 1 512390678,
   unpack 25 1 5549631,
   unpack 28 1 206727120,
   unpack 23 1 918952,
   unpack 26 1 66780306,
   unpack 61 1 11922826239408818,
   unpack 57 1 130345142221406702,
   unpack 53 1 1093429378204927,
   unpack 50 1 933641024130521,
   unpack 47 1 24290477127309,
   unpack 44 1 15192703443697,
   unpack 41 1 25016263916,
   unpack 38 1 233045883087,
   unpack 35 1 5305444334,
   unpack 31 1 338505328,
   unpack 32 1 1051307760,
   unpack 29 1 437046882,
   unpack 30 1 155615216,
   unpack 28 1 243439480,
   unpack 28 1 46768646,
   unpack 26 1 52978431,
   unpack 27 1 17498554,
   unpack 25 1 29056760,
   unpack 26 1 11805483,
   unpack 61 1 30625881153931483,
   unpack 57 1 127767157226145453,
   unpack 53 1 1503710499965514,
   unpack 50 1 886679999405550,
   unpack 46 1 4199142821602,
   unpack 44 1 13307555122364,
   unpack 41 1 500801726819,
   unpack 37 1 117979802450,
   unpack 32 1 4225839337,
   unpack 32 1 3601570432,
   unpack 28 1 52786911,
   unpack 31 1 1698201324,
   unpack 29 1 45426082,
   unpack 29 1 479467135,
   unpack 27 1 28732582,
   unpack 28 1 212361322,
   unpack 26 1 4128196,
   unpack 26 1 65927762,
   unpack 25 1 402680,
   unpack 26 1 60664935,
   unpack 63 1 1563993766694077708,
   unpack 57 1 124153012529693182,
   unpack 53 1 850388550502036,
   unpack 49 1 494731724160987,
   unpack 46 1 7827307563111,
   unpack 43 1 6956641463784,
   unpack 41 1 533941952466,
   unpack 33 1 8384572430,
   unpack 34 1 2679741724,
   unpack 31 1 178681514,
   unpack 31 1 58443305,
   unpack 30 1 901593134,
   unpack 30 1 44680598,
   unpack 29 1 453610952,
   unpack 28 1 11175119,
   unpack 27 1 127407453,
   unpack 28 1 64370022,
   unpack 26 1 57390041,
   unpack 26 1 15864424,
   unpack 24 1 1773474,
   unpack 26 1 13719342,
   unpack 64 1 3391703077170670612,
   unpack 57 1 137856678186545620,
   unpack 53 1 1056826694070058,
   unpack 49 1 484998098447248,
   unpack 45 1 252498540327,
   unpack 43 1 7650816262885,
   unpack 40 1 133686861330,
   unpack 37 1 116135746629,
   unpack 33 1 35842395,
   unpack 32 1 3721967217,
   unpack 29 1 40949766,
   unpack 31 1 1944942905,
   unpack 30 1 63401513,
   unpack 30 1 955862459,
   unpack 29 1 81864073,
   unpack 29 1 426616196,
   unpack 28 1 57376752,
   unpack 27 1 123599904,
   unpack 26 1 15868981,
   unpack 22 1 343967,
   unpack 26 1 60497695,
   unpack 26 1 5285528,
   unpack 65 1 7914223958725990333,
   unpack 58 1 263409821052550777,
   unpack 53 1 1236235986950573,
   unpack 49 1 500668965097893,
   unpack 46 1 12783340080177,
   unpack 44 1 13382031135790,
   unpack 40 1 17323463448,
   unpack 38 1 248630581216,
   unpack 35 1 3205035940,
   unpack 31 1 2065174254,
   unpack 31 1 433623078,
   unpack 30 1 1037795846,
   unpack 31 1 315627180,
   unpack 30 1 1036131742,
   unpack 30 1 171119973,
   unpack 29 1 507313989,
   unpack 29 1 51267065,
   unpack 29 1 403861970,
   unpack 28 1 15101407,
   unpack 28 1 216065907,
   unpack 28 1 42523367,
   unpack 28 1 202678270,
   unpack 25 1 2199665,
   unpack 65 1 2251432958988529263,
   unpack 59 1 501540600925473047,
   unpack 54 1 3368051710892297,
   unpack 50 1 898452639219526,
   unpack 47 1 23954966640394,
   unpack 45 1 26704631297092,
   unpack 42 1 1023411607808,
   unpack 40 1 870247930543,
   unpack 37 1 32052834717,
   unpack 34 1 16869904248,
   unpack 30 1 903421496,
   unpack 28 1 238813118,
   unpack 30 1 114606035,
   unpack 30 1 1036756355,
   unpack 30 1 100983880,
   unpack 30 1 827495567,
   unpack 29 1 73433859,
   unpack 29 1 416814688,
   unpack 29 1 130266728,
   unpack 27 1 133602047,
   unpack 23 1 2084631,
   unpack 22 1 3947107,
   unpack 28 1 36329717,
   unpack 29 1 411493878,
   unpack 66 1 13818381924556158204,
   unpack 60 1 944566969356889970,
   unpack 55 1 2546739272374571,
   unpack 51 1 2185613298050271,
   unpack 48 1 15581823739346,
   unpack 46 1 60168937043410,
   unpack 43 1 52212531456,
   unpack 41 1 2079100260952,
   unpack 39 1 113600872363,
   unpack 37 1 110814468231,
   unpack 34 1 1188019997,
   unpack 31 1 1936035353,
   unpack 31 1 1788033298,
   unpack 30 1 261669742,
   unpack 31 1 260483657,
   unpack 31 1 1997889089,
   unpack 31 1 362634412,
   unpack 30 1 950347851,
   unpack 30 1 91186558,
   unpack 31 1 1619126888,
   unpack 31 1 413728945,
   unpack 30 1 999152595,
   unpack 28 1 9822982,
   unpack 28 1 22420143,
   unpack 27 1 2771346,
   unpack 66 1 7869020484392019494,
   unpack 61 1 2065030371585675902,
   unpack 57 1 14803535230181059,
   unpack 54 1 14417888563815748,
   unpack 51 1 510252175107755,
   unpack 48 1 225850973007520,
   unpack 46 1 16668779791631,
   unpack 43 1 8705639279014,
   unpack 41 1 277387307507,
   unpack 39 1 477924216551,
   unpack 37 1 9690558451,
   unpack 35 1 33992524226,
   unpack 33 1 464421739,
   unpack 34 1 12936370052,
   unpack 35 1 8214667227,
   unpack 35 1 28576557702,
   unpack 35 1 6526101938,
   unpack 34 1 17025685406,
   unpack 34 1 776243503,
   unpack 35 1 27291969857,
   unpack 35 1 5152563207,
   unpack 35 1 28167148216,
   unpack 34 1 2872373126,
   unpack 32 1 515279628,
   unpack 34 1 15809933174,
   unpack 35 1 6090873327,
   unpack 69 1 137851100653226412327,
   unpack 63 1 8064645294786686140,
   unpack 59 1 30027098844444105,
   unpack 56 1 67112003565703131,
   unpack 53 1 467413237338704,
   unpack 50 1 1000288869432400,
   unpack 48 1 65314233539263,
   unpack 46 1 58995512944340,
   unpack 44 1 3467176449168,
   unpack 42 1 3342875694395,
   unpack 40 1 55536361893,
   unpack 40 1 906610093604,
   unpack 40 1 239101849632,
   unpack 40 1 828931837447,
   unpack 39 1 32047440452,
   unpack 39 1 495544085370,
   unpack 39 1 60678378250,
   unpack 39 1 489262281239,
   unpack 39 1 68165498499,
   unpack 39 1 462992470820,
   unpack 39 1 104034348181,
   unpack 39 1 443761998043,
   unpack 39 1 92421601837,
   unpack 39 1 495061345904,
   unpack 39 1 490181829,
   unpack 40 1 895501524114,
   unpack 40 1 199350570491]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 45 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 45 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 45 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 45 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 45 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 45 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 45 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 45 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 45 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 45 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 45 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 45 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 45 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 45 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 45 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 45 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 45 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 45 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 45 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 45 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 45 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 45 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 45 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 45 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 45 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 45 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 45 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 45 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 45 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s45

namespace FermionOffset.Pt27s46

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 108 1 262259276829213363391578010288128

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 102 1 423631281374557108706253784468,
   unpack 97 1 33742981955752366654712685172,
   unpack 91 1 2170488373309404136670935141,
   unpack 94 1 4001520149542766065788974149,
   unpack 86 1 12418180597038307066092723,
   unpack 83 1 766043578272994084497275,
   unpack 88 1 58923315536027548708905091,
   unpack 84 1 15429487611130318674546537,
   unpack 79 1 64372156383866566851797,
   unpack 74 1 17040808576944925816222,
   unpack 87 1 22793180235951312477217873,
   unpack 80 1 1138578076058862460697307,
   unpack 77 1 33993084788670482634441,
   unpack 69 1 507675411392783299406,
   unpack 67 1 3047277702111856259,
   unpack 84 1 3177097021230029504043074,
   unpack 79 1 461096241819775144658380,
   unpack 71 1 208196605950252903869,
   unpack 70 1 996509679358795348721,
   unpack 67 1 114980973544394089835,
   unpack 64 1 15566563571933279717,
   unpack 81 1 201448351208563855405723,
   unpack 75 1 32717061915514191200160,
   unpack 71 1 583000206692420134371,
   unpack 65 1 3110802527081397901,
   unpack 62 1 117040960873397661,
   unpack 60 1 998693566822898577,
   unpack 58 1 56176970619590061,
   unpack 79 1 111311671258024866238914,
   unpack 73 1 8090251430722920593146,
   unpack 68 1 232804426730269384514,
   unpack 64 1 17228790110072766181,
   unpack 60 1 1028249492930152590,
   unpack 59 1 455252447384263812,
   unpack 53 1 7802554661625892,
   unpack 54 1 13523049669866988,
   unpack 77 1 16149270125001768392378,
   unpack 67 1 32104768454607198890,
   unpack 64 1 2988702530712969926,
   unpack 60 1 66534922671891832,
   unpack 59 1 108037556004165437,
   unpack 55 1 7578963806262669,
   unpack 54 1 3022189349574950,
   unpack 50 1 223147403028776,
   unpack 49 1 10185921029290,
   unpack 75 1 8998156381214738109988,
   unpack 68 1 223536575940131898910,
   unpack 63 1 7755408720741998543,
   unpack 60 1 956150507852518992,
   unpack 56 1 62847896968797012,
   unpack 54 1 16054630109974502,
   unpack 47 1 109376586711727,
   unpack 49 1 540350985812801,
   unpack 45 1 5176441813017,
   unpack 45 1 31590848335473,
   unpack 73 1 1703750849450616011679,
   unpack 65 1 5480221363130403359,
   unpack 62 1 684474262700531476,
   unpack 56 1 7282542547162345,
   unpack 54 1 1676147318650078,
   unpack 50 1 949628192753870,
   unpack 50 1 174112579106162,
   unpack 47 1 111014585777945,
   unpack 45 1 301724228681,
   unpack 42 1 3907200943496,
   unpack 41 1 310681067352,
   unpack 71 1 345321220874270469885,
   unpack 64 1 15652148221657631037,
   unpack 59 1 8279154630796310,
   unpack 57 1 113233595666725199,
   unpack 52 1 4333550230914607,
   unpack 51 1 2109616620340335,
   unpack 48 1 56180131536578,
   unpack 47 1 109949327054465,
   unpack 44 1 3964261359786,
   unpack 41 1 2044808808208,
   unpack 39 1 134457228383,
   unpack 37 1 126915494222,
   unpack 70 1 167159608037663468821,
   unpack 63 1 7327395980092644104,
   unpack 60 1 159318065926424707,
   unpack 53 1 8931886126031343,
   unpack 52 1 469098894139694,
   unpack 50 1 858275922996939,
   unpack 48 1 41023021430481,
   unpack 45 1 30656773770596,
   unpack 43 1 1069129584429,
   unpack 38 1 260926262009,
   unpack 39 1 131371228898,
   unpack 34 1 1971202241,
   unpack 36 1 13180794528,
   unpack 68 1 61453280478731256547,
   unpack 63 1 7343554931069073889,
   unpack 58 1 25895024849826235,
   unpack 55 1 31443406908347109,
   unpack 51 1 18118199456318,
   unpack 50 1 877693507131352,
   unpack 47 1 24133364452698,
   unpack 45 1 27453752424428,
   unpack 41 1 140906347187,
   unpack 39 1 501212059515,
   unpack 33 1 1983358291,
   unpack 36 1 59265826644,
   unpack 28 1 244829924,
   unpack 34 1 14322898530,
   unpack 67 1 16697348232002359327,
   unpack 62 1 4184572429594442906,
   unpack 58 1 32916269705983237,
   unpack 54 1 15138326660009379,
   unpack 52 1 977608862970675,
   unpack 49 1 481462172592149,
   unpack 47 1 33687480515421,
   unpack 44 1 13945886285750,
   unpack 41 1 388878578787,
   unpack 32 1 3532212403,
   unpack 37 1 26866514097,
   unpack 33 1 2004674895,
   unpack 34 1 1086668160,
   unpack 29 1 126382774,
   unpack 33 1 1836874026,
   unpack 66 1 8575356977570487559,
   unpack 62 1 3632078802320744352,
   unpack 57 1 12465446274028309,
   unpack 54 1 15425805158226445,
   unpack 51 1 264736523330173,
   unpack 49 1 446398127761986,
   unpack 46 1 9907111816086,
   unpack 43 1 8591405867998,
   unpack 39 1 58380603464,
   unpack 38 1 211233084615,
   unpack 32 1 350739541,
   unpack 34 1 16946613423,
   unpack 26 1 54074431,
   unpack 33 1 7241469989,
   unpack 28 1 222950472,
   unpack 32 1 3222779573,
   unpack 66 1 15405704958843070726,
   unpack 61 1 2070738133997672373,
   unpack 57 1 35223566011857796,
   unpack 53 1 8933042734566583,
   unpack 51 1 356597806229999,
   unpack 48 1 252107543313392,
   unpack 46 1 13973863505579,
   unpack 43 1 6869891113084,
   unpack 40 1 218740671363,
   unpack 35 1 28489322414,
   unpack 36 1 16825020247,
   unpack 31 1 215699009,
   unpack 33 1 602617108,
   unpack 30 1 846485912,
   unpack 32 1 985788717,
   unpack 29 1 412915716,
   unpack 30 1 76938031,
   unpack 65 1 5535633895970938597,
   unpack 61 1 1846561692908360771,
   unpack 56 1 1702610922643204,
   unpack 53 1 8174093269549187,
   unpack 50 1 35382519947439,
   unpack 48 1 227503612215768,
   unpack 45 1 3715538941577,
   unpack 42 1 4057453958521,
   unpack 39 1 135998411299,
   unpack 37 1 111161214862,
   unpack 33 1 6936243913,
   unpack 34 1 14554275305,
   unpack 28 1 30885763,
   unpack 32 1 4115536822,
   unpack 28 1 32783970,
   unpack 31 1 1694938922,
   unpack 27 1 19255872,
   unpack 30 1 806984692,
   unpack 65 1 3580252692735294579,
   unpack 61 1 1771109568332090355,
   unpack 56 1 4786599232780931,
   unpack 53 1 7767775200370357,
   unpack 50 1 162877823453625,
   unpack 47 1 124103333860672,
   unpack 45 1 7487429849363,
   unpack 41 1 1696674814081,
   unpack 38 1 17824731150,
   unpack 34 1 1083786940,
   unpack 35 1 8119183874,
   unpack 26 1 3535463,
   unpack 33 1 1729191132,
   unpack 31 1 1785452913,
   unpack 31 1 418685254,
   unpack 28 1 202760160,
   unpack 30 1 191837645,
   unpack 27 1 109106763,
   unpack 29 1 106608833,
   unpack 65 1 2473039026663254694,
   unpack 61 1 1782126406329190780,
   unpack 56 1 9749040303300030,
   unpack 53 1 7244238502580890,
   unpack 49 1 29018029134581,
   unpack 47 1 112148169439667,
   unpack 44 1 3083853241840,
   unpack 39 1 487853221693,
   unpack 34 1 16081561609,
   unpack 35 1 27831359661,
   unpack 30 1 219634464,
   unpack 34 1 13216532214,
   unpack 32 1 1034283949,
   unpack 32 1 3881984843,
   unpack 29 1 71857837,
   unpack 31 1 1631045450,
   unpack 29 1 98861028,
   unpack 29 1 499240375,
   unpack 28 1 26701326,
   unpack 29 1 456807572,
   unpack 66 1 4555234160155015989,
   unpack 61 1 1759921520843855714,
   unpack 56 1 6865650797486899,
   unpack 52 1 3770007954169044,
   unpack 49 1 81302224471418,
   unpack 46 1 61194108949792,
   unpack 43 1 145579925601,
   unpack 36 1 62558473937,
   unpack 37 1 27208254542,
   unpack 34 1 1840028609,
   unpack 34 1 635058130,
   unpack 32 1 4185700572,
   unpack 33 1 649602166,
   unpack 32 1 3571371342,
   unpack 31 1 209923275,
   unpack 30 1 869131784,
   unpack 30 1 22421890,
   unpack 29 1 430931231,
   unpack 28 1 18748308,
   unpack 27 1 14318825,
   unpack 29 1 78100115,
   unpack 67 1 16068922269336607258,
   unpack 61 1 1875743842619171353,
   unpack 56 1 8296626149807278,
   unpack 52 1 3475751930828855,
   unpack 48 1 31361745075488,
   unpack 46 1 62794507859055,
   unpack 42 1 239096920361,
   unpack 40 1 1058741440506,
   unpack 34 1 1231382433,
   unpack 35 1 32069473364,
   unpack 29 1 523026821,
   unpack 34 1 13991546400,
   unpack 33 1 1781310979,
   unpack 33 1 6875762564,
   unpack 31 1 40459861,
   unpack 31 1 1904303459,
   unpack 30 1 131389948,
   unpack 30 1 805916179,
   unpack 28 1 39337488,
   unpack 26 1 3216823,
   unpack 29 1 452075904,
   unpack 29 1 128395168,
   unpack 68 1 63744101857094953069,
   unpack 61 1 2284365055169727759,
   unpack 56 1 4407383132040942,
   unpack 52 1 3612533400032420,
   unpack 48 1 1893910957731,
   unpack 46 1 66652678132841,
   unpack 43 1 1929744272795,
   unpack 41 1 2104140746008,
   unpack 38 1 51758670150,
   unpack 35 1 27086141952,
   unpack 33 1 796783249,
   unpack 29 1 517028953,
   unpack 33 1 325546427,
   unpack 33 1 6574280033,
   unpack 32 1 511717177,
   unpack 31 1 1863742517,
   unpack 31 1 240420830,
   unpack 30 1 951658798,
   unpack 30 1 141976295,
   unpack 29 1 512372074,
   unpack 30 1 125056912,
   unpack 30 1 898809312,
   unpack 29 1 69154902,
   unpack 68 1 35605468001529723826,
   unpack 62 1 4147359163393238668,
   unpack 57 1 11720896174758675,
   unpack 53 1 7280228297071088,
   unpack 50 1 238883861489232,
   unpack 47 1 127995345249380,
   unpack 44 1 2307568635529,
   unpack 43 1 6897892296062,
   unpack 40 1 255057395039,
   unpack 37 1 133467291405,
   unpack 34 1 13134099368,
   unpack 33 1 371205129,
   unpack 28 1 223776641,
   unpack 32 1 4040440689,
   unpack 32 1 92232668,
   unpack 31 1 1923716068,
   unpack 30 1 259415857,
   unpack 30 1 852169386,
   unpack 31 1 482836311,
   unpack 30 1 1067243832,
   unpack 30 1 937774571,
   unpack 29 1 77778538,
   unpack 31 1 56621417,
   unpack 33 1 6487557153,
   unpack 69 1 107075030385382701556,
   unpack 63 1 7719694695416253229,
   unpack 59 1 141140550119162582,
   unpack 55 1 28485741424787770,
   unpack 52 1 1112466914480968,
   unpack 48 1 275085663962249,
   unpack 46 1 9701796780448,
   unpack 44 1 15827121770697,
   unpack 41 1 15101511976,
   unpack 39 1 505500687850,
   unpack 37 1 27657768272,
   unpack 35 1 31544506827,
   unpack 34 1 15005525214,
   unpack 31 1 311972443,
   unpack 34 1 405571159,
   unpack 34 1 16081445043,
   unpack 34 1 2513611040,
   unpack 34 1 13091926884,
   unpack 34 1 3991476165,
   unpack 34 1 14501576383,
   unpack 34 1 2234841061,
   unpack 34 1 12939839632,
   unpack 33 1 633172168,
   unpack 33 1 8013615043,
   unpack 33 1 6823470225,
   unpack 69 1 80775263653041925804,
   unpack 64 1 16946030143963463660,
   unpack 60 1 80810729066735926,
   unpack 57 1 123218775041249393,
   unpack 54 1 3103567040310813,
   unpack 51 1 1701561402720746,
   unpack 48 1 36915720160212,
   unpack 46 1 63913998239304,
   unpack 44 1 3517558244275,
   unpack 41 1 2066599722907,
   unpack 40 1 274531481792,
   unpack 38 1 259432671381,
   unpack 37 1 34132521408,
   unpack 37 1 116100143053,
   unpack 38 1 58179181527,
   unpack 38 1 226557009387,
   unpack 38 1 53029831879,
   unpack 38 1 209086867638,
   unpack 37 1 2658996559,
   unpack 38 1 219319690244,
   unpack 38 1 42599852182,
   unpack 38 1 218425316919,
   unpack 37 1 18080128337,
   unpack 36 1 64160724454,
   unpack 38 1 50687591688,
   unpack 39 1 537590494552,
   unpack 72 1 1003076567359783959169,
   unpack 66 1 66652888811785876104,
   unpack 62 1 189334602290425750,
   unpack 59 1 555840858005351490,
   unpack 57 1 34837524153118281,
   unpack 53 1 8183397053942658,
   unpack 50 1 69759346525807,
   unpack 49 1 428635489726377,
   unpack 47 1 35070471099275,
   unpack 44 1 15460535178015,
   unpack 43 1 2145049043882,
   unpack 42 1 4084638506016,
   unpack 42 1 183054012395,
   unpack 42 1 3976837176343,
   unpack 42 1 664884227808,
   unpack 42 1 3592435558882,
   unpack 42 1 830239319341,
   unpack 42 1 3573077215461,
   unpack 42 1 878842738877,
   unpack 42 1 3394426032939,
   unpack 41 1 16871001765,
   unpack 41 1 2108547935110,
   unpack 41 1 102955972611,
   unpack 42 1 3401652747943,
   unpack 42 1 511204344043,
   unpack 42 1 3861856074403,
   unpack 41 1 1942336860618]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 46 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 46 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 46 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 46 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 46 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 46 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 46 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 46 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 46 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 46 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 46 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 46 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 46 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 46 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 46 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 46 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 46 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 46 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 46 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 46 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 46 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 46 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 46 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 46 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 46 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 46 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 46 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 46 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 46 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s46

namespace FermionOffset.Pt27s47

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 108 1 262259276829213363391578010288128

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 102 1 380036034753473223127824700240,
   unpack 97 1 34957791750578913298619322363,
   unpack 91 1 2218636580233792372716270301,
   unpack 94 1 3932958779190821037275054887,
   unpack 86 1 11680207654566064187852034,
   unpack 83 1 1443833086696780390542745,
   unpack 88 1 69300426135852904535289830,
   unpack 84 1 14925301472856859688581859,
   unpack 79 1 75299782716767891376340,
   unpack 74 1 18042198090960372489778,
   unpack 87 1 34048190836633017549000177,
   unpack 81 1 1840814668742236346096014,
   unpack 76 1 1237909275673156495383,
   unpack 70 1 1166790276742144008385,
   unpack 68 1 72238094810780333795,
   unpack 84 1 3107989132082180264033701,
   unpack 79 1 457453320727101421138579,
   unpack 71 1 289732251776909409091,
   unpack 70 1 1034641520979869548260,
   unpack 67 1 114417272195649811411,
   unpack 64 1 14987593446354508902,
   unpack 81 1 88083912872783683766006,
   unpack 75 1 28492453198813284024375,
   unpack 71 1 487208787666021818158,
   unpack 65 1 4371386019148876436,
   unpack 62 1 550758528840267894,
   unpack 60 1 935637166889465799,
   unpack 58 1 59373203994555076,
   unpack 79 1 111531746195241543423245,
   unpack 73 1 8176953223657463777525,
   unpack 68 1 231427927075017686343,
   unpack 64 1 17459095433371551278,
   unpack 61 1 1731656550807871246,
   unpack 58 1 287105884247413942,
   unpack 53 1 7876294487549115,
   unpack 53 1 8959121884216072,
   unpack 77 1 12833687351254109401214,
   unpack 66 1 17585034660449556573,
   unpack 65 1 8296888390841458287,
   unpack 60 1 136276640814407487,
   unpack 58 1 10620290419208483,
   unpack 55 1 4234060209410269,
   unpack 54 1 2582368339697005,
   unpack 50 1 6347160755381,
   unpack 49 1 2708651609820,
   unpack 75 1 7580149110665623820976,
   unpack 67 1 125243983596534896579,
   unpack 63 1 8184485455218110547,
   unpack 60 1 1042734486417695729,
   unpack 57 1 114962259836500406,
   unpack 54 1 17249633409038362,
   unpack 49 1 493569792064340,
   unpack 49 1 514908465266649,
   unpack 45 1 2375487644556,
   unpack 45 1 26538743655109,
   unpack 73 1 1849088060926880976896,
   unpack 65 1 3045419209741731242,
   unpack 62 1 831424163243201707,
   unpack 56 1 2356817406864601,
   unpack 54 1 2509255042275350,
   unpack 50 1 948000385815353,
   unpack 50 1 198489963724324,
   unpack 46 1 67391695498547,
   unpack 45 1 2982297355307,
   unpack 41 1 1827116346192,
   unpack 40 1 163365214484,
   unpack 70 1 42209921530642221805,
   unpack 64 1 16267875030273548913,
   unpack 59 1 24192954220584353,
   unpack 56 1 62471729967005604,
   unpack 52 1 3456758287071102,
   unpack 51 1 1953227684625352,
   unpack 48 1 60003192659229,
   unpack 46 1 64624364094280,
   unpack 43 1 297360429629,
   unpack 40 1 1000398073886,
   unpack 38 1 45863892933,
   unpack 37 1 122864163973,
   unpack 70 1 251326970050566938468,
   unpack 63 1 7646326007121539423,
   unpack 60 1 212487953976813031,
   unpack 49 1 672805511309,
   unpack 52 1 624106406896716,
   unpack 50 1 846908187584184,
   unpack 48 1 66166482634739,
   unpack 45 1 29080105111997,
   unpack 43 1 1801702617940,
   unpack 37 1 120968419984,
   unpack 38 1 1161563892,
   unpack 35 1 3135506482,
   unpack 36 1 15133845316,
   unpack 67 1 3066890144860709945,
   unpack 63 1 7129004632178500787,
   unpack 58 1 63058465449864162,
   unpack 55 1 27573809221469466,
   unpack 51 1 155811810847854,
   unpack 49 1 531522781462258,
   unpack 47 1 32599872546743,
   unpack 44 1 16603063136402,
   unpack 41 1 393287101772,
   unpack 39 1 518651543783,
   unpack 32 1 776527460,
   unpack 36 1 56733700168,
   unpack 31 1 1971102975,
   unpack 34 1 13172514624,
   unpack 68 1 73076484912582141226,
   unpack 62 1 3965757056449032573,
   unpack 58 1 62938481500989313,
   unpack 53 1 8797128188192456,
   unpack 51 1 15990171908347,
   unpack 49 1 444265716065980,
   unpack 46 1 3519543167077,
   unpack 43 1 8612341859280,
   unpack 41 1 488624826836,
   unpack 37 1 116964498969,
   unpack 37 1 31126342091,
   unpack 33 1 1837623603,
   unpack 34 1 947511211,
   unpack 31 1 60236063,
   unpack 32 1 225618221,
   unpack 66 1 11966756880292640584,
   unpack 62 1 3518272148151996897,
   unpack 57 1 27186600659563603,
   unpack 53 1 8983724191550417,
   unpack 51 1 359960917916944,
   unpack 48 1 278470977580592,
   unpack 46 1 12732508271322,
   unpack 43 1 8248048592228,
   unpack 39 1 47200224468,
   unpack 38 1 241394899130,
   unpack 31 1 143838006,
   unpack 35 1 26407542781,
   unpack 30 1 1062564508,
   unpack 33 1 6582039700,
   unpack 28 1 268246551,
   unpack 31 1 1871775131,
   unpack 66 1 17404807673263655362,
   unpack 61 1 2018921217774127834,
   unpack 56 1 4141484279939758,
   unpack 53 1 7930030473403396,
   unpack 51 1 504605205510541,
   unpack 48 1 230243706390972,
   unpack 46 1 16487047738107,
   unpack 42 1 4276085694831,
   unpack 40 1 234265952705,
   unpack 36 1 60168467575,
   unpack 36 1 17080270806,
   unpack 32 1 514385432,
   unpack 33 1 700841180,
   unpack 29 1 39990039,
   unpack 31 1 114920700,
   unpack 29 1 417766748,
   unpack 30 1 183848081,
   unpack 65 1 4857429039755154015,
   unpack 61 1 1829719899366382255,
   unpack 56 1 5392260796313158,
   unpack 53 1 7734892852713103,
   unpack 50 1 141313921702651,
   unpack 48 1 212869770673303,
   unpack 45 1 5633595714408,
   unpack 42 1 3766329276660,
   unpack 38 1 29258913815,
   unpack 37 1 124549279146,
   unpack 33 1 7629348561,
   unpack 34 1 14019669969,
   unpack 31 1 1618301814,
   unpack 32 1 3696412059,
   unpack 26 1 55075892,
   unpack 30 1 1051643304,
   unpack 26 1 11374209,
   unpack 29 1 511937505,
   unpack 66 1 16431918330959006257,
   unpack 61 1 1792193686861622281,
   unpack 56 1 9686123046651925,
   unpack 53 1 7187535970297973,
   unpack 50 1 233019528916980,
   unpack 47 1 116194479620902,
   unpack 45 1 8223976460096,
   unpack 40 1 974322201875,
   unpack 39 1 136102389755,
   unpack 34 1 13167897668,
   unpack 34 1 666358444,
   unpack 31 1 332516911,
   unpack 32 1 14090319,
   unpack 29 1 484081096,
   unpack 31 1 462404796,
   unpack 27 1 118854662,
   unpack 29 1 6927827,
   unpack 26 1 57911486,
   unpack 29 1 99081654,
   unpack 66 1 14379354364935989211,
   unpack 61 1 1820755121769148715,
   unpack 56 1 16221145989771795,
   unpack 52 1 4274404055006726,
   unpack 49 1 94843249121059,
   unpack 47 1 108135218092657,
   unpack 44 1 4309213520016,
   unpack 39 1 453951383880,
   unpack 35 1 2005256479,
   unpack 36 1 55566319044,
   unpack 32 1 3714770816,
   unpack 33 1 8276478024,
   unpack 31 1 468382784,
   unpack 32 1 3572308708,
   unpack 28 1 13289651,
   unpack 30 1 981649699,
   unpack 28 1 21357024,
   unpack 29 1 471402062,
   unpack 28 1 48367310,
   unpack 29 1 445842148,
   unpack 66 1 478777972577293052,
   unpack 61 1 1740165634986192757,
   unpack 56 1 15910379873211900,
   unpack 51 1 1898851024800068,
   unpack 49 1 130552863407548,
   unpack 46 1 59947190624040,
   unpack 43 1 1922006481398,
   unpack 37 1 108561485176,
   unpack 37 1 8760433115,
   unpack 34 1 3826980058,
   unpack 34 1 1092555520,
   unpack 31 1 1924983200,
   unpack 33 1 1678667729,
   unpack 31 1 1916392344,
   unpack 31 1 385549389,
   unpack 29 1 479959433,
   unpack 30 1 190133945,
   unpack 28 1 262783883,
   unpack 29 1 108923143,
   unpack 24 1 13638679,
   unpack 29 1 93505087,
   unpack 67 1 24164220220954513065,
   unpack 60 1 1094728376599994118,
   unpack 55 1 846636583300070,
   unpack 50 1 1036395612364203,
   unpack 48 1 38328792680454,
   unpack 46 1 55785285902336,
   unpack 41 1 431853917657,
   unpack 40 1 1084304495911,
   unpack 33 1 1950400076,
   unpack 35 1 33210455737,
   unpack 32 1 4153319746,
   unpack 33 1 7217976841,
   unpack 32 1 926825332,
   unpack 32 1 3904751561,
   unpack 30 1 18298097,
   unpack 31 1 1655561272,
   unpack 29 1 37434054,
   unpack 29 1 486009034,
   unpack 27 1 4206800,
   unpack 24 1 13114059,
   unpack 29 1 457735122,
   unpack 29 1 133732040,
   unpack 67 1 11181198961083618002,
   unpack 61 1 1824225650038503771,
   unpack 55 1 1339434763552406,
   unpack 51 1 1892866616133530,
   unpack 49 1 135992166733000,
   unpack 46 1 52844247501940,
   unpack 42 1 353355012927,
   unpack 41 1 1943679474663,
   unpack 38 1 54291102084,
   unpack 35 1 27462627918,
   unpack 28 1 3973275,
   unpack 32 1 1072898086,
   unpack 32 1 342386948,
   unpack 32 1 3324997859,
   unpack 31 1 240553906,
   unpack 30 1 920884056,
   unpack 30 1 124920334,
   unpack 29 1 512718687,
   unpack 30 1 265993825,
   unpack 29 1 418211497,
   unpack 29 1 14557622,
   unpack 29 1 453664450,
   unpack 28 1 240215291,
   unpack 67 1 5068122650074841677,
   unpack 62 1 3474490475828121734,
   unpack 56 1 5827337230228721,
   unpack 52 1 4174079111498897,
   unpack 49 1 4465978033646,
   unpack 46 1 69897895812462,
   unpack 44 1 4182099791990,
   unpack 42 1 4206670316107,
   unpack 39 1 60266379217,
   unpack 37 1 134145196125,
   unpack 34 1 12970797872,
   unpack 33 1 1234139673,
   unpack 32 1 3862578746,
   unpack 32 1 3347468660,
   unpack 32 1 825586859,
   unpack 31 1 1680971614,
   unpack 26 1 13459303,
   unpack 29 1 482338248,
   unpack 30 1 52423908,
   unpack 31 1 1614070343,
   unpack 26 1 57308646,
   unpack 30 1 188409468,
   unpack 31 1 46709801,
   unpack 32 1 4190928242,
   unpack 68 1 47606276835372793802,
   unpack 62 1 4417201462100523542,
   unpack 58 1 59778725044912133,
   unpack 54 1 16652888633983903,
   unpack 51 1 284206343770671,
   unpack 48 1 223237390051063,
   unpack 46 1 15334707882960,
   unpack 44 1 14021194912326,
   unpack 41 1 479874582422,
   unpack 39 1 438894968377,
   unpack 37 1 30126044543,
   unpack 34 1 16809223892,
   unpack 33 1 7050181831,
   unpack 32 1 3685436848,
   unpack 34 1 414628178,
   unpack 34 1 16794249760,
   unpack 34 1 2380406617,
   unpack 34 1 13508274104,
   unpack 34 1 2723426031,
   unpack 34 1 15211899047,
   unpack 34 1 1600622348,
   unpack 34 1 13970181173,
   unpack 33 1 828427265,
   unpack 34 1 14601407428,
   unpack 33 1 1480605519,
   unpack 68 1 5014809151765427647,
   unpack 64 1 14604526196718895357,
   unpack 60 1 244082552774940831,
   unpack 57 1 112063605571806041,
   unpack 54 1 4272376107899514,
   unpack 50 1 943046305472010,
   unpack 48 1 65702260806009,
   unpack 46 1 56355644773793,
   unpack 43 1 1897172364153,
   unpack 40 1 901287853731,
   unpack 38 1 18496349850,
   unpack 37 1 130140534376,
   unpack 37 1 32224776872,
   unpack 37 1 108392372242,
   unpack 37 1 18500490145,
   unpack 37 1 125690230097,
   unpack 37 1 17495329733,
   unpack 37 1 113890680364,
   unpack 37 1 22618016650,
   unpack 37 1 122918149973,
   unpack 37 1 9861829746,
   unpack 37 1 116967032304,
   unpack 36 1 7007414209,
   unpack 36 1 56585732102,
   unpack 38 1 19202860357,
   unpack 40 1 962598969912,
   unpack 71 1 171199859868946814919,
   unpack 66 1 61009368289892501944,
   unpack 62 1 805821093756493642,
   unpack 59 1 493943996746631397,
   unpack 56 1 6697957390029745,
   unpack 53 1 7204804360290449,
   unpack 50 1 232564770684261,
   unpack 48 1 257894813869504,
   unpack 46 1 11064662035277,
   unpack 43 1 7903837714982,
   unpack 42 1 418618462024,
   unpack 42 1 3835050875115,
   unpack 42 1 762678765838,
   unpack 42 1 3381155452415,
   unpack 41 1 131475765674,
   unpack 41 1 2003805441527,
   unpack 41 1 185069551251,
   unpack 41 1 1974016491884,
   unpack 41 1 265824573927,
   unpack 41 1 1865666014689,
   unpack 41 1 452648266064,
   unpack 41 1 1656281162110,
   unpack 40 1 23318602000,
   unpack 41 1 1797408470289,
   unpack 41 1 115882467345,
   unpack 41 1 2043483761488,
   unpack 42 1 743913831657]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 47 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 47 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 47 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 47 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 47 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 47 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 47 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 47 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 47 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 47 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 47 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 47 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 47 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 47 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 47 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 47 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 47 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 47 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 47 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 47 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 47 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 47 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 47 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 47 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 47 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 47 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 47 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 47 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 47 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s47

namespace FermionOffset.Pt27s48

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 111 1 2298074214633706907132624082305024

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 106 1 18505488907583149163394536357602,
   unpack 100 1 206603133576427261495001937163,
   unpack 95 1 29904556994208532210384370727,
   unpack 97 1 18257167253739594998655206390,
   unpack 89 1 60561690023723810677217672,
   unpack 86 1 10897606802852619540712053,
   unpack 91 1 523304564536191044837136457,
   unpack 87 1 124253585053255674246862217,
   unpack 82 1 176244308422789606451834,
   unpack 78 1 249070655870775296190644,
   unpack 89 1 30928817821019870369959611,
   unpack 84 1 16815095121673654815681189,
   unpack 79 1 132118396520428227547,
   unpack 75 1 29518529548516932207439,
   unpack 70 1 2700222643337210200,
   unpack 87 1 10834469862130977417342944,
   unpack 82 1 3953717058700569841693667,
   unpack 74 1 4546522616014468233120,
   unpack 73 1 9347283286570909477596,
   unpack 70 1 982422922966640945793,
   unpack 67 1 119946363420244668956,
   unpack 85 1 5797587267951714624241665,
   unpack 77 1 120329643116015287536650,
   unpack 74 1 1684600297373955614773,
   unpack 69 1 140261862550536522275,
   unpack 65 1 57751018065094024,
   unpack 61 1 2085538664041502079,
   unpack 61 1 185279391657549077,
   unpack 82 1 244026208887226716613675,
   unpack 76 1 75086466869802351619357,
   unpack 71 1 1916290364598087189384,
   unpack 68 1 256193311458244210545,
   unpack 64 1 18221909582628261247,
   unpack 62 1 3605095888922087969,
   unpack 55 1 30369557538058247,
   unpack 57 1 121504854352206442,
   unpack 81 1 511058008819092395406864,
   unpack 69 1 107424683122231076352,
   unpack 69 1 136605827174734957696,
   unpack 64 1 3850823732376554372,
   unpack 61 1 82259438691818345,
   unpack 59 1 116526908005425035,
   unpack 58 1 68739305750586224,
   unpack 54 1 3397114921259838,
   unpack 53 1 1408520539299601,
   unpack 78 1 46849948908796301295395,
   unpack 70 1 1144205945140120973983,
   unpack 66 1 58788232058434264699,
   unpack 64 1 13857907512298957851,
   unpack 60 1 1084389420059709345,
   unpack 58 1 229310014977839907,
   unpack 52 1 3405394585755090,
   unpack 52 1 4207324927238771,
   unpack 49 1 63101021887209,
   unpack 47 1 115991083408976,
   unpack 76 1 17373523223578887452500,
   unpack 69 1 138840866457794430965,
   unpack 65 1 5890389035905420462,
   unpack 59 1 11662691963130173,
   unpack 57 1 18530305172647963,
   unpack 54 1 14338796151950542,
   unpack 53 1 1665970150837355,
   unpack 50 1 924330914609548,
   unpack 48 1 52585867168855,
   unpack 43 1 7992870285910,
   unpack 42 1 763829201640,
   unpack 73 1 1407604145930526952214,
   unpack 67 1 129747273407671476014,
   unpack 63 1 2142429565500497303,
   unpack 59 1 440133559024063260,
   unpack 54 1 17344853973469085,
   unpack 54 1 15793598420002520,
   unpack 51 1 402876516945370,
   unpack 49 1 463587241274846,
   unpack 46 1 4228541431060,
   unpack 42 1 3696205065422,
   unpack 41 1 444268989483,
   unpack 40 1 999047043973,
   unpack 71 1 127087124772703183554,
   unpack 66 1 69493657472662090137,
   unpack 62 1 292022330860175607,
   unpack 56 1 54403336251370437,
   unpack 55 1 5715445624351665,
   unpack 53 1 7115959137052617,
   unpack 50 1 143031471920612,
   unpack 48 1 238976073598951,
   unpack 45 1 4783954252949,
   unpack 41 1 1955233289131,
   unpack 42 1 1035223688881,
   unpack 38 1 19262857036,
   unpack 38 1 11937098269,
   unpack 69 1 13051425644782097452,
   unpack 66 1 58228078139722293312,
   unpack 61 1 256212555723364657,
   unpack 57 1 115864485810766090,
   unpack 55 1 7505120532897637,
   unpack 52 1 3748883122112215,
   unpack 50 1 234983262937148,
   unpack 47 1 126849372716643,
   unpack 44 1 3280388743445,
   unpack 43 1 7016871301243,
   unpack 39 1 97413640202,
   unpack 39 1 417881397790,
   unpack 34 1 13805075441,
   unpack 37 1 103306933821,
   unpack 71 1 310657182417763621868,
   unpack 65 1 31629079839504986479,
   unpack 61 1 221070244437352147,
   unpack 56 1 65727422892057226,
   unpack 54 1 283088109014949,
   unpack 52 1 3410908176158399,
   unpack 49 1 910097129704,
   unpack 46 1 66919653569683,
   unpack 44 1 2016587929235,
   unpack 41 1 2043099976908,
   unpack 40 1 99770036890,
   unpack 37 1 24068303518,
   unpack 38 1 65717679632,
   unpack 35 1 4184012158,
   unpack 35 1 2899293896,
   unpack 69 1 28553403742383077592,
   unpack 65 1 30369303419275365572,
   unpack 60 1 160022498152304623,
   unpack 56 1 68696551209270809,
   unpack 54 1 2388163045352862,
   unpack 51 1 2191619847801191,
   unpack 49 1 103550585533297,
   unpack 46 1 67814120453671,
   unpack 43 1 1912474609179,
   unpack 42 1 3554184987046,
   unpack 34 1 426237885,
   unpack 38 1 225220860976,
   unpack 35 1 28983577788,
   unpack 35 1 33372162090,
   unpack 33 1 7105152333,
   unpack 34 1 15462498592,
   unpack 69 1 104094595484675781653,
   unpack 65 1 28127350595609261081,
   unpack 59 1 64346032993055709,
   unpack 56 1 65251452900515895,
   unpack 54 1 3746415930802299,
   unpack 51 1 1837292209143866,
   unpack 49 1 125957702119930,
   unpack 45 1 32923857236769,
   unpack 43 1 465998989630,
   unpack 39 1 530757235978,
   unpack 39 1 51526622111,
   unpack 37 1 28300130080,
   unpack 37 1 33813837092,
   unpack 35 1 7646251880,
   unpack 34 1 190696052,
   unpack 29 1 35015550,
   unpack 33 1 415347313,
   unpack 69 1 114384903949516479089,
   unpack 64 1 16797640219830272873,
   unpack 59 1 53860503140220013,
   unpack 56 1 64655041654622708,
   unpack 53 1 1377542061300148,
   unpack 51 1 1740545502994300,
   unpack 48 1 38789973090283,
   unpack 45 1 29055167703117,
   unpack 42 1 314085157406,
   unpack 41 1 1693944185246,
   unpack 35 1 28175556600,
   unpack 37 1 122498730360,
   unpack 35 1 28563980176,
   unpack 35 1 29501234534,
   unpack 29 1 532710358,
   unpack 34 1 13570743823,
   unpack 30 1 118176749,
   unpack 33 1 6971436049,
   unpack 70 1 224830461594231019683,
   unpack 64 1 15565872953475625811,
   unpack 59 1 14386937524451890,
   unpack 55 1 34959463558633559,
   unpack 53 1 1839006279459680,
   unpack 50 1 989028436748203,
   unpack 48 1 64229800204931,
   unpack 44 1 14161611348085,
   unpack 42 1 173319982738,
   unpack 38 1 254841547912,
   unpack 38 1 10068484304,
   unpack 36 1 13131231112,
   unpack 36 1 10239943861,
   unpack 33 1 1100508056,
   unpack 34 1 1646524024,
   unpack 31 1 2007275484,
   unpack 33 1 1428749610,
   unpack 30 1 871920515,
   unpack 32 1 184579665,
   unpack 69 1 69586717166021690533,
   unpack 64 1 15447526882579446588,
   unpack 59 1 118805809520441789,
   unpack 55 1 32194651912469705,
   unpack 52 1 439640157544443,
   unpack 50 1 909203419288021,
   unpack 47 1 28415606366112,
   unpack 44 1 13856707830450,
   unpack 40 1 118001005687,
   unpack 40 1 975079537629,
   unpack 36 1 66115342161,
   unpack 37 1 117142903242,
   unpack 33 1 8110893866,
   unpack 35 1 29442903808,
   unpack 30 1 47862534,
   unpack 33 1 7896914482,
   unpack 29 1 8493766,
   unpack 32 1 3861810028,
   unpack 30 1 183416467,
   unpack 32 1 3563905860,
   unpack 70 1 246336189856252939574,
   unpack 64 1 14757211424350047847,
   unpack 58 1 68902421049198875,
   unpack 55 1 27834359677070937,
   unpack 52 1 746124010767993,
   unpack 49 1 502935192703965,
   unpack 46 1 4052532254795,
   unpack 40 1 865298644417,
   unpack 42 1 865437942740,
   unpack 38 1 62719443224,
   unpack 38 1 50056870942,
   unpack 35 1 4920852731,
   unpack 36 1 15365395805,
   unpack 32 1 3390249415,
   unpack 34 1 2244801955,
   unpack 32 1 3639369546,
   unpack 33 1 1829521811,
   unpack 31 1 1619567259,
   unpack 32 1 113269684,
   unpack 30 1 903538855,
   unpack 32 1 548791271,
   unpack 70 1 182946289860930000912,
   unpack 63 1 8522659894667916779,
   unpack 57 1 11022921808311731,
   unpack 54 1 13819314428615741,
   unpack 51 1 39081397609085,
   unpack 49 1 460302290246816,
   unpack 45 1 8682209672156,
   unpack 43 1 8396138571416,
   unpack 40 1 243438076443,
   unpack 38 1 243371526798,
   unpack 36 1 54938283051,
   unpack 36 1 55758020090,
   unpack 34 1 12989366334,
   unpack 35 1 27239913778,
   unpack 28 1 4613779,
   unpack 33 1 8011879960,
   unpack 30 1 229083500,
   unpack 32 1 3727273501,
   unpack 27 1 25499412,
   unpack 31 1 1856977136,
   unpack 30 1 814482494,
   unpack 29 1 433310953,
   unpack 70 1 68339924766624499921,
   unpack 63 1 7538659666488637487,
   unpack 58 1 51622524656930554,
   unpack 52 1 4300776101146283,
   unpack 52 1 732815321003443,
   unpack 48 1 248191249985784,
   unpack 45 1 1144973581029,
   unpack 44 1 14304535351588,
   unpack 41 1 294615425368,
   unpack 37 1 112523998371,
   unpack 36 1 29489548,
   unpack 36 1 12142596866,
   unpack 35 1 8215442586,
   unpack 31 1 1655373877,
   unpack 34 1 2897010972,
   unpack 32 1 3823967601,
   unpack 32 1 1061862787,
   unpack 31 1 1615539012,
   unpack 32 1 205997623,
   unpack 31 1 2067367837,
   unpack 31 1 136444907,
   unpack 26 1 11047685,
   unpack 30 1 63868179,
   unpack 69 1 55482044567613671025,
   unpack 64 1 14565360706320073257,
   unpack 58 1 23228442407856428,
   unpack 55 1 29500842045749878,
   unpack 52 1 311299462252764,
   unpack 49 1 487246537353734,
   unpack 47 1 33959333987143,
   unpack 45 1 29215943488361,
   unpack 41 1 22351827831,
   unpack 40 1 1079793925832,
   unpack 36 1 63584620552,
   unpack 34 1 17168404486,
   unpack 35 1 29470194829,
   unpack 35 1 30934117386,
   unpack 35 1 4295848547,
   unpack 35 1 28060890567,
   unpack 34 1 2229139008,
   unpack 35 1 25848779243,
   unpack 34 1 105467082,
   unpack 35 1 26411164709,
   unpack 34 1 1051740695,
   unpack 34 1 15909346581,
   unpack 34 1 500943558,
   unpack 35 1 30833362936,
   unpack 70 1 292741086455736367125,
   unpack 65 1 28793368187751625789,
   unpack 60 1 231288915521304496,
   unpack 56 1 72015713943821676,
   unpack 54 1 3754044416008510,
   unpack 50 1 1079384988133568,
   unpack 48 1 27051780912174,
   unpack 46 1 62211451837006,
   unpack 43 1 1065999249808,
   unpack 41 1 1659632955858,
   unpack 40 1 266588383031,
   unpack 37 1 129660396037,
   unpack 35 1 5960477577,
   unpack 37 1 117119460799,
   unpack 38 1 63049642823,
   unpack 38 1 210990964238,
   unpack 37 1 7465945095,
   unpack 37 1 123438201930,
   unpack 37 1 5833444488,
   unpack 37 1 132761001317,
   unpack 37 1 4052308454,
   unpack 37 1 128266525524,
   unpack 37 1 28973856552,
   unpack 37 1 124546312531,
   unpack 38 1 38780109453,
   unpack 70 1 148957438125309644951,
   unpack 66 1 60498722964788988785,
   unpack 62 1 735338156734371190,
   unpack 59 1 501087063820153395,
   unpack 56 1 3573456848130926,
   unpack 53 1 7344965021516330,
   unpack 50 1 157823063254495,
   unpack 48 1 256159841437275,
   unpack 44 1 186320617821,
   unpack 41 1 538318825328,
   unpack 41 1 510860895161,
   unpack 40 1 988267917561,
   unpack 40 1 238501823144,
   unpack 40 1 866897382947,
   unpack 39 1 29119789714,
   unpack 39 1 534158659755,
   unpack 39 1 3703832090,
   unpack 39 1 541379577236,
   unpack 39 1 10303579105,
   unpack 39 1 544647976422,
   unpack 40 1 257219221660,
   unpack 40 1 835138738544,
   unpack 39 1 68996746322,
   unpack 38 1 272312514119,
   unpack 40 1 166663429445,
   unpack 42 1 3802543517242,
   unpack 74 1 305059362672453319081,
   unpack 69 1 465826074286341888472,
   unpack 65 1 8214125505916655765,
   unpack 62 1 3790001231624058592,
   unpack 59 1 63103115903919352,
   unpack 56 1 58488774620113904,
   unpack 53 1 2203318906046149,
   unpack 50 1 984878041789549,
   unpack 48 1 23270054591729,
   unpack 45 1 33919742893947,
   unpack 45 1 7886523438230,
   unpack 45 1 28536747436669,
   unpack 44 1 262716048134,
   unpack 44 1 15493975181491,
   unpack 44 1 2897936661407,
   unpack 44 1 14649737960691,
   unpack 44 1 2975145913049,
   unpack 44 1 14375668218628,
   unpack 44 1 3485855566626,
   unpack 44 1 13860121129743,
   unpack 44 1 4111740075653,
   unpack 43 1 8644391420216,
   unpack 43 1 681348912093,
   unpack 43 1 8618576936352,
   unpack 44 1 2934949253690,
   unpack 44 1 15310758843941,
   unpack 44 1 1892802013276]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 48 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 48 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 48 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 48 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 48 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 48 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 48 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 48 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 48 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 48 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 48 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 48 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 48 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 48 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 48 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 48 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 48 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 48 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 48 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 48 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 48 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 48 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 48 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 48 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 48 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 48 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 48 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 48 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 48 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s48

namespace FermionOffset.Pt27s49

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 108 1 262259276829213363391578010288128

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 102 1 251865942564258170677948103808,
   unpack 96 1 2972321783890178487068437919,
   unpack 91 1 2193387122679442523215852935,
   unpack 94 1 3885336091252558158600315547,
   unpack 85 1 4281577485133466513840790,
   unpack 82 1 188710852879231140583994,
   unpack 88 1 44918676959694154472787233,
   unpack 83 1 9409664570173815559223271,
   unpack 78 1 50934400432535508086736,
   unpack 75 1 29007351937330082389356,
   unpack 86 1 12208910898214113564187694,
   unpack 81 1 1879423083657693730572034,
   unpack 75 1 1817141606462046970762,
   unpack 72 1 3832114038656724585912,
   unpack 64 1 33742038837875875,
   unpack 84 1 3542089585647735578946191,
   unpack 78 1 292354761195004692466240,
   unpack 66 1 68436465701933178960,
   unpack 70 1 1049749256609522690018,
   unpack 66 1 67247242856270567227,
   unpack 63 1 7238580519731931301,
   unpack 82 1 1115865959316165256075968,
   unpack 74 1 15891076910288123092422,
   unpack 71 1 283845031650930180663,
   unpack 63 1 7172000210988443574,
   unpack 61 1 237920807082096484,
   unpack 59 1 57317341058702441,
   unpack 58 1 28730847302086703,
   unpack 79 1 97007300898872888338494,
   unpack 73 1 8396719756585202154651,
   unpack 66 1 8526340527219039495,
   unpack 65 1 28721114867055912385,
   unpack 61 1 2096787505796558842,
   unpack 58 1 243730235906906521,
   unpack 54 1 2560732700077659,
   unpack 53 1 8613075839000460,
   unpack 77 1 17306457662764983007533,
   unpack 66 1 64136211248198773262,
   unpack 66 1 17389133849548429759,
   unpack 59 1 4379330154580703,
   unpack 58 1 68533235895089060,
   unpack 55 1 8695260691254664,
   unpack 54 1 1376696475658847,
   unpack 49 1 9538143200891,
   unpack 49 1 25589042151992,
   unpack 74 1 424588738461867651764,
   unpack 68 1 223487667801308725289,
   unpack 63 1 2156452892429799621,
   unpack 60 1 915558845798418001,
   unpack 57 1 120987181258813307,
   unpack 54 1 17048443994174908,
   unpack 49 1 36859328649408,
   unpack 48 1 270131768551468,
   unpack 46 1 12278810928918,
   unpack 40 1 183074927899,
   unpack 72 1 108662675373398463946,
   unpack 66 1 16401117262205810879,
   unpack 62 1 881148311585449024,
   unpack 57 1 18244443174476767,
   unpack 54 1 3693119062436973,
   unpack 51 1 1708582592645043,
   unpack 49 1 112854735751347,
   unpack 46 1 62293040202052,
   unpack 43 1 954089151413,
   unpack 39 1 61740006774,
   unpack 39 1 108394126078,
   unpack 70 1 144336030357194214442,
   unpack 63 1 8846298328343744071,
   unpack 56 1 68120631689489610,
   unpack 56 1 60883615096502648,
   unpack 52 1 4487418788813078,
   unpack 51 1 1731205447204623,
   unpack 45 1 1949736159947,
   unpack 45 1 29328010080684,
   unpack 42 1 1003675505356,
   unpack 36 1 58683481061,
   unpack 37 1 12800832566,
   unpack 37 1 109897999238,
   unpack 68 1 58723930989882093663,
   unpack 62 1 3986975972048151476,
   unpack 58 1 31258266626697864,
   unpack 51 1 1827153324696200,
   unpack 51 1 249279789817338,
   unpack 48 1 269181118785972,
   unpack 46 1 13435737079490,
   unpack 44 1 14015030247027,
   unpack 41 1 286288757472,
   unpack 38 1 259043266992,
   unpack 38 1 37693299064,
   unpack 34 1 14355367313,
   unpack 35 1 8343759119,
   unpack 67 1 4459495465841041428,
   unpack 62 1 3485826248360844359,
   unpack 57 1 12954506659583930,
   unpack 54 1 13815064698202458,
   unpack 51 1 461444429879536,
   unpack 48 1 235356651972000,
   unpack 45 1 1028742431791,
   unpack 44 1 13757553701194,
   unpack 41 1 491134400138,
   unpack 39 1 524401094036,
   unpack 37 1 27508699973,
   unpack 35 1 32849201418,
   unpack 32 1 3748894849,
   unpack 34 1 12975982346,
   unpack 68 1 56231744102376707853,
   unpack 61 1 2202121679240055892,
   unpack 58 1 65099198608061379,
   unpack 52 1 4243909240064423,
   unpack 51 1 490572452219910,
   unpack 47 1 128908716775076,
   unpack 46 1 14656927022488,
   unpack 43 1 6814449405538,
   unpack 41 1 151359871061,
   unpack 38 1 216589945828,
   unpack 37 1 3292042388,
   unpack 33 1 1230205305,
   unpack 34 1 2862060384,
   unpack 30 1 165867974,
   unpack 32 1 979036604,
   unpack 66 1 11801791605984281962,
   unpack 61 1 2024931713892169666,
   unpack 56 1 7915340330292551,
   unpack 53 1 8481725690338206,
   unpack 50 1 212294507463484,
   unpack 48 1 214158151363008,
   unpack 45 1 6924262536796,
   unpack 43 1 7642129154588,
   unpack 40 1 128509358601,
   unpack 38 1 272311167045,
   unpack 35 1 460437839,
   unpack 34 1 15226117226,
   unpack 31 1 1944794230,
   unpack 32 1 3817669142,
   unpack 31 1 1631629813,
   unpack 31 1 1640965004,
   unpack 66 1 7289910982382553541,
   unpack 61 1 1784932011176953721,
   unpack 56 1 16196764925681923,
   unpack 53 1 6918501293434909,
   unpack 50 1 180434190398496,
   unpack 47 1 105796924172779,
   unpack 45 1 4122025113009,
   unpack 42 1 3463867908297,
   unpack 40 1 3625072748,
   unpack 36 1 67420082644,
   unpack 36 1 7013788148,
   unpack 33 1 1668431225,
   unpack 33 1 1976499048,
   unpack 31 1 60013577,
   unpack 31 1 470993812,
   unpack 29 1 87300932,
   unpack 30 1 183266176,
   unpack 66 1 17636798825619774431,
   unpack 60 1 1141205665994528033,
   unpack 56 1 11503947112367768,
   unpack 52 1 4389605975047225,
   unpack 49 1 134759448018113,
   unpack 47 1 122611010412685,
   unpack 44 1 2245687474884,
   unpack 42 1 3897475224079,
   unpack 39 1 12171254474,
   unpack 37 1 134686978451,
   unpack 33 1 1882771367,
   unpack 34 1 13446588258,
   unpack 32 1 3513131078,
   unpack 32 1 3263410010,
   unpack 29 1 519580215,
   unpack 30 1 956881027,
   unpack 24 1 3964667,
   unpack 29 1 444131545,
   unpack 67 1 35246443257308216126,
   unpack 60 1 1097520553612403048,
   unpack 56 1 10938937853137766,
   unpack 51 1 2249895118122305,
   unpack 49 1 100972903615380,
   unpack 46 1 64948931638197,
   unpack 44 1 1542213306612,
   unpack 41 1 1907525869877,
   unpack 40 1 220844733022,
   unpack 32 1 818951095,
   unpack 36 1 13317394207,
   unpack 33 1 1872272459,
   unpack 32 1 425017144,
   unpack 30 1 189922976,
   unpack 31 1 478695026,
   unpack 27 1 106905594,
   unpack 30 1 260107063,
   unpack 25 1 29113708,
   unpack 28 1 30907540,
   unpack 66 1 17462426429648191765,
   unpack 60 1 1038070985840271007,
   unpack 55 1 3486866993473550,
   unpack 51 1 2065256155604150,
   unpack 48 1 21379118445242,
   unpack 46 1 67918908552552,
   unpack 43 1 692575989363,
   unpack 42 1 3458854174199,
   unpack 38 1 51498443330,
   unpack 37 1 121134075568,
   unpack 32 1 93109794,
   unpack 33 1 7796871260,
   unpack 30 1 983500004,
   unpack 31 1 2028237301,
   unpack 27 1 131556594,
   unpack 30 1 835701521,
   unpack 26 1 64324850,
   unpack 27 1 110808618,
   unpack 25 1 28350831,
   unpack 26 1 51485514,
   unpack 66 1 5452923398940238276,
   unpack 60 1 920936894546951063,
   unpack 54 1 3026362225992653,
   unpack 51 1 1879716443614595,
   unpack 48 1 12548665153207,
   unpack 45 1 33427184957098,
   unpack 44 1 3807151711151,
   unpack 40 1 957338093493,
   unpack 39 1 79033347038,
   unpack 34 1 3890423796,
   unpack 35 1 7362707570,
   unpack 33 1 1659950702,
   unpack 32 1 933386405,
   unpack 29 1 91358254,
   unpack 31 1 509752422,
   unpack 27 1 125462517,
   unpack 29 1 114608512,
   unpack 26 1 58508513,
   unpack 28 1 1117397,
   unpack 28 1 266863859,
   unpack 28 1 3023237,
   unpack 66 1 15573844776054704586,
   unpack 59 1 516662179962070476,
   unpack 53 1 79634250211226,
   unpack 51 1 1784139329422208,
   unpack 47 1 20444356078941,
   unpack 46 1 53621263824246,
   unpack 42 1 285211320510,
   unpack 41 1 1694140260519,
   unpack 36 1 6865438652,
   unpack 36 1 51768179377,
   unpack 34 1 14484061995,
   unpack 33 1 7138726956,
   unpack 31 1 1930572488,
   unpack 31 1 1695238660,
   unpack 26 1 4475887,
   unpack 30 1 827830814,
   unpack 28 1 43183285,
   unpack 29 1 432415480,
   unpack 28 1 54121464,
   unpack 29 1 408982208,
   unpack 28 1 3598286,
   unpack 29 1 418554842,
   unpack 67 1 30894534136420659714,
   unpack 59 1 508421713308137603,
   unpack 54 1 368631702294000,
   unpack 49 1 489946298280688,
   unpack 48 1 46737660215805,
   unpack 45 1 28601816975366,
   unpack 43 1 1769711500249,
   unpack 39 1 536607718131,
   unpack 38 1 7625518909,
   unpack 36 1 16935185874,
   unpack 35 1 7830732347,
   unpack 32 1 424658285,
   unpack 30 1 126661527,
   unpack 29 1 17753849,
   unpack 31 1 286802359,
   unpack 29 1 526460281,
   unpack 29 1 21190575,
   unpack 27 1 124008711,
   unpack 30 1 179075435,
   unpack 29 1 530240977,
   unpack 29 1 125047862,
   unpack 27 1 132181044,
   unpack 30 1 142507640,
   unpack 65 1 3167660792045800508,
   unpack 60 1 1010904428512336747,
   unpack 55 1 5077281709089156,
   unpack 50 1 953717054680226,
   unpack 49 1 126119711109243,
   unpack 46 1 53939168057391,
   unpack 43 1 2052161269819,
   unpack 41 1 1830905727389,
   unpack 37 1 10123781359,
   unpack 36 1 68557084193,
   unpack 34 1 4119474884,
   unpack 32 1 3319830533,
   unpack 31 1 2089318938,
   unpack 32 1 3595941376,
   unpack 32 1 514216486,
   unpack 31 1 2135541996,
   unpack 31 1 91584898,
   unpack 32 1 3312481720,
   unpack 31 1 21851687,
   unpack 31 1 2038197452,
   unpack 31 1 53672925,
   unpack 32 1 3384229834,
   unpack 31 1 355271758,
   unpack 32 1 3242265868,
   unpack 66 1 17978713640792803220,
   unpack 61 1 1949683783684236772,
   unpack 56 1 4007780214698540,
   unpack 52 1 3917498263032000,
   unpack 50 1 222997253096582,
   unpack 47 1 117206514084796,
   unpack 44 1 3053207631435,
   unpack 42 1 3756403507517,
   unpack 40 1 175606564189,
   unpack 37 1 129375569229,
   unpack 36 1 16111944936,
   unpack 32 1 482759042,
   unpack 33 1 766799424,
   unpack 34 1 13975496142,
   unpack 34 1 2906499257,
   unpack 34 1 13535649440,
   unpack 33 1 320778177,
   unpack 33 1 7805060285,
   unpack 33 1 1038609082,
   unpack 33 1 7700321184,
   unpack 33 1 1320306327,
   unpack 32 1 3927655834,
   unpack 30 1 71434253,
   unpack 32 1 3631667860,
   unpack 34 1 2008060726,
   unpack 67 1 24387244804423181324,
   unpack 63 1 6952075842292391858,
   unpack 58 1 18380122542856776,
   unpack 55 1 28073171267439633,
   unpack 52 1 543186407785413,
   unpack 49 1 504427296370490,
   unpack 46 1 13723615121092,
   unpack 43 1 8014081693898,
   unpack 41 1 203975480364,
   unpack 39 1 502058085633,
   unpack 37 1 15767776151,
   unpack 37 1 105153984757,
   unpack 36 1 15484881754,
   unpack 34 1 13499767625,
   unpack 32 1 3411400222,
   unpack 33 1 1301342009,
   unpack 31 1 1891315782,
   unpack 32 1 3881858696,
   unpack 32 1 980437771,
   unpack 32 1 3336288827,
   unpack 30 1 1025157662,
   unpack 29 1 112216596,
   unpack 32 1 576909268,
   unpack 30 1 239336204,
   unpack 35 1 7763027851,
   unpack 36 1 63172474373,
   unpack 71 1 536343972325946659413,
   unpack 65 1 34448860673382583577,
   unpack 61 1 544907231192281804,
   unpack 57 1 143225701748568461,
   unpack 55 1 4879056391225347,
   unpack 52 1 3758183115538064,
   unpack 49 1 91543760835551,
   unpack 46 1 54254160615439,
   unpack 44 1 1291432637864,
   unpack 43 1 7237325338542,
   unpack 41 1 59764781424,
   unpack 41 1 1667699695499,
   unpack 40 1 200491680909,
   unpack 40 1 854061328652,
   unpack 40 1 206823606217,
   unpack 40 1 909552354618,
   unpack 40 1 189349822259,
   unpack 40 1 898663526067,
   unpack 40 1 202905404975,
   unpack 40 1 896029465782,
   unpack 40 1 186622974429,
   unpack 40 1 906439228647,
   unpack 40 1 248607902735,
   unpack 40 1 866880929893,
   unpack 40 1 122198186277,
   unpack 41 1 1877744393659,
   unpack 42 1 366931800520]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 49 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 49 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 49 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 49 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 49 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 49 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 49 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 49 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 49 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 49 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 49 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 49 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 49 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 49 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 49 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 49 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 49 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 49 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 49 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 49 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 49 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 49 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 49 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 49 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 49 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 49 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 49 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 49 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 49 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s49

namespace FermionOffset.Pt27s50

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 108 1 262259276829213363391578010288128

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 102 1 238496922561016995645842867486,
   unpack 97 1 35672304540326145657870912050,
   unpack 91 1 2475347830827617708553981618,
   unpack 94 1 4650789875416369344258173509,
   unpack 84 1 2106787994374030239097658,
   unpack 82 1 661458102023452690483157,
   unpack 88 1 68063871550545003957536339,
   unpack 83 1 8060838760086031383133964,
   unpack 78 1 72607133624843408862522,
   unpack 75 1 28684798041791178926662,
   unpack 86 1 14932601251320099512081022,
   unpack 80 1 965827585478405990888620,
   unpack 76 1 11615303811672763043802,
   unpack 72 1 3629477010700910232065,
   unpack 66 1 2331146520734845471,
   unpack 84 1 3870743202212166091894262,
   unpack 78 1 288653214682910524736976,
   unpack 70 1 55327067182116666048,
   unpack 70 1 995670836393825034722,
   unpack 66 1 57236975057074293224,
   unpack 62 1 4038844623870338142,
   unpack 82 1 919960686836537666023216,
   unpack 73 1 8610537720722337294632,
   unpack 71 1 145181398139402608634,
   unpack 64 1 18331066146838208782,
   unpack 62 1 907758073580994038,
   unpack 60 1 258226701629680703,
   unpack 58 1 26149619055068343,
   unpack 79 1 94742172313518464674618,
   unpack 73 1 7911759544661765358036,
   unpack 67 1 24332647140563418030,
   unpack 64 1 17389593069028506404,
   unpack 61 1 1840228798387689680,
   unpack 58 1 219679866564573452,
   unpack 54 1 1409007774266928,
   unpack 53 1 8343641436726255,
   unpack 77 1 15567802769915302881533,
   unpack 67 1 136191141975281448931,
   unpack 65 1 450182989596778466,
   unpack 59 1 21254134457496944,
   unpack 58 1 56532414743944419,
   unpack 55 1 7182110504368294,
   unpack 54 1 1340351644120541,
   unpack 50 1 274844334661015,
   unpack 49 1 38786008455772,
   unpack 74 1 777158398057806923490,
   unpack 67 1 116704365762089196749,
   unpack 62 1 897317819592708975,
   unpack 60 1 869201217583976704,
   unpack 56 1 71284945964426363,
   unpack 54 1 15744536913155540,
   unpack 49 1 3221113944034,
   unpack 48 1 262527489836856,
   unpack 46 1 17551299745779,
   unpack 38 1 18116893383,
   unpack 72 1 488430720645581995983,
   unpack 65 1 6121983707037242008,
   unpack 62 1 1152680763225006875,
   unpack 57 1 31640322115162799,
   unpack 54 1 4397552853805301,
   unpack 50 1 1105754703182732,
   unpack 49 1 123137947318771,
   unpack 46 1 57687977571947,
   unpack 43 1 858272797089,
   unpack 39 1 69356894098,
   unpack 39 1 46103365763,
   unpack 69 1 41387316830530222454,
   unpack 64 1 14521765758836980348,
   unpack 55 1 30835587084817116,
   unpack 55 1 35538147289104661,
   unpack 52 1 3423420366738556,
   unpack 50 1 962190985428451,
   unpack 46 1 14976153371537,
   unpack 45 1 27287523388715,
   unpack 41 1 224852417243,
   unpack 39 1 459241132781,
   unpack 36 1 10135058682,
   unpack 37 1 107394193915,
   unpack 68 1 54215602765638047842,
   unpack 63 1 7183020765313069367,
   unpack 58 1 45615201089760238,
   unpack 52 1 3894499612432250,
   unpack 51 1 478445919702743,
   unpack 48 1 211192988138698,
   unpack 46 1 13693090281448,
   unpack 43 1 7565773395408,
   unpack 41 1 97717551133,
   unpack 38 1 213147047689,
   unpack 38 1 52115065085,
   unpack 31 1 2076998376,
   unpack 35 1 8540115330,
   unpack 67 1 29585541218749825450,
   unpack 62 1 4124982012453206005,
   unpack 57 1 32264798708068051,
   unpack 53 1 8528174819215272,
   unpack 50 1 87254271019000,
   unpack 47 1 130707153691114,
   unpack 45 1 5904754216903,
   unpack 44 1 13218939141547,
   unpack 40 1 70084177644,
   unpack 39 1 521750411054,
   unpack 36 1 13120030583,
   unpack 35 1 32987984328,
   unpack 33 1 6604814600,
   unpack 33 1 7723710723,
   unpack 67 1 34865067695956841930,
   unpack 62 1 3678356093906513082,
   unpack 56 1 5144445243247496,
   unpack 53 1 7625413308773759,
   unpack 50 1 112166405535025,
   unpack 46 1 67582934312736,
   unpack 45 1 181173922862,
   unpack 42 1 4366118458643,
   unpack 41 1 293945167397,
   unpack 38 1 215550175013,
   unpack 37 1 21421732241,
   unpack 33 1 509060776,
   unpack 34 1 3979440519,
   unpack 29 1 1553405,
   unpack 31 1 81953176,
   unpack 66 1 12278044442100527238,
   unpack 61 1 2008458328532581524,
   unpack 56 1 12897944725894521,
   unpack 53 1 7523484175832516,
   unpack 49 1 75595912794747,
   unpack 47 1 130245312732657,
   unpack 45 1 8445387976745,
   unpack 43 1 7181476654521,
   unpack 40 1 180640474571,
   unpack 38 1 251758092833,
   unpack 34 1 2704361150,
   unpack 34 1 14174241191,
   unpack 31 1 2060343320,
   unpack 32 1 3440598572,
   unpack 30 1 893242467,
   unpack 30 1 1030874914,
   unpack 66 1 7003134506127190169,
   unpack 60 1 1139440420933040133,
   unpack 56 1 9405063080639455,
   unpack 52 1 3714076795142520,
   unpack 49 1 10921763053127,
   unpack 46 1 66305201261261,
   unpack 45 1 6142930363861,
   unpack 42 1 3460339820851,
   unpack 40 1 80972460519,
   unpack 36 1 58145097289,
   unpack 36 1 15777585578,
   unpack 33 1 1694609215,
   unpack 32 1 306765660,
   unpack 31 1 485610918,
   unpack 30 1 15259749,
   unpack 28 1 31378522,
   unpack 30 1 267359297,
   unpack 65 1 379925152933331227,
   unpack 60 1 1121857700272539169,
   unpack 56 1 17677823679810228,
   unpack 52 1 3841397545715807,
   unpack 48 1 46431196297954,
   unpack 47 1 112699152112923,
   unpack 44 1 3228338352084,
   unpack 42 1 3805364711108,
   unpack 39 1 67105732674,
   unpack 37 1 123514895490,
   unpack 31 1 1628163834,
   unpack 33 1 8075794815,
   unpack 31 1 2110190528,
   unpack 31 1 1936759108,
   unpack 29 1 403864197,
   unpack 30 1 901757254,
   unpack 26 1 5685396,
   unpack 29 1 410253577,
   unpack 66 1 14096453417652265802,
   unpack 60 1 1023628071591024162,
   unpack 55 1 5043374994128759,
   unpack 51 1 2055940448471231,
   unpack 48 1 26462267213227,
   unpack 46 1 62747078094634,
   unpack 44 1 2744168980861,
   unpack 41 1 2055227198269,
   unpack 39 1 30479694430,
   unpack 34 1 15476799836,
   unpack 35 1 4830109468,
   unpack 32 1 599841611,
   unpack 32 1 873144177,
   unpack 28 1 9109679,
   unpack 30 1 88711297,
   unpack 28 1 204929028,
   unpack 29 1 110354520,
   unpack 23 1 7079507,
   unpack 27 1 3919977,
   unpack 65 1 469129797682214785,
   unpack 59 1 571877518108693462,
   unpack 54 1 513603410988427,
   unpack 51 1 1768466740052384,
   unpack 48 1 63163621246118,
   unpack 46 1 63400381060777,
   unpack 43 1 978155099193,
   unpack 41 1 2192332575383,
   unpack 38 1 50548817778,
   unpack 36 1 67154513912,
   unpack 31 1 289151631,
   unpack 33 1 6700184667,
   unpack 29 1 502260965,
   unpack 31 1 1704834728,
   unpack 22 1 270827,
   unpack 29 1 472696138,
   unpack 26 1 62555905,
   unpack 27 1 130200434,
   unpack 24 1 15124883,
   unpack 27 1 112495612,
   unpack 66 1 13568574190438228936,
   unpack 59 1 454674195332907892,
   unpack 54 1 2321150498677838,
   unpack 49 1 558204701031694,
   unpack 48 1 35706086896087,
   unpack 45 1 32982627164303,
   unpack 43 1 90865786945,
   unpack 40 1 1053974927484,
   unpack 39 1 134161767198,
   unpack 33 1 973154093,
   unpack 34 1 3196151365,
   unpack 32 1 461059300,
   unpack 31 1 384578683,
   unpack 27 1 26247973,
   unpack 30 1 117417320,
   unpack 28 1 211910154,
   unpack 28 1 15889777,
   unpack 26 1 51401605,
   unpack 28 1 24931510,
   unpack 28 1 245889609,
   unpack 28 1 13935820,
   unpack 65 1 2591754103536058255,
   unpack 59 1 463734801032501980,
   unpack 54 1 3974719442989436,
   unpack 50 1 876817602916209,
   unpack 47 1 19641927685500,
   unpack 45 1 33801894049482,
   unpack 42 1 314474344949,
   unpack 41 1 1662703006239,
   unpack 36 1 7173937335,
   unpack 35 1 26390415303,
   unpack 33 1 7417475015,
   unpack 32 1 3481991161,
   unpack 30 1 893528995,
   unpack 30 1 1033811269,
   unpack 28 1 45964754,
   unpack 29 1 465650914,
   unpack 27 1 17787061,
   unpack 29 1 404235844,
   unpack 28 1 50750906,
   unpack 28 1 220098081,
   unpack 27 1 6005774,
   unpack 28 1 233308807,
   unpack 66 1 17893844072459216190,
   unpack 59 1 551404335008009423,
   unpack 54 1 3084940425971534,
   unpack 49 1 561687907453838,
   unpack 48 1 66000201410344,
   unpack 45 1 30400575701445,
   unpack 43 1 2035420637487,
   unpack 40 1 998867189817,
   unpack 38 1 65567873328,
   unpack 32 1 3325652931,
   unpack 33 1 976229740,
   unpack 31 1 424054961,
   unpack 30 1 259340533,
   unpack 28 1 242032153,
   unpack 31 1 456320950,
   unpack 30 1 875302499,
   unpack 29 1 35643657,
   unpack 29 1 407919040,
   unpack 29 1 1379402,
   unpack 29 1 502459095,
   unpack 29 1 114488387,
   unpack 27 1 103342044,
   unpack 29 1 21104195,
   unpack 64 1 1205614783189755774,
   unpack 60 1 951961374093094724,
   unpack 55 1 5723466124016409,
   unpack 51 1 1875580342506040,
   unpack 48 1 20571281198209,
   unpack 46 1 53625894892085,
   unpack 43 1 1278323695681,
   unpack 41 1 1703468428516,
   unpack 38 1 63502413534,
   unpack 36 1 57534886822,
   unpack 32 1 701555249,
   unpack 30 1 904046587,
   unpack 29 1 473210968,
   unpack 32 1 3360344928,
   unpack 32 1 918677006,
   unpack 31 1 1782577412,
   unpack 31 1 505121867,
   unpack 31 1 1760236529,
   unpack 31 1 449314849,
   unpack 30 1 986472002,
   unpack 30 1 168788344,
   unpack 30 1 1045652238,
   unpack 29 1 13604104,
   unpack 31 1 1670079162,
   unpack 65 1 6909260201289251905,
   unpack 61 1 1876977686148802319,
   unpack 57 1 31901142006236670,
   unpack 53 1 7228740258282772,
   unpack 50 1 252109773139013,
   unpack 47 1 109955997326340,
   unpack 44 1 3302551004542,
   unpack 42 1 3423360143275,
   unpack 39 1 31271997932,
   unpack 37 1 104767600471,
   unpack 35 1 7059748815,
   unpack 31 1 1725767439,
   unpack 32 1 844737206,
   unpack 33 1 6693620712,
   unpack 33 1 1977250950,
   unpack 32 1 3910392118,
   unpack 31 1 57298272,
   unpack 31 1 1826526122,
   unpack 31 1 378560919,
   unpack 30 1 988956668,
   unpack 29 1 133126245,
   unpack 31 1 173349184,
   unpack 32 1 3223780063,
   unpack 30 1 15651859,
   unpack 29 1 510444224,
   unpack 67 1 3226420899621012582,
   unpack 63 1 7742151828662848710,
   unpack 59 1 126381898356514238,
   unpack 55 1 30723233275518113,
   unpack 52 1 606902273300023,
   unpack 49 1 450652329844340,
   unpack 45 1 1931949195701,
   unpack 43 1 8518619616425,
   unpack 41 1 43770282193,
   unpack 39 1 459097656098,
   unpack 38 1 43940071835,
   unpack 37 1 109952840600,
   unpack 35 1 684267209,
   unpack 33 1 6756129264,
   unpack 33 1 7961708626,
   unpack 33 1 1194088696,
   unpack 30 1 854682260,
   unpack 32 1 3876576904,
   unpack 31 1 308426357,
   unpack 28 1 259109712,
   unpack 31 1 1785857782,
   unpack 30 1 179216350,
   unpack 31 1 327172808,
   unpack 32 1 323404824,
   unpack 35 1 7042009242,
   unpack 34 1 785989829,
   unpack 71 1 445511365512660201792,
   unpack 65 1 33488432912066948788,
   unpack 61 1 462946132307714369,
   unpack 57 1 140060273285401315,
   unpack 55 1 8020628983798083,
   unpack 51 1 2119132222103850,
   unpack 48 1 4921663460036,
   unpack 46 1 56332685600344,
   unpack 45 1 8507330490303,
   unpack 43 1 6743961172466,
   unpack 41 1 127129215035,
   unpack 40 1 999802585065,
   unpack 39 1 39376399106,
   unpack 39 1 466035580546,
   unpack 39 1 59248693119,
   unpack 39 1 506660540341,
   unpack 39 1 42486589622,
   unpack 39 1 504933917989,
   unpack 39 1 51430134907,
   unpack 39 1 503304258391,
   unpack 39 1 43730131396,
   unpack 39 1 508627212607,
   unpack 39 1 76839911449,
   unpack 39 1 502587295646,
   unpack 40 1 258876368245,
   unpack 41 1 1649662687460,
   unpack 42 1 780520282602]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 50 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 50 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 50 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 50 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 50 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 50 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 50 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 50 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 50 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 50 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 50 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 50 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 50 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 50 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 50 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 50 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 50 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 50 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 50 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 50 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 50 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 50 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 50 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 50 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 50 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 50 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 50 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 50 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 50 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s50

namespace FermionOffset.Pt27s51

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 114 1 20384593717069655257060992658440192

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 109 1 89172974699249479691106526184685,
   unpack 103 1 1776938821255890811635326004030,
   unpack 98 1 251928980265611197774771115381,
   unpack 100 1 52678635418291083537124844252,
   unpack 89 1 557855434041186031389711114,
   unpack 89 1 131993627676301659113030815,
   unpack 95 1 7773558138053683520617053091,
   unpack 90 1 964585044967522439778598480,
   unpack 82 1 928300473424852271703674,
   unpack 81 1 2306480229945037095560980,
   unpack 93 1 1917234757773664042996804295,
   unpack 87 1 127297714019310126900331847,
   unpack 81 1 113770511154727866329390,
   unpack 79 1 459581591221200772816877,
   unpack 73 1 700429242254906179161,
   unpack 90 1 44034413381323002545116221,
   unpack 85 1 33134874530185489009231564,
   unpack 74 1 2959162641066982009594,
   unpack 77 1 121593222400497141284045,
   unpack 72 1 4263480695136670945910,
   unpack 69 1 486111955563134118158,
   unpack 88 1 38343521605599898086116463,
   unpack 81 1 2127626857920511614228287,
   unpack 78 1 61058867469025780941970,
   unpack 72 1 4605023830461053467133,
   unpack 69 1 139382996446800668632,
   unpack 66 1 4190794557968734403,
   unpack 65 1 6561070549365041382,
   unpack 85 1 7279415131701366849390767,
   unpack 79 1 604195772256479880199796,
   unpack 74 1 2686885041494664889776,
   unpack 71 1 1986508890094806747537,
   unpack 67 1 131682760827452259920,
   unpack 64 1 17220305613281483629,
   unpack 61 1 101107556356170285,
   unpack 59 1 563028245199915017,
   unpack 83 1 99997337216558928562602,
   unpack 75 1 6762044855738800760971,
   unpack 73 1 2316333933566717099989,
   unpack 66 1 13768218816207357935,
   unpack 64 1 3032012549414202207,
   unpack 56 1 3550049153224935,
   unpack 60 1 43564074249912525,
   unpack 51 1 1707432321103892,
   unpack 55 1 5951030583878898,
   unpack 81 1 521756551333237616382411,
   unpack 74 1 14572629638171812201051,
   unpack 69 1 49886265471698501636,
   unpack 66 1 62190451975374426700,
   unpack 63 1 7471217713210779848,
   unpack 61 1 1740606083532607945,
   unpack 57 1 31159240872577208,
   unpack 54 1 17955434214423015,
   unpack 52 1 1100891359234478,
   unpack 48 1 7067767380541,
   unpack 79 1 34515401355724415575825,
   unpack 72 1 334734080102272019108,
   unpack 69 1 127372138241419169443,
   unpack 64 1 3268843832937007769,
   unpack 60 1 45050434828347164,
   unpack 57 1 127142257924572113,
   unpack 55 1 4148058279331380,
   unpack 52 1 4239947424668026,
   unpack 49 1 87772568181923,
   unpack 47 1 24548861299580,
   unpack 46 1 5536964948431,
   unpack 77 1 17375732056997016392008,
   unpack 71 1 1894905095723199443486,
   unpack 65 1 33684282042096159577,
   unpack 63 1 7761587534041273582,
   unpack 59 1 520121844933470622,
   unpack 57 1 118843445650562473,
   unpack 50 1 1009594847351031,
   unpack 52 1 3438431620667781,
   unpack 44 1 15223517990764,
   unpack 46 1 65542095740173,
   unpack 42 1 3561554719397,
   unpack 44 1 13750376157996,
   unpack 76 1 14183765796329185462847,
   unpack 69 1 531771579984932597329,
   unpack 65 1 4958846403919505266,
   unpack 58 1 270318140867536046,
   unpack 58 1 67776995288838503,
   unpack 52 1 469486201707839,
   unpack 53 1 1623702823835724,
   unpack 45 1 32942044669273,
   unpack 48 1 7754051089248,
   unpack 39 1 420633806611,
   unpack 44 1 1034920459731,
   unpack 39 1 526687373858,
   unpack 41 1 106108845268,
   unpack 74 1 2339273856866482363650,
   unpack 69 1 482763430565146927257,
   unpack 63 1 563913389068807265,
   unpack 61 1 1798910133745834005,
   unpack 56 1 8502998875693162,
   unpack 54 1 13832424544815661,
   unpack 50 1 73920760295320,
   unpack 50 1 989232647153860,
   unpack 47 1 32504170425368,
   unpack 46 1 55856890339536,
   unpack 43 1 2136861975236,
   unpack 42 1 3942967888344,
   unpack 38 1 246498615969,
   unpack 40 1 897627533361,
   unpack 73 1 1739149563230329013021,
   unpack 68 1 294060777508674069638,
   unpack 63 1 1355988277796485509,
   unpack 60 1 984098685500368299,
   unpack 57 1 35406786687829417,
   unpack 51 1 2209387826813917,
   unpack 52 1 760689002106207,
   unpack 49 1 453856841291110,
   unpack 48 1 67437969264252,
   unpack 44 1 14602567447650,
   unpack 43 1 275695649182,
   unpack 38 1 34858364705,
   unpack 40 1 186307414669,
   unpack 35 1 32728231360,
   unpack 38 1 60328406548,
   unpack 73 1 2163976795533174243287,
   unpack 67 1 140406771875805800059,
   unpack 63 1 2052310637340874312,
   unpack 60 1 908270633536713266,
   unpack 55 1 6500654835181154,
   unpack 54 1 13830664451745874,
   unpack 51 1 422247978655218,
   unpack 49 1 527115588877113,
   unpack 46 1 2879975735387,
   unpack 44 1 16607135148184,
   unpack 41 1 198791527045,
   unpack 40 1 916013288724,
   unpack 37 1 103820266288,
   unpack 38 1 252287557785,
   unpack 36 1 53396840813,
   unpack 37 1 109163347818,
   unpack 73 1 1281109317724738127298,
   unpack 66 1 73154827253137243376,
   unpack 62 1 51953553682569734,
   unpack 59 1 454533423370934953,
   unpack 56 1 15854659093811053,
   unpack 52 1 4184843929810589,
   unpack 51 1 168092000519084,
   unpack 48 1 258784532935505,
   unpack 47 1 31570541185811,
   unpack 42 1 3647324746015,
   unpack 42 1 693141708238,
   unpack 38 1 38782240643,
   unpack 39 1 133240930866,
   unpack 35 1 965337052,
   unpack 37 1 31093538642,
   unpack 32 1 272384274,
   unpack 36 1 14596358495,
   unpack 72 1 510571186649657943872,
   unpack 66 1 72799305174703749667,
   unpack 62 1 617316619366937658,
   unpack 59 1 440359683927028124,
   unpack 54 1 2522159886011939,
   unpack 53 1 7543108841950945,
   unpack 50 1 44245695629819,
   unpack 49 1 429754669103626,
   unpack 45 1 227146572027,
   unpack 44 1 13360458874901,
   unpack 39 1 68754035950,
   unpack 40 1 868374129218,
   unpack 37 1 123542600114,
   unpack 38 1 211581396015,
   unpack 35 1 27351700549,
   unpack 36 1 63831835934,
   unpack 32 1 3416305197,
   unpack 35 1 28212002267,
   unpack 72 1 263082210577254790062,
   unpack 66 1 60662656778708517554,
   unpack 62 1 767137618899454305,
   unpack 57 1 136507836314881348,
   unpack 55 1 8622050546304260,
   unpack 52 1 4192994014588473,
   unpack 50 1 14819711284030,
   unpack 48 1 230633326891383,
   unpack 46 1 13145260649459,
   unpack 41 1 2167519736547,
   unpack 41 1 10133447477,
   unpack 37 1 2200649506,
   unpack 38 1 17027085681,
   unpack 34 1 804634074,
   unpack 37 1 28845238775,
   unpack 34 1 13314118809,
   unpack 35 1 3726776752,
   unpack 30 1 108665189,
   unpack 34 1 2906969206,
   unpack 72 1 398266159710732565645,
   unpack 65 1 30466782907620328100,
   unpack 61 1 170151867857246820,
   unpack 57 1 113389868138694345,
   unpack 54 1 3253956269905696,
   unpack 52 1 4449987529971223,
   unpack 50 1 241267015999229,
   unpack 48 1 237860830881030,
   unpack 44 1 1675071643568,
   unpack 43 1 6691502297617,
   unpack 36 1 67730020498,
   unpack 39 1 492442994574,
   unpack 37 1 108484035911,
   unpack 37 1 133082384248,
   unpack 32 1 81738197,
   unpack 36 1 54537041318,
   unpack 31 1 2021316257,
   unpack 35 1 25811298714,
   unpack 33 1 75363138,
   unpack 34 1 15086910986,
   unpack 73 1 2272842684895118565180,
   unpack 64 1 18268183530724821865,
   unpack 60 1 55542563977843109,
   unpack 57 1 109465277913289753,
   unpack 54 1 3572691652439677,
   unpack 52 1 3750198706234075,
   unpack 50 1 244127812972765,
   unpack 47 1 122651627720264,
   unpack 45 1 8707105205372,
   unpack 41 1 255893354753,
   unpack 41 1 482667589345,
   unpack 39 1 94051374528,
   unpack 38 1 31492267529,
   unpack 35 1 6749984869,
   unpack 37 1 26809041423,
   unpack 34 1 15721668363,
   unpack 35 1 2490533365,
   unpack 34 1 13336497570,
   unpack 35 1 5933087951,
   unpack 35 1 26607292674,
   unpack 35 1 4358220843,
   unpack 72 1 832191854197564527805,
   unpack 65 1 29315813150895227324,
   unpack 60 1 268988033739576368,
   unpack 56 1 70415034109924112,
   unpack 53 1 47866910831430,
   unpack 52 1 3563156072934526,
   unpack 49 1 70565155145858,
   unpack 47 1 126773193655560,
   unpack 41 1 31843026839,
   unpack 42 1 3464397524425,
   unpack 40 1 842666048823,
   unpack 39 1 434028887648,
   unpack 37 1 116086774472,
   unpack 37 1 136388960793,
   unpack 36 1 13130756204,
   unpack 36 1 61546933467,
   unpack 35 1 8506579862,
   unpack 36 1 53787903828,
   unpack 35 1 2709844665,
   unpack 35 1 28474798423,
   unpack 34 1 3402246387,
   unpack 35 1 31651032961,
   unpack 72 1 292564310222575743496,
   unpack 65 1 31195878769218408190,
   unpack 60 1 16036966207788340,
   unpack 56 1 67004029690376941,
   unpack 54 1 2434297813802541,
   unpack 51 1 2047581436884632,
   unpack 49 1 26582775244079,
   unpack 47 1 110399590475297,
   unpack 44 1 778452935153,
   unpack 39 1 531540588009,
   unpack 40 1 206367163574,
   unpack 38 1 37894319294,
   unpack 37 1 8113762341,
   unpack 36 1 53009732648,
   unpack 37 1 3142209866,
   unpack 36 1 66796528070,
   unpack 36 1 3047942337,
   unpack 36 1 53811910959,
   unpack 36 1 9331560012,
   unpack 36 1 56536577528,
   unpack 36 1 16054238119,
   unpack 34 1 14073354854,
   unpack 35 1 1668307331,
   unpack 72 1 1096749396382225319209,
   unpack 66 1 60038407166883546026,
   unpack 62 1 1088642169169114728,
   unpack 58 1 217362070346937466,
   unpack 55 1 7084934410158430,
   unpack 52 1 3909297704341522,
   unpack 50 1 258991555443803,
   unpack 47 1 136522243921722,
   unpack 45 1 6823374611840,
   unpack 42 1 4222217736643,
   unpack 37 1 125732870375,
   unpack 38 1 234649682325,
   unpack 36 1 58314504034,
   unpack 38 1 231158131574,
   unpack 38 1 57408101777,
   unpack 37 1 123896394727,
   unpack 36 1 1550904540,
   unpack 37 1 104959360715,
   unpack 36 1 3126418718,
   unpack 36 1 56453031122,
   unpack 35 1 7892439161,
   unpack 35 1 26323142013,
   unpack 32 1 884121004,
   unpack 37 1 104815991236,
   unpack 72 1 1000738651704086299934,
   unpack 67 1 132329849225437055132,
   unpack 63 1 1381227062653907543,
   unpack 59 1 549161920270503187,
   unpack 56 1 5890859553526087,
   unpack 53 1 8910696564157695,
   unpack 51 1 488445471121898,
   unpack 49 1 425553472903817,
   unpack 46 1 2850874073349,
   unpack 43 1 8115569254482,
   unpack 41 1 25402856733,
   unpack 40 1 940263248224,
   unpack 38 1 18563848997,
   unpack 39 1 420694486094,
   unpack 39 1 69474523747,
   unpack 38 1 259033128314,
   unpack 37 1 14847796672,
   unpack 36 1 58744589673,
   unpack 36 1 7366108365,
   unpack 35 1 30615447168,
   unpack 37 1 132154992234,
   unpack 38 1 16010096712,
   unpack 38 1 274298072685,
   unpack 38 1 33605905844,
   unpack 39 1 492237792182,
   unpack 73 1 830018826007031348520,
   unpack 69 1 485460739839199247434,
   unpack 65 1 7687217121837296249,
   unpack 61 1 2174363283398075367,
   unpack 58 1 6355789166518689,
   unpack 56 1 56203248035708405,
   unpack 53 1 1793404777543832,
   unpack 51 1 1700041541576979,
   unpack 49 1 113161658149937,
   unpack 47 1 110628771379590,
   unpack 45 1 6123415921898,
   unpack 43 1 8704075577839,
   unpack 42 1 736672917312,
   unpack 38 1 234768432851,
   unpack 40 1 996739935930,
   unpack 39 1 17060128811,
   unpack 38 1 62258940818,
   unpack 39 1 427023601972,
   unpack 35 1 3336212857,
   unpack 38 1 13260316267,
   unpack 36 1 11145358727,
   unpack 39 1 430883841768,
   unpack 37 1 21150923290,
   unpack 40 1 247094497444,
   unpack 40 1 251558994718,
   unpack 41 1 32063616672,
   unpack 77 1 303977013262076211318,
   unpack 71 1 1960830285101203818874,
   unpack 67 1 28998445366117318089,
   unpack 63 1 9101920964403790003,
   unpack 61 1 408227066059551573,
   unpack 58 1 251601055534294068,
   unpack 55 1 3701810614296683,
   unpack 53 1 7233737428644549,
   unpack 51 1 221666990853970,
   unpack 49 1 534061654127814,
   unpack 47 1 14287560282,
   unpack 46 1 63702521205599,
   unpack 45 1 2822755357039,
   unpack 45 1 29762383700451,
   unpack 45 1 3579908772830,
   unpack 45 1 32852591644619,
   unpack 45 1 2474530878822,
   unpack 45 1 32363949427217,
   unpack 45 1 2688123643825,
   unpack 45 1 32905602790974,
   unpack 45 1 2661672344863,
   unpack 45 1 31718190575499,
   unpack 45 1 3726579945861,
   unpack 45 1 32918252020138,
   unpack 46 1 15214671124087,
   unpack 47 1 113154764043329,
   unpack 48 1 65393198268890]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 51 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 51 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 51 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 51 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 51 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 51 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 51 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 51 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 51 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 51 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 51 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 51 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 51 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 51 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 51 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 51 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 51 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 51 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 51 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 51 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 51 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 51 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 51 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 51 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 51 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 51 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 51 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 51 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 51 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s51

namespace FermionOffset.Pt27s52

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 111 1 2298074214633706907132624082305024

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 106 1 17743738811256077444567445164812,
   unpack 100 1 177284908870059458422498828911,
   unpack 95 1 33373904010428693032228056332,
   unpack 97 1 26528617344031726889424920900,
   unpack 86 1 64452505872878047762325990,
   unpack 85 1 3727528880064554278231989,
   unpack 91 1 603251085167639558761530298,
   unpack 85 1 37131420199529799072141904,
   unpack 81 1 561200075094924410337993,
   unpack 78 1 261990755043278871422521,
   unpack 89 1 10994706614441310592074609,
   unpack 82 1 3709233152039532905773324,
   unpack 79 1 98224123720976950144095,
   unpack 75 1 30983998471547796785767,
   unpack 70 1 37798234021023750428,
   unpack 87 1 26505125194118501716471030,
   unpack 82 1 3722928205423110454140600,
   unpack 73 1 518803430990567975977,
   unpack 73 1 8834833203398178847122,
   unpack 68 1 244679406000190180961,
   unpack 65 1 32828630652409285095,
   unpack 85 1 5092368629415254805779157,
   unpack 77 1 116578408982891744497475,
   unpack 75 1 9182892462243458223210,
   unpack 69 1 489639765226164468046,
   unpack 66 1 14476592284728954998,
   unpack 63 1 1344390634567536499,
   unpack 62 1 1134808378197987055,
   unpack 82 1 1046993401544252750613641,
   unpack 76 1 61666925982512747875305,
   unpack 71 1 231908039924106955925,
   unpack 67 1 138050509294729690852,
   unpack 63 1 7994468972142717058,
   unpack 61 1 1732358354560372450,
   unpack 58 1 39234592342382303,
   unpack 56 1 61261539712340976,
   unpack 80 1 26585466146671977906796,
   unpack 71 1 130742044148880128849,
   unpack 70 1 273934911899282397784,
   unpack 63 1 2233845377833424985,
   unpack 61 1 441907932725807038,
   unpack 57 1 33034456325504775,
   unpack 57 1 22127206818225768,
   unpack 48 1 6328186678407,
   unpack 51 1 43542860543160,
   unpack 77 1 17157626416696675459845,
   unpack 70 1 1043663416912561842284,
   unpack 66 1 15225481120371127962,
   unpack 62 1 4288316927910712069,
   unpack 59 1 455836968037515748,
   unpack 57 1 110478262294968010,
   unpack 53 1 1441325761953906,
   unpack 51 1 1870867013248756,
   unpack 47 1 6670641520857,
   unpack 45 1 29966723361644,
   unpack 75 1 4256502741629322945038,
   unpack 65 1 5113556512505592549,
   unpack 65 1 4953825728531780927,
   unpack 58 1 13099328538469744,
   unpack 56 1 12440421747102168,
   unpack 53 1 8494567973443135,
   unpack 52 1 1047171135232891,
   unpack 49 1 456643481308803,
   unpack 46 1 7017254439737,
   unpack 41 1 1905081823591,
   unpack 43 1 2088964561993,
   unpack 71 1 29564571411093268472,
   unpack 67 1 133383680866478837642,
   unpack 62 1 112068979870146097,
   unpack 58 1 234215555346001158,
   unpack 53 1 1963961221188138,
   unpack 51 1 2246730656026834,
   unpack 49 1 49243896300873,
   unpack 47 1 137254353483070,
   unpack 44 1 3715031591338,
   unpack 43 1 7667483145216,
   unpack 38 1 4517600992,
   unpack 40 1 916274438624,
   unpack 71 1 422322007424938473059,
   unpack 67 1 114233307423716012731,
   unpack 62 1 970800612971463089,
   unpack 57 1 129938927444443752,
   unpack 53 1 2159862626980834,
   unpack 45 1 32500646000643,
   unpack 49 1 117239399832639,
   unpack 45 1 30760309666278,
   unpack 45 1 7681605736129,
   unpack 41 1 1810493650060,
   unpack 41 1 482628749052,
   unpack 34 1 13464689255,
   unpack 38 1 64414110947,
   unpack 70 1 36778009739545088074,
   unpack 66 1 60084730212442988070,
   unpack 61 1 425685081284060707,
   unpack 57 1 125619262709234977,
   unpack 52 1 864328655660131,
   unpack 50 1 905392977823067,
   unpack 47 1 18427506573315,
   unpack 46 1 68200666811480,
   unpack 43 1 347180369785,
   unpack 42 1 4184905984551,
   unpack 37 1 3140716754,
   unpack 38 1 272747018505,
   unpack 35 1 29317738391,
   unpack 36 1 61931445489,
   unpack 69 1 39909948282571431544,
   unpack 65 1 32869746446867664167,
   unpack 60 1 109553857039399381,
   unpack 56 1 68123176548136734,
   unpack 53 1 1853033038775757,
   unpack 48 1 259955484999654,
   unpack 48 1 36119886897000,
   unpack 45 1 34770705546041,
   unpack 44 1 2421740453630,
   unpack 41 1 1737518035286,
   unpack 40 1 236351038885,
   unpack 35 1 5601786448,
   unpack 36 1 4121169860,
   unpack 32 1 90757244,
   unpack 35 1 7874201925,
   unpack 69 1 107024931193848233536,
   unpack 64 1 17937160180919215423,
   unpack 60 1 212754498680052951,
   unpack 56 1 61920969904729812,
   unpack 51 1 140890378058988,
   unpack 50 1 861748526664958,
   unpack 47 1 13303927511763,
   unpack 46 1 53378093470664,
   unpack 43 1 1725069697594,
   unpack 41 1 1864252582015,
   unpack 37 1 34271565365,
   unpack 37 1 116346342116,
   unpack 34 1 15679440204,
   unpack 35 1 28105771535,
   unpack 32 1 3221270681,
   unpack 33 1 8503128706,
   unpack 69 1 81034997849093017039,
   unpack 64 1 14114583256175456478,
   unpack 60 1 287620567184552055,
   unpack 55 1 31539473472020535,
   unpack 52 1 930405043802401,
   unpack 49 1 476525633061257,
   unpack 47 1 1112816207692,
   unpack 45 1 27816705659645,
   unpack 43 1 1599026743125,
   unpack 39 1 495961855186,
   unpack 38 1 14192145364,
   unpack 34 1 3718108655,
   unpack 35 1 2996737618,
   unpack 31 1 110896534,
   unpack 34 1 3949418397,
   unpack 29 1 491683654,
   unpack 32 1 348571048,
   unpack 68 1 34856501203545553115,
   unpack 63 1 7928520471224634762,
   unpack 58 1 14356730588353575,
   unpack 55 1 28151059052390781,
   unpack 51 1 229279599150247,
   unpack 49 1 542591697086601,
   unpack 47 1 14772442920553,
   unpack 45 1 31324237366599,
   unpack 42 1 375598490369,
   unpack 40 1 1028227392171,
   unpack 34 1 2509054033,
   unpack 36 1 61533391486,
   unpack 33 1 7273257244,
   unpack 34 1 14545380615,
   unpack 29 1 22610498,
   unpack 33 1 6454667690,
   unpack 29 1 53360836,
   unpack 31 1 1868166047,
   unpack 69 1 145818845436958129775,
   unpack 62 1 4066668478467279284,
   unpack 57 1 5459641402844877,
   unpack 53 1 8791552836511539,
   unpack 51 1 224641366416938,
   unpack 49 1 425430848682905,
   unpack 47 1 28152430472197,
   unpack 44 1 15564320301384,
   unpack 42 1 521803345945,
   unpack 39 1 432766385783,
   unpack 38 1 60035744910,
   unpack 30 1 868506581,
   unpack 35 1 8115716229,
   unpack 30 1 843530436,
   unpack 33 1 1544726021,
   unpack 29 1 459605334,
   unpack 31 1 191425360,
   unpack 28 1 230632134,
   unpack 30 1 152942400,
   unpack 69 1 140431319630334876809,
   unpack 60 1 1126823209970054108,
   unpack 57 1 21758330274069437,
   unpack 53 1 7309318653979504,
   unpack 50 1 34443327448246,
   unpack 49 1 463006626878510,
   unpack 46 1 7302848171289,
   unpack 44 1 16796030276386,
   unpack 41 1 305149016518,
   unpack 39 1 531866545920,
   unpack 25 1 25558182,
   unpack 36 1 53374214416,
   unpack 31 1 1875599202,
   unpack 34 1 13327305824,
   unpack 31 1 329484894,
   unpack 32 1 3680521352,
   unpack 29 1 75282598,
   unpack 31 1 1721103519,
   unpack 29 1 21383327,
   unpack 30 1 894579503,
   unpack 69 1 109557044856960877882,
   unpack 60 1 924463001451923990,
   unpack 57 1 29886530465467209,
   unpack 52 1 3884060603568712,
   unpack 51 1 497967383308321,
   unpack 48 1 248600968148476,
   unpack 46 1 10506339214699,
   unpack 43 1 7836411191446,
   unpack 41 1 470801134426,
   unpack 34 1 13604120576,
   unpack 37 1 24262863233,
   unpack 33 1 1287673488,
   unpack 34 1 872961014,
   unpack 31 1 1950175574,
   unpack 33 1 1536808011,
   unpack 31 1 1833275322,
   unpack 32 1 899030950,
   unpack 31 1 1737378199,
   unpack 31 1 445659448,
   unpack 30 1 862949017,
   unpack 30 1 122666983,
   unpack 68 1 31561494400799607438,
   unpack 62 1 3511282361383869315,
   unpack 56 1 17443736126057918,
   unpack 53 1 7552172907353093,
   unpack 50 1 85206666098671,
   unpack 48 1 279326708611731,
   unpack 46 1 15190550358672,
   unpack 44 1 14185269140072,
   unpack 39 1 57350739060,
   unpack 39 1 424110800316,
   unpack 35 1 33451654265,
   unpack 35 1 29200963887,
   unpack 32 1 3555872529,
   unpack 34 1 13112075319,
   unpack 32 1 287394564,
   unpack 32 1 3855345845,
   unpack 30 1 29012148,
   unpack 31 1 1917780333,
   unpack 31 1 535835304,
   unpack 29 1 507300861,
   unpack 28 1 235145562,
   unpack 30 1 815591879,
   unpack 68 1 7313674422442935979,
   unpack 62 1 4429553948348753725,
   unpack 56 1 9751796195340707,
   unpack 54 1 13749216271050067,
   unpack 51 1 439810083965155,
   unpack 48 1 229233531549953,
   unpack 46 1 6503801015232,
   unpack 43 1 6805768422595,
   unpack 41 1 296266520434,
   unpack 35 1 28986625066,
   unpack 37 1 33255143088,
   unpack 33 1 1232266149,
   unpack 34 1 772010216,
   unpack 33 1 8522901204,
   unpack 34 1 3074518601,
   unpack 33 1 7623621142,
   unpack 33 1 1504443892,
   unpack 32 1 4049077170,
   unpack 32 1 498423670,
   unpack 32 1 3294541056,
   unpack 31 1 258355186,
   unpack 27 1 1651126,
   unpack 29 1 449349992,
   unpack 68 1 69150143027006404065,
   unpack 63 1 7279947725606236784,
   unpack 58 1 35543133620760339,
   unpack 55 1 27710735850866632,
   unpack 51 1 130290472155093,
   unpack 48 1 278255747395566,
   unpack 46 1 5705645723014,
   unpack 44 1 14321473352607,
   unpack 41 1 252860429973,
   unpack 39 1 434659752756,
   unpack 34 1 3886015317,
   unpack 35 1 31367704608,
   unpack 34 1 3899822898,
   unpack 35 1 25855725478,
   unpack 34 1 2744861106,
   unpack 34 1 12888569609,
   unpack 33 1 1759882345,
   unpack 32 1 4092683364,
   unpack 31 1 210528505,
   unpack 28 1 246022100,
   unpack 31 1 1988284433,
   unpack 32 1 658547817,
   unpack 31 1 1821422290,
   unpack 32 1 449586669,
   unpack 68 1 43361384981667557957,
   unpack 64 1 15191489658318453515,
   unpack 60 1 229356983723311867,
   unpack 56 1 66192756666033187,
   unpack 53 1 1393791274282115,
   unpack 50 1 857896333311533,
   unpack 47 1 10042242479632,
   unpack 45 1 32380875043570,
   unpack 43 1 2005996053374,
   unpack 40 1 1018777357013,
   unpack 38 1 12737352382,
   unpack 36 1 61548761957,
   unpack 35 1 3885452110,
   unpack 33 1 6896946835,
   unpack 33 1 588146993,
   unpack 33 1 6481548321,
   unpack 33 1 1883222841,
   unpack 33 1 7930343208,
   unpack 32 1 3855062445,
   unpack 32 1 4247890799,
   unpack 33 1 6992489039,
   unpack 31 1 102598707,
   unpack 34 1 15505446890,
   unpack 32 1 326336446,
   unpack 34 1 15851083557,
   unpack 71 1 153695160556336263540,
   unpack 66 1 64293784750648905520,
   unpack 62 1 1067664634292601517,
   unpack 58 1 251617978531413670,
   unpack 55 1 5907416240384470,
   unpack 52 1 3940051452071047,
   unpack 49 1 58649420013592,
   unpack 47 1 133106313579299,
   unpack 45 1 3251368350221,
   unpack 43 1 8352863696184,
   unpack 41 1 191940553309,
   unpack 40 1 902169695245,
   unpack 37 1 3894801033,
   unpack 34 1 1910569184,
   unpack 36 1 59696383049,
   unpack 36 1 14437151526,
   unpack 33 1 1769722208,
   unpack 35 1 31149394276,
   unpack 33 1 546161849,
   unpack 34 1 727685258,
   unpack 35 1 26454392441,
   unpack 35 1 30948706575,
   unpack 33 1 704047232,
   unpack 34 1 13675758916,
   unpack 34 1 1180965342,
   unpack 36 1 9597331879,
   unpack 74 1 510507051750196383658,
   unpack 68 1 261817467983435091477,
   unpack 64 1 4294293517312089795,
   unpack 60 1 934819686149626389,
   unpack 57 1 23283464092762898,
   unpack 54 1 17506559246470625,
   unpack 52 1 1062755818743686,
   unpack 49 1 484278116815905,
   unpack 48 1 59238358661644,
   unpack 46 1 57586876284997,
   unpack 44 1 3614814771910,
   unpack 43 1 6858074364723,
   unpack 41 1 27662347289,
   unpack 41 1 1896480476239,
   unpack 41 1 161380121037,
   unpack 41 1 2127459232894,
   unpack 41 1 179614389662,
   unpack 41 1 2022802454502,
   unpack 42 1 1061840367317,
   unpack 41 1 2027378732984,
   unpack 41 1 101113408112,
   unpack 41 1 1911014542384,
   unpack 41 1 60109426470,
   unpack 41 1 2197171735744,
   unpack 42 1 871163652177,
   unpack 43 1 7228011878371,
   unpack 43 1 1642360918198]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 52 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 52 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 52 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 52 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 52 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 52 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 52 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 52 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 52 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 52 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 52 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 52 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 52 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 52 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 52 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 52 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 52 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 52 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 52 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 52 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 52 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 52 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 52 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 52 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 52 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 52 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 52 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 52 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 52 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s52

namespace FermionOffset.Pt27s53

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 111 1 2298074214633706907132624082305024

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 106 1 17441142182664107154454432513891,
   unpack 100 1 196738352675184587088652023160,
   unpack 95 1 33254718290997067498682832072,
   unpack 97 1 28645711990603095594599383006,
   unpack 88 1 254341729122917435851177364,
   unpack 85 1 7313464000854664378346530,
   unpack 91 1 293446605279256991568841402,
   unpack 86 1 59806975357189189248790586,
   unpack 79 1 24444052024474565877862,
   unpack 78 1 285537069784691299775853,
   unpack 90 1 273950581874691021544655304,
   unpack 79 1 52215126576976054300169,
   unpack 79 1 108082797329902764409480,
   unpack 75 1 29346309243088427399898,
   unpack 71 1 561493154769543944420,
   unpack 87 1 32892172815982209423863112,
   unpack 81 1 2348531377472659704586950,
   unpack 74 1 2313645524095749524148,
   unpack 73 1 8938171644318629534930,
   unpack 67 1 131473781430777610845,
   unpack 65 1 32828469862110186309,
   unpack 85 1 7264191128326087051341540,
   unpack 77 1 115370251066596670584940,
   unpack 74 1 769716748907622519516,
   unpack 69 1 474781530054766231358,
   unpack 65 1 419328529620531982,
   unpack 63 1 2227304907691513397,
   unpack 61 1 159491714554977779,
   unpack 82 1 1184306518981566854401558,
   unpack 76 1 61618034734525504598735,
   unpack 72 1 1109537606261154131584,
   unpack 68 1 225601813255584585943,
   unpack 63 1 7584967653508296065,
   unpack 60 1 977870103790146707,
   unpack 58 1 69788418136613200,
   unpack 56 1 54345092830966839,
   unpack 80 1 39043311178929859741598,
   unpack 72 1 768748678504139858297,
   unpack 69 1 5321854183279498676,
   unpack 63 1 1020467414298985839,
   unpack 61 1 390519654556268251,
   unpack 57 1 32036142737915996,
   unpack 56 1 1435967093693604,
   unpack 51 1 373713584889281,
   unpack 51 1 452216201660124,
   unpack 76 1 7066096443113352785313,
   unpack 71 1 2294215242104823532153,
   unpack 66 1 10800829641155895570,
   unpack 62 1 3986145916494876436,
   unpack 58 1 287106938031803663,
   unpack 56 1 64113946690004403,
   unpack 53 1 2188845751582630,
   unpack 51 1 1789573865595909,
   unpack 46 1 17463195227731,
   unpack 46 1 68955413470925,
   unpack 75 1 1739134961414696262274,
   unpack 67 1 17863629715225857823,
   unpack 65 1 7106487479992354896,
   unpack 59 1 61133051578354106,
   unpack 56 1 8063198909712954,
   unpack 50 1 1105593088803236,
   unpack 51 1 340974615852118,
   unpack 48 1 258087109353035,
   unpack 46 1 8207564958468,
   unpack 41 1 2176047948736,
   unpack 43 1 1250002247308,
   unpack 73 1 1937190000283544683440,
   unpack 68 1 237893996214367042811,
   unpack 62 1 30906288670622448,
   unpack 59 1 515572508411098801,
   unpack 55 1 27382072469812372,
   unpack 52 1 3581642441865543,
   unpack 47 1 18577518434888,
   unpack 48 1 231112046088076,
   unpack 44 1 1996572418455,
   unpack 43 1 8554214133615,
   unpack 41 1 549071999618,
   unpack 40 1 1083669227723,
   unpack 72 1 1045299466510111264528,
   unpack 67 1 141694248408012265628,
   unpack 62 1 1088978838431707119,
   unpack 57 1 128320246319773109,
   unpack 53 1 1121566475714512,
   unpack 51 1 356521227761822,
   unpack 50 1 277261290586345,
   unpack 44 1 1555105429830,
   unpack 45 1 2334169038546,
   unpack 40 1 1005020467890,
   unpack 41 1 209151773054,
   unpack 37 1 29986775279,
   unpack 38 1 27560712196,
   unpack 71 1 572766210418029132693,
   unpack 66 1 60729534889350887621,
   unpack 60 1 46907454765745566,
   unpack 56 1 71672608188257392,
   unpack 51 1 469817321496952,
   unpack 50 1 935568598704335,
   unpack 41 1 1937605305425,
   unpack 46 1 62548273725846,
   unpack 43 1 908040893546,
   unpack 42 1 3707759550580,
   unpack 37 1 19386894439,
   unpack 38 1 252466655191,
   unpack 35 1 33583503593,
   unpack 37 1 106081021538,
   unpack 69 1 55016146836038335904,
   unpack 65 1 29965977251296471287,
   unpack 60 1 218328440895614788,
   unpack 56 1 61377560575416091,
   unpack 53 1 1352343676018769,
   unpack 47 1 133618664638949,
   unpack 47 1 2110770725565,
   unpack 46 1 53333391802429,
   unpack 44 1 4138599558256,
   unpack 39 1 523523398859,
   unpack 40 1 264212886752,
   unpack 36 1 16216677022,
   unpack 37 1 34161635771,
   unpack 33 1 7181472810,
   unpack 35 1 5495433189,
   unpack 69 1 120618969041526999177,
   unpack 64 1 16277771880964169631,
   unpack 60 1 231006081881487235,
   unpack 56 1 65959104557611200,
   unpack 51 1 463093510939865,
   unpack 50 1 882228920704746,
   unpack 47 1 19814519452271,
   unpack 45 1 34423055126994,
   unpack 43 1 1715893039698,
   unpack 41 1 1685424555250,
   unpack 38 1 49768974303,
   unpack 36 1 55542069629,
   unpack 33 1 7658507311,
   unpack 35 1 29902780659,
   unpack 30 1 1005917177,
   unpack 33 1 6552950408,
   unpack 70 1 290885024193354761971,
   unpack 63 1 7534755690646790721,
   unpack 59 1 31156498687068668,
   unpack 54 1 16596480712367179,
   unpack 52 1 984418508232557,
   unpack 49 1 454621107372459,
   unpack 48 1 64490774431046,
   unpack 45 1 27001857434829,
   unpack 43 1 1599147606261,
   unpack 39 1 545765359434,
   unpack 38 1 9352354971,
   unpack 33 1 7572849822,
   unpack 35 1 3894501244,
   unpack 32 1 3296262829,
   unpack 34 1 3961803419,
   unpack 32 1 971659503,
   unpack 32 1 495380013,
   unpack 66 1 1366167448795193837,
   unpack 62 1 4427307989251715293,
   unpack 57 1 3350317436878491,
   unpack 50 1 140900463672698,
   unpack 48 1 57378370346984,
   unpack 48 1 219680185505053,
   unpack 46 1 15364045910249,
   unpack 44 1 16904734594057,
   unpack 42 1 300882234249,
   unpack 40 1 854549486171,
   unpack 36 1 11692158416,
   unpack 34 1 14610642256,
   unpack 29 1 47679856,
   unpack 34 1 15551726956,
   unpack 32 1 3693284927,
   unpack 32 1 3247112132,
   unpack 29 1 40303494,
   unpack 31 1 2033481229,
   unpack 68 1 31347837983255764532,
   unpack 62 1 4061053610768323586,
   unpack 56 1 14283066679127433,
   unpack 54 1 14514969369939408,
   unpack 51 1 101385863567602,
   unpack 49 1 462419148394153,
   unpack 47 1 21447631952655,
   unpack 44 1 14928642861604,
   unpack 42 1 705912609088,
   unpack 37 1 111693578037,
   unpack 37 1 8238839475,
   unpack 31 1 248455086,
   unpack 35 1 6214825805,
   unpack 32 1 3700106932,
   unpack 33 1 963330691,
   unpack 30 1 951640030,
   unpack 32 1 382663382,
   unpack 31 1 2103262929,
   unpack 31 1 143096445,
   unpack 68 1 73476876747766590882,
   unpack 60 1 1142431040673401790,
   unpack 57 1 35876934048521156,
   unpack 54 1 13916137445640433,
   unpack 50 1 101751170829100,
   unpack 49 1 433743909151821,
   unpack 46 1 15929772890215,
   unpack 44 1 14194260628999,
   unpack 41 1 230802390916,
   unpack 39 1 488025287490,
   unpack 36 1 11811085172,
   unpack 35 1 27988022306,
   unpack 33 1 1679560677,
   unpack 33 1 8183699048,
   unpack 31 1 1727029875,
   unpack 31 1 1803241318,
   unpack 30 1 113539500,
   unpack 30 1 824228475,
   unpack 30 1 980373984,
   unpack 29 1 443218024,
   unpack 69 1 112329566496558940081,
   unpack 60 1 189743291326321373,
   unpack 57 1 17791589822212862,
   unpack 48 1 1720240985259,
   unpack 51 1 158272827836409,
   unpack 47 1 108898786108951,
   unpack 47 1 29026601471226,
   unpack 43 1 6787646083349,
   unpack 42 1 971169702749,
   unpack 37 1 18794494159,
   unpack 37 1 31894402721,
   unpack 34 1 3547489093,
   unpack 35 1 8406946873,
   unpack 31 1 1649008497,
   unpack 32 1 206445869,
   unpack 30 1 985812753,
   unpack 32 1 1010874255,
   unpack 31 1 1755220856,
   unpack 31 1 532395845,
   unpack 27 1 118405002,
   unpack 27 1 102165373,
   unpack 67 1 18120962135208485083,
   unpack 61 1 1916738621666191877,
   unpack 56 1 13623331557226496,
   unpack 53 1 8366738534011127,
   unpack 49 1 27101049647195,
   unpack 48 1 228916070811614,
   unpack 45 1 4657467121346,
   unpack 43 1 7506561855218,
   unpack 40 1 156880578572,
   unpack 39 1 445255571011,
   unpack 32 1 3368867752,
   unpack 35 1 26401845545,
   unpack 31 1 245466456,
   unpack 34 1 13142774490,
   unpack 32 1 945974442,
   unpack 32 1 4271952941,
   unpack 32 1 911673994,
   unpack 31 1 1925069448,
   unpack 30 1 259903677,
   unpack 30 1 988458171,
   unpack 28 1 66838066,
   unpack 29 1 445623679,
   unpack 69 1 87249179090289060713,
   unpack 63 1 7626942733225495286,
   unpack 57 1 35836322556400740,
   unpack 54 1 16923780366486452,
   unpack 51 1 522285175534584,
   unpack 48 1 252613308464536,
   unpack 45 1 2427135799612,
   unpack 43 1 7939139662070,
   unpack 41 1 530847581894,
   unpack 37 1 132741655061,
   unpack 35 1 2135899271,
   unpack 33 1 596937669,
   unpack 35 1 6947470246,
   unpack 33 1 8061540000,
   unpack 34 1 4087836569,
   unpack 33 1 6812256717,
   unpack 33 1 962069384,
   unpack 31 1 1745953222,
   unpack 33 1 1747440359,
   unpack 29 1 411712967,
   unpack 31 1 249461972,
   unpack 31 1 1716255904,
   unpack 30 1 945023245,
   unpack 67 1 437386245796609271,
   unpack 63 1 8072458972573369259,
   unpack 58 1 24558495843025617,
   unpack 55 1 27436959320952640,
   unpack 52 1 867535762866824,
   unpack 48 1 244107233366457,
   unpack 46 1 17515331251601,
   unpack 44 1 14705552924495,
   unpack 41 1 202256247974,
   unpack 39 1 441507015090,
   unpack 37 1 31104791807,
   unpack 34 1 16147252992,
   unpack 34 1 4099582038,
   unpack 34 1 13123759907,
   unpack 33 1 184101712,
   unpack 33 1 6590075766,
   unpack 32 1 96283790,
   unpack 31 1 1758612184,
   unpack 31 1 1959249009,
   unpack 31 1 203325846,
   unpack 29 1 37779638,
   unpack 32 1 90201901,
   unpack 31 1 296092539,
   unpack 31 1 5253331,
   unpack 67 1 14945131217478446198,
   unpack 63 1 8281273988410122490,
   unpack 59 1 38779125938890698,
   unpack 56 1 59754999249025005,
   unpack 53 1 1396057994707057,
   unpack 50 1 970000511609320,
   unpack 47 1 7286291835030,
   unpack 45 1 29499649368690,
   unpack 42 1 396519446895,
   unpack 40 1 1022932918076,
   unpack 39 1 94507293417,
   unpack 35 1 26999442990,
   unpack 34 1 2139082085,
   unpack 33 1 1860747277,
   unpack 34 1 14718075270,
   unpack 31 1 1883852110,
   unpack 33 1 198719534,
   unpack 33 1 6732794437,
   unpack 34 1 14158175504,
   unpack 31 1 2043649076,
   unpack 34 1 3572185028,
   unpack 34 1 3625271872,
   unpack 31 1 1897952736,
   unpack 33 1 1232881715,
   unpack 35 1 26500116799,
   unpack 71 1 478923682300178183405,
   unpack 66 1 59455857031244585016,
   unpack 61 1 567022205220286776,
   unpack 57 1 118626921442672268,
   unpack 54 1 3073732463039758,
   unpack 50 1 1082308242277308,
   unpack 46 1 16143555671212,
   unpack 43 1 6997146210939,
   unpack 45 1 7637587575496,
   unpack 38 1 63660444575,
   unpack 38 1 7985413245,
   unpack 38 1 259127525802,
   unpack 36 1 55948497034,
   unpack 36 1 540490965,
   unpack 33 1 7922918052,
   unpack 34 1 17032751102,
   unpack 35 1 6778901345,
   unpack 34 1 16863933360,
   unpack 37 1 106281320491,
   unpack 36 1 63392849467,
   unpack 33 1 8566918018,
   unpack 34 1 15149609461,
   unpack 35 1 32806587315,
   unpack 33 1 6874397297,
   unpack 38 1 213582009140,
   unpack 40 1 991719913613,
   unpack 74 1 1199820289823762513401,
   unpack 68 1 266178108176423029303,
   unpack 63 1 1911379245731782539,
   unpack 60 1 930032043957106154,
   unpack 56 1 17839860371502221,
   unpack 54 1 15525572232208695,
   unpack 51 1 455673899502294,
   unpack 49 1 434991929847840,
   unpack 47 1 31438822638018,
   unpack 44 1 16864972041302,
   unpack 43 1 1897886249969,
   unpack 41 1 2130443953741,
   unpack 41 1 174141160608,
   unpack 41 1 1809478977069,
   unpack 40 1 23341010878,
   unpack 41 1 1739566402565,
   unpack 41 1 401867960787,
   unpack 41 1 1836320579289,
   unpack 40 1 82040043332,
   unpack 41 1 1852449807412,
   unpack 41 1 474731590982,
   unpack 41 1 1830612033241,
   unpack 40 1 26601292883,
   unpack 41 1 1816075267151,
   unpack 41 1 311626686065,
   unpack 40 1 969827594883,
   unpack 44 1 180383830356]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 53 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 53 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 53 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 53 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 53 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 53 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 53 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 53 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 53 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 53 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 53 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 53 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 53 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 53 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 53 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 53 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 53 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 53 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 53 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 53 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 53 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 53 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 53 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 53 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 53 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 53 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 53 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 53 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 53 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s53

namespace FermionOffset.Pt27s54

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 111 1 2298074214633706907132624082305024

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 106 1 17565986888243923145180081313908,
   unpack 100 1 230380317704249164252479439179,
   unpack 95 1 32376096298685408496278501040,
   unpack 97 1 23712903702319202909081326359,
   unpack 88 1 272922549558343483944088099,
   unpack 85 1 6905424332159012543264633,
   unpack 91 1 14402244626870257623085653,
   unpack 86 1 60496226075460646861337458,
   unpack 79 1 469963870119620065947827,
   unpack 79 1 460382018827882099956449,
   unpack 90 1 305194047801877521129854263,
   unpack 79 1 62400390246686000865147,
   unpack 79 1 126732125415621573360325,
   unpack 75 1 30612680289331301959978,
   unpack 71 1 288459209241357369039,
   unpack 87 1 31978518752328866416515767,
   unpack 81 1 2355603067376517247520465,
   unpack 73 1 721667413561299547799,
   unpack 73 1 8769297562620396747009,
   unpack 67 1 135295077458605431692,
   unpack 65 1 35805070712287235126,
   unpack 85 1 7104863562133769296098563,
   unpack 76 1 71293804596339920842536,
   unpack 74 1 856499396773726954016,
   unpack 69 1 533502617386630072325,
   unpack 66 1 9542779259186179159,
   unpack 63 1 2224449513287474246,
   unpack 61 1 265302428990684464,
   unpack 80 1 56072932136248960499901,
   unpack 76 1 60033027989416321583894,
   unpack 71 1 97344564018665183651,
   unpack 67 1 141435884935589420693,
   unpack 62 1 3988245386302216281,
   unpack 60 1 970091134583370004,
   unpack 58 1 58981277065277840,
   unpack 55 1 31576685676471546,
   unpack 80 1 177113970330549493100409,
   unpack 71 1 453852898631212420127,
   unpack 70 1 252453487012974416842,
   unpack 61 1 2036818352034643197,
   unpack 60 1 191244498133906848,
   unpack 54 1 2149195267317438,
   unpack 56 1 10898623808266764,
   unpack 52 1 3457699347878879,
   unpack 50 1 265518610351869,
   unpack 77 1 35321980123375041399992,
   unpack 71 1 1943776818790400651985,
   unpack 66 1 3878956426564281191,
   unpack 61 1 2268996298215967759,
   unpack 58 1 219178322778630075,
   unpack 55 1 34049286624195333,
   unpack 52 1 22093036240355,
   unpack 51 1 1705278439354201,
   unpack 45 1 33640785686906,
   unpack 46 1 68788408677149,
   unpack 76 1 16268085959011068894147,
   unpack 65 1 29439922817235965238,
   unpack 65 1 4347522565922907758,
   unpack 58 1 36191219447509453,
   unpack 56 1 8883094036093300,
   unpack 53 1 2046448180471418,
   unpack 52 1 1028327250001295,
   unpack 45 1 33355380448184,
   unpack 47 1 34260725231491,
   unpack 39 1 81087547801,
   unpack 43 1 1226071936716,
   unpack 73 1 1751123447976113740356,
   unpack 68 1 240754165752935960582,
   unpack 62 1 898837906155150147,
   unpack 59 1 482633715268646040,
   unpack 54 1 17223901492476139,
   unpack 52 1 3534134668571046,
   unpack 46 1 11434519913897,
   unpack 48 1 224274078720075,
   unpack 41 1 13623826472,
   unpack 43 1 8701615223135,
   unpack 37 1 110394408369,
   unpack 40 1 970720176268,
   unpack 71 1 90592266012583588125,
   unpack 67 1 123875726613416056801,
   unpack 62 1 933776504041346826,
   unpack 57 1 135621960872370526,
   unpack 53 1 1459940289985723,
   unpack 51 1 537825274366873,
   unpack 49 1 52133390936961,
   unpack 44 1 13913387118754,
   unpack 45 1 6759148413466,
   unpack 39 1 523983746539,
   unpack 41 1 488401100288,
   unpack 35 1 7183516647,
   unpack 38 1 49568988827,
   unpack 70 1 148491155564087803760,
   unpack 66 1 56528409615648689376,
   unpack 61 1 360073882689196528,
   unpack 57 1 123679426447789132,
   unpack 50 1 1113375771382319,
   unpack 49 1 472861724433774,
   unpack 47 1 29157773343218,
   unpack 46 1 58785290604250,
   unpack 43 1 1022334886320,
   unpack 42 1 3453478953818,
   unpack 38 1 49552935284,
   unpack 38 1 233606795978,
   unpack 33 1 6728297729,
   unpack 36 1 56568281820,
   unpack 69 1 46994637682214064083,
   unpack 65 1 29220325683037683373,
   unpack 60 1 111409345676726882,
   unpack 56 1 56722769016867404,
   unpack 52 1 1029590249429211,
   unpack 46 1 61261600272558,
   unpack 47 1 1435899741406,
   unpack 45 1 28403031082734,
   unpack 43 1 438543381476,
   unpack 40 1 964034055474,
   unpack 39 1 53481989957,
   unpack 30 1 993703727,
   unpack 36 1 11472410784,
   unpack 29 1 474274695,
   unpack 34 1 2849893052,
   unpack 68 1 9559042963026042710,
   unpack 64 1 15415729081599007513,
   unpack 59 1 49286463919381417,
   unpack 55 1 33811634932268283,
   unpack 50 1 139999904995994,
   unpack 49 1 508431815520112,
   unpack 47 1 28524717405407,
   unpack 45 1 30088716236109,
   unpack 42 1 260332137565,
   unpack 41 1 1666769563982,
   unpack 37 1 7226369715,
   unpack 37 1 107083447873,
   unpack 32 1 3415051975,
   unpack 34 1 16956435678,
   unpack 30 1 1072119837,
   unpack 33 1 6634045681,
   unpack 69 1 89207302628765813442,
   unpack 63 1 7024777171139137508,
   unpack 59 1 122857038571369916,
   unpack 54 1 15224360014598236,
   unpack 51 1 50562057273208,
   unpack 48 1 258268997539280,
   unpack 47 1 16466144916941,
   unpack 44 1 16478191542449,
   unpack 43 1 2197118124321,
   unpack 39 1 521932856381,
   unpack 38 1 38659228942,
   unpack 33 1 7709917005,
   unpack 35 1 7416961596,
   unpack 31 1 1902617711,
   unpack 33 1 1433558447,
   unpack 29 1 534030873,
   unpack 31 1 57115528,
   unpack 68 1 18709414885541914234,
   unpack 62 1 3669248649587860170,
   unpack 57 1 118566697991534,
   unpack 54 1 14619044089504667,
   unpack 50 1 23312840672323,
   unpack 49 1 447271757151116,
   unpack 46 1 4488099268936,
   unpack 44 1 17025605320509,
   unpack 42 1 1051841729701,
   unpack 40 1 890145614379,
   unpack 36 1 11556487518,
   unpack 36 1 55431519980,
   unpack 30 1 872279155,
   unpack 33 1 8290691371,
   unpack 30 1 192726218,
   unpack 32 1 3441362498,
   unpack 29 1 17057115,
   unpack 30 1 1034982739,
   unpack 69 1 131103313910543796812,
   unpack 61 1 1983840429659584561,
   unpack 57 1 28250254336450414,
   unpack 53 1 7610573340692836,
   unpack 51 1 423246085683019,
   unpack 48 1 234930448836249,
   unpack 46 1 3263567994944,
   unpack 44 1 14025811703187,
   unpack 42 1 898412929026,
   unpack 39 1 424880313271,
   unpack 37 1 13516854694,
   unpack 32 1 3601524634,
   unpack 34 1 2911231275,
   unpack 31 1 1687602350,
   unpack 32 1 483835082,
   unpack 30 1 860881170,
   unpack 31 1 528671480,
   unpack 29 1 431857698,
   unpack 29 1 49908863,
   unpack 68 1 30341313552707957881,
   unpack 59 1 540560116361979314,
   unpack 57 1 34752635757652070,
   unpack 53 1 7809773904307246,
   unpack 50 1 125967019952353,
   unpack 48 1 261633021458327,
   unpack 46 1 16615482494169,
   unpack 44 1 14098097389863,
   unpack 41 1 488124889368,
   unpack 39 1 482981980838,
   unpack 34 1 261665945,
   unpack 35 1 31720223979,
   unpack 29 1 531695100,
   unpack 33 1 7397558311,
   unpack 30 1 39793020,
   unpack 31 1 2143608993,
   unpack 30 1 261411830,
   unpack 30 1 917227113,
   unpack 28 1 53446852,
   unpack 29 1 404142872,
   unpack 68 1 32139508853988228507,
   unpack 59 1 446514085787562622,
   unpack 57 1 33938198952650794,
   unpack 53 1 7282202176357009,
   unpack 50 1 57562936019858,
   unpack 48 1 217835194034270,
   unpack 46 1 14460097851880,
   unpack 43 1 7543306277153,
   unpack 41 1 410974759862,
   unpack 37 1 135391780897,
   unpack 36 1 4852512304,
   unpack 31 1 1812484868,
   unpack 34 1 4127401762,
   unpack 31 1 2076960722,
   unpack 32 1 514247322,
   unpack 30 1 1035454293,
   unpack 31 1 529951983,
   unpack 29 1 485730076,
   unpack 29 1 65920370,
   unpack 28 1 222369061,
   unpack 29 1 133989639,
   unpack 67 1 13562894223034748077,
   unpack 61 1 2064963322102959049,
   unpack 56 1 5738019863971596,
   unpack 53 1 8129175366381773,
   unpack 50 1 142518236922528,
   unpack 48 1 227895170386939,
   unpack 45 1 3959092637629,
   unpack 43 1 7397608286335,
   unpack 40 1 249999644017,
   unpack 38 1 219564851782,
   unpack 33 1 951834741,
   unpack 35 1 25838073561,
   unpack 32 1 674177020,
   unpack 33 1 7426752806,
   unpack 32 1 782275960,
   unpack 32 1 3394530715,
   unpack 30 1 62002471,
   unpack 30 1 959797089,
   unpack 28 1 22047754,
   unpack 28 1 213373943,
   unpack 28 1 219737304,
   unpack 26 1 63932640,
   unpack 67 1 2303147088439851577,
   unpack 62 1 4095886084701107961,
   unpack 57 1 16179585264373017,
   unpack 54 1 14733433168547508,
   unpack 50 1 2974677665007,
   unpack 48 1 214863747392034,
   unpack 45 1 1459312265904,
   unpack 43 1 6945581529295,
   unpack 40 1 140681798318,
   unpack 37 1 109328962377,
   unpack 36 1 16756135314,
   unpack 33 1 6657609216,
   unpack 33 1 884486209,
   unpack 32 1 4015515391,
   unpack 33 1 2106130015,
   unpack 32 1 3318533792,
   unpack 31 1 214840078,
   unpack 30 1 1037300252,
   unpack 30 1 177277597,
   unpack 30 1 860611715,
   unpack 29 1 28622218,
   unpack 28 1 204859917,
   unpack 28 1 19110666,
   unpack 67 1 19110397189775649685,
   unpack 63 1 7044586393257481115,
   unpack 58 1 2586113334339921,
   unpack 55 1 30130192722665299,
   unpack 52 1 1090991229833175,
   unpack 48 1 275122443778408,
   unpack 46 1 10617693422380,
   unpack 44 1 13864972665825,
   unpack 41 1 330619605465,
   unpack 38 1 269546218913,
   unpack 36 1 15727062352,
   unpack 34 1 15644745174,
   unpack 30 1 35028216,
   unpack 32 1 3490181875,
   unpack 32 1 920522487,
   unpack 32 1 3386492324,
   unpack 31 1 357399170,
   unpack 30 1 893465225,
   unpack 28 1 62867038,
   unpack 27 1 10524601,
   unpack 29 1 422863759,
   unpack 29 1 93668196,
   unpack 30 1 963790386,
   unpack 29 1 62506449,
   unpack 68 1 63441698461349618785,
   unpack 64 1 14656380900596456218,
   unpack 60 1 238818835382627594,
   unpack 56 1 65609037070343197,
   unpack 53 1 1088715245609360,
   unpack 50 1 957269087703360,
   unpack 47 1 3297026435478,
   unpack 45 1 32041438986124,
   unpack 43 1 1433294337542,
   unpack 40 1 1042606196638,
   unpack 38 1 47278766966,
   unpack 35 1 32699899996,
   unpack 32 1 61026837,
   unpack 26 1 64289267,
   unpack 32 1 3553746472,
   unpack 28 1 36728629,
   unpack 32 1 433112985,
   unpack 31 1 1795225829,
   unpack 30 1 114217210,
   unpack 29 1 76433223,
   unpack 31 1 426165511,
   unpack 30 1 258220825,
   unpack 28 1 23452410,
   unpack 29 1 43243644,
   unpack 29 1 110271671,
   unpack 71 1 359647971548293007615,
   unpack 66 1 58614218073980047471,
   unpack 61 1 254938030161097366,
   unpack 58 1 224737525060962563,
   unpack 55 1 7678042896605489,
   unpack 52 1 3646871930002281,
   unpack 49 1 90706971602211,
   unpack 47 1 112006300315377,
   unpack 45 1 7481845385388,
   unpack 42 1 4181663825212,
   unpack 40 1 202903336418,
   unpack 38 1 224010187136,
   unpack 36 1 10827835119,
   unpack 33 1 7580200606,
   unpack 34 1 15106738969,
   unpack 34 1 2764477087,
   unpack 31 1 101126771,
   unpack 33 1 8322535861,
   unpack 32 1 919775199,
   unpack 32 1 217155654,
   unpack 31 1 2037768311,
   unpack 32 1 3779197998,
   unpack 34 1 1659432039,
   unpack 33 1 8156164578,
   unpack 35 1 31392250897,
   unpack 38 1 55475918560,
   unpack 74 1 3361197704120696906560,
   unpack 68 1 227115936415973492930,
   unpack 63 1 1575711620849596756,
   unpack 59 1 524178326597960020,
   unpack 56 1 4194568430688653,
   unpack 54 1 13684813483287509,
   unpack 51 1 511536444607793,
   unpack 48 1 259147442543210,
   unpack 46 1 3105475942681,
   unpack 44 1 16815404835435,
   unpack 42 1 142475931077,
   unpack 41 1 1866701217629,
   unpack 40 1 44101846746,
   unpack 40 1 1007113231769,
   unpack 40 1 126727549896,
   unpack 40 1 962972254596,
   unpack 40 1 123746250501,
   unpack 40 1 997303870757,
   unpack 40 1 114619236163,
   unpack 40 1 987123908689,
   unpack 40 1 121867778049,
   unpack 40 1 973645505066,
   unpack 40 1 147052146992,
   unpack 40 1 977664522116,
   unpack 41 1 450934855747,
   unpack 41 1 2140285856596,
   unpack 41 1 478226088737]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 54 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 54 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 54 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 54 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 54 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 54 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 54 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 54 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 54 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 54 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 54 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 54 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 54 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 54 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 54 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 54 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 54 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 54 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 54 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 54 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 54 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 54 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 54 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 54 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 54 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 54 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 54 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 54 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 54 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s54

namespace FermionOffset.Pt27s55

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 118 1 266153499473114484112975882535043072

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 112 1 272030413789079453159492276505928,
   unpack 107 1 40363945951619412515450773329336,
   unpack 102 1 3835755787782463060437669931985,
   unpack 104 1 4849797496871328782083508652590,
   unpack 95 1 33364345618810706528927391514,
   unpack 91 1 202194427570314018624472846,
   unpack 98 1 23519654706923710156848728969,
   unpack 92 1 4736777699404895962290130407,
   unpack 86 1 77143661702607464621383464,
   unpack 85 1 36107391202700585184350530,
   unpack 96 1 8780937520767408680579138060,
   unpack 87 1 9702892987394354630433171,
   unpack 85 1 349334330991716435487578,
   unpack 81 1 2289847889439549059758432,
   unpack 78 1 62020218765054774397999,
   unpack 93 1 1096146735825910851802694705,
   unpack 88 1 252623375380318141479918231,
   unpack 80 1 99954089877131531560295,
   unpack 80 1 967737118912718440341455,
   unpack 73 1 8561039121701812924688,
   unpack 72 1 3983362201836694526736,
   unpack 91 1 55649020584902959128435550,
   unpack 82 1 4533062846216946360321500,
   unpack 81 1 372694393521597569298482,
   unpack 76 1 60040877827895750292780,
   unpack 73 1 2116299765279851690228,
   unpack 69 1 80293057095556643264,
   unpack 67 1 2625599193874397835,
   unpack 87 1 7540799646542222789567926,
   unpack 82 1 4054421645991851467746476,
   unpack 78 1 33054713694080904594026,
   unpack 74 1 16089176817262087006020,
   unpack 68 1 254826314009681562713,
   unpack 66 1 63281963654685514365,
   unpack 64 1 3273239430928639784,
   unpack 61 1 1992321627179143048,
   unpack 87 1 33238481646903543850207083,
   unpack 78 1 21207274419683147493669,
   unpack 76 1 866647643131089044971,
   unpack 67 1 13091557634247908199,
   unpack 66 1 6099159584219003600,
   unpack 62 1 3672484712209192268,
   unpack 62 1 808888282345211792,
   unpack 59 1 433573462731964347,
   unpack 55 1 4122615106426654,
   unpack 83 1 1640179433694202617228186,
   unpack 78 1 277735504714186303012626,
   unpack 73 1 1894113436357765275324,
   unpack 69 1 456744836795042595314,
   unpack 64 1 16131252497410851998,
   unpack 62 1 3497914668568857381,
   unpack 58 1 27749322101092848,
   unpack 58 1 218543424394737412,
   unpack 54 1 16627617069418241,
   unpack 54 1 13937720239842237,
   unpack 82 1 1153369730165039200517919,
   unpack 76 1 64886541399516714560538,
   unpack 71 1 220488095838177747777,
   unpack 64 1 16724085979765922106,
   unpack 62 1 162973981405525639,
   unpack 60 1 221142148520900728,
   unpack 58 1 5292979900532698,
   unpack 53 1 1425443305151795,
   unpack 54 1 4364218692458769,
   unpack 46 1 13128376540868,
   unpack 50 1 147119987241113,
   unpack 79 1 44898555999696491664682,
   unpack 75 1 29519934617273208965066,
   unpack 69 1 39388906716859053125,
   unpack 65 1 30053853986641925957,
   unpack 60 1 1132218809873187932,
   unpack 58 1 254384195244669760,
   unpack 54 1 3094896975143374,
   unpack 54 1 16649584699598352,
   unpack 50 1 212323016687678,
   unpack 50 1 1036741799883205,
   unpack 45 1 5848933131946,
   unpack 47 1 125727867172233,
   unpack 78 1 51346214421411581403087,
   unpack 74 1 14947829986549491682918,
   unpack 68 1 21634341689729519814,
   unpack 63 1 8811598758215754821,
   unpack 59 1 49971002478066644,
   unpack 57 1 26131678463674966,
   unpack 56 1 14526818832528666,
   unpack 50 1 896749562920225,
   unpack 51 1 67221822977043,
   unpack 47 1 112565347215703,
   unpack 47 1 5514358369891,
   unpack 41 1 2021191524255,
   unpack 45 1 6662585994432,
   unpack 77 1 8141465825029434925894,
   unpack 73 1 7417233146535797572252,
   unpack 67 1 3778583340997749957,
   unpack 63 1 8694790910150036869,
   unpack 59 1 454544820816253026,
   unpack 56 1 64784328584994962,
   unpack 52 1 931341911407603,
   unpack 52 1 4449933480831848,
   unpack 49 1 98852716312931,
   unpack 49 1 422287385737868,
   unpack 44 1 3566812263847,
   unpack 45 1 31470296835371,
   unpack 41 1 1954544208687,
   unpack 43 1 7306247508975,
   unpack 76 1 7462955147189357123339,
   unpack 72 1 3864213975842472360845,
   unpack 67 1 26975548064704742200,
   unpack 62 1 3725736274624885520,
   unpack 58 1 29896231177334106,
   unpack 52 1 776954389853322,
   unpack 54 1 2615816949749595,
   unpack 51 1 1824387700727718,
   unpack 50 1 201569428564222,
   unpack 46 1 58416570249647,
   unpack 46 1 11214848713911,
   unpack 41 1 503716750441,
   unpack 43 1 993960150646,
   unpack 39 1 6609151556,
   unpack 41 1 209903889397,
   unpack 76 1 16563502869915754826472,
   unpack 71 1 2012937207916037038946,
   unpack 66 1 17175408501415178035,
   unpack 62 1 3635770369832024283,
   unpack 56 1 11023021994165972,
   unpack 56 1 58976092349284322,
   unpack 53 1 1919321729589196,
   unpack 52 1 3459847675281448,
   unpack 48 1 16237948362475,
   unpack 47 1 127197245347077,
   unpack 44 1 3799658286073,
   unpack 44 1 13622599971417,
   unpack 40 1 1015179731728,
   unpack 41 1 2149348753344,
   unpack 38 1 245198634801,
   unpack 40 1 902362397192,
   unpack 75 1 773096447545314614542,
   unpack 69 1 580733631134227330642,
   unpack 65 1 5676895678599407931,
   unpack 60 1 1027505508064311098,
   unpack 58 1 56478502866176613,
   unpack 55 1 28495906973428888,
   unpack 53 1 323235721001361,
   unpack 51 1 1717555006200789,
   unpack 49 1 92554761043877,
   unpack 46 1 53550963989144,
   unpack 45 1 7777396601540,
   unpack 40 1 1091317526752,
   unpack 42 1 1028254937842,
   unpack 36 1 54897736462,
   unpack 40 1 190668157238,
   unpack 37 1 111505524219,
   unpack 39 1 136723231400,
   unpack 75 1 8959778912127808302143,
   unpack 68 1 234982468838391170228,
   unpack 64 1 3823721753940788625,
   unpack 60 1 899676623027718160,
   unpack 57 1 11061297832769674,
   unpack 55 1 32055841242898818,
   unpack 53 1 2033096319861584,
   unpack 51 1 1796237093203421,
   unpack 48 1 35412205753604,
   unpack 46 1 63198970911181,
   unpack 43 1 931160587616,
   unpack 42 1 3940860052018,
   unpack 35 1 29110293172,
   unpack 40 1 866188064711,
   unpack 36 1 1924634577,
   unpack 38 1 265450959696,
   unpack 37 1 34244958886,
   unpack 37 1 119605011942,
   unpack 75 1 8431432941621891126264,
   unpack 67 1 114773016662733821304,
   unpack 63 1 1291603379683955416,
   unpack 59 1 529658187489651596,
   unpack 57 1 15019499149824576,
   unpack 54 1 17754805421959485,
   unpack 53 1 1868109115204133,
   unpack 50 1 994764891020927,
   unpack 48 1 26364562801632,
   unpack 45 1 31293701199060,
   unpack 44 1 3558260143641,
   unpack 40 1 945580171053,
   unpack 40 1 26566504144,
   unpack 36 1 56173090821,
   unpack 38 1 3269834048,
   unpack 36 1 57608836039,
   unpack 37 1 19219829467,
   unpack 34 1 13626595592,
   unpack 35 1 1182061525,
   unpack 75 1 9145098613987308037857,
   unpack 66 1 64244093572951374348,
   unpack 62 1 327971812435082124,
   unpack 60 1 885035880329719782,
   unpack 57 1 32112020129553527,
   unpack 55 1 28267020622471155,
   unpack 52 1 817907658292504,
   unpack 50 1 1030814478087132,
   unpack 47 1 15095731377540,
   unpack 46 1 53373591022440,
   unpack 42 1 896902089464,
   unpack 42 1 3530062331386,
   unpack 35 1 7095495291,
   unpack 39 1 547128626872,
   unpack 37 1 27581408467,
   unpack 38 1 244665733359,
   unpack 37 1 34184063564,
   unpack 37 1 107362225972,
   unpack 33 1 90138289,
   unpack 34 1 16503634492,
   unpack 74 1 501424169288492502858,
   unpack 66 1 73137714688815269604,
   unpack 63 1 2087319527195041446,
   unpack 60 1 873883705534435916,
   unpack 57 1 31621505590011035,
   unpack 54 1 15445215597789644,
   unpack 52 1 626350269084196,
   unpack 49 1 528032581376083,
   unpack 47 1 9180632908696,
   unpack 43 1 8093598618501,
   unpack 43 1 1371754427525,
   unpack 37 1 13194556907,
   unpack 40 1 109016568753,
   unpack 36 1 62808525761,
   unpack 38 1 3782162227,
   unpack 37 1 105072804021,
   unpack 37 1 19925823250,
   unpack 35 1 32748711443,
   unpack 36 1 14285656088,
   unpack 34 1 16989336768,
   unpack 35 1 5142315431,
   unpack 74 1 4506045907029879491454,
   unpack 68 1 243158874404889649608,
   unpack 63 1 952088170028509692,
   unpack 60 1 1028149729542215829,
   unpack 57 1 31592876715179238,
   unpack 54 1 14985740519975228,
   unpack 51 1 27119004827907,
   unpack 49 1 522669023933908,
   unpack 46 1 8031569029480,
   unpack 44 1 16391693982107,
   unpack 40 1 29117054809,
   unpack 41 1 2018182133446,
   unpack 34 1 15308510066,
   unpack 39 1 514995809290,
   unpack 36 1 13623497532,
   unpack 38 1 235945533617,
   unpack 35 1 2014035234,
   unpack 36 1 64095120027,
   unpack 34 1 15496223398,
   unpack 34 1 13308020282,
   unpack 33 1 7240984181,
   unpack 35 1 27862971362,
   unpack 74 1 3160113747967440288143,
   unpack 69 1 455086226403666548643,
   unpack 64 1 2160146401146056537,
   unpack 60 1 1147123182216935598,
   unpack 57 1 13182926358806244,
   unpack 54 1 15976740261212675,
   unpack 52 1 953822062575961,
   unpack 49 1 489534159597661,
   unpack 47 1 25384271115077,
   unpack 43 1 7518130260296,
   unpack 43 1 2116657719419,
   unpack 38 1 240777401993,
   unpack 40 1 197581719712,
   unpack 37 1 132037527711,
   unpack 39 1 124527257948,
   unpack 37 1 115264141283,
   unpack 37 1 15317705949,
   unpack 35 1 33105901509,
   unpack 36 1 16987805973,
   unpack 33 1 7020246408,
   unpack 35 1 7260609599,
   unpack 33 1 631627039,
   unpack 34 1 3824634967,
   unpack 73 1 1912196726336757622559,
   unpack 69 1 492603154912869399147,
   unpack 65 1 4649266340299340008,
   unpack 61 1 2156167355079380235,
   unpack 58 1 39939483305040316,
   unpack 55 1 31639055329265301,
   unpack 52 1 133895362845675,
   unpack 50 1 968407773334779,
   unpack 48 1 64646031321313,
   unpack 45 1 29701579890292,
   unpack 43 1 1226861494256,
   unpack 40 1 1076688104706,
   unpack 37 1 129240152512,
   unpack 38 1 232246867586,
   unpack 38 1 63837222944,
   unpack 38 1 240206884024,
   unpack 37 1 1840842182,
   unpack 36 1 61524999122,
   unpack 36 1 14141918144,
   unpack 35 1 7525988875,
   unpack 34 1 13267719594,
   unpack 35 1 6954363169,
   unpack 37 1 106750099813,
   unpack 37 1 13934619951,
   unpack 74 1 2079841654545413078940,
   unpack 70 1 1040095164781011913805,
   unpack 66 1 7468497580059616384,
   unpack 62 1 4492405672708045294,
   unpack 59 1 22637328297678218,
   unpack 57 1 111653832727326382,
   unpack 54 1 3410209911606786,
   unpack 51 1 2123124941118811,
   unpack 49 1 63084230530636,
   unpack 46 1 69651194562962,
   unpack 44 1 2131710823418,
   unpack 42 1 4253358152688,
   unpack 39 1 9125020923,
   unpack 38 1 40448588127,
   unpack 38 1 244909772272,
   unpack 34 1 13312806553,
   unpack 39 1 113270471605,
   unpack 38 1 233948291503,
   unpack 37 1 12413809614,
   unpack 36 1 58423733925,
   unpack 37 1 8164785206,
   unpack 33 1 7142034614,
   unpack 38 1 12393224695,
   unpack 37 1 128978242171,
   unpack 38 1 268212787051,
   unpack 78 1 58643541818539304052320,
   unpack 72 1 4217211732950361119765,
   unpack 68 1 70382072590553372582,
   unpack 64 1 15326527428948785255,
   unpack 61 1 397495577166636611,
   unpack 58 1 249554335412439492,
   unpack 55 1 3752048057697785,
   unpack 53 1 6950523120724154,
   unpack 50 1 34487297357404,
   unpack 48 1 246096106096243,
   unpack 46 1 15710030543404,
   unpack 43 1 8549481300825,
   unpack 43 1 2127693680982,
   unpack 40 1 1080664332972,
   unpack 41 1 1875528564093,
   unpack 39 1 54067601700,
   unpack 38 1 65291923792,
   unpack 39 1 538284903733,
   unpack 38 1 35725668641,
   unpack 39 1 123174591060,
   unpack 38 1 249756777958,
   unpack 39 1 542532545521,
   unpack 40 1 192556507824,
   unpack 39 1 528554214430,
   unpack 42 1 3566601505315,
   unpack 43 1 794371889789,
   unpack 80 1 34322054105047634966962,
   unpack 74 1 16133869000785616916837,
   unpack 69 1 61426441596716339698,
   unpack 66 1 56182830910638096230,
   unpack 62 1 10793620432790126,
   unpack 60 1 884432134635425325,
   unpack 57 1 26929117786007200,
   unpack 54 1 16245386590200877,
   unpack 52 1 574416856703305,
   unpack 50 1 1071553368926089,
   unpack 49 1 126589022205010,
   unpack 47 1 132114656057066,
   unpack 47 1 31336325402444,
   unpack 46 1 69157241095523,
   unpack 46 1 7520790227693,
   unpack 46 1 62376680630658,
   unpack 46 1 6164997982128,
   unpack 46 1 64332229562552,
   unpack 46 1 5623130807181,
   unpack 46 1 65022377124426,
   unpack 46 1 6131355015456,
   unpack 46 1 62154922089038,
   unpack 46 1 9264314210584,
   unpack 46 1 66821601497557,
   unpack 47 1 22002921684871,
   unpack 47 1 132712888063206,
   unpack 46 1 7221043048383]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 55 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 55 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 55 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 55 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 55 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 55 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 55 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 55 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 55 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 55 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 55 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 55 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 55 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 55 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 55 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 55 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 55 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 55 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 55 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 55 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 55 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 55 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 55 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 55 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 55 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 55 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 55 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 55 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 55 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s55

namespace FermionOffset.Pt27s56

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 118 1 266153499473114484112975882535043072

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 112 1 227393688193946703631092605380052,
   unpack 106 1 2419100935745458919332570155774,
   unpack 101 1 2512078831239737839005494317393,
   unpack 104 1 5028149817288624793923404093566,
   unpack 95 1 38819112223905840238851836613,
   unpack 91 1 436470970746631727694452336,
   unpack 99 1 156678837161324239739274003017,
   unpack 93 1 7521453752687271868273572524,
   unpack 87 1 141244913355616084037179262,
   unpack 85 1 38221358199241717407259190,
   unpack 96 1 8487450085950926041334548226,
   unpack 88 1 38251939024163405618013865,
   unpack 86 1 19089540829499101211802615,
   unpack 81 1 2147158582152439393035348,
   unpack 78 1 55604963065400970844295,
   unpack 93 1 1489490625480890350032227479,
   unpack 88 1 241567512602797662642263497,
   unpack 80 1 53258900991241164170264,
   unpack 80 1 950778430647524658739297,
   unpack 73 1 7152951348152173920776,
   unpack 72 1 4017163808123437896438,
   unpack 91 1 121084160303803724106132910,
   unpack 82 1 3691800986837744207019669,
   unpack 81 1 419951696573441491208943,
   unpack 76 1 60128101034518973554399,
   unpack 73 1 1909154241965324604431,
   unpack 69 1 120248914149346538195,
   unpack 67 1 19865187645346747337,
   unpack 87 1 20555629193323191239231502,
   unpack 82 1 4203848309896654850222546,
   unpack 78 1 37004813695392393018332,
   unpack 74 1 16127172647153124000785,
   unpack 67 1 144768921481665503256,
   unpack 66 1 59806592717241879243,
   unpack 63 1 211577042431032031,
   unpack 61 1 1811304727033727778,
   unpack 86 1 2441411345470706063284431,
   unpack 74 1 3623176838150856400487,
   unpack 76 1 4035317606946605289583,
   unpack 68 1 244581794547733748909,
   unpack 66 1 12094635299412011610,
   unpack 60 1 978707783172224807,
   unpack 61 1 155228598786836371,
   unpack 58 1 286171140835608822,
   unpack 55 1 3065212199099650,
   unpack 83 1 1213273446349853194675906,
   unpack 78 1 291526918395350061607924,
   unpack 73 1 2062187250279039163425,
   unpack 69 1 447127924487046166727,
   unpack 64 1 15857111660727562183,
   unpack 61 1 2219700535149412612,
   unpack 56 1 15687494533862824,
   unpack 58 1 225384945641052982,
   unpack 54 1 16712007510942157,
   unpack 54 1 14371931430758854,
   unpack 82 1 826758512780108956521133,
   unpack 76 1 63150146930292723089191,
   unpack 71 1 235935192600299258242,
   unpack 63 1 7238960159076830452,
   unpack 63 1 1620678941883207370,
   unpack 60 1 75383280880539608,
   unpack 58 1 247457616446372,
   unpack 53 1 108571070169179,
   unpack 54 1 3828824517813813,
   unpack 44 1 3341661611735,
   unpack 50 1 108812133936859,
   unpack 80 1 288758126283656911008120,
   unpack 75 1 29853766419617128287759,
   unpack 69 1 96458563321709303642,
   unpack 65 1 34341033856658377699,
   unpack 61 1 2294264402074238559,
   unpack 59 1 436144793364602662,
   unpack 52 1 18066058639673,
   unpack 54 1 16106770298164793,
   unpack 50 1 211713876731875,
   unpack 50 1 1038839356724214,
   unpack 45 1 1784010181941,
   unpack 47 1 121915512467190,
   unpack 78 1 49902339148938280874651,
   unpack 74 1 14886510637563531918104,
   unpack 68 1 39539689479278021311,
   unpack 63 1 7911425014400622360,
   unpack 59 1 27273241721682230,
   unpack 57 1 21097539226624848,
   unpack 56 1 15449093053903646,
   unpack 46 1 58931023342173,
   unpack 51 1 126875441698578,
   unpack 46 1 68849586818217,
   unpack 47 1 6832944656164,
   unpack 40 1 47756837036,
   unpack 45 1 8088684226745,
   unpack 77 1 11871854772393013170664,
   unpack 72 1 4627424690420058265314,
   unpack 67 1 15903966103496697401,
   unpack 63 1 8453390041808394867,
   unpack 59 1 502121413009345614,
   unpack 56 1 69357547520035689,
   unpack 52 1 1006579172403606,
   unpack 52 1 4026694033257080,
   unpack 49 1 73021582793986,
   unpack 48 1 255621772657594,
   unpack 44 1 1679611419364,
   unpack 45 1 29139700694662,
   unpack 40 1 1029417096470,
   unpack 43 1 6776426426710,
   unpack 76 1 1301877769228033732062,
   unpack 71 1 2253107001915876239521,
   unpack 67 1 33262618616744241202,
   unpack 61 1 1740432928943670121,
   unpack 58 1 39835697949492068,
   unpack 49 1 522186959295331,
   unpack 54 1 3515905905840808,
   unpack 50 1 1116786607614100,
   unpack 50 1 259073487747981,
   unpack 46 1 60811489412402,
   unpack 46 1 14379387983415,
   unpack 41 1 524827072661,
   unpack 43 1 1543165557819,
   unpack 39 1 134951349974,
   unpack 41 1 423182500094,
   unpack 75 1 2402110571245029572583,
   unpack 71 1 1804376830361672004937,
   unpack 65 1 6218017951318493689,
   unpack 61 1 1984969049254527887,
   unpack 56 1 13909106177243310,
   unpack 56 1 56220698094013148,
   unpack 52 1 145743422527416,
   unpack 51 1 2044557926892139,
   unpack 48 1 28328548421383,
   unpack 47 1 117587376773394,
   unpack 44 1 4096660311273,
   unpack 43 1 8272724203517,
   unpack 39 1 509952031514,
   unpack 41 1 1900400717841,
   unpack 37 1 120059156303,
   unpack 39 1 517452953143,
   unpack 75 1 4144232306655282617498,
   unpack 69 1 504828321153850507227,
   unpack 64 1 996565943297026057,
   unpack 59 1 522199717377828038,
   unpack 58 1 63111919335073104,
   unpack 54 1 17792184522350045,
   unpack 53 1 1258182785503105,
   unpack 50 1 1030814790986825,
   unpack 49 1 121387086160063,
   unpack 45 1 34527468604068,
   unpack 44 1 446445387262,
   unpack 40 1 943308732002,
   unpack 41 1 175307649741,
   unpack 36 1 64401827747,
   unpack 39 1 17331382860,
   unpack 36 1 67369931248,
   unpack 38 1 48047936695,
   unpack 75 1 7323501737467615762854,
   unpack 67 1 121609098086287540057,
   unpack 63 1 406686217228296350,
   unpack 59 1 530807058662166476,
   unpack 57 1 14888516998364079,
   unpack 55 1 29544474501818612,
   unpack 52 1 319617177154682,
   unpack 51 1 1697146228557255,
   unpack 48 1 54677306352849,
   unpack 46 1 60962854786473,
   unpack 43 1 1632388046132,
   unpack 42 1 3792980978875,
   unpack 35 1 33306766665,
   unpack 39 1 532643241860,
   unpack 36 1 10527863518,
   unpack 38 1 221018115272,
   unpack 36 1 16037051522,
   unpack 36 1 61646018470,
   unpack 75 1 7985732430729265918590,
   unpack 66 1 65738234866101311076,
   unpack 63 1 1994621160083899730,
   unpack 59 1 524282202029302592,
   unpack 57 1 16021819779304760,
   unpack 54 1 15873895754833798,
   unpack 53 1 2245295634783630,
   unpack 50 1 907797363670152,
   unpack 48 1 38927076396419,
   unpack 45 1 29099143840742,
   unpack 44 1 4180671489523,
   unpack 39 1 516548603596,
   unpack 40 1 112093251392,
   unpack 36 1 56489177209,
   unpack 38 1 32369047496,
   unpack 36 1 55415976623,
   unpack 36 1 1954075440,
   unpack 32 1 3599783784,
   unpack 34 1 1024759061,
   unpack 74 1 3072897567187848745936,
   unpack 67 1 110771208491552905002,
   unpack 62 1 921150417045112376,
   unpack 60 1 873183528591786284,
   unpack 57 1 32407964350000928,
   unpack 54 1 17319220131943881,
   unpack 52 1 1056434240871357,
   unpack 50 1 948468917500640,
   unpack 47 1 20509417028163,
   unpack 45 1 32490150945944,
   unpack 42 1 1011898223460,
   unpack 41 1 2113354392987,
   unpack 36 1 51596332069,
   unpack 39 1 457598197073,
   unpack 36 1 6939016063,
   unpack 37 1 130805508771,
   unpack 35 1 183213743,
   unpack 36 1 54942234736,
   unpack 34 1 3532620210,
   unpack 34 1 15090731109,
   unpack 74 1 4294138966978464125735,
   unpack 67 1 112599261739722946752,
   unpack 62 1 145582960467272545,
   unpack 60 1 893338415909669833,
   unpack 57 1 33746878479336412,
   unpack 54 1 14012306665335732,
   unpack 52 1 926291935614928,
   unpack 49 1 500127804034298,
   unpack 47 1 18277881426496,
   unpack 44 1 13738956870598,
   unpack 43 1 2035374904610,
   unpack 38 1 239943993879,
   unpack 40 1 238449100200,
   unpack 36 1 60292203047,
   unpack 38 1 44136813371,
   unpack 36 1 54101899833,
   unpack 36 1 9513488098,
   unpack 33 1 7409155580,
   unpack 34 1 2157710908,
   unpack 33 1 7068877252,
   unpack 34 1 849480427,
   unpack 73 1 1757299454512016460765,
   unpack 67 1 142360625611996428464,
   unpack 63 1 674685884377152967,
   unpack 60 1 1049772098660979377,
   unpack 56 1 890926388068587,
   unpack 54 1 13960220474243967,
   unpack 51 1 254540302451123,
   unpack 49 1 516311520280075,
   unpack 46 1 10553022843264,
   unpack 44 1 15533266415558,
   unpack 41 1 287033266021,
   unpack 41 1 1745261437665,
   unpack 35 1 5982312885,
   unpack 39 1 434853399674,
   unpack 36 1 10446752469,
   unpack 37 1 128104380100,
   unpack 34 1 1306992701,
   unpack 35 1 33890425321,
   unpack 32 1 3562075867,
   unpack 33 1 7984253012,
   unpack 33 1 8046109260,
   unpack 34 1 16526580301,
   unpack 74 1 4526340369850113547218,
   unpack 68 1 264203110408675392330,
   unpack 64 1 2031696980997048479,
   unpack 60 1 1149849982533581911,
   unpack 57 1 19220529425245733,
   unpack 54 1 15373833390832630,
   unpack 51 1 54017363837588,
   unpack 49 1 503326168309264,
   unpack 47 1 32463280871258,
   unpack 43 1 8692276521115,
   unpack 42 1 434637532764,
   unpack 38 1 242820754866,
   unpack 39 1 57337185975,
   unpack 37 1 106123488050,
   unpack 38 1 42610910767,
   unpack 36 1 61775800946,
   unpack 36 1 4533037870,
   unpack 35 1 26343275783,
   unpack 34 1 87391098,
   unpack 32 1 4249417650,
   unpack 34 1 827719011,
   unpack 30 1 41117400,
   unpack 34 1 301671561,
   unpack 73 1 2346275129429749281981,
   unpack 69 1 469994236146445646808,
   unpack 65 1 5837389855187850429,
   unpack 61 1 2174577623430731150,
   unpack 58 1 38177974259002813,
   unpack 55 1 29733050252020582,
   unpack 52 1 211721047299090,
   unpack 50 1 947533737539689,
   unpack 47 1 10629737368137,
   unpack 45 1 28017044898403,
   unpack 43 1 2155710853310,
   unpack 40 1 900024029973,
   unpack 37 1 108289139641,
   unpack 36 1 68461133668,
   unpack 37 1 22056960296,
   unpack 37 1 129753356672,
   unpack 37 1 26104657128,
   unpack 36 1 53091733235,
   unpack 35 1 6597708634,
   unpack 33 1 835154301,
   unpack 33 1 7406264334,
   unpack 33 1 445394105,
   unpack 36 1 60007040806,
   unpack 36 1 11300568240,
   unpack 75 1 6054211632030830160601,
   unpack 70 1 1022294804128749589619,
   unpack 66 1 11089514131067175095,
   unpack 62 1 4511918644896989798,
   unpack 59 1 33655486485481202,
   unpack 56 1 70561524480879303,
   unpack 54 1 4376141381562127,
   unpack 51 1 1914703379993409,
   unpack 49 1 116767736611309,
   unpack 46 1 53786455733022,
   unpack 43 1 180562476038,
   unpack 42 1 3688484125015,
   unpack 39 1 14361548861,
   unpack 37 1 26046142194,
   unpack 38 1 221095593494,
   unpack 36 1 14411079841,
   unpack 38 1 31339143419,
   unpack 37 1 124275094712,
   unpack 37 1 31867504993,
   unpack 34 1 14345034592,
   unpack 36 1 8478543739,
   unpack 35 1 32795791157,
   unpack 38 1 60024400978,
   unpack 34 1 15206446651,
   unpack 39 1 421729531376,
   unpack 77 1 94784255092405911640,
   unpack 72 1 3919013311894604273367,
   unpack 67 1 7917486721167286949,
   unpack 64 1 14861827385847884195,
   unpack 61 1 521606393844749813,
   unpack 58 1 221595852074996584,
   unpack 55 1 8722757033211617,
   unpack 52 1 3768901328770436,
   unpack 50 1 253297595804546,
   unpack 47 1 126488534020718,
   unpack 45 1 8010486364021,
   unpack 43 1 7290473398799,
   unpack 42 1 726498885681,
   unpack 40 1 1056772302205,
   unpack 40 1 865605996779,
   unpack 38 1 14068121738,
   unpack 37 1 27093790111,
   unpack 38 1 265960354020,
   unpack 37 1 24270780717,
   unpack 36 1 12888455392,
   unpack 35 1 4725367634,
   unpack 38 1 260028266438,
   unpack 38 1 5281699429,
   unpack 37 1 119533128694,
   unpack 40 1 1070536647157,
   unpack 40 1 15371381463,
   unpack 80 1 213324049111406528028223,
   unpack 74 1 14598316503989659288238,
   unpack 69 1 110872712421091620371,
   unpack 65 1 34523145310559025584,
   unpack 62 1 499938903556852711,
   unpack 59 1 524532093474452502,
   unpack 56 1 5485037742016661,
   unpack 54 1 13662487029428088,
   unpack 51 1 32695611495749,
   unpack 50 1 881337931239747,
   unpack 48 1 24524363972385,
   unpack 47 1 112917316730336,
   unpack 46 1 8065573673414,
   unpack 46 1 58289668408886,
   unpack 46 1 15468060355132,
   unpack 46 1 54266192984083,
   unpack 46 1 15827256290630,
   unpack 46 1 54563059323311,
   unpack 46 1 15245086556447,
   unpack 46 1 55439681906395,
   unpack 46 1 15751559363157,
   unpack 46 1 53330829637138,
   unpack 46 1 17405506556895,
   unpack 46 1 57452423068563,
   unpack 46 1 3508788157006,
   unpack 46 1 65307755488070,
   unpack 45 1 3667059091298]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 56 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 56 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 56 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 56 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 56 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 56 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 56 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 56 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 56 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 56 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 56 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 56 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 56 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 56 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 56 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 56 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 56 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 56 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 56 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 56 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 56 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 56 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 56 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 56 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 56 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 56 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 56 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 56 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 56 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s56

namespace FermionOffset.Pt27s57

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 118 1 266153499473114484112975882535043072

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 112 1 216140483280298320791270065148011,
   unpack 106 1 137957029027748792883901913333,
   unpack 102 1 3865909558734355443517138435735,
   unpack 103 1 361000690393098190903350743614,
   unpack 95 1 38211168337590034255074115520,
   unpack 91 1 528069301097832753198817330,
   unpack 98 1 1198642632105044529911652640,
   unpack 93 1 7493826801054295961925533218,
   unpack 87 1 143549859153993641412515779,
   unpack 85 1 37566025208909888002971992,
   unpack 96 1 4705019914022556978138464597,
   unpack 89 1 75297525625428795139841802,
   unpack 86 1 16723609284688609563062641,
   unpack 81 1 1998152147390044247722320,
   unpack 78 1 68700866931194933970607,
   unpack 93 1 1884521731897678912717606465,
   unpack 88 1 233296142642281590875503752,
   unpack 81 1 392564882999264373677786,
   unpack 79 1 604082802572766344417960,
   unpack 71 1 2261634292544100180829,
   unpack 72 1 3763508206099535659326,
   unpack 91 1 128555988804616603134139583,
   unpack 80 1 1124401187350937381799767,
   unpack 81 1 448639434620053882860313,
   unpack 75 1 37570576920768200697937,
   unpack 73 1 2125585292137093780938,
   unpack 69 1 131361025852424785240,
   unpack 67 1 30347067199845404772,
   unpack 87 1 37085749195721021864668656,
   unpack 82 1 4130518878754289136438966,
   unpack 78 1 40938021740935764601847,
   unpack 74 1 15176085833302067598157,
   unpack 65 1 35514226727121722781,
   unpack 65 1 31387159154946452551,
   unpack 63 1 1144418852757979058,
   unpack 61 1 1800605726347195388,
   unpack 86 1 7235557927971633731447666,
   unpack 77 1 149006095163095946243230,
   unpack 76 1 4385707778592525005791,
   unpack 69 1 496825437447039084005,
   unpack 65 1 3597679128256151109,
   unpack 56 1 14193269338666218,
   unpack 61 1 441646252115540133,
   unpack 58 1 270213881349682111,
   unpack 56 1 15710104155558356,
   unpack 83 1 895420659617661305832988,
   unpack 78 1 287138430563952212700826,
   unpack 73 1 1702172190231467109451,
   unpack 69 1 445786240182777156146,
   unpack 64 1 15482486985971273114,
   unpack 61 1 1921972510755088372,
   unpack 51 1 2187794722102680,
   unpack 58 1 223607985833592397,
   unpack 54 1 16166293797679338,
   unpack 54 1 14030630045906696,
   unpack 82 1 610605622347537043271587,
   unpack 76 1 65336673990999629730755,
   unpack 71 1 158000482639831549770,
   unpack 62 1 278265536086905511,
   unpack 63 1 1409294234177416728,
   unpack 60 1 15904202784415012,
   unpack 59 1 137052711053560153,
   unpack 54 1 3301438796471135,
   unpack 54 1 3618285963616524,
   unpack 47 1 2827183018695,
   unpack 50 1 122439551522125,
   unpack 80 1 249643052459771480457142,
   unpack 75 1 31839854920683255100447,
   unpack 69 1 55397318623895519331,
   unpack 65 1 33968397843425804771,
   unpack 62 1 3615648861361497227,
   unpack 58 1 285514059639333946,
   unpack 53 1 1228789073157074,
   unpack 54 1 16321321295074933,
   unpack 47 1 4135047940184,
   unpack 50 1 1108181794309911,
   unpack 43 1 1367506855905,
   unpack 47 1 124830514671525,
   unpack 78 1 62837412518113535432986,
   unpack 74 1 14557958875587606842702,
   unpack 68 1 18115854690555897554,
   unpack 63 1 6982526051320150910,
   unpack 58 1 40229005282293418,
   unpack 56 1 6969047855324023,
   unpack 55 1 1232010165820789,
   unpack 49 1 549196010200106,
   unpack 51 1 281012640504122,
   unpack 47 1 111431509585093,
   unpack 47 1 10655467044300,
   unpack 41 1 2153026550802,
   unpack 45 1 8539282739432,
   unpack 77 1 30351244640768617510203,
   unpack 72 1 4379169481628687726968,
   unpack 67 1 13319849783299376530,
   unpack 62 1 4449078544421078727,
   unpack 58 1 257247751827115184,
   unpack 56 1 59057436307469870,
   unpack 53 1 2148962077528504,
   unpack 52 1 3751312899069201,
   unpack 49 1 103572012856502,
   unpack 48 1 251819944547470,
   unpack 44 1 1974453586343,
   unpack 45 1 28034869559873,
   unpack 36 1 53291336945,
   unpack 42 1 4213304383012,
   unpack 76 1 18411299701845057990827,
   unpack 71 1 2325907519638638431864,
   unpack 66 1 7211854207788140814,
   unpack 60 1 1022101108205738512,
   unpack 58 1 69456097843409319,
   unpack 54 1 15450398595758109,
   unpack 54 1 4167582284264380,
   unpack 50 1 1124745344651932,
   unpack 49 1 263663980351,
   unpack 46 1 63410321880608,
   unpack 46 1 15453714984026,
   unpack 39 1 522734849209,
   unpack 43 1 1735131260650,
   unpack 38 1 55177131241,
   unpack 41 1 528371563411,
   unpack 75 1 4472573134118779652534,
   unpack 70 1 1139855620065564906474,
   unpack 65 1 8449510147342712045,
   unpack 61 1 1799978405192823719,
   unpack 56 1 12093704881713463,
   unpack 56 1 54080563223240621,
   unpack 52 1 353069539967298,
   unpack 51 1 1884854884838293,
   unpack 48 1 51014358445678,
   unpack 47 1 115073215711117,
   unpack 43 1 14820578179,
   unpack 43 1 8081269558759,
   unpack 37 1 25046961987,
   unpack 41 1 1794177791755,
   unpack 33 1 1868196158,
   unpack 39 1 482870524779,
   unpack 75 1 5144868403586829860113,
   unpack 68 1 255537464226611629789,
   unpack 64 1 1482684546847960276,
   unpack 58 1 285688797903096747,
   unpack 58 1 70962673475843716,
   unpack 54 1 16738042225259039,
   unpack 53 1 1972181831118987,
   unpack 50 1 947215078437550,
   unpack 48 1 13791076955300,
   unpack 45 1 34020507717737,
   unpack 44 1 1693079182321,
   unpack 41 1 1713858024765,
   unpack 41 1 315337495266,
   unpack 38 1 206376101773,
   unpack 39 1 82281649051,
   unpack 37 1 112020844595,
   unpack 37 1 187930731,
   unpack 74 1 919690497351453217982,
   unpack 66 1 64974361215436572245,
   unpack 63 1 1728954946707665776,
   unpack 59 1 506353551922580139,
   unpack 57 1 20432203850371382,
   unpack 55 1 27719226883709099,
   unpack 52 1 564534686166817,
   unpack 50 1 1033449188481812,
   unpack 48 1 65068778203469,
   unpack 46 1 58036526639339,
   unpack 43 1 1684984016850,
   unpack 42 1 3457664464814,
   unpack 38 1 59632640727,
   unpack 39 1 458724419069,
   unpack 36 1 4174320852,
   unpack 37 1 121581399143,
   unpack 35 1 4195312378,
   unpack 35 1 31459908589,
   unpack 74 1 1659814355020860393051,
   unpack 67 1 123498486731394326966,
   unpack 62 1 865161377172322402,
   unpack 59 1 526185695739674056,
   unpack 57 1 21805860990853682,
   unpack 54 1 14641574223842571,
   unpack 52 1 422051523335467,
   unpack 49 1 539148352578053,
   unpack 48 1 60951758146877,
   unpack 45 1 26919949387702,
   unpack 43 1 264765362358,
   unpack 39 1 535278419914,
   unpack 40 1 160871885784,
   unpack 36 1 63347108200,
   unpack 38 1 58875693183,
   unpack 36 1 55456774998,
   unpack 36 1 11775714010,
   unpack 31 1 203372878,
   unpack 33 1 1284532198,
   unpack 74 1 3980050121779517505170,
   unpack 67 1 119658164248226647624,
   unpack 62 1 1089821630518419651,
   unpack 59 1 560578638538200941,
   unpack 56 1 1920900846407300,
   unpack 54 1 16042320638260488,
   unpack 51 1 157107553877333,
   unpack 50 1 884367636791831,
   unpack 47 1 29182258724866,
   unpack 45 1 31337433922859,
   unpack 42 1 1088615665181,
   unpack 41 1 1993672564326,
   unpack 34 1 13513151600,
   unpack 39 1 426699157586,
   unpack 36 1 16679663786,
   unpack 37 1 115441459468,
   unpack 35 1 8182685019,
   unpack 35 1 31521346310,
   unpack 33 1 826253388,
   unpack 34 1 14677679291,
   unpack 73 1 1145269837245456585520,
   unpack 66 1 68442172611386455261,
   unpack 63 1 1952606916935663672,
   unpack 59 1 542399533616806400,
   unpack 56 1 4676820798027929,
   unpack 53 1 8037458274143507,
   unpack 51 1 120437658546512,
   unpack 49 1 456943369272470,
   unpack 47 1 30546001115355,
   unpack 44 1 13850291585621,
   unpack 42 1 91548269436,
   unpack 39 1 435318608613,
   unpack 39 1 29315514076,
   unpack 36 1 54828704532,
   unpack 37 1 3023481890,
   unpack 35 1 31718775743,
   unpack 35 1 1919934334,
   unpack 30 1 42394068,
   unpack 33 1 1863153090,
   unpack 31 1 1772345294,
   unpack 34 1 2660428227,
   unpack 72 1 965718523119269941967,
   unpack 67 1 135654814171049158997,
   unpack 63 1 131286335401406382,
   unpack 60 1 961447657814849319,
   unpack 56 1 9354471644801283,
   unpack 53 1 7793973472728938,
   unpack 51 1 396925383011923,
   unpack 49 1 464496674685512,
   unpack 46 1 13335655772206,
   unpack 44 1 14387285431301,
   unpack 41 1 304727829871,
   unpack 40 1 989839199611,
   unpack 33 1 1387093099,
   unpack 38 1 237562282889,
   unpack 35 1 8265535390,
   unpack 37 1 107178731523,
   unpack 32 1 3280223678,
   unpack 35 1 28287035967,
   unpack 31 1 1739475345,
   unpack 33 1 8154163423,
   unpack 33 1 7238550515,
   unpack 34 1 13668056655,
   unpack 73 1 622564040598307649040,
   unpack 68 1 278898022429450702227,
   unpack 64 1 2256983798929415015,
   unpack 60 1 1105387150071807966,
   unpack 57 1 32900586109321762,
   unpack 54 1 14069091145745112,
   unpack 51 1 227588687669021,
   unpack 49 1 468445183788906,
   unpack 46 1 6056285540399,
   unpack 44 1 13505931788219,
   unpack 42 1 850220136878,
   unpack 35 1 27384878231,
   unpack 39 1 133279721912,
   unpack 31 1 2117970614,
   unpack 37 1 3987737427,
   unpack 35 1 26411888470,
   unpack 36 1 13158946803,
   unpack 32 1 3776999433,
   unpack 35 1 8325430889,
   unpack 32 1 907931387,
   unpack 35 1 7904560876,
   unpack 32 1 419139201,
   unpack 34 1 4221197359,
   unpack 74 1 4106354180548326403798,
   unpack 69 1 522086719312694723688,
   unpack 65 1 7539392866044905463,
   unpack 61 1 2112680383562926444,
   unpack 58 1 52540708031357771,
   unpack 55 1 27624935362403075,
   unpack 52 1 542961004330506,
   unpack 50 1 874971700606463,
   unpack 47 1 21985466111211,
   unpack 45 1 26979722372075,
   unpack 42 1 795970446679,
   unpack 40 1 827825492981,
   unpack 33 1 786301513,
   unpack 36 1 64965210051,
   unpack 35 1 7819680021,
   unpack 37 1 117620677207,
   unpack 36 1 5535698049,
   unpack 35 1 33869354333,
   unpack 33 1 2122120452,
   unpack 33 1 7218468499,
   unpack 32 1 518338476,
   unpack 32 1 3295073235,
   unpack 35 1 29071696237,
   unpack 34 1 2735960972,
   unpack 75 1 2718459673628960717282,
   unpack 70 1 1069296382780360055837,
   unpack 66 1 15599387718649354618,
   unpack 62 1 4220321804988665772,
   unpack 59 1 89196734825545407,
   unpack 56 1 60358311881655024,
   unpack 53 1 922143474085959,
   unpack 50 1 1055959093811776,
   unpack 48 1 15081444581155,
   unpack 45 1 27365049955304,
   unpack 43 1 1915228956259,
   unpack 42 1 3321538606602,
   unpack 39 1 59129879607,
   unpack 37 1 133720497396,
   unpack 36 1 63078759949,
   unpack 34 1 15907866231,
   unpack 38 1 18004265220,
   unpack 37 1 131823860120,
   unpack 37 1 29730940626,
   unpack 37 1 118369130559,
   unpack 37 1 22017009234,
   unpack 37 1 116951829894,
   unpack 37 1 15880881972,
   unpack 36 1 63625215433,
   unpack 37 1 109188323288,
   unpack 78 1 70665057596286570316590,
   unpack 72 1 3751185225519007022464,
   unpack 67 1 20258253768596325189,
   unpack 63 1 8881705616299223680,
   unpack 60 1 157143405646871732,
   unpack 57 1 122228041846004889,
   unpack 54 1 3862816351774759,
   unpack 51 1 2097571681670755,
   unpack 49 1 90077678956140,
   unpack 47 1 107277922218836,
   unpack 44 1 706371576806,
   unpack 43 1 7202406772368,
   unpack 41 1 66377456906,
   unpack 39 1 512146984856,
   unpack 38 1 256538770942,
   unpack 36 1 12880796473,
   unpack 36 1 13427000200,
   unpack 37 1 121410665869,
   unpack 36 1 3503864109,
   unpack 37 1 115283397071,
   unpack 36 1 8892895333,
   unpack 36 1 62797229814,
   unpack 37 1 1403036029,
   unpack 39 1 416067681464,
   unpack 39 1 466071788288,
   unpack 35 1 30372481269,
   unpack 80 1 235555759255257174940687,
   unpack 73 1 8874902774649133627196,
   unpack 69 1 141211400211944945694,
   unpack 65 1 29669648598225229636,
   unpack 62 1 1123077663665664155,
   unpack 59 1 447638982456339553,
   unpack 56 1 16732022438242719,
   unpack 53 1 7834046733406997,
   unpack 51 1 332453893771460,
   unpack 49 1 527612997587871,
   unpack 48 1 57766611966733,
   unpack 46 1 68642710605380,
   unpack 46 1 14271620689405,
   unpack 45 1 34202879009477,
   unpack 45 1 3217510821587,
   unpack 45 1 32715527192106,
   unpack 45 1 3861105189843,
   unpack 45 1 30619253678702,
   unpack 45 1 3677747579460,
   unpack 45 1 30641395953838,
   unpack 45 1 4416344842859,
   unpack 45 1 28980385120972,
   unpack 45 1 6344811103970,
   unpack 45 1 32309095284128,
   unpack 46 1 15296443043358,
   unpack 45 1 32167144048579,
   unpack 44 1 454873487581]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 57 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 57 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 57 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 57 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 57 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 57 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 57 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 57 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 57 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 57 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 57 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 57 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 57 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 57 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 57 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 57 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 57 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 57 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 57 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 57 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 57 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 57 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 57 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 57 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 57 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 57 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 57 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 57 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 57 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s57

namespace FermionOffset.Pt27s58

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 114 1 20384593717069655257060992658440192

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 109 1 81910286909840712869807073470678,
   unpack 103 1 1466172723618652278000141338324,
   unpack 98 1 276201790140987346779721611566,
   unpack 100 1 153584427680573525072962279934,
   unpack 93 1 7613821067415895722351445407,
   unpack 88 1 74300774307801508662861092,
   unpack 95 1 1900376863574852699596085152,
   unpack 89 1 606214146781873703044111141,
   unpack 84 1 17162246636697701443475707,
   unpack 82 1 4433647186073931211271352,
   unpack 93 1 1637169946838450828786162263,
   unpack 86 1 16666928593244750850101468,
   unpack 82 1 469918016176057709621005,
   unpack 77 1 145400966859235152089522,
   unpack 74 1 703532938171223749194,
   unpack 89 1 62431539259880790065558147,
   unpack 84 1 15934975283978619813934775,
   unpack 78 1 73875175347921978678721,
   unpack 76 1 65199927695126576342192,
   unpack 68 1 233640901195489140489,
   unpack 68 1 267498632046402917238,
   unpack 88 1 50382218206592255147217912,
   unpack 78 1 275542058489419484983203,
   unpack 77 1 6110466756808744812610,
   unpack 72 1 4133618343623740921888,
   unpack 69 1 8588440114930204566,
   unpack 65 1 4938528487942163695,
   unpack 63 1 1547853921467670133,
   unpack 84 1 3562680101640321920467568,
   unpack 79 1 517371430010781683306913,
   unpack 74 1 196047937596578041804,
   unpack 71 1 1875098219746069612063,
   unpack 63 1 8909475237080173509,
   unpack 62 1 4141291294894500203,
   unpack 57 1 12009062404279373,
   unpack 58 1 223242244987715518,
   unpack 83 1 2192342771479644460058790,
   unpack 75 1 34653547799766860479046,
   unpack 73 1 1814728288416976235913,
   unpack 66 1 66932162642714564126,
   unpack 63 1 2227635819658206903,
   unpack 58 1 32181834441212174,
   unpack 57 1 25711296639717903,
   unpack 55 1 32266011546118431,
   unpack 53 1 1694775116341833,
   unpack 80 1 179454159483786185523784,
   unpack 75 1 32859040696676171902076,
   unpack 69 1 59381523473202369911,
   unpack 65 1 36628115945109039478,
   unpack 61 1 1918248185297708765,
   unpack 58 1 244116165468090740,
   unpack 54 1 14397966149076975,
   unpack 54 1 17398468206928630,
   unpack 50 1 940133366989119,
   unpack 50 1 1055787101784635,
   unpack 78 1 35936383481724933460020,
   unpack 73 1 7553844860377550685182,
   unpack 67 1 8000622299971135821,
   unpack 61 1 2230567748468645813,
   unpack 60 1 268061908873309054,
   unpack 57 1 18814397737277303,
   unpack 55 1 4902515769438818,
   unpack 49 1 130997640410654,
   unpack 50 1 48295151052714,
   unpack 45 1 28299403465576,
   unpack 47 1 30461935252481,
   unpack 76 1 4417438477273164343631,
   unpack 71 1 2188336893823772342178,
   unpack 65 1 6500504920437867462,
   unpack 62 1 4284618047667249715,
   unpack 58 1 285486018955330885,
   unpack 55 1 33093160005749589,
   unpack 47 1 22470511435722,
   unpack 51 1 1783104103659794,
   unpack 47 1 31142873543878,
   unpack 47 1 112230440521372,
   unpack 42 1 104825689582,
   unpack 43 1 8039756595702,
   unpack 75 1 7278370888011356226527,
   unpack 70 1 994973400060879659208,
   unpack 65 1 8401785882820410299,
   unpack 59 1 434668215960174230,
   unpack 56 1 8146892762080216,
   unpack 53 1 346896380125746,
   unpack 52 1 716451576083812,
   unpack 46 1 54833991872220,
   unpack 48 1 61730572525095,
   unpack 43 1 7673200706127,
   unpack 44 1 3328265347574,
   unpack 38 1 18060285498,
   unpack 41 1 437138044408,
   unpack 74 1 4040818658454620678372,
   unpack 69 1 447676578537376983019,
   unpack 63 1 410833163387330311,
   unpack 60 1 867788606238240060,
   unpack 55 1 35734963217882181,
   unpack 53 1 7281013314692306,
   unpack 49 1 137086892117481,
   unpack 48 1 260851919146460,
   unpack 46 1 16829110298391,
   unpack 44 1 17243346535867,
   unpack 41 1 393484226348,
   unpack 41 1 1861738404488,
   unpack 32 1 615125329,
   unpack 39 1 421054746368,
   unpack 73 1 792760676418219615110,
   unpack 67 1 121442006031269004108,
   unpack 63 1 1585373992704082429,
   unpack 55 1 7148749183491278,
   unpack 55 1 7383823783322031,
   unpack 49 1 528693972229021,
   unpack 50 1 221525309860636,
   unpack 47 1 110983914935191,
   unpack 46 1 13622345737099,
   unpack 42 1 4265610619075,
   unpack 42 1 668853634760,
   unpack 34 1 926119921,
   unpack 39 1 97446819419,
   unpack 30 1 971979280,
   unpack 37 1 29474326116,
   unpack 72 1 852142395804508987267,
   unpack 66 1 63238374520222242291,
   unpack 61 1 390545722811847752,
   unpack 57 1 109884523278188756,
   unpack 53 1 378967830804904,
   unpack 52 1 3541137971817423,
   unpack 49 1 129004378200017,
   unpack 47 1 127086640623956,
   unpack 44 1 402908693012,
   unpack 43 1 7982395570698,
   unpack 40 1 185120134543,
   unpack 39 1 528817533638,
   unpack 35 1 4084321111,
   unpack 37 1 108029764308,
   unpack 33 1 2080467228,
   unpack 35 1 28713847450,
   unpack 72 1 1162363867179199594786,
   unpack 65 1 27913013301044510893,
   unpack 60 1 145083238778722274,
   unpack 55 1 35660214136055428,
   unpack 54 1 1838642038945812,
   unpack 51 1 1695081926524780,
   unpack 49 1 71748673163991,
   unpack 46 1 64752877948371,
   unpack 45 1 6190962099599,
   unpack 42 1 3606648390058,
   unpack 41 1 481501976363,
   unpack 37 1 117312503302,
   unpack 37 1 13316915898,
   unpack 34 1 14510260084,
   unpack 35 1 4828879013,
   unpack 32 1 4162062827,
   unpack 33 1 937529498,
   unpack 71 1 325028182379688734255,
   unpack 63 1 7202358066494718058,
   unpack 59 1 38288802616175615,
   unpack 56 1 62545099834559125,
   unpack 54 1 4258871991320101,
   unpack 51 1 1930815434425001,
   unpack 48 1 23310342693251,
   unpack 47 1 108517724536763,
   unpack 44 1 2646208678480,
   unpack 42 1 4128752970382,
   unpack 39 1 69336175071,
   unpack 38 1 248883036359,
   unpack 34 1 1083500380,
   unpack 35 1 31273035229,
   unpack 33 1 1800114827,
   unpack 33 1 7898652664,
   unpack 30 1 92038655,
   unpack 31 1 1806376308,
   unpack 71 1 485826231851276443211,
   unpack 62 1 4540154377809094896,
   unpack 59 1 77636510311992147,
   unpack 56 1 60729875118450022,
   unpack 54 1 4154903275138917,
   unpack 50 1 1020145394750612,
   unpack 49 1 138931230114006,
   unpack 46 1 58822197639215,
   unpack 44 1 1578167325167,
   unpack 41 1 1992956866839,
   unpack 40 1 236545877155,
   unpack 36 1 59199010922,
   unpack 36 1 8454454687,
   unpack 33 1 6526184675,
   unpack 34 1 3142814463,
   unpack 32 1 3721900183,
   unpack 32 1 821920965,
   unpack 29 1 417599538,
   unpack 30 1 257659168,
   unpack 70 1 291903126538698007306,
   unpack 63 1 8117271729333095014,
   unpack 59 1 134661726829359932,
   unpack 56 1 67784117215956937,
   unpack 53 1 1312794991396176,
   unpack 50 1 1108019727002260,
   unpack 48 1 61924246308629,
   unpack 46 1 61009701078449,
   unpack 43 1 312702662622,
   unpack 41 1 2137274518130,
   unpack 38 1 8109173502,
   unpack 37 1 128083367317,
   unpack 33 1 1007822208,
   unpack 35 1 25873849547,
   unpack 32 1 686293695,
   unpack 32 1 4284970625,
   unpack 30 1 197526449,
   unpack 31 1 1770445500,
   unpack 29 1 53287559,
   unpack 31 1 1661391375,
   unpack 69 1 35038577789949538410,
   unpack 63 1 8397832138200172197,
   unpack 59 1 44810013842646732,
   unpack 56 1 68889189604015319,
   unpack 53 1 1384471209796613,
   unpack 50 1 872393972308185,
   unpack 48 1 56769504693874,
   unpack 45 1 34771752725952,
   unpack 43 1 435342081506,
   unpack 40 1 1071881978015,
   unpack 39 1 93626775265,
   unpack 36 1 54625606642,
   unpack 36 1 16653748409,
   unpack 32 1 3917282707,
   unpack 34 1 4019506517,
   unpack 31 1 1883651911,
   unpack 31 1 109589667,
   unpack 28 1 20674815,
   unpack 28 1 31593235,
   unpack 26 1 54597926,
   unpack 30 1 139934012,
   unpack 69 1 130134019852186166370,
   unpack 64 1 14608966175962825160,
   unpack 60 1 192543282125877600,
   unpack 57 1 112630171387586702,
   unpack 53 1 1785496291751144,
   unpack 50 1 888295679105618,
   unpack 47 1 12282690106955,
   unpack 46 1 53150601949211,
   unpack 43 1 1983687943328,
   unpack 41 1 1672206809266,
   unpack 38 1 68073351838,
   unpack 37 1 110132037859,
   unpack 31 1 30530334,
   unpack 34 1 17018834010,
   unpack 31 1 341539398,
   unpack 33 1 7077379071,
   unpack 29 1 32759058,
   unpack 31 1 2105341238,
   unpack 29 1 124205245,
   unpack 30 1 1042809308,
   unpack 27 1 19664755,
   unpack 30 1 884651835,
   unpack 70 1 266451328718294312514,
   unpack 65 1 27840430137625549846,
   unpack 61 1 572434820977070399,
   unpack 57 1 120484174605371721,
   unpack 53 1 846491769591690,
   unpack 50 1 977756844976095,
   unpack 48 1 64395612757224,
   unpack 45 1 34940711817428,
   unpack 43 1 1467465309600,
   unpack 40 1 1007837108515,
   unpack 38 1 38786154534,
   unpack 34 1 4000145440,
   unpack 35 1 6410573077,
   unpack 31 1 118108222,
   unpack 34 1 3859297413,
   unpack 31 1 2101085660,
   unpack 32 1 499414315,
   unpack 30 1 977930601,
   unpack 31 1 366816360,
   unpack 30 1 876661414,
   unpack 31 1 523948913,
   unpack 29 1 437600358,
   unpack 29 1 16165973,
   unpack 70 1 214466479290847798566,
   unpack 65 1 35854741350404862908,
   unpack 61 1 221363481887349573,
   unpack 58 1 222109216602658175,
   unpack 54 1 1564692583043064,
   unpack 51 1 1963290217677997,
   unpack 48 1 11862755685172,
   unpack 46 1 61164839175081,
   unpack 43 1 681982103204,
   unpack 41 1 1676480110784,
   unpack 38 1 33683258119,
   unpack 36 1 56605381686,
   unpack 29 1 31740722,
   unpack 33 1 7801311805,
   unpack 31 1 271609221,
   unpack 33 1 7584658831,
   unpack 33 1 1860710670,
   unpack 32 1 3707371357,
   unpack 29 1 43787475,
   unpack 30 1 852415812,
   unpack 30 1 210420908,
   unpack 27 1 112222977,
   unpack 31 1 2058982066,
   unpack 30 1 163871756,
   unpack 72 1 98440712309039227595,
   unpack 67 1 112122736924272628092,
   unpack 62 1 485431958021159684,
   unpack 59 1 452146248831744357,
   unpack 55 1 362846565131935,
   unpack 52 1 4112931657929248,
   unpack 49 1 39579345176725,
   unpack 47 1 110393031330571,
   unpack 44 1 1563966024755,
   unpack 41 1 1778147803937,
   unpack 39 1 102880610108,
   unpack 38 1 207631605546,
   unpack 36 1 14177873715,
   unpack 33 1 7709606478,
   unpack 31 1 2077536624,
   unpack 30 1 214536479,
   unpack 34 1 3102771942,
   unpack 33 1 8173851602,
   unpack 33 1 1282136953,
   unpack 32 1 3244419181,
   unpack 32 1 79341218,
   unpack 33 1 7687213822,
   unpack 33 1 1252528845,
   unpack 32 1 351304601,
   unpack 32 1 4011910404,
   unpack 74 1 3010804368424476754470,
   unpack 68 1 249356082859374876952,
   unpack 63 1 75772156609718624,
   unpack 60 1 948514710788829379,
   unpack 57 1 32721935756642148,
   unpack 53 1 8524239408760585,
   unpack 50 1 160628215070340,
   unpack 48 1 212305832714060,
   unpack 45 1 3526867574155,
   unpack 43 1 7380789563767,
   unpack 41 1 475938490408,
   unpack 39 1 533109662281,
   unpack 37 1 1179510777,
   unpack 36 1 54205277458,
   unpack 34 1 14503243691,
   unpack 29 1 6338340,
   unpack 32 1 573704103,
   unpack 33 1 6788157807,
   unpack 33 1 1318160315,
   unpack 34 1 13846752629,
   unpack 33 1 796219279,
   unpack 30 1 816326364,
   unpack 32 1 788916658,
   unpack 34 1 16980689330,
   unpack 35 1 2179765323,
   unpack 36 1 55532158901,
   unpack 75 1 531121818422288649522,
   unpack 69 1 571295588202209595928,
   unpack 65 1 5700839033944500054,
   unpack 61 1 2137484129340146227,
   unpack 58 1 26287952785748226,
   unpack 55 1 31674463819780368,
   unpack 52 1 614780914311521,
   unpack 49 1 537839315060870,
   unpack 47 1 10566842937638,
   unpack 46 1 54995540857527,
   unpack 44 1 1860525399639,
   unpack 43 1 6823437972563,
   unpack 42 1 732120878917,
   unpack 42 1 3332774964039,
   unpack 41 1 88352562636,
   unpack 41 1 2029869622028,
   unpack 41 1 188999316080,
   unpack 41 1 2000966404005,
   unpack 41 1 190234791453,
   unpack 41 1 2016409836909,
   unpack 41 1 211207195514,
   unpack 41 1 1958291501143,
   unpack 41 1 242974646659,
   unpack 41 1 2129539632802,
   unpack 42 1 937929934270,
   unpack 42 1 3317194663556,
   unpack 41 1 106087782590]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 58 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 58 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 58 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 58 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 58 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 58 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 58 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 58 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 58 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 58 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 58 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 58 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 58 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 58 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 58 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 58 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 58 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 58 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 58 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 58 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 58 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 58 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 58 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 58 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 58 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 58 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 58 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 58 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 58 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s58

namespace FermionOffset.Pt27s59

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 118 1 266153499473114484112975882535043072

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 112 1 147978864187623855972877665729908,
   unpack 106 1 5862282403427292451971460427037,
   unpack 101 1 2393195271346420953048164955951,
   unpack 103 1 271824915710166870153332434880,
   unpack 96 1 67620703117208800448971753592,
   unpack 91 1 351934305028790873744544742,
   unpack 99 1 128357109800271181896316180876,
   unpack 93 1 8267643985203767293013517014,
   unpack 87 1 150160102261285275851065822,
   unpack 86 1 59277800126240768218799830,
   unpack 96 1 7519377964779958572841483960,
   unpack 89 1 82073718510024946614257128,
   unpack 85 1 1383925247120933800826234,
   unpack 80 1 1206415481235539326496407,
   unpack 78 1 66918694597187371230869,
   unpack 92 1 489468874891343453736332294,
   unpack 87 1 129342644902510186769691104,
   unpack 81 1 234281267635417195447095,
   unpack 79 1 545999706183135362123781,
   unpack 70 1 103595382833147401354,
   unpack 71 1 2154204928477803511644,
   unpack 91 1 247384932141966651898981077,
   unpack 81 1 2193626174899549529887643,
   unpack 81 1 565761038738488404742071,
   unpack 75 1 34056593398252210152518,
   unpack 73 1 2031663543732978408501,
   unpack 68 1 32292943595577618291,
   unpack 66 1 15485226576289121821,
   unpack 87 1 8214206021953095711489341,
   unpack 82 1 4745487204761031845125750,
   unpack 78 1 74572425034276253252948,
   unpack 74 1 16454068210895845237096,
   unpack 66 1 71445209870653306616,
   unpack 66 1 57320670050791336794,
   unpack 61 1 2082470766100606093,
   unpack 61 1 2036632956480686458,
   unpack 86 1 16176245827576983918420037,
   unpack 79 1 543719423401459531086802,
   unpack 76 1 11555990748508682751567,
   unpack 70 1 1000968111769868915005,
   unpack 66 1 3256255051700036462,
   unpack 62 1 262852967678131475,
   unpack 60 1 172930187000326618,
   unpack 58 1 256686903069301254,
   unpack 56 1 943718870489954,
   unpack 83 1 937064673947778371850092,
   unpack 78 1 282407123300343474459239,
   unpack 72 1 321110131390647749260,
   unpack 69 1 485237561964747335574,
   unpack 64 1 16761831746970367718,
   unpack 61 1 2191650223817451238,
   unpack 57 1 133093475876301858,
   unpack 58 1 220304678091295176,
   unpack 51 1 2108581999284041,
   unpack 53 1 8701407431813332,
   unpack 81 1 283307692302284159443757,
   unpack 76 1 65884331622011458855004,
   unpack 71 1 572885198431976966149,
   unpack 65 1 33082874292891376507,
   unpack 63 1 1750228238748110167,
   unpack 60 1 91718396813973740,
   unpack 58 1 30003082539320288,
   unpack 50 1 178792743449071,
   unpack 54 1 4435864637398461,
   unpack 48 1 232175060940860,
   unpack 50 1 222112116551258,
   unpack 80 1 271161192877542643671057,
   unpack 75 1 28522745231535815221938,
   unpack 68 1 63534661375005034973,
   unpack 66 1 57086750997355858796,
   unpack 62 1 3673990271960780764,
   unpack 59 1 433877813263920151,
   unpack 49 1 526119195658752,
   unpack 54 1 15563802955586806,
   unpack 50 1 126002924927662,
   unpack 50 1 970406905310098,
   unpack 46 1 9847869444494,
   unpack 46 1 66332859802519,
   unpack 78 1 11742621103137603479914,
   unpack 73 1 7753081623254538123888,
   unpack 68 1 55974953309073213561,
   unpack 59 1 565158826232937586,
   unpack 60 1 250852882040240624,
   unpack 57 1 33373723246510630,
   unpack 55 1 4651711990748978,
   unpack 48 1 265523007734572,
   unpack 51 1 445127583562869,
   unpack 46 1 63794915092709,
   unpack 47 1 22514810887566,
   unpack 42 1 1002316442475,
   unpack 44 1 3409030093049,
   unpack 77 1 26290414948531951348507,
   unpack 71 1 2316834721186764956352,
   unpack 66 1 4335819382789558647,
   unpack 62 1 4403967651907301297,
   unpack 58 1 252051299994320951,
   unpack 56 1 60242575426052035,
   unpack 52 1 904285800479535,
   unpack 51 1 2102236950108623,
   unpack 49 1 124551849444094,
   unpack 48 1 213110867369822,
   unpack 44 1 2907256089693,
   unpack 44 1 15200671700200,
   unpack 40 1 203210178484,
   unpack 42 1 3349083266010,
   unpack 76 1 637941973262744688601,
   unpack 70 1 906243547578309391752,
   unpack 66 1 13255393876763529659,
   unpack 58 1 56851810749129551,
   unpack 58 1 32641193500733308,
   unpack 52 1 3456301628075951,
   unpack 53 1 1590520618614015,
   unpack 49 1 562141916235808,
   unpack 49 1 100002554164928,
   unpack 45 1 32817574314841,
   unpack 45 1 5955548444182,
   unpack 40 1 866238455733,
   unpack 42 1 807919580790,
   unpack 36 1 57743761863,
   unpack 39 1 5227978140,
   unpack 75 1 59587659887098948809,
   unpack 69 1 443776040331694390209,
   unpack 64 1 1675584106471343464,
   unpack 60 1 894927938599147617,
   unpack 57 1 21220260181789005,
   unpack 55 1 28696297866660486,
   unpack 52 1 775374157555175,
   unpack 51 1 1707856466041786,
   unpack 48 1 46939495371560,
   unpack 47 1 110150013650576,
   unpack 43 1 334546413407,
   unpack 42 1 4201153902747,
   unpack 38 1 44995338724,
   unpack 39 1 543686820238,
   unpack 36 1 8481351600,
   unpack 38 1 216419879105,
   unpack 75 1 5786364666050777356007,
   unpack 67 1 132135900658542227868,
   unpack 63 1 184853307381451939,
   unpack 59 1 447446635407604730,
   unpack 57 1 4527031397264391,
   unpack 53 1 8054355738203232,
   unpack 52 1 838514896095413,
   unpack 48 1 257887663589503,
   unpack 47 1 5486826995575,
   unpack 43 1 7625289859060,
   unpack 43 1 518704945901,
   unpack 41 1 1767839198182,
   unpack 41 1 476170879412,
   unpack 37 1 130752806226,
   unpack 38 1 60285398131,
   unpack 34 1 16137873147,
   unpack 36 1 11705252168,
   unpack 74 1 3069840517326201697326,
   unpack 67 1 113329836285426224802,
   unpack 62 1 334173372667927549,
   unpack 59 1 559410307380840365,
   unpack 57 1 27066644089829548,
   unpack 54 1 16185909512601089,
   unpack 51 1 11967740728215,
   unpack 50 1 934079317719373,
   unpack 47 1 3241551348152,
   unpack 46 1 56507180267335,
   unpack 43 1 2040357876185,
   unpack 41 1 1917868300841,
   unpack 32 1 3748001306,
   unpack 38 1 228453791742,
   unpack 36 1 15305252288,
   unpack 36 1 59062629533,
   unpack 33 1 711626370,
   unpack 34 1 13253711668,
   unpack 73 1 271603874217079542741,
   unpack 67 1 113180275683163620587,
   unpack 62 1 245040381163101937,
   unpack 59 1 558870562866144797,
   unpack 57 1 28131206577306987,
   unpack 53 1 7887422766969124,
   unpack 51 1 40777730170870,
   unpack 49 1 433709876311189,
   unpack 47 1 18102057576143,
   unpack 44 1 14070599323827,
   unpack 42 1 72109238854,
   unpack 40 1 912557962638,
   unpack 39 1 20550342205,
   unpack 36 1 52171954647,
   unpack 36 1 6801826462,
   unpack 33 1 8375355603,
   unpack 35 1 8132474193,
   unpack 30 1 1042651963,
   unpack 33 1 36562120,
   unpack 73 1 2274214677935142836637,
   unpack 67 1 113393753805043759439,
   unpack 62 1 451309962717851159,
   unpack 60 1 897200398885705366,
   unpack 56 1 5721133674412185,
   unpack 53 1 8795226234387074,
   unpack 51 1 443110674687299,
   unpack 49 1 511607620649164,
   unpack 47 1 33918919119290,
   unpack 45 1 28147166037494,
   unpack 42 1 897867122824,
   unpack 40 1 973107031546,
   unpack 35 1 7337875486,
   unpack 37 1 130220839779,
   unpack 34 1 1603928408,
   unpack 36 1 52074722552,
   unpack 31 1 195536934,
   unpack 34 1 13921912040,
   unpack 32 1 731214145,
   unpack 34 1 12919489797,
   unpack 72 1 189912317010095509235,
   unpack 66 1 72479874753876237601,
   unpack 63 1 2055608682701059944,
   unpack 60 1 904704415491086876,
   unpack 56 1 5125134536542699,
   unpack 53 1 7200750840668607,
   unpack 51 1 422552573719588,
   unpack 48 1 273175483334772,
   unpack 46 1 1687788408043,
   unpack 44 1 13676200618517,
   unpack 42 1 726782036584,
   unpack 39 1 548531069404,
   unpack 39 1 92781889991,
   unpack 32 1 587472558,
   unpack 36 1 2014764626,
   unpack 33 1 7716970003,
   unpack 34 1 1835000545,
   unpack 33 1 8151158499,
   unpack 32 1 617824150,
   unpack 33 1 6484326606,
   unpack 32 1 622464693,
   unpack 72 1 1129093572103900739292,
   unpack 67 1 122491170529998817992,
   unpack 63 1 1093663099991928407,
   unpack 60 1 928930644643552602,
   unpack 56 1 9587490093649201,
   unpack 53 1 7334503652332495,
   unpack 51 1 522728435444541,
   unpack 49 1 459065776070142,
   unpack 46 1 8995578987575,
   unpack 44 1 15124775200814,
   unpack 41 1 459869971777,
   unpack 40 1 826486536813,
   unpack 32 1 1034844076,
   unpack 37 1 129028974459,
   unpack 33 1 41521503,
   unpack 36 1 56300659870,
   unpack 32 1 263550827,
   unpack 35 1 27112652360,
   unpack 31 1 65166568,
   unpack 34 1 14804254148,
   unpack 29 1 67001517,
   unpack 33 1 8164519061,
   unpack 73 1 1959454088963923303071,
   unpack 68 1 230730015211331548357,
   unpack 63 1 127297331207475352,
   unpack 60 1 981000020371448583,
   unpack 56 1 3458056147295910,
   unpack 53 1 7833794145944382,
   unpack 51 1 516448791870698,
   unpack 48 1 242973288993103,
   unpack 46 1 11229601057127,
   unpack 43 1 8469732855084,
   unpack 41 1 482810086320,
   unpack 37 1 124528498018,
   unpack 37 1 5176446499,
   unpack 32 1 4098855188,
   unpack 36 1 9167606357,
   unpack 31 1 1808690426,
   unpack 36 1 10781224253,
   unpack 35 1 6049850574,
   unpack 35 1 3410126923,
   unpack 33 1 635019046,
   unpack 34 1 1699473981,
   unpack 32 1 330372184,
   unpack 33 1 56235823,
   unpack 74 1 4241071495021646156145,
   unpack 69 1 444598963057501995058,
   unpack 64 1 2845158095885834637,
   unpack 61 1 1872908416449623328,
   unpack 57 1 11183332213236316,
   unpack 54 1 15706472962126903,
   unpack 51 1 89750425910903,
   unpack 49 1 481343829661922,
   unpack 46 1 3906802714300,
   unpack 43 1 7649906762430,
   unpack 41 1 197720673816,
   unpack 38 1 210999248312,
   unpack 37 1 10166252450,
   unpack 34 1 13076519052,
   unpack 32 1 674019221,
   unpack 36 1 57872465332,
   unpack 35 1 1680296968,
   unpack 34 1 16004037224,
   unpack 35 1 8357641145,
   unpack 33 1 1550918602,
   unpack 35 1 8117593877,
   unpack 33 1 7617043446,
   unpack 33 1 7611352382,
   unpack 34 1 15857358288,
   unpack 76 1 14701163590965969187533,
   unpack 70 1 921631033126188582223,
   unpack 65 1 5163483046742419934,
   unpack 62 1 3729302505964683617,
   unpack 58 1 13163590867727504,
   unpack 55 1 32465890103452393,
   unpack 52 1 464035500955264,
   unpack 49 1 546079229964753,
   unpack 47 1 20902412269001,
   unpack 44 1 15956604400497,
   unpack 42 1 1050849468529,
   unpack 41 1 1877947432779,
   unpack 36 1 888097357,
   unpack 37 1 120020588876,
   unpack 37 1 21688141194,
   unpack 36 1 54620759453,
   unpack 35 1 26878565334,
   unpack 38 1 257121068296,
   unpack 36 1 58708931361,
   unpack 37 1 121421517143,
   unpack 34 1 3947002757,
   unpack 37 1 128684709751,
   unpack 33 1 6645880971,
   unpack 36 1 53691863212,
   unpack 33 1 46888252,
   unpack 77 1 26320617134811875502449,
   unpack 71 1 2139592964325548110377,
   unpack 67 1 36013463459635673466,
   unpack 63 1 7662209063291320851,
   unpack 60 1 255431327609200976,
   unpack 56 1 62588604309679953,
   unpack 53 1 1750988598933704,
   unpack 51 1 1739950975773883,
   unpack 48 1 28711494280211,
   unpack 46 1 58542443183568,
   unpack 44 1 1854077898320,
   unpack 42 1 3999806635618,
   unpack 41 1 480566135752,
   unpack 39 1 459145407626,
   unpack 37 1 130865815837,
   unpack 37 1 113260318989,
   unpack 36 1 52401852301,
   unpack 37 1 125816432602,
   unpack 33 1 8528499753,
   unpack 38 1 219985562006,
   unpack 34 1 3580259799,
   unpack 35 1 34061681159,
   unpack 36 1 15468625418,
   unpack 37 1 130359542382,
   unpack 39 1 57149721676,
   unpack 36 1 66532086029,
   unpack 78 1 28842762669210032413576,
   unpack 73 1 7671299072374859742844,
   unpack 68 1 615723439424423856,
   unpack 64 1 17693591197327114981,
   unpack 61 1 424533707414131394,
   unpack 58 1 280282388349871931,
   unpack 55 1 4268775001292328,
   unpack 52 1 3571277657862067,
   unpack 51 1 534310073405151,
   unpack 49 1 440158460562416,
   unpack 47 1 26871986867310,
   unpack 45 1 34896626334101,
   unpack 45 1 4817111828423,
   unpack 44 1 16712344719886,
   unpack 44 1 1397603744383,
   unpack 44 1 15053274769318,
   unpack 44 1 862361183409,
   unpack 43 1 8484678674155,
   unpack 44 1 1259357793326,
   unpack 44 1 14154811590675,
   unpack 44 1 2321022638314,
   unpack 44 1 14684139719937,
   unpack 44 1 1810171662017,
   unpack 44 1 14628566435229,
   unpack 45 1 8785436656461,
   unpack 44 1 15622805908366,
   unpack 44 1 649104911691]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 59 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 59 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 59 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 59 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 59 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 59 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 59 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 59 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 59 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 59 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 59 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 59 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 59 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 59 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 59 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 59 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 59 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 59 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 59 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 59 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 59 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 59 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 59 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 59 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 59 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 59 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 59 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 59 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 59 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s59

namespace FermionOffset.Pt27s60

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 118 1 266153499473114484112975882535043072

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 112 1 137228286567125269390748402078035,
   unpack 107 1 40535216261486471697085514716980,
   unpack 102 1 3855857847589733387890582539544,
   unpack 103 1 921508099720432875693149867666,
   unpack 96 1 59510994802590315876213956362,
   unpack 91 1 487397592718577382716791219,
   unpack 98 1 5487864058351536159915030214,
   unpack 93 1 7716084689402764693573027064,
   unpack 87 1 139244559064796009839309503,
   unpack 85 1 35349312498483691329882007,
   unpack 96 1 8136964147872191268566987234,
   unpack 89 1 47495869826576849431591242,
   unpack 86 1 17638025269692719777994845,
   unpack 81 1 1934591815502794665011110,
   unpack 77 1 9502456708732178598399,
   unpack 92 1 412616316551692681021078486,
   unpack 87 1 126790144768841870105594382,
   unpack 82 1 1166019382140036806900257,
   unpack 79 1 508634036880495902148582,
   unpack 71 1 376394907184699040287,
   unpack 71 1 1992176685184425618452,
   unpack 91 1 33965548512205228055471724,
   unpack 81 1 338154306732360793615105,
   unpack 81 1 548498728434065610021916,
   unpack 74 1 14726998544145260546218,
   unpack 72 1 103244833985846673094,
   unpack 68 1 20938902316825353574,
   unpack 66 1 15544039136814281267,
   unpack 87 1 16370243821255767313717755,
   unpack 82 1 4821654511817061687689476,
   unpack 78 1 69579051126958545780227,
   unpack 74 1 15905739978920431918500,
   unpack 68 1 241085940012998674842,
   unpack 64 1 16811870182440646842,
   unpack 61 1 2274092139215590130,
   unpack 61 1 2099511707978514636,
   unpack 86 1 8330596003679482543784411,
   unpack 79 1 477334037384151718592583,
   unpack 76 1 8461665757669038879127,
   unpack 68 1 266805185242247188753,
   unpack 66 1 11630808637440614340,
   unpack 62 1 864652302407262445,
   unpack 60 1 184587853275421447,
   unpack 58 1 265059464400059592,
   unpack 57 1 35322730644821535,
   unpack 83 1 1716633285538918578584094,
   unpack 78 1 279104197914339796956372,
   unpack 73 1 1752615848209699203573,
   unpack 68 1 291272974974751343528,
   unpack 63 1 8010629925880242376,
   unpack 60 1 1092848555502038485,
   unpack 53 1 7047080709146671,
   unpack 58 1 225786770612578595,
   unpack 52 1 3994445753003791,
   unpack 54 1 13551390075817135,
   unpack 80 1 30985712148318757614571,
   unpack 76 1 68467929827849886662795,
   unpack 70 1 45094070808627318632,
   unpack 65 1 33669447432759859268,
   unpack 62 1 214037786653125292,
   unpack 60 1 222987783181404408,
   unpack 58 1 33968155295884503,
   unpack 52 1 4480416020026689,
   unpack 54 1 4327759207493475,
   unpack 49 1 502353967556905,
   unpack 50 1 259715402382432,
   unpack 79 1 98900286217014678724254,
   unpack 74 1 18154193961785033708775,
   unpack 69 1 96771960829993171747,
   unpack 64 1 15221707408095639660,
   unpack 60 1 1037492967219378738,
   unpack 58 1 230774654035473977,
   unpack 54 1 1809660888675006,
   unpack 54 1 15238993820294727,
   unpack 50 1 133816386549322,
   unpack 50 1 972024287796741,
   unpack 45 1 4565701284880,
   unpack 46 1 64079426342689,
   unpack 78 1 74169537893247363941982,
   unpack 73 1 9038105489948641051375,
   unpack 68 1 61667556640137487854,
   unpack 60 1 926065639581987365,
   unpack 59 1 84235762445391069,
   unpack 56 1 17007159880581752,
   unpack 55 1 5660804699642984,
   unpack 50 1 941932039640035,
   unpack 51 1 401498234130264,
   unpack 46 1 66660595323947,
   unpack 47 1 22090447947267,
   unpack 42 1 364327343084,
   unpack 44 1 3133331198724,
   unpack 77 1 8503504825340215089016,
   unpack 72 1 3747859791946578580719,
   unpack 67 1 29680185031950432430,
   unpack 62 1 4105896195377600968,
   unpack 59 1 439727057316756269,
   unpack 56 1 61533252201103649,
   unpack 52 1 487796009754751,
   unpack 51 1 2144395458049425,
   unpack 48 1 19969695336693,
   unpack 48 1 224525229981711,
   unpack 43 1 146352807414,
   unpack 44 1 15761224525861,
   unpack 38 1 17126087078,
   unpack 42 1 3499571154220,
   unpack 77 1 37754997046396010640871,
   unpack 69 1 558563957250070446130,
   unpack 66 1 10347305303149003283,
   unpack 59 1 143133201086302478,
   unpack 58 1 53798567855158109,
   unpack 54 1 14866738299143833,
   unpack 53 1 2145474502506771,
   unpack 50 1 920598571204599,
   unpack 49 1 108631245877033,
   unpack 46 1 56137098527442,
   unpack 45 1 5221416113268,
   unpack 40 1 890471716920,
   unpack 42 1 857821638313,
   unpack 38 1 260131680027,
   unpack 40 1 244594649103,
   unpack 74 1 2397227678035314729570,
   unpack 69 1 525069250070724696568,
   unpack 63 1 2079228686838353774,
   unpack 60 1 958587055722314695,
   unpack 56 1 13742033323916616,
   unpack 55 1 31225421006325666,
   unpack 52 1 1067365724563305,
   unpack 50 1 961035177248886,
   unpack 48 1 55037859258065,
   unpack 46 1 62077790500140,
   unpack 43 1 506473350141,
   unpack 42 1 4186166563955,
   unpack 39 1 75150214075,
   unpack 40 1 864331874523,
   unpack 36 1 6642532795,
   unpack 37 1 136549244550,
   unpack 74 1 2642917208124360003575,
   unpack 69 1 450894478270489473212,
   unpack 58 1 62183109929251428,
   unpack 59 1 503806173571902704,
   unpack 57 1 14006873298390607,
   unpack 54 1 14184827637596159,
   unpack 52 1 516963948811562,
   unpack 49 1 466879072211188,
   unpack 48 1 45140661698166,
   unpack 45 1 30206004992876,
   unpack 44 1 4285185611580,
   unpack 40 1 966019481364,
   unpack 40 1 75976961226,
   unpack 38 1 215375889096,
   unpack 38 1 38763925944,
   unpack 35 1 31195581956,
   unpack 35 1 1508999124,
   unpack 74 1 3161712447559074844520,
   unpack 67 1 139089635794808313853,
   unpack 62 1 1018605020600319527,
   unpack 60 1 873724983916685473,
   unpack 56 1 4035894432132673,
   unpack 54 1 16085424238954709,
   unpack 51 1 393577590748444,
   unpack 49 1 534940391640266,
   unpack 47 1 22916357316520,
   unpack 45 1 30892439671966,
   unpack 42 1 349942781186,
   unpack 41 1 2003483922074,
   unpack 37 1 8735163356,
   unpack 38 1 268047433600,
   unpack 35 1 3685637671,
   unpack 36 1 61039805098,
   unpack 30 1 116654891,
   unpack 33 1 6990127019,
   unpack 74 1 4384926921949619610227,
   unpack 66 1 56621661164764749981,
   unpack 63 1 1768481103819865449,
   unpack 59 1 488217263556356305,
   unpack 56 1 2675343580971526,
   unpack 53 1 8004313141072074,
   unpack 51 1 200096319794678,
   unpack 48 1 276930214923459,
   unpack 47 1 23383328590821,
   unpack 44 1 15263157596176,
   unpack 42 1 230668163804,
   unpack 39 1 549516699967,
   unpack 39 1 115423640085,
   unpack 37 1 103866445314,
   unpack 36 1 1655685173,
   unpack 34 1 13338040883,
   unpack 34 1 1958691135,
   unpack 32 1 4095681591,
   unpack 33 1 502194398,
   unpack 70 1 156508576298438162872,
   unpack 66 1 63695614711267855564,
   unpack 63 1 2291355376827864975,
   unpack 59 1 495238877249748893,
   unpack 56 1 13032680624067842,
   unpack 53 1 7653166803432890,
   unpack 51 1 557451386132152,
   unpack 49 1 423197881602355,
   unpack 46 1 5758414947350,
   unpack 44 1 14717065634226,
   unpack 42 1 895187433297,
   unpack 40 1 840266028488,
   unpack 37 1 14601089924,
   unpack 37 1 122942187795,
   unpack 31 1 445458591,
   unpack 35 1 31696981701,
   unpack 33 1 8170742863,
   unpack 32 1 4253299581,
   unpack 31 1 347808743,
   unpack 33 1 6628323774,
   unpack 71 1 135300971398621380810,
   unpack 67 1 114483202427314040778,
   unpack 62 1 89244249752294914,
   unpack 59 1 477492545677290966,
   unpack 55 1 1782348568307439,
   unpack 53 1 7095844896200044,
   unpack 50 1 2737656920787,
   unpack 48 1 228044844528748,
   unpack 46 1 8858248005916,
   unpack 43 1 8616761366804,
   unpack 41 1 94297959350,
   unpack 39 1 499068199551,
   unpack 38 1 29953988596,
   unpack 35 1 31211050111,
   unpack 36 1 5045149960,
   unpack 33 1 344803103,
   unpack 34 1 1994093958,
   unpack 31 1 158315806,
   unpack 32 1 144713096,
   unpack 31 1 222322851,
   unpack 30 1 1979499,
   unpack 70 1 80865137393299174748,
   unpack 67 1 119350092175944876089,
   unpack 63 1 1789155025396113523,
   unpack 59 1 451084196313280920,
   unpack 56 1 16356476544470199,
   unpack 52 1 4453000794086866,
   unpack 50 1 200454232926428,
   unpack 48 1 237221041702139,
   unpack 45 1 1042302385847,
   unpack 43 1 7586767174097,
   unpack 40 1 11272856431,
   unpack 39 1 489280337440,
   unpack 35 1 29431757731,
   unpack 37 1 135614533575,
   unpack 35 1 27699091640,
   unpack 36 1 62842860794,
   unpack 31 1 1630062239,
   unpack 35 1 29749079320,
   unpack 32 1 971977918,
   unpack 34 1 13401523112,
   unpack 32 1 176725468,
   unpack 33 1 7619018892,
   unpack 72 1 99470930566036040615,
   unpack 67 1 134183972318903341723,
   unpack 63 1 619073008057144005,
   unpack 59 1 469577094973990079,
   unpack 56 1 17289152649411996,
   unpack 53 1 7676845347352694,
   unpack 50 1 52607327581408,
   unpack 47 1 137870356803646,
   unpack 45 1 1484416716348,
   unpack 43 1 7007665151388,
   unpack 40 1 151732442839,
   unpack 37 1 107487475608,
   unpack 37 1 23415496591,
   unpack 34 1 2301154098,
   unpack 36 1 3562888611,
   unpack 33 1 7700847939,
   unpack 35 1 5148772913,
   unpack 33 1 8003898778,
   unpack 34 1 1955621783,
   unpack 33 1 6462355699,
   unpack 33 1 303558277,
   unpack 32 1 4258564994,
   unpack 33 1 1620660215,
   unpack 73 1 2335894898132800215089,
   unpack 68 1 278053238737075854943,
   unpack 64 1 3375511814041686302,
   unpack 60 1 891826952099485875,
   unpack 56 1 5056638184111998,
   unpack 54 1 14896399489362532,
   unpack 51 1 282804296602123,
   unpack 48 1 226576425220092,
   unpack 45 1 3259523446426,
   unpack 43 1 7382947150053,
   unpack 40 1 57645447855,
   unpack 39 1 417127474997,
   unpack 37 1 28662163764,
   unpack 35 1 28111719254,
   unpack 35 1 26567638836,
   unpack 35 1 31936336264,
   unpack 35 1 7364740895,
   unpack 34 1 16973235611,
   unpack 30 1 983811761,
   unpack 33 1 6812596973,
   unpack 33 1 290694170,
   unpack 33 1 7385769600,
   unpack 33 1 1847526814,
   unpack 33 1 7384195592,
   unpack 76 1 17582061342478249190299,
   unpack 70 1 913549880020534213865,
   unpack 65 1 6790802955024629022,
   unpack 61 1 1956882107483802428,
   unpack 58 1 51579602948693613,
   unpack 55 1 28578143996239594,
   unpack 52 1 839793610067941,
   unpack 49 1 427875885394240,
   unpack 46 1 10974411615155,
   unpack 43 1 7610690337861,
   unpack 42 1 242556222664,
   unpack 38 1 272671616553,
   unpack 39 1 86275628108,
   unpack 36 1 62792393231,
   unpack 37 1 30302846596,
   unpack 36 1 62427367957,
   unpack 37 1 23439651342,
   unpack 36 1 66107683836,
   unpack 37 1 31742277400,
   unpack 36 1 61886872346,
   unpack 36 1 8857612652,
   unpack 36 1 68660482415,
   unpack 36 1 16905119578,
   unpack 34 1 14898527858,
   unpack 36 1 3459955560,
   unpack 77 1 11296765313987946202242,
   unpack 71 1 1955158494312786847063,
   unpack 66 1 9034275530465626552,
   unpack 63 1 7055061277781686025,
   unpack 59 1 87772663000807649,
   unpack 56 1 57158505871580091,
   unpack 53 1 1770310629797425,
   unpack 50 1 966957052357844,
   unpack 47 1 17503402950511,
   unpack 46 1 55165797810831,
   unpack 44 1 3699155700087,
   unpack 43 1 6759182572289,
   unpack 40 1 243141288007,
   unpack 39 1 513411247696,
   unpack 35 1 32689448002,
   unpack 34 1 16378392030,
   unpack 36 1 8172615204,
   unpack 37 1 127614809685,
   unpack 36 1 6992965869,
   unpack 37 1 123929904170,
   unpack 37 1 34295519207,
   unpack 35 1 31947736008,
   unpack 37 1 16043356664,
   unpack 38 1 245402200063,
   unpack 38 1 53634322988,
   unpack 34 1 17129390392,
   unpack 79 1 119484884815413719793786,
   unpack 72 1 4074220189775794046223,
   unpack 67 1 5615629628015832915,
   unpack 64 1 15805417549216378311,
   unpack 61 1 495066942520285074,
   unpack 57 1 138692213568183576,
   unpack 55 1 6717995207562066,
   unpack 52 1 4024921355400156,
   unpack 50 1 147733337576995,
   unpack 48 1 258240372605146,
   unpack 47 1 23292342067163,
   unpack 46 1 55797425733687,
   unpack 45 1 7635155451341,
   unpack 44 1 16276127212395,
   unpack 44 1 2708123640214,
   unpack 44 1 14300935322621,
   unpack 44 1 3566634661731,
   unpack 44 1 13705147681669,
   unpack 44 1 4370342639914,
   unpack 43 1 8402133018016,
   unpack 43 1 650362584629,
   unpack 43 1 7984603927268,
   unpack 43 1 1100811377100,
   unpack 43 1 7798294274277,
   unpack 43 1 735447868722,
   unpack 43 1 7537201592085,
   unpack 43 1 1769735701624]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 60 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 60 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 60 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 60 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 60 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 60 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 60 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 60 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 60 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 60 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 60 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 60 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 60 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 60 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 60 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 60 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 60 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 60 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 60 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 60 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 60 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 60 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 60 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 60 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 60 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 60 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 60 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 60 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 60 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s60

namespace FermionOffset.Pt27s61

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 124 1 20633823966279326983230456482242756608

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 119 1 86221923801902801572547102718252376,
   unpack 113 1 1301600280170105849696951819787292,
   unpack 108 1 287698856346530346719971835567622,
   unpack 110 1 228680272081096345546510040569137,
   unpack 102 1 4789866515845422888171286535677,
   unpack 98 1 71963539255007372763907072577,
   unpack 105 1 3056150936688903675217340396982,
   unpack 100 1 957880219918635467729146736194,
   unpack 94 1 16613598012229403591170752928,
   unpack 92 1 4205168287667360994137072343,
   unpack 103 1 1510634426164813747900792618389,
   unpack 96 1 8102493914511001678162013050,
   unpack 92 1 482254075954216985166181407,
   unpack 87 1 130052612641171518201796545,
   unpack 84 1 2997704140048844692206953,
   unpack 99 1 77138124580377535229197221965,
   unpack 93 1 8091034380095739824147976501,
   unpack 88 1 2704156999273901417940689,
   unpack 85 1 36560696063757143210154546,
   unpack 79 1 136045447898425557217543,
   unpack 77 1 138349731324264376493963,
   unpack 98 1 72287701793348312665956520212,
   unpack 88 1 300530457888045253368301443,
   unpack 87 1 24089113144481359833782085,
   unpack 81 1 2096916534040091008967954,
   unpack 79 1 85790747804743873597415,
   unpack 74 1 1278019054679085645538,
   unpack 71 1 4375437858484841623,
   unpack 93 1 95762601917241102903929150,
   unpack 89 1 530731522803773270150429347,
   unpack 84 1 861712528869431665234389,
   unpack 80 1 1138958294133894822808186,
   unpack 73 1 915454473557037593889,
   unpack 70 1 1180549834047532706420,
   unpack 69 1 445412834247423547639,
   unpack 68 1 234859098986152905614,
   unpack 92 1 869598881533378289222136081,
   unpack 86 1 71233751585279703578736177,
   unpack 82 1 65016311892495530283052,
   unpack 77 1 119848308965128187620082,
   unpack 72 1 225573743396120853293,
   unpack 68 1 2123408132114311593,
   unpack 66 1 3963561628314625770,
   unpack 65 1 28009192069080492843,
   unpack 63 1 955004445985291414,
   unpack 90 1 248840309152362375260850633,
   unpack 85 1 32373346464821697664291353,
   unpack 79 1 85540634799066176014999,
   unpack 76 1 59794239960120068057830,
   unpack 71 1 1888811584671402054775,
   unpack 68 1 230612255872749445365,
   unpack 64 1 14240346217841253676,
   unpack 64 1 16959416764584312415,
   unpack 58 1 248562798732180286,
   unpack 60 1 949853544855741704,
   unpack 88 1 51848051980090770612881560,
   unpack 83 1 7265850742306169576620962,
   unpack 77 1 9432154370574285917429,
   unpack 71 1 1793954706598306288428,
   unpack 69 1 37378198409566191969,
   unpack 66 1 472385136393163293,
   unpack 65 1 7890397537443187155,
   unpack 58 1 252387373457217715,
   unpack 60 1 122118395842975167,
   unpack 56 1 56696955389328039,
   unpack 56 1 8860536885195346,
   unpack 85 1 3023746739308033185004764,
   unpack 81 1 1976971603717901333918830,
   unpack 76 1 16094315416678967260184,
   unpack 70 1 1104685315610562812950,
   unpack 67 1 119246898648526404025,
   unpack 64 1 16654854497012225060,
   unpack 61 1 328911265714156421,
   unpack 60 1 1069932225199501974,
   unpack 57 1 27374215257853769,
   unpack 56 1 70168326154547513,
   unpack 52 1 509854216810454,
   unpack 53 1 7111534341169762,
   unpack 84 1 3526630473520013110272117,
   unpack 80 1 946901977953546351090531,
   unpack 74 1 3082001578429062783769,
   unpack 66 1 17899881642956999170,
   unpack 65 1 2144513934939551397,
   unpack 61 1 155090372279542700,
   unpack 61 1 126451780191839940,
   unpack 55 1 32072487483092870,
   unpack 57 1 13488068365400688,
   unpack 53 1 8293265584421007,
   unpack 53 1 772459007444812,
   unpack 43 1 8697230062462,
   unpack 50 1 93947195919128,
   unpack 83 1 1139785713434280164845176,
   unpack 78 1 266410106773741416816365,
   unpack 72 1 138044207446848688450,
   unpack 69 1 443353631582079605877,
   unpack 65 1 29193840720020899565,
   unpack 62 1 4544374701958628414,
   unpack 58 1 42622237158728627,
   unpack 58 1 222003455472328158,
   unpack 55 1 7188199970127962,
   unpack 54 1 15391251698135482,
   unpack 51 1 482758384696776,
   unpack 50 1 1109661441781500,
   unpack 47 1 31570465994137,
   unpack 48 1 238896959114184,
   unpack 83 1 2244484361200012491581461,
   unpack 76 1 56905914090578152124651,
   unpack 72 1 462277880283963823326,
   unpack 65 1 7849950143477477242,
   unpack 64 1 2604408423194094773,
   unpack 60 1 1056883803813905832,
   unpack 59 1 86929178507931326,
   unpack 56 1 59022685130172652,
   unpack 55 1 4016151731861358,
   unpack 52 1 4464857368089694,
   unpack 51 1 216334270950341,
   unpack 48 1 220846167000449,
   unpack 48 1 36308918484784,
   unpack 45 1 30628336917477,
   unpack 46 1 11858614717474,
   unpack 78 1 9057836511040456252063,
   unpack 75 1 30049452500889914814667,
   unpack 70 1 110382174791180395509,
   unpack 66 1 57772798540522603455,
   unpack 64 1 3503117307435485746,
   unpack 61 1 1922476712984247454,
   unpack 58 1 28244751405453306,
   unpack 56 1 65282394472077249,
   unpack 54 1 2283504467534516,
   unpack 53 1 6840555542974742,
   unpack 50 1 195001094464188,
   unpack 49 1 422656347091133,
   unpack 46 1 5929124287803,
   unpack 46 1 53510130377982,
   unpack 43 1 870900901678,
   unpack 43 1 8481422044286,
   unpack 81 1 375440749218427058325216,
   unpack 74 1 15833099912620925942499,
   unpack 69 1 90678932246125497123,
   unpack 66 1 66921768096536307368,
   unpack 64 1 2323051070938110165,
   unpack 60 1 998837771207935775,
   unpack 58 1 18311171269561262,
   unpack 55 1 33893992878585211,
   unpack 54 1 1302892068359948,
   unpack 51 1 2188879408101495,
   unpack 50 1 182213642294725,
   unpack 47 1 116086216478856,
   unpack 46 1 3876415490397,
   unpack 44 1 15398560224186,
   unpack 44 1 2887639465661,
   unpack 41 1 2182769623766,
   unpack 40 1 121723794765,
   unpack 80 1 87185821282776579795172,
   unpack 73 1 7612432332182000396332,
   unpack 68 1 25734286090328866933,
   unpack 66 1 65383783341987259977,
   unpack 63 1 1799839950131194027,
   unpack 61 1 1753954098271398162,
   unpack 57 1 8346764810268553,
   unpack 56 1 55976667802532908,
   unpack 53 1 388294437995805,
   unpack 51 1 2245248769443197,
   unpack 49 1 116288074208713,
   unpack 47 1 135339806393779,
   unpack 44 1 819502375684,
   unpack 44 1 15973176042012,
   unpack 42 1 830569005888,
   unpack 42 1 3738674909769,
   unpack 39 1 116285104117,
   unpack 39 1 537260839639,
   unpack 80 1 114503129009488855945763,
   unpack 72 1 3666514293858340585789,
   unpack 69 1 117419036244385275807,
   unpack 65 1 33586999567688361692,
   unpack 63 1 1794555287623161016,
   unpack 59 1 508664983269752301,
   unpack 58 1 69227815354922812,
   unpack 55 1 29811709328358736,
   unpack 53 1 541597927668162,
   unpack 51 1 1719167690201655,
   unpack 49 1 89613876302185,
   unpack 46 1 53249594099032,
   unpack 45 1 4635598902351,
   unpack 42 1 3621499431461,
   unpack 43 1 2061978359026,
   unpack 39 1 457787085351,
   unpack 40 1 141123465292,
   unpack 39 1 511712973864,
   unpack 40 1 144045312006,
   unpack 77 1 14201793410181814251823,
   unpack 73 1 7438303472371816849743,
   unpack 69 1 96926892643004032062,
   unpack 66 1 56974740904689550150,
   unpack 62 1 522437262853606971,
   unpack 59 1 544047540383427367,
   unpack 57 1 29455773049166013,
   unpack 55 1 29661151519102443,
   unpack 53 1 1934026499939306,
   unpack 51 1 1693386301383473,
   unpack 48 1 32770619407213,
   unpack 46 1 64959164342812,
   unpack 43 1 1780214310012,
   unpack 43 1 7729179638703,
   unpack 37 1 119088399142,
   unpack 41 1 1921751177027,
   unpack 37 1 118868205527,
   unpack 39 1 448623374912,
   unpack 37 1 128689560,
   unpack 39 1 423365400816,
   unpack 78 1 70916400385758592307084,
   unpack 73 1 9351810233099019388935,
   unpack 69 1 13406695932936922232,
   unpack 66 1 57570239428478809733,
   unpack 62 1 597070077283913899,
   unpack 59 1 488622684386233950,
   unpack 57 1 32545045146877449,
   unpack 55 1 27183510790481740,
   unpack 53 1 2160588961373839,
   unpack 50 1 923488664311025,
   unpack 48 1 34006808606679,
   unpack 45 1 27083679377544,
   unpack 45 1 7945191712496,
   unpack 32 1 3480644740,
   unpack 42 1 162586452899,
   unpack 40 1 195080832142,
   unpack 41 1 514920663491,
   unpack 38 1 57208532300,
   unpack 39 1 26002801594,
   unpack 34 1 1491889795,
   unpack 38 1 28830613348,
   unpack 77 1 8568098759183293674510,
   unpack 74 1 15528676727607413709660,
   unpack 70 1 208103712674306349395,
   unpack 66 1 57007863147939517118,
   unpack 62 1 502233212038469469,
   unpack 59 1 468778901981241827,
   unpack 57 1 30829189890498000,
   unpack 54 1 17980915139218309,
   unpack 52 1 814552274455557,
   unpack 50 1 998418041796937,
   unpack 45 1 2704320385334,
   unpack 46 1 63295894893938,
   unpack 43 1 8512229055106,
   unpack 44 1 13999410419958,
   unpack 41 1 2041209812986,
   unpack 42 1 4135528534524,
   unpack 39 1 42161580173,
   unpack 41 1 2027321565134,
   unpack 38 1 54637714709,
   unpack 40 1 848429247184,
   unpack 38 1 26831913868,
   unpack 40 1 832795303038,
   unpack 80 1 139213930343896268039721,
   unpack 74 1 17342909919896660841032,
   unpack 70 1 155606464950806988902,
   unpack 66 1 61720688748206332595,
   unpack 62 1 173646053066892337,
   unpack 59 1 565025828018845025,
   unpack 57 1 25369842122058232,
   unpack 54 1 15589301005318844,
   unpack 52 1 469307718156606,
   unpack 48 1 266835457215833,
   unpack 48 1 68133510173495,
   unpack 45 1 8592723175251,
   unpack 44 1 3106447795652,
   unpack 42 1 627175902616,
   unpack 43 1 1980075380724,
   unpack 39 1 468082311522,
   unpack 41 1 53553852200,
   unpack 38 1 267269624166,
   unpack 40 1 86631202926,
   unpack 39 1 478607765309,
   unpack 40 1 236161143857,
   unpack 39 1 463163917567,
   unpack 38 1 38693687561,
   unpack 80 1 273835764839049376519418,
   unpack 75 1 31366085912986377035012,
   unpack 70 1 145978420824924024323,
   unpack 66 1 73162748558695813422,
   unpack 63 1 615144043310081146,
   unpack 60 1 999652491619323768,
   unpack 57 1 18585869192667819,
   unpack 54 1 17206024137585995,
   unpack 52 1 971555519186729,
   unpack 49 1 499382327192251,
   unpack 47 1 16425539734566,
   unpack 45 1 27810537217613,
   unpack 44 1 3771910319488,
   unpack 41 1 1681610854977,
   unpack 39 1 88333684382,
   unpack 41 1 1673531773784,
   unpack 42 1 611785973795,
   unpack 41 1 2116434199885,
   unpack 38 1 35823170013,
   unpack 40 1 893494476924,
   unpack 41 1 480730707581,
   unpack 40 1 934885022920,
   unpack 40 1 190472446761,
   unpack 39 1 467248669295,
   unpack 82 1 636279713901617840841835,
   unpack 76 1 61785925454606930200198,
   unpack 71 1 529956035534484798638,
   unpack 67 1 135885613737023482475,
   unpack 64 1 1172471196701790342,
   unpack 61 1 1797838467779380258,
   unpack 58 1 66847433735592768,
   unpack 55 1 27566452870158233,
   unpack 52 1 304873615696453,
   unpack 50 1 987296579919588,
   unpack 48 1 26376590937875,
   unpack 46 1 60888917421400,
   unpack 44 1 1607181746394,
   unpack 44 1 14562540220636,
   unpack 42 1 312398867592,
   unpack 42 1 3866264311316,
   unpack 43 1 1898716178477,
   unpack 43 1 6817885680965,
   unpack 43 1 2108557882815,
   unpack 41 1 2190883646855,
   unpack 42 1 868415602207,
   unpack 42 1 3785982776685,
   unpack 41 1 542369419454,
   unpack 40 1 250366606853,
   unpack 42 1 853015596560,
   unpack 83 1 1881308408792593993959273,
   unpack 77 1 127794056403109383070315,
   unpack 72 1 888898895297193128421,
   unpack 69 1 479536717107957814178,
   unpack 65 1 5558813458335278277,
   unpack 62 1 3520434518369899248,
   unpack 59 1 116836000371097895,
   unpack 56 1 60067350074265262,
   unpack 54 1 3442215596240262,
   unpack 52 1 4030053523054304,
   unpack 50 1 63254922567356,
   unpack 49 1 481713244940275,
   unpack 47 1 29888353623194,
   unpack 45 1 31186856460103,
   unpack 43 1 6789708574511,
   unpack 43 1 1899436790115,
   unpack 42 1 318970058759,
   unpack 43 1 8559538031725,
   unpack 43 1 1254728592672,
   unpack 42 1 3863193286871,
   unpack 40 1 17482820861,
   unpack 41 1 2038280798268,
   unpack 44 1 3678203407432,
   unpack 45 1 27513007870983,
   unpack 42 1 512964744057,
   unpack 45 1 2454968805183,
   unpack 84 1 176028669928619941573147,
   unpack 78 1 266784554544038882816326,
   unpack 73 1 710536860849325617078,
   unpack 70 1 1050302826575206961163,
   unpack 67 1 34194656312176501932,
   unpack 64 1 14090512356997190598,
   unpack 61 1 469804295579257292,
   unpack 59 1 432771508307188803,
   unpack 56 1 4226452954140978,
   unpack 55 1 27468568084788113,
   unpack 53 1 844951295200318,
   unpack 52 1 3803404459290731,
   unpack 51 1 381573536294325,
   unpack 50 1 1086263418200535,
   unpack 50 1 150986009097012,
   unpack 50 1 941092881511846,
   unpack 50 1 206640429414350,
   unpack 50 1 899711647063617,
   unpack 50 1 255704680149871,
   unpack 49 1 559303802280563,
   unpack 49 1 21901371365714,
   unpack 49 1 539621488466626,
   unpack 49 1 19862565399537,
   unpack 49 1 545217350180573,
   unpack 49 1 34300512078014,
   unpack 49 1 456478624602571,
   unpack 46 1 17588402386518]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 61 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 61 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 61 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 61 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 61 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 61 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 61 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 61 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 61 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 61 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 61 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 61 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 61 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 61 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 61 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 61 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 61 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 61 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 61 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 61 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 61 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 61 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 61 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 61 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 61 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 61 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 61 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 61 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 61 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s61

namespace FermionOffset.Pt27s62

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 118 1 266153499473114484112975882535043072

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 112 1 83865709664210923832319833152677,
   unpack 107 1 39187309943415612203112172816992,
   unpack 102 1 3908297603969348376868880250142,
   unpack 103 1 1668962243698317993095212761818,
   unpack 95 1 36677586471474094906222105542,
   unpack 91 1 565825184983882834409863605,
   unpack 98 1 1507547178266751347843236661,
   unpack 93 1 8115815284724031629406752021,
   unpack 87 1 138668130609031933176509268,
   unpack 85 1 33152027186617073808986445,
   unpack 96 1 3745500014423221969689821548,
   unpack 90 1 304598264399864234938654939,
   unpack 86 1 18636061168236936409567426,
   unpack 80 1 1042426611433695350792027,
   unpack 77 1 20518902728470641806048,
   unpack 93 1 2404075627946064189060669717,
   unpack 86 1 58299894235627946977774722,
   unpack 82 1 571351284128224994829213,
   unpack 78 1 283651666141955744107384,
   unpack 73 1 1975198480673191393232,
   unpack 70 1 1064268223819992504978,
   unpack 91 1 294037577443060272323283419,
   unpack 82 1 3968741253052118682659177,
   unpack 80 1 31780141648853224266593,
   unpack 74 1 14553911916849509532820,
   unpack 72 1 378635260194543981980,
   unpack 68 1 73747147504955868956,
   unpack 64 1 352312150333981591,
   unpack 87 1 25345040106009848160264479,
   unpack 83 1 7312001423164140066907207,
   unpack 78 1 61543049215704609547506,
   unpack 73 1 9325089517963836954258,
   unpack 67 1 24050139975078346839,
   unpack 64 1 15661595632501252262,
   unpack 62 1 4568140430593870458,
   unpack 61 1 2157481442076834286,
   unpack 86 1 16654319352982237457178972,
   unpack 79 1 579019777825078643079239,
   unpack 76 1 12464649023488757231296,
   unpack 69 1 551777978631030975038,
   unpack 66 1 11839712632312837741,
   unpack 61 1 227637664672709980,
   unpack 59 1 9876213051215491,
   unpack 58 1 253643624182162045,
   unpack 57 1 29027652303936911,
   unpack 83 1 2013223913218991821837050,
   unpack 78 1 265715193593883632543195,
   unpack 73 1 2086589574735777600029,
   unpack 68 1 282325950794991243207,
   unpack 63 1 7067560566380266824,
   unpack 61 1 1769671514603016897,
   unpack 52 1 3621269212751442,
   unpack 58 1 220182175196121817,
   unpack 52 1 862096931606309,
   unpack 53 1 8289236479874107,
   unpack 80 1 79532572029462957067258,
   unpack 76 1 66727935398406098089727,
   unpack 70 1 23996089780875284456,
   unpack 65 1 29377331303763225929,
   unpack 62 1 460527189349082576,
   unpack 59 1 41462540000124056,
   unpack 58 1 42985056684589562,
   unpack 53 1 8991682017030044,
   unpack 54 1 4378030631780583,
   unpack 50 1 845678106907844,
   unpack 49 1 29132584709277,
   unpack 79 1 146894091472471559499691,
   unpack 74 1 17040912496123081723595,
   unpack 69 1 84531552004600744683,
   unpack 63 1 7469502182583705013,
   unpack 60 1 912098610945375027,
   unpack 58 1 231487762299298034,
   unpack 55 1 8703571932317860,
   unpack 54 1 14428447122061896,
   unpack 51 1 484704694290663,
   unpack 50 1 908689846707103,
   unpack 45 1 4423801436921,
   unpack 46 1 61685758645219,
   unpack 77 1 14410622429389255565607,
   unpack 73 1 8209812950655328904975,
   unpack 67 1 6238234817551444268,
   unpack 61 1 221940675166487582,
   unpack 59 1 143699268128016217,
   unpack 51 1 538121284708684,
   unpack 55 1 8828059469301556,
   unpack 50 1 904600502298337,
   unpack 51 1 524406129956151,
   unpack 46 1 70123187524067,
   unpack 47 1 32569690254294,
   unpack 40 1 54482612817,
   unpack 44 1 3905772191491,
   unpack 76 1 7935766721170500274996,
   unpack 72 1 3551071441918378793280,
   unpack 66 1 13723675434452912066,
   unpack 61 1 2056829096819836765,
   unpack 57 1 134335814859914041,
   unpack 56 1 55224903421686627,
   unpack 51 1 182497819503608,
   unpack 51 1 1914473932776449,
   unpack 48 1 47004015826249,
   unpack 47 1 133519555919585,
   unpack 44 1 4089002064621,
   unpack 44 1 13896825063206,
   unpack 40 1 248162415395,
   unpack 41 1 2054660705582,
   unpack 75 1 251282493749470499011,
   unpack 69 1 457736361856766010461,
   unpack 65 1 2529302199636161085,
   unpack 58 1 220090020891009390,
   unpack 57 1 19274972904901733,
   unpack 54 1 14845994595072060,
   unpack 52 1 811569140761581,
   unpack 49 1 540895165852690,
   unpack 48 1 19418827373391,
   unpack 46 1 56121689219600,
   unpack 44 1 1056801715795,
   unpack 41 1 2054802740608,
   unpack 41 1 265448654182,
   unpack 38 1 230455089836,
   unpack 39 1 92692658931,
   unpack 72 1 1138535212489284715727,
   unpack 68 1 241083732133937363436,
   unpack 63 1 1116830874620198342,
   unpack 58 1 240388274709933756,
   unpack 57 1 24093617695479217,
   unpack 54 1 16476989373575015,
   unpack 51 1 171331199586533,
   unpack 49 1 540872924318711,
   unpack 47 1 1180593285980,
   unpack 46 1 54540102444031,
   unpack 43 1 1326003063155,
   unpack 42 1 3493411702589,
   unpack 39 1 63092229526,
   unpack 39 1 454562828808,
   unpack 36 1 7500775517,
   unpack 36 1 59124622400,
   unpack 73 1 177863912979705148390,
   unpack 68 1 244311955844195469585,
   unpack 61 1 11111864272120060,
   unpack 59 1 459526957464804031,
   unpack 57 1 24111267671563731,
   unpack 53 1 8368627339122297,
   unpack 51 1 63067142736922,
   unpack 49 1 428474840961420,
   unpack 47 1 2560138206590,
   unpack 45 1 26953761550546,
   unpack 43 1 1370454664087,
   unpack 40 1 886609416710,
   unpack 40 1 264944384135,
   unpack 36 1 67997852773,
   unpack 37 1 11319024569,
   unpack 34 1 16217995128,
   unpack 32 1 86791735,
   unpack 73 1 2285712535669390814850,
   unpack 67 1 132838839420799271537,
   unpack 61 1 261416317881655475,
   unpack 59 1 515326278548726290,
   unpack 56 1 12267549232466114,
   unpack 53 1 8983301272089440,
   unpack 50 1 40324999489242,
   unpack 49 1 459169729118842,
   unpack 46 1 635594171878,
   unpack 45 1 26821538032919,
   unpack 42 1 899919266893,
   unpack 40 1 1098501931063,
   unpack 37 1 31707484688,
   unpack 37 1 128574649707,
   unpack 33 1 206559755,
   unpack 35 1 28158727444,
   unpack 30 1 880048185,
   unpack 32 1 3712842650,
   unpack 73 1 1934356423267493917042,
   unpack 66 1 59277231012622270684,
   unpack 62 1 399427191258421122,
   unpack 58 1 284079108599123307,
   unpack 56 1 14919073173419116,
   unpack 52 1 4428142952349366,
   unpack 51 1 517238847157764,
   unpack 48 1 236275983549131,
   unpack 46 1 1060218600494,
   unpack 44 1 13955468785748,
   unpack 42 1 917760902968,
   unpack 39 1 490587923654,
   unpack 38 1 52368487895,
   unpack 35 1 27031692851,
   unpack 36 1 14819415617,
   unpack 28 1 242681573,
   unpack 32 1 234138633,
   unpack 32 1 3831751224,
   unpack 33 1 1897639306,
   unpack 70 1 121104832250151658154,
   unpack 66 1 64083199556485246124,
   unpack 62 1 304488184412837824,
   unpack 59 1 449256272789084079,
   unpack 55 1 4234338618119610,
   unpack 52 1 4168551731023840,
   unpack 50 1 192536934706114,
   unpack 48 1 241759301249118,
   unpack 46 1 13890351128459,
   unpack 44 1 13495601911568,
   unpack 41 1 214530754300,
   unpack 39 1 477598397367,
   unpack 36 1 3058867890,
   unpack 36 1 64966888182,
   unpack 34 1 14443079143,
   unpack 35 1 26721154412,
   unpack 33 1 7441617174,
   unpack 33 1 6909659380,
   unpack 30 1 854759616,
   unpack 32 1 3347294380,
   unpack 71 1 96824652345085275095,
   unpack 67 1 116568822862554011320,
   unpack 63 1 2247991598332675866,
   unpack 59 1 433341087097273191,
   unpack 55 1 6557624370289098,
   unpack 52 1 3839941298373455,
   unpack 50 1 226522721842948,
   unpack 48 1 211286282413626,
   unpack 46 1 14402312841019,
   unpack 43 1 7121622526932,
   unpack 41 1 295070597845,
   unpack 38 1 209110572146,
   unpack 37 1 524427274,
   unpack 34 1 1915990124,
   unpack 36 1 12869633189,
   unpack 33 1 138111871,
   unpack 34 1 2870857858,
   unpack 30 1 27262793,
   unpack 32 1 346555146,
   unpack 29 1 517252815,
   unpack 32 1 1057066678,
   unpack 70 1 80566772944164072644,
   unpack 67 1 119250911785756358074,
   unpack 63 1 1918301467099524949,
   unpack 58 1 268590658361843505,
   unpack 55 1 5895423790512879,
   unpack 52 1 3609941116683502,
   unpack 50 1 261787029257680,
   unpack 47 1 140251904739386,
   unpack 45 1 6564366718238,
   unpack 43 1 7421061518323,
   unpack 38 1 65240532288,
   unpack 39 1 446674121007,
   unpack 36 1 63957536728,
   unpack 37 1 108452389254,
   unpack 34 1 15195061672,
   unpack 35 1 33050379237,
   unpack 32 1 701753020,
   unpack 35 1 26043739003,
   unpack 30 1 87505889,
   unpack 33 1 7236727231,
   unpack 32 1 981678233,
   unpack 33 1 6652791886,
   unpack 73 1 2326029530578414720200,
   unpack 67 1 116053672083510286073,
   unpack 63 1 1643295514838440455,
   unpack 58 1 275299197324726098,
   unpack 55 1 2666024841558204,
   unpack 52 1 4190130868649333,
   unpack 50 1 247484447746435,
   unpack 47 1 119096499660600,
   unpack 45 1 6425419543517,
   unpack 42 1 3419493861987,
   unpack 40 1 253471412999,
   unpack 35 1 3305343181,
   unpack 36 1 6096754977,
   unpack 35 1 6705013098,
   unpack 35 1 1640915924,
   unpack 33 1 7024396700,
   unpack 34 1 2577840831,
   unpack 32 1 3593979011,
   unpack 33 1 1109614003,
   unpack 32 1 3924033274,
   unpack 33 1 1943576218,
   unpack 32 1 4252145838,
   unpack 32 1 621453511,
   unpack 72 1 263788918537109474524,
   unpack 67 1 144862604266824685556,
   unpack 63 1 1253729338038893537,
   unpack 59 1 516157139247713914,
   unpack 56 1 12799177761270652,
   unpack 53 1 7837981124679040,
   unpack 50 1 165483090426064,
   unpack 47 1 117312861281866,
   unpack 44 1 271934663270,
   unpack 42 1 4048230169413,
   unpack 40 1 224031090391,
   unpack 38 1 209594209415,
   unpack 36 1 2808144272,
   unpack 34 1 12995495150,
   unpack 32 1 3447854654,
   unpack 33 1 7582144949,
   unpack 35 1 8498673027,
   unpack 33 1 8419083246,
   unpack 31 1 132702480,
   unpack 32 1 3850493717,
   unpack 33 1 2142652568,
   unpack 33 1 6670380407,
   unpack 32 1 668199486,
   unpack 32 1 4070505325,
   unpack 75 1 4096517710436419526755,
   unpack 69 1 484228356152019289935,
   unpack 64 1 3810421533913693512,
   unpack 60 1 1024516278943378596,
   unpack 57 1 22546563606747960,
   unpack 54 1 13721572088401936,
   unpack 51 1 522758749092183,
   unpack 47 1 137301204717041,
   unpack 45 1 1460813312574,
   unpack 43 1 7096674251662,
   unpack 42 1 889303125126,
   unpack 39 1 438404890435,
   unpack 38 1 50883518388,
   unpack 36 1 63164873290,
   unpack 35 1 2474997166,
   unpack 35 1 30269325754,
   unpack 35 1 969648780,
   unpack 35 1 32916092316,
   unpack 35 1 3390436738,
   unpack 34 1 16677020223,
   unpack 34 1 1028792790,
   unpack 34 1 14375811450,
   unpack 29 1 17013375,
   unpack 32 1 284602815,
   unpack 34 1 836090240,
   unpack 76 1 5229594121104742348278,
   unpack 70 1 1068995237998173199066,
   unpack 65 1 6434517266305446030,
   unpack 61 1 2244907268408115456,
   unpack 58 1 45583814701456631,
   unpack 54 1 17633031298595052,
   unpack 52 1 904825079817039,
   unpack 49 1 531283786557414,
   unpack 47 1 25246069169253,
   unpack 45 1 31304101135677,
   unpack 44 1 3732310837623,
   unpack 42 1 4052518702759,
   unpack 40 1 128540005202,
   unpack 38 1 271569945131,
   unpack 34 1 2753957567,
   unpack 36 1 13251868613,
   unpack 36 1 2634553880,
   unpack 37 1 115037151048,
   unpack 37 1 30154438385,
   unpack 36 1 65340893406,
   unpack 35 1 1039252500,
   unpack 36 1 55914151862,
   unpack 37 1 11145895464,
   unpack 38 1 219315339848,
   unpack 36 1 3690814189,
   unpack 38 1 14389841199,
   unpack 78 1 64666377338196516472660,
   unpack 71 1 2219553302876827763522,
   unpack 66 1 7074291636707996962,
   unpack 63 1 7785575049187317419,
   unpack 59 1 15175484390052580,
   unpack 56 1 70432001941541083,
   unpack 54 1 3103591969447960,
   unpack 52 1 3516749262497568,
   unpack 50 1 278671414762566,
   unpack 48 1 219599079620577,
   unpack 46 1 2378823524289,
   unpack 45 1 31734146725839,
   unpack 44 1 1725930606372,
   unpack 44 1 13493410065385,
   unpack 43 1 941615479775,
   unpack 43 1 7367621160505,
   unpack 43 1 1694191508206,
   unpack 43 1 6836425753388,
   unpack 42 1 59623581133,
   unpack 42 1 4117779227270,
   unpack 42 1 411123262921,
   unpack 42 1 3913669126134,
   unpack 42 1 621544772204,
   unpack 42 1 3677872681949,
   unpack 42 1 744123538447,
   unpack 42 1 3526483061309,
   unpack 40 1 48486084359]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 62 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 62 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 62 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 62 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 62 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 62 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 62 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 62 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 62 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 62 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 62 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 62 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 62 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 62 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 62 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 62 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 62 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 62 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 62 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 62 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 62 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 62 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 62 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 62 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 62 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 62 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 62 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 62 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 62 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s62

namespace FermionOffset.Pt27s63

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 124 1 20633823966279326983230456482242756608

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 119 1 80157669884985103601004938070147411,
   unpack 113 1 1276097447944432103843322594774959,
   unpack 108 1 287554369608681515283295582580256,
   unpack 110 1 281291697982639126696768761335344,
   unpack 102 1 4585155662788279437589878550616,
   unpack 98 1 53667877312238864500559927942,
   unpack 105 1 3389063513611999790505005112497,
   unpack 100 1 993703573589522649295904102328,
   unpack 94 1 16197524268291693075254987690,
   unpack 92 1 3840217509664822001165796381,
   unpack 103 1 1573903970970242476332300158445,
   unpack 96 1 6977825440020656595111110608,
   unpack 92 1 725253933003765477583704715,
   unpack 86 1 75014703606477711721166074,
   unpack 84 1 4177349531587112282888523,
   unpack 99 1 81176751547561752594669336054,
   unpack 92 1 3866759427734750818923096736,
   unpack 89 1 129150736039980746196202507,
   unpack 85 1 30554605640857237773778796,
   unpack 80 1 253828639409659289486755,
   unpack 77 1 114684306372910541808581,
   unpack 97 1 1156545801958769031016454066,
   unpack 90 1 951153169592008901035535919,
   unpack 87 1 28461634496357710415611067,
   unpack 80 1 1195716019473137965712404,
   unpack 79 1 97739844077633932862658,
   unpack 74 1 3736620951750974375465,
   unpack 71 1 586514876755326706347,
   unpack 93 1 65634497986132848817727510,
   unpack 89 1 542013630949436998945203476,
   unpack 84 1 1296562164816272605299743,
   unpack 80 1 1059865698171930270166044,
   unpack 75 1 8868100241138584682057,
   unpack 71 1 1776959310218753608401,
   unpack 69 1 517530651533407646618,
   unpack 68 1 250442158667958924062,
   unpack 92 1 852801720373492122440422461,
   unpack 86 1 71004787529189570335804437,
   unpack 82 1 374360604502954222207300,
   unpack 77 1 113537205542692989109205,
   unpack 73 1 918838557860150246162,
   unpack 69 1 101729729007493177652,
   unpack 67 1 35251456108580557425,
   unpack 65 1 28768645612076227137,
   unpack 64 1 4606662082901343897,
   unpack 90 1 234544814565508677720949181,
   unpack 85 1 32172447314713339786973122,
   unpack 79 1 145104644008386013785802,
   unpack 76 1 59307212010244406650224,
   unpack 71 1 1870886972193382845959,
   unpack 68 1 241145062036589844146,
   unpack 63 1 9007547975525991690,
   unpack 64 1 17290289270465041758,
   unpack 54 1 2965319745807932,
   unpack 60 1 936578971477754593,
   unpack 88 1 33211142224533595809745886,
   unpack 82 1 4166746832035632914247415,
   unpack 77 1 22229092370592390884710,
   unpack 68 1 7830386149637071767,
   unpack 70 1 275650647264769037404,
   unpack 66 1 1729056322683697361,
   unpack 65 1 8476300345099498394,
   unpack 60 1 879687940343730645,
   unpack 60 1 135509210417120326,
   unpack 56 1 58834211170322478,
   unpack 56 1 13938743965397256,
   unpack 86 1 17192914769180759395519406,
   unpack 81 1 1944501392671526541293609,
   unpack 75 1 8856561553157452353942,
   unpack 71 1 2119096298528778298189,
   unpack 67 1 144225184005531646067,
   unpack 65 1 28284909352253882962,
   unpack 60 1 206848364737289728,
   unpack 60 1 1046483839848977493,
   unpack 57 1 33141651103195667,
   unpack 56 1 62941456808557453,
   unpack 51 1 304271527487210,
   unpack 52 1 4247957055802272,
   unpack 84 1 3773892601837408658746998,
   unpack 80 1 926966955174864984692180,
   unpack 74 1 4322732039755251747426,
   unpack 67 1 22088928218072572436,
   unpack 66 1 14952885853445841317,
   unpack 62 1 906411719367657932,
   unpack 61 1 374795778732345334,
   unpack 54 1 16182690445427930,
   unpack 57 1 23886521867711664,
   unpack 51 1 1916282159286704,
   unpack 53 1 1380216906909342,
   unpack 49 1 96533338797142,
   unpack 50 1 217543456728941,
   unpack 82 1 899699139128151529419400,
   unpack 77 1 143671536230159573070186,
   unpack 72 1 293058892095343392417,
   unpack 68 1 231735188294002242213,
   unpack 63 1 7588803340477820853,
   unpack 62 1 3559808298237744541,
   unpack 58 1 24962480793519875,
   unpack 57 1 119985383677620990,
   unpack 55 1 7720374971427936,
   unpack 53 1 8870506443956703,
   unpack 51 1 528851367494561,
   unpack 50 1 911202086250208,
   unpack 47 1 31545059565479,
   unpack 47 1 131134837529134,
   unpack 82 1 371806702838602020292882,
   unpack 70 1 1007957544582833481522,
   unpack 72 1 880186999475738247616,
   unpack 65 1 30634768245890381761,
   unpack 64 1 2873178509512092630,
   unpack 61 1 1746907148925821123,
   unpack 58 1 47481580584407487,
   unpack 56 1 61577657965210638,
   unpack 55 1 7941200444582126,
   unpack 52 1 4147290231386442,
   unpack 51 1 463064331247941,
   unpack 47 1 134850055966286,
   unpack 47 1 12335135988253,
   unpack 45 1 27669530825881,
   unpack 45 1 6693494332999,
   unpack 77 1 9065378812074371297341,
   unpack 74 1 15075432784075823884234,
   unpack 70 1 266182244246461386233,
   unpack 66 1 61900816166862698698,
   unpack 63 1 11575355407574515,
   unpack 61 1 1736877101513811401,
   unpack 58 1 62307894114345822,
   unpack 56 1 57955335700197244,
   unpack 54 1 3118129841222452,
   unpack 52 1 3915910853826716,
   unpack 50 1 272158549374874,
   unpack 48 1 228897194307305,
   unpack 46 1 15465883595594,
   unpack 45 1 28562039303960,
   unpack 43 1 2186159848113,
   unpack 42 1 3369975506032,
   unpack 81 1 362336962377809613765497,
   unpack 74 1 15585676117259536169425,
   unpack 69 1 80894783209734247522,
   unpack 66 1 60851995243935538957,
   unpack 64 1 4299260679975159511,
   unpack 59 1 534121912465741695,
   unpack 58 1 59464452938582667,
   unpack 55 1 30636039638029671,
   unpack 54 1 3225613785585141,
   unpack 51 1 1886597798205217,
   unpack 50 1 273954076410177,
   unpack 46 1 54602011838098,
   unpack 46 1 13848386229571,
   unpack 43 1 8135269913098,
   unpack 43 1 1181995070034,
   unpack 41 1 1651458352161,
   unpack 40 1 246619516259,
   unpack 79 1 72020585527668245905894,
   unpack 73 1 9094911003570229426356,
   unpack 69 1 134370220901134438597,
   unpack 66 1 59988535331177241263,
   unpack 62 1 346660972939552871,
   unpack 60 1 929710450076513359,
   unpack 57 1 29759832448741665,
   unpack 55 1 32136892764886019,
   unpack 53 1 1382018176652562,
   unpack 51 1 1897278128152357,
   unpack 48 1 24634487796950,
   unpack 47 1 110663435092861,
   unpack 43 1 1197441915493,
   unpack 44 1 13642922225744,
   unpack 40 1 162920596051,
   unpack 41 1 1907580056347,
   unpack 37 1 16900652516,
   unpack 40 1 985854914226,
   unpack 79 1 21835074928953742413130,
   unpack 72 1 4420695519090224509894,
   unpack 69 1 84357420626436567875,
   unpack 65 1 33330745688649894764,
   unpack 62 1 588953109644822619,
   unpack 59 1 445092789434349554,
   unpack 57 1 23266954728542509,
   unpack 54 1 17554839235818665,
   unpack 53 1 1714319528807408,
   unpack 50 1 1019250181347700,
   unpack 48 1 23960568976692,
   unpack 45 1 31844565780497,
   unpack 44 1 1750083712307,
   unpack 41 1 2048600740601,
   unpack 42 1 1036615326674,
   unpack 37 1 13523361221,
   unpack 39 1 57631555818,
   unpack 38 1 230540443543,
   unpack 39 1 3183351792,
   unpack 76 1 8925153616769600131252,
   unpack 72 1 4461297992416524020304,
   unpack 69 1 92556157896428022440,
   unpack 65 1 35688681674935224465,
   unpack 62 1 1099860829899629637,
   unpack 59 1 436928563758604772,
   unpack 56 1 4868110753980961,
   unpack 54 1 17390726127087028,
   unpack 52 1 275012556829195,
   unpack 50 1 964019695096896,
   unpack 48 1 61373328341543,
   unpack 45 1 33016473175013,
   unpack 43 1 1603299634116,
   unpack 43 1 6720792282627,
   unpack 39 1 540658001337,
   unpack 40 1 1098337911370,
   unpack 38 1 218067676652,
   unpack 40 1 828530501408,
   unpack 36 1 64193645406,
   unpack 38 1 215093636474,
   unpack 77 1 13372150117100825098301,
   unpack 73 1 8464787679617926443175,
   unpack 69 1 56349444570215080677,
   unpack 65 1 31760514953346472662,
   unpack 61 1 205466047804487971,
   unpack 58 1 277632633009771487,
   unpack 56 1 10105673387806765,
   unpack 54 1 15785815771038592,
   unpack 52 1 549731959213519,
   unpack 49 1 534290636216830,
   unpack 47 1 1141173632927,
   unpack 41 1 1926084901366,
   unpack 44 1 2786850313852,
   unpack 39 1 117188488594,
   unpack 42 1 613684017082,
   unpack 37 1 26253783260,
   unpack 40 1 60857037448,
   unpack 38 1 247244364650,
   unpack 39 1 27566300941,
   unpack 38 1 225254577690,
   unpack 39 1 137163999782,
   unpack 77 1 13622393076404596105549,
   unpack 74 1 14791284334272192656656,
   unpack 69 1 6112601535796558548,
   unpack 65 1 29146424715847773266,
   unpack 61 1 44201956562731638,
   unpack 58 1 261062802777201698,
   unpack 56 1 10061097893483187,
   unpack 54 1 15078618978428532,
   unpack 51 1 200431648919149,
   unpack 50 1 870205746578016,
   unpack 45 1 32618583221695,
   unpack 46 1 57702279160564,
   unpack 44 1 13682399180009,
   unpack 43 1 8331709706770,
   unpack 41 1 1739870422553,
   unpack 42 1 3559903857612,
   unpack 40 1 268168300277,
   unpack 41 1 1826380211177,
   unpack 39 1 124769862040,
   unpack 39 1 511787883296,
   unpack 38 1 21729722436,
   unpack 39 1 533060960976,
   unpack 80 1 217340017410739470076826,
   unpack 74 1 15252854228570086425922,
   unpack 69 1 12367666027293221369,
   unpack 65 1 33532164973527268229,
   unpack 62 1 798627703178655960,
   unpack 59 1 460982105215335564,
   unpack 56 1 8267761970909623,
   unpack 53 1 8475944923134476,
   unpack 52 1 1070233783434182,
   unpack 47 1 113949055211890,
   unpack 47 1 19858117956919,
   unpack 45 1 7157257352675,
   unpack 44 1 3949973401910,
   unpack 42 1 742008680410,
   unpack 42 1 749766052216,
   unpack 40 1 886779269471,
   unpack 40 1 39296207337,
   unpack 39 1 462754787226,
   unpack 40 1 222492622047,
   unpack 39 1 447151178732,
   unpack 39 1 26480156862,
   unpack 39 1 492175039212,
   unpack 39 1 91179254075,
   unpack 78 1 18281045995969530568729,
   unpack 74 1 15359419291766035498703,
   unpack 69 1 37609275358375845886,
   unpack 66 1 58425316024108897233,
   unpack 62 1 261690652340187467,
   unpack 59 1 530347630971436015,
   unpack 56 1 7371248930574172,
   unpack 53 1 8884295760499403,
   unpack 51 1 378729724899592,
   unpack 48 1 276511864661504,
   unpack 47 1 24108444768523,
   unpack 41 1 484737630561,
   unpack 43 1 1021789227946,
   unpack 40 1 846282552944,
   unpack 40 1 246805860424,
   unpack 40 1 865082335110,
   unpack 41 1 454799542194,
   unpack 40 1 951549066425,
   unpack 38 1 12672502119,
   unpack 39 1 466941442897,
   unpack 39 1 98315796133,
   unpack 38 1 269832539949,
   unpack 39 1 133094414761,
   unpack 39 1 461355123922,
   unpack 82 1 1022793151783299809844531,
   unpack 75 1 28558270991933249946129,
   unpack 70 1 243433475866583306464,
   unpack 66 1 67427426776126972023,
   unpack 63 1 837857469582423088,
   unpack 59 1 573354424269406784,
   unpack 57 1 34057965427362476,
   unpack 54 1 15334451390361633,
   unpack 52 1 1116566210195516,
   unpack 50 1 974420231069696,
   unpack 47 1 5120464930134,
   unpack 46 1 59988358647063,
   unpack 43 1 944504149861,
   unpack 43 1 7912788982557,
   unpack 38 1 19649312181,
   unpack 41 1 2115155324634,
   unpack 41 1 163011205679,
   unpack 41 1 2061937914232,
   unpack 41 1 297541265604,
   unpack 40 1 965037821384,
   unpack 40 1 153252375538,
   unpack 38 1 245750960446,
   unpack 36 1 53095718294,
   unpack 40 1 210267234972,
   unpack 38 1 11549161061,
   unpack 82 1 905151627983651525879175,
   unpack 76 1 65878508830473957069457,
   unpack 71 1 439067675700060909069,
   unpack 68 1 228157660346991143976,
   unpack 64 1 2697680201437128060,
   unpack 60 1 1145765061083420438,
   unpack 58 1 45881572258302287,
   unpack 56 1 55924078429759403,
   unpack 54 1 4480244574508394,
   unpack 52 1 3599024457011612,
   unpack 50 1 169765491962804,
   unpack 48 1 279146801285325,
   unpack 46 1 3429717306010,
   unpack 45 1 28525003438251,
   unpack 42 1 951851415954,
   unpack 41 1 1946585348939,
   unpack 43 1 1239829179906,
   unpack 43 1 7879124882664,
   unpack 43 1 1261001638940,
   unpack 43 1 6886249350580,
   unpack 42 1 576536211023,
   unpack 43 1 7017638999047,
   unpack 44 1 3898042261375,
   unpack 44 1 15456211258183,
   unpack 42 1 691552098189,
   unpack 45 1 8402798379619,
   unpack 84 1 3271816303685204675051521,
   unpack 78 1 232568082221122620959689,
   unpack 72 1 106942038727122572874,
   unpack 69 1 577198358890140539510,
   unpack 66 1 13401060573986670613,
   unpack 63 1 7539725994017444080,
   unpack 60 1 123070586462294196,
   unpack 58 1 249090032269482400,
   unpack 56 1 7664485601676069,
   unpack 54 1 16710299353430515,
   unpack 53 1 1798587068307010,
   unpack 51 1 2226914513066570,
   unpack 50 1 99219089619136,
   unpack 50 1 853968007582067,
   unpack 49 1 50288479222485,
   unpack 49 1 499287229364154,
   unpack 49 1 86266204092155,
   unpack 49 1 454167950540013,
   unpack 49 1 131961420390015,
   unpack 48 1 274849269881630,
   unpack 48 1 12949379310188,
   unpack 48 1 261383172247722,
   unpack 48 1 28983840632229,
   unpack 48 1 246908773751713,
   unpack 48 1 44508139850938,
   unpack 48 1 235072498254919,
   unpack 48 1 60508094831982]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 63 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 63 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 63 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 63 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 63 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 63 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 63 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 63 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 63 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 63 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 63 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 63 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 63 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 63 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 63 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 63 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 63 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 63 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 63 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 63 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 63 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 63 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 63 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 63 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 63 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 63 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 63 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 63 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 63 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s63

namespace FermionOffset.Pt27s64

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 124 1 20633823966279326983230456482242756608

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 119 1 71884940754589310120521612770140279,
   unpack 113 1 1045110150016472170182782364318776,
   unpack 108 1 295784683385916124614346985109948,
   unpack 109 1 51448017887126314102944365904242,
   unpack 102 1 4618618395921961949669855767220,
   unpack 98 1 66504630597453550024196229569,
   unpack 105 1 6552510809452177088750979324721,
   unpack 99 1 626058662939366083540345499795,
   unpack 94 1 15022624156955257149724248003,
   unpack 91 1 2188322703291561506546404448,
   unpack 103 1 1510478264862030685791869727131,
   unpack 96 1 4782454147100231632926236329,
   unpack 92 1 830266430763570263735720004,
   unpack 86 1 67455837358104689880369113,
   unpack 84 1 4783019092685041541069248,
   unpack 99 1 92693168240368291487425134001,
   unpack 92 1 4809500695668569156587205226,
   unpack 89 1 132020953088474775992282279,
   unpack 85 1 29086675232595171499332612,
   unpack 79 1 64084115817492277182705,
   unpack 77 1 120745530571005415053345,
   unpack 98 1 55037375635759624965824222870,
   unpack 88 1 282853932101639279875931272,
   unpack 87 1 18740142097074744509944872,
   unpack 78 1 240613715214667015943133,
   unpack 79 1 120019672471993189107630,
   unpack 74 1 3073090242592803398848,
   unpack 71 1 326861896835695963923,
   unpack 94 1 4277098842620140523804966801,
   unpack 89 1 565264148190924657983218596,
   unpack 84 1 2003172654260320157649020,
   unpack 80 1 996206504487929113513812,
   unpack 73 1 38974322663912643839,
   unpack 71 1 1917760692725116364360,
   unpack 69 1 550707523102228006757,
   unpack 68 1 260665044515506776148,
   unpack 92 1 45355968666706370458321497,
   unpack 86 1 67714212457215090208421518,
   unpack 82 1 65829096067561547116538,
   unpack 76 1 68670749198297446773653,
   unpack 73 1 740835206956021642660,
   unpack 69 1 30948880801952310086,
   unpack 67 1 13518872425538211405,
   unpack 64 1 17384625924938939969,
   unpack 64 1 3545681621244056486,
   unpack 89 1 5804905652233904080712679,
   unpack 85 1 30919051951661461020160955,
   unpack 79 1 89937343183849785520725,
   unpack 75 1 33057153402853708718041,
   unpack 69 1 584860328606575610004,
   unpack 67 1 142791853759634261377,
   unpack 61 1 1896613454332416545,
   unpack 64 1 17018437853405995112,
   unpack 57 1 3988967345201486,
   unpack 60 1 937219382095452909,
   unpack 87 1 28437197311134782475328506,
   unpack 83 1 7413203708626636323976122,
   unpack 77 1 35450080013753866726183,
   unpack 71 1 2341012180826477225747,
   unpack 69 1 76844586174653239639,
   unpack 66 1 6785620024388957697,
   unpack 65 1 7722633183016777448,
   unpack 60 1 1079120494173173800,
   unpack 60 1 139570055913678658,
   unpack 57 1 109645444872191783,
   unpack 56 1 17696965328409374,
   unpack 86 1 18295048312916111385245923,
   unpack 81 1 1877402722362636631779950,
   unpack 74 1 3779700858531008727707,
   unpack 71 1 1919204316168259781994,
   unpack 67 1 128898913969280452263,
   unpack 65 1 29043743028610777900,
   unpack 61 1 568074390674846816,
   unpack 60 1 1123318123110126223,
   unpack 57 1 16228068280402787,
   unpack 56 1 64390016586427622,
   unpack 51 1 251574459071072,
   unpack 52 1 4009898879141339,
   unpack 84 1 3864795577788227937479604,
   unpack 79 1 595065501519369149789691,
   unpack 72 1 106301171490489475857,
   unpack 68 1 65245813847347657532,
   unpack 66 1 9818407529003059911,
   unpack 62 1 24886424913336008,
   unpack 61 1 185791596569473153,
   unpack 55 1 28135783504880804,
   unpack 57 1 20622049939818417,
   unpack 53 1 7344864832229641,
   unpack 53 1 1536560590783863,
   unpack 47 1 16150901180303,
   unpack 49 1 24294495782422,
   unpack 83 1 2405667533296077905720073,
   unpack 77 1 138524242778092399277213,
   unpack 70 1 164688635369986077938,
   unpack 68 1 241799196928342220619,
   unpack 63 1 7262549363920914641,
   unpack 62 1 3709210314784167306,
   unpack 58 1 57608401895915277,
   unpack 57 1 139934902992791600,
   unpack 54 1 495234472178291,
   unpack 54 1 13785874660382301,
   unpack 51 1 526559744196123,
   unpack 50 1 881515761915771,
   unpack 47 1 25564136019950,
   unpack 47 1 109941598121893,
   unpack 82 1 1192687663647822008975393,
   unpack 73 1 342906899275772656773,
   unpack 71 1 261696782150257826797,
   unpack 67 1 111987675141518312504,
   unpack 64 1 2953711209995477877,
   unpack 60 1 1056811848935680225,
   unpack 58 1 37948985322886956,
   unpack 56 1 64336445880890806,
   unpack 55 1 7943770288740770,
   unpack 52 1 4497240089056595,
   unpack 50 1 41064442856354,
   unpack 48 1 251197272640002,
   unpack 46 1 987227414304,
   unpack 44 1 16023362986804,
   unpack 44 1 3177834157094,
   unpack 80 1 210515614904228733607424,
   unpack 74 1 17715096091070376252485,
   unpack 68 1 253245284763550491622,
   unpack 66 1 73593880404656777822,
   unpack 62 1 966988742786762876,
   unpack 61 1 1825962460649956980,
   unpack 57 1 5777480809827067,
   unpack 56 1 60052670340530077,
   unpack 54 1 3383295858970423,
   unpack 52 1 3862188643504767,
   unpack 50 1 276242842462693,
   unpack 48 1 218517157971910,
   unpack 45 1 5313614538904,
   unpack 44 1 17430697746056,
   unpack 41 1 97959801795,
   unpack 40 1 962266290160,
   unpack 79 1 53957560961446778009630,
   unpack 75 1 30681898809155118800956,
   unpack 68 1 66801505236754331769,
   unpack 65 1 30036239731016276650,
   unpack 63 1 1390142556963766057,
   unpack 58 1 247136662447631780,
   unpack 58 1 56356198643142405,
   unpack 55 1 28253051472044239,
   unpack 54 1 3778141024853122,
   unpack 51 1 1794615735167050,
   unpack 49 1 33034346351855,
   unpack 46 1 58463110110561,
   unpack 45 1 523797946011,
   unpack 40 1 922065720305,
   unpack 43 1 1833375359425,
   unpack 28 1 13033350,
   unpack 40 1 233557244809,
   unpack 79 1 143706902827983799944697,
   unpack 74 1 15470077133583521426630,
   unpack 69 1 145093523732366828632,
   unpack 65 1 34336401191953405922,
   unpack 62 1 894528420159351307,
   unpack 59 1 520735638490708417,
   unpack 56 1 5549249780646650,
   unpack 55 1 30015659472266898,
   unpack 53 1 2154043765303599,
   unpack 51 1 1827867647681890,
   unpack 48 1 47918051210721,
   unpack 46 1 69467086173661,
   unpack 41 1 542942696912,
   unpack 43 1 8649709940821,
   unpack 40 1 881257371888,
   unpack 41 1 1753219407895,
   unpack 39 1 438578584755,
   unpack 40 1 846066627741,
   unpack 78 1 39853016507193581000445,
   unpack 72 1 4126596257631341700377,
   unpack 69 1 103705203828862345409,
   unpack 65 1 29798512098117740834,
   unpack 61 1 141862400592267050,
   unpack 59 1 443648883309537479,
   unpack 57 1 35972226862434562,
   unpack 54 1 16117941281621599,
   unpack 52 1 174504101891107,
   unpack 50 1 1014046457937015,
   unpack 48 1 67250784618598,
   unpack 46 1 54820280564532,
   unpack 44 1 4179553344993,
   unpack 40 1 268913021889,
   unpack 42 1 1075612379260,
   unpack 39 1 97353199442,
   unpack 39 1 32663317981,
   unpack 37 1 118838354774,
   unpack 39 1 113392658784,
   unpack 76 1 13616460173767474302796,
   unpack 72 1 4305939086175781866509,
   unpack 69 1 123869649024027830279,
   unpack 65 1 30064927206718803248,
   unpack 61 1 485374659694343711,
   unpack 58 1 257072118146383147,
   unpack 56 1 8139393742407995,
   unpack 54 1 15875117208447725,
   unpack 52 1 636794404407598,
   unpack 50 1 909463927133622,
   unpack 47 1 6958730616914,
   unpack 45 1 26945430387629,
   unpack 43 1 1588769956635,
   unpack 43 1 6631848683632,
   unpack 40 1 1029776160759,
   unpack 41 1 1684364889165,
   unpack 39 1 494964775682,
   unpack 40 1 827682386013,
   unpack 37 1 120526533431,
   unpack 38 1 222312612148,
   unpack 77 1 13774380895235077665814,
   unpack 73 1 7714772620253819977082,
   unpack 68 1 7047864624827807364,
   unpack 64 1 16109338536876690398,
   unpack 60 1 42780140048277340,
   unpack 58 1 231928517382708526,
   unpack 56 1 10713670491607642,
   unpack 54 1 13790038874233898,
   unpack 52 1 1083627529427741,
   unpack 49 1 525175546532201,
   unpack 47 1 23028637951577,
   unpack 42 1 3496134702155,
   unpack 44 1 3934591876219,
   unpack 42 1 729644283301,
   unpack 42 1 769959950188,
   unpack 37 1 115535357286,
   unpack 40 1 74946846454,
   unpack 38 1 237187651665,
   unpack 39 1 122068989065,
   unpack 37 1 135239618751,
   unpack 38 1 3617105903,
   unpack 77 1 37223543761885355425453,
   unpack 73 1 7761334814457907541159,
   unpack 68 1 24589959921854889411,
   unpack 62 1 4342558812857468789,
   unpack 61 1 294905764938471658,
   unpack 58 1 251088865645631774,
   unpack 55 1 7375941133816043,
   unpack 53 1 8835817161974075,
   unpack 51 1 323655101354673,
   unpack 48 1 273611932950364,
   unpack 44 1 1611235360916,
   unpack 45 1 31202297493155,
   unpack 44 1 14475877655104,
   unpack 43 1 8373394115068,
   unpack 41 1 1801482460872,
   unpack 42 1 3302428583223,
   unpack 39 1 87283856218,
   unpack 40 1 973533134895,
   unpack 39 1 95172733597,
   unpack 39 1 413240966144,
   unpack 38 1 16384366935,
   unpack 37 1 134475897338,
   unpack 78 1 30487828183001395634921,
   unpack 73 1 7926612444465344204636,
   unpack 69 1 124658379741682133857,
   unpack 64 1 16340059737908742729,
   unpack 61 1 332861887703235141,
   unpack 58 1 249016516704947445,
   unpack 56 1 17245274317357794,
   unpack 53 1 6762193311715228,
   unpack 50 1 31230522286611,
   unpack 48 1 250418721175699,
   unpack 45 1 1518163658073,
   unpack 41 1 252496996382,
   unpack 43 1 1291869739529,
   unpack 42 1 703576760494,
   unpack 41 1 22586597372,
   unpack 39 1 506742317653,
   unpack 40 1 150681049424,
   unpack 38 1 271150147368,
   unpack 39 1 81858638780,
   unpack 39 1 424563871634,
   unpack 39 1 101399275174,
   unpack 39 1 435182192752,
   unpack 38 1 38980958624,
   unpack 80 1 251322093700466760978495,
   unpack 74 1 16144196129122755069874,
   unpack 69 1 85244351359415112829,
   unpack 65 1 34795475951323418428,
   unpack 61 1 269840661707764265,
   unpack 59 1 478119414632098076,
   unpack 56 1 9217546893199999,
   unpack 53 1 7148610686155282,
   unpack 48 1 55663473762023,
   unpack 49 1 492653427411069,
   unpack 46 1 9541874806202,
   unpack 43 1 77709954774,
   unpack 44 1 3839887257995,
   unpack 40 1 79335463024,
   unpack 40 1 273856123134,
   unpack 41 1 1744379360559,
   unpack 40 1 221283266844,
   unpack 39 1 453315098689,
   unpack 39 1 106033237156,
   unpack 39 1 505708957635,
   unpack 36 1 52023610749,
   unpack 38 1 254391963714,
   unpack 38 1 65551729154,
   unpack 39 1 489816586025,
   unpack 82 1 1152213437108933320681840,
   unpack 75 1 35721535288605602987474,
   unpack 70 1 201245367372618456324,
   unpack 66 1 67495504823196876888,
   unpack 63 1 1592603702427460858,
   unpack 59 1 543336167674556998,
   unpack 56 1 3752302314237952,
   unpack 54 1 14290221393162736,
   unpack 51 1 268555286255047,
   unpack 49 1 490897927217387,
   unpack 47 1 206819198578,
   unpack 46 1 58894007807403,
   unpack 43 1 1441976645516,
   unpack 40 1 1027497570484,
   unpack 40 1 6588621018,
   unpack 38 1 210833560425,
   unpack 41 1 495911314942,
   unpack 40 1 956494005642,
   unpack 39 1 76265796414,
   unpack 39 1 530067543416,
   unpack 39 1 81368001400,
   unpack 38 1 8045813340,
   unpack 39 1 457008660549,
   unpack 38 1 59105454257,
   unpack 35 1 3777382036,
   unpack 83 1 1640611428291180374553547,
   unpack 76 1 74859117572268208961093,
   unpack 71 1 196277909745662035645,
   unpack 68 1 221796904296227210825,
   unpack 64 1 4228631261338372272,
   unpack 61 1 1772943943130373725,
   unpack 58 1 64254367761057493,
   unpack 56 1 56280789806004005,
   unpack 53 1 1029122337784156,
   unpack 51 1 1930513031332980,
   unpack 50 1 226730296650524,
   unpack 48 1 259038148764882,
   unpack 46 1 3483702279425,
   unpack 45 1 29973339883970,
   unpack 40 1 828133551455,
   unpack 42 1 3593970949930,
   unpack 43 1 2163829672436,
   unpack 42 1 4262328555532,
   unpack 42 1 567772040401,
   unpack 42 1 3981342141518,
   unpack 42 1 630934138138,
   unpack 42 1 4343089242554,
   unpack 43 1 1155185764993,
   unpack 43 1 7214623063201,
   unpack 41 1 168237211292,
   unpack 44 1 3725692186370,
   unpack 84 1 2663697632531551534783864,
   unpack 77 1 146356918614678958490386,
   unpack 72 1 167394218694568766244,
   unpack 69 1 529588997602374711545,
   unpack 66 1 14865042004955922813,
   unpack 63 1 7230350334492340682,
   unpack 60 1 7698880649591296,
   unpack 58 1 248327096991885977,
   unpack 56 1 6893748367594046,
   unpack 54 1 15804551838064531,
   unpack 53 1 1701622296920168,
   unpack 52 1 3383209218892422,
   unpack 51 1 552892585843084,
   unpack 50 1 897723161994171,
   unpack 49 1 34414162168423,
   unpack 49 1 485801918127190,
   unpack 49 1 115669838051090,
   unpack 48 1 270214607848316,
   unpack 48 1 39014406263408,
   unpack 48 1 231529152941319,
   unpack 48 1 53230341612835,
   unpack 48 1 216795205845810,
   unpack 47 1 10351406154952,
   unpack 47 1 121866240081026,
   unpack 47 1 17393605838762,
   unpack 47 1 139243809589165,
   unpack 48 1 52167211061768]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 64 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 64 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 64 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 64 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 64 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 64 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 64 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 64 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 64 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 64 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 64 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 64 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 64 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 64 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 64 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 64 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 64 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 64 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 64 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 64 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 64 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 64 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 64 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 64 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 64 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 64 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 64 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 64 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 64 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s64

namespace FermionOffset.Pt27s65

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 128 1 270141183460469231731687303715884105728

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 122 1 8612660771214138887411606794913983,
   unpack 117 1 40448269190777371702597122866218709,
   unpack 112 1 3937024333226464924096327669902959,
   unpack 112 1 331447109863387058312168137294929,
   unpack 106 1 62508968924098339062033380069497,
   unpack 101 1 491171359139281058285043913946,
   unpack 108 1 42957561104926463782139433754351,
   unpack 103 1 8027063263541805846092587723604,
   unpack 96 1 60432080251615574778045412409,
   unpack 94 1 18913293046549636203036038656,
   unpack 106 1 8290572774181762785914287152834,
   unpack 99 1 34684834135848023520892213643,
   unpack 95 1 3849171737496568222919169254,
   unpack 89 1 532866312466390751671158063,
   unpack 86 1 4319969296593549567750528,
   unpack 103 1 1710538655110046696790516926750,
   unpack 91 1 487928639691260591089900312,
   unpack 92 1 732976814345352484456691186,
   unpack 87 1 141933511486264908693508126,
   unpack 82 1 2206842475495883124303,
   unpack 79 1 585110323934557029685365,
   unpack 101 1 292439265713450564043571915042,
   unpack 92 1 4763774036028190839758633013,
   unpack 90 1 54612113352795839879656355,
   unpack 81 1 436167025677086219912319,
   unpack 82 1 851693040073142172783118,
   unpack 77 1 24380182411137246947106,
   unpack 74 1 1931121032855492644322,
   unpack 98 1 69021716981835382090319362802,
   unpack 93 1 7579463666998924615315222899,
   unpack 87 1 17376383845474778915961011,
   unpack 83 1 8809832424957652285798079,
   unpack 76 1 17095382357228789997570,
   unpack 75 1 33090489024559315320490,
   unpack 73 1 8278444873356473956289,
   unpack 72 1 3599552402642035807886,
   unpack 95 1 3543983591412965072792835768,
   unpack 90 1 1033501553420873844797932757,
   unpack 86 1 18485810815773947217873170,
   unpack 80 1 1050128087484954122159604,
   unpack 77 1 34179864242861826337949,
   unpack 73 1 1034862905349319744383,
   unpack 71 1 528222001126099935937,
   unpack 67 1 137240667528693627857,
   unpack 67 1 16016607865679891897,
   unpack 93 1 1993004859892843636572761072,
   unpack 88 1 271959605540052987821293757,
   unpack 83 1 2394127827825992464451278,
   unpack 78 1 297704491608746040907592,
   unpack 73 1 7795749084945342436016,
   unpack 71 1 1953720874759187132600,
   unpack 66 1 67433720783435641722,
   unpack 67 1 141876454062715492006,
   unpack 63 1 1866486281435656275,
   unpack 63 1 7938009986908298231,
   unpack 90 1 208716862519382493772616225,
   unpack 86 1 62013760766959401185153935,
   unpack 80 1 93773832248794259216412,
   unpack 75 1 28673786014375881330019,
   unpack 72 1 628432847248889507646,
   unpack 69 1 139516764414930285097,
   unpack 68 1 69302652163732300080,
   unpack 64 1 17378064806708653110,
   unpack 63 1 370911872347590348,
   unpack 60 1 914649681336918538,
   unpack 59 1 63667470743419205,
   unpack 88 1 61285699875268428203488852,
   unpack 83 1 9192188115987943088363694,
   unpack 78 1 37672099724950769065337,
   unpack 72 1 4327163683750513177129,
   unpack 69 1 496166908178855951156,
   unpack 68 1 223736055924314891258,
   unpack 65 1 7406277041796720944,
   unpack 63 1 8928037957276663728,
   unpack 61 1 424121556591572683,
   unpack 59 1 536918589186514660,
   unpack 56 1 17762321805261050,
   unpack 55 1 33619677711859909,
   unpack 86 1 16823114918164831499322046,
   unpack 82 1 3796646274247713194846303,
   unpack 76 1 5240291178393921499665,
   unpack 71 1 130029284110997574421,
   unpack 68 1 36363815899560158219,
   unpack 66 1 61148606063614631880,
   unpack 63 1 1831287152115919013,
   unpack 61 1 2134771274993850634,
   unpack 60 1 193969660201255045,
   unpack 56 1 66212238450638407,
   unpack 56 1 8122193740089969,
   unpack 49 1 522969539879701,
   unpack 52 1 306899618390931,
   unpack 84 1 3843741066149842619879256,
   unpack 80 1 1039194401567328954005679,
   unpack 75 1 5044699512031691625901,
   unpack 67 1 8811134493696148061,
   unpack 68 1 49940449433334623431,
   unpack 64 1 16333795651352787782,
   unpack 61 1 79137677023277306,
   unpack 61 1 1766343554277563878,
   unpack 57 1 2164157590199867,
   unpack 57 1 119346919129126372,
   unpack 54 1 3404605534660374,
   unpack 53 1 6929593712733007,
   unpack 50 1 239468639997547,
   unpack 49 1 482431723646448,
   unpack 84 1 2099634600811531745752433,
   unpack 78 1 287787331914270691596028,
   unpack 74 1 1897188738579885831437,
   unpack 70 1 896628904724122438154,
   unpack 67 1 13387733594975896144,
   unpack 63 1 8460516055834559643,
   unpack 61 1 239213990124618017,
   unpack 59 1 462964594779889306,
   unpack 58 1 50950617543700915,
   unpack 56 1 54314061425523801,
   unpack 54 1 3730186989603973,
   unpack 51 1 1823763566198587,
   unpack 50 1 218125467894020,
   unpack 43 1 293720306964,
   unpack 47 1 23445844938581,
   unpack 84 1 3540938115997505743695525,
   unpack 78 1 276835263313242792896741,
   unpack 64 1 17994337689164216024,
   unpack 70 1 970724418845100761823,
   unpack 66 1 17537632636400428514,
   unpack 64 1 14406422589831546854,
   unpack 59 1 64303608914011789,
   unpack 59 1 505701219240959060,
   unpack 57 1 33517649942822080,
   unpack 55 1 32899070856247131,
   unpack 52 1 207058204116759,
   unpack 51 1 1984140233449465,
   unpack 47 1 22448271664040,
   unpack 47 1 114197183088874,
   unpack 41 1 437549904077,
   unpack 44 1 14317599904406,
   unpack 83 1 1709563941513413969420035,
   unpack 78 1 236942293837557495069670,
   unpack 72 1 930721804517556332023,
   unpack 69 1 463728267623522705754,
   unpack 66 1 8185155546510009920,
   unpack 62 1 3583728099418311903,
   unpack 61 1 558117476147147173,
   unpack 58 1 226446558846254563,
   unpack 57 1 30298838081051843,
   unpack 54 1 15469917378604186,
   unpack 52 1 118631627326496,
   unpack 49 1 480212404816903,
   unpack 48 1 35504000358111,
   unpack 44 1 4053884381332,
   unpack 45 1 2125986077648,
   unpack 41 1 392091028034,
   unpack 44 1 4236231309743,
   unpack 81 1 157743357946683447626265,
   unpack 77 1 121826959569791798935803,
   unpack 72 1 690764481917758363982,
   unpack 69 1 454923693682222098161,
   unpack 65 1 1894246740199491710,
   unpack 62 1 4109427507754989261,
   unpack 59 1 2160904383643731,
   unpack 58 1 243994545745718676,
   unpack 56 1 15359128630930524,
   unpack 54 1 15316355834656996,
   unpack 51 1 126499739980370,
   unpack 50 1 847502343649192,
   unpack 45 1 6263668176640,
   unpack 46 1 54356290865603,
   unpack 43 1 7137099315151,
   unpack 44 1 15843686939333,
   unpack 39 1 454472584704,
   unpack 43 1 6927243490991,
   unpack 80 1 129561010852016488636857,
   unpack 76 1 58944873673306056068893,
   unpack 72 1 724002773967092517348,
   unpack 68 1 269238697530829158788,
   unpack 65 1 7453258835186226491,
   unpack 62 1 3696646706376779740,
   unpack 59 1 6499444529209632,
   unpack 57 1 135528800803617813,
   unpack 56 1 17190105509367146,
   unpack 53 1 8855172314424966,
   unpack 51 1 367250947496427,
   unpack 49 1 424320967896548,
   unpack 47 1 34062846861721,
   unpack 42 1 791340407097,
   unpack 44 1 472216218271,
   unpack 38 1 215578353859,
   unpack 43 1 1593620156938,
   unpack 39 1 507617210493,
   unpack 42 1 994315170105,
   unpack 79 1 111411331850381126349555,
   unpack 75 1 32576477588719984413331,
   unpack 71 1 82723705152766551622,
   unpack 68 1 233614965950668059466,
   unpack 64 1 1899652203740172999,
   unpack 61 1 2167002939979809993,
   unpack 59 1 86527129621082704,
   unpack 57 1 127895049633223170,
   unpack 55 1 4344551197962262,
   unpack 53 1 7542249305878660,
   unpack 51 1 543662650199779,
   unpack 48 1 255754008084215,
   unpack 44 1 1764169876591,
   unpack 45 1 27920150035699,
   unpack 42 1 3563041160114,
   unpack 44 1 13568923286172,
   unpack 37 1 136246152704,
   unpack 42 1 3843360112591,
   unpack 39 1 78780791195,
   unpack 41 1 2065331818866,
   unpack 79 1 129269093533074423716080,
   unpack 75 1 31312978252868100303498,
   unpack 71 1 330115105238090598658,
   unpack 67 1 126214327193878000848,
   unpack 64 1 4554682449942827719,
   unpack 61 1 1862359313238915119,
   unpack 59 1 141616307935182568,
   unpack 57 1 109400252470832282,
   unpack 54 1 312863890766436,
   unpack 52 1 4233480329841797,
   unpack 50 1 169668289038735,
   unpack 47 1 120270135776635,
   unpack 45 1 3845274349730,
   unpack 43 1 2108661756440,
   unpack 44 1 1959090774236,
   unpack 43 1 7114472985727,
   unpack 43 1 1169710221957,
   unpack 42 1 3426871260494,
   unpack 42 1 1021294632851,
   unpack 40 1 1081899132764,
   unpack 41 1 88286539525,
   unpack 79 1 59563317262938674464417,
   unpack 75 1 31999362733936597011229,
   unpack 71 1 313557912825958195679,
   unpack 67 1 127146140301061544043,
   unpack 64 1 4406159280459016381,
   unpack 60 1 1136983593656978029,
   unpack 58 1 45908912911233939,
   unpack 56 1 62921171119792801,
   unpack 54 1 4226325282021418,
   unpack 52 1 3492448695770399,
   unpack 49 1 117313798093483,
   unpack 47 1 107103072700776,
   unpack 45 1 30420266405257,
   unpack 45 1 28919653164973,
   unpack 42 1 315028129810,
   unpack 44 1 16220333943609,
   unpack 41 1 469935842486,
   unpack 43 1 6660693764572,
   unpack 41 1 450292057745,
   unpack 42 1 3597842840304,
   unpack 39 1 97140010156,
   unpack 39 1 415517715599,
   unpack 82 1 1203687120107189044035143,
   unpack 75 1 35171395842529758635356,
   unpack 71 1 141676020143856528098,
   unpack 67 1 137403444916319438424,
   unpack 64 1 2637454250372411343,
   unpack 61 1 1820725281060145738,
   unpack 58 1 67252935262314164,
   unpack 55 1 30549637217361271,
   unpack 53 1 81618402947000,
   unpack 51 1 1878574084401254,
   unpack 49 1 136697858793166,
   unpack 42 1 306969455262,
   unpack 45 1 224426948835,
   unpack 36 1 65161789821,
   unpack 45 1 7185760980839,
   unpack 44 1 13645413386405,
   unpack 44 1 4003137451702,
   unpack 43 1 8007344259168,
   unpack 43 1 996666433113,
   unpack 43 1 6933432283172,
   unpack 43 1 1982005222950,
   unpack 42 1 4327670108989,
   unpack 42 1 417536441309,
   unpack 83 1 1560963144101808191094542,
   unpack 76 1 70142886027336245368377,
   unpack 72 1 799110180774795493689,
   unpack 68 1 247661482402039975884,
   unpack 64 1 1876612431175101923,
   unpack 61 1 2035856989723003820,
   unpack 58 1 46077389238619150,
   unpack 55 1 33417450484312278,
   unpack 52 1 11843542192141,
   unpack 52 1 3688607461711401,
   unpack 48 1 59199864481729,
   unpack 47 1 108475136649818,
   unpack 43 1 931374021448,
   unpack 44 1 15514361401521,
   unpack 43 1 690259147338,
   unpack 44 1 13515281290049,
   unpack 43 1 1611778711284,
   unpack 42 1 4154986947880,
   unpack 42 1 147119971365,
   unpack 42 1 3970100589535,
   unpack 41 1 293026574507,
   unpack 41 1 1876226292152,
   unpack 41 1 438588310579,
   unpack 42 1 4010604923608,
   unpack 84 1 2308797673560463516990531,
   unpack 78 1 228487050814262546553102,
   unpack 73 1 533595704762961350889,
   unpack 69 1 511112917039310601008,
   unpack 66 1 17694672004540848764,
   unpack 61 1 2218121958002698551,
   unpack 59 1 68506791560272898,
   unpack 56 1 69708546219230203,
   unpack 54 1 1807648128757522,
   unpack 52 1 3688867292198450,
   unpack 51 1 531797156213332,
   unpack 48 1 248242846907326,
   unpack 47 1 31325340648259,
   unpack 44 1 15007677544386,
   unpack 44 1 4165067815020,
   unpack 43 1 1188377253517,
   unpack 40 1 141640592467,
   unpack 40 1 1024787122467,
   unpack 42 1 868765799552,
   unpack 41 1 2061228606098,
   unpack 40 1 146458243904,
   unpack 40 1 175377201936,
   unpack 40 1 923084889094,
   unpack 37 1 28914557106,
   unpack 41 1 281881476854,
   unpack 85 1 5914517119663242790378349,
   unpack 79 1 480846066457402870306915,
   unpack 75 1 8797048396946049482585,
   unpack 71 1 1801510774444608226410,
   unpack 67 1 24260872126500176348,
   unpack 64 1 15015661596144401965,
   unpack 61 1 403311502870444277,
   unpack 59 1 478892747796287166,
   unpack 56 1 8504495757381631,
   unpack 54 1 16190207816904395,
   unpack 53 1 1497483391627358,
   unpack 52 1 3430084500773691,
   unpack 50 1 211206197593751,
   unpack 48 1 266887843058727,
   unpack 43 1 524925097126,
   unpack 44 1 4389577363175,
   unpack 40 1 898123638294,
   unpack 45 1 31298944756256,
   unpack 45 1 3936635324197,
   unpack 45 1 32170682619584,
   unpack 45 1 6278698857695,
   unpack 45 1 27243041175999,
   unpack 45 1 493607725008,
   unpack 45 1 31439700243025,
   unpack 44 1 3808686267063,
   unpack 44 1 988025973700,
   unpack 86 1 15799801453500577521125518,
   unpack 80 1 981096990610735906926718,
   unpack 76 1 14428598593010717096778,
   unpack 72 1 4093849958790388953905,
   unpack 69 1 93411339748060286119,
   unpack 66 1 59303586594492118632,
   unpack 63 1 441805391250901387,
   unpack 61 1 2059874241358864002,
   unpack 59 1 68520768655726592,
   unpack 57 1 129760487767003611,
   unpack 56 1 11516023162012553,
   unpack 55 1 30423036905184060,
   unpack 54 1 2828405609990359,
   unpack 53 1 7838448226205563,
   unpack 52 1 152095236408073,
   unpack 52 1 3774388566904874,
   unpack 52 1 1103409405642306,
   unpack 51 1 2039714389263285,
   unpack 51 1 356756067609752,
   unpack 51 1 1818696714347414,
   unpack 51 1 508108146621669,
   unpack 50 1 1043460868205532,
   unpack 50 1 212424945299229,
   unpack 49 1 559892471345887,
   unpack 50 1 274117062219608,
   unpack 50 1 1044832306765855,
   unpack 51 1 24694116676098]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 65 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 65 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 65 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 65 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 65 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 65 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 65 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 65 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 65 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 65 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 65 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 65 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 65 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 65 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 65 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 65 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 65 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 65 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 65 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 65 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 65 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 65 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 65 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 65 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 65 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 65 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 65 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 65 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 65 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s65

namespace FermionOffset.Pt27s66

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 128 1 270141183460469231731687303715884105728

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 122 1 126762577460598960530835356860941802,
   unpack 116 1 5106290111918246378706073762996767,
   unpack 111 1 2395228076095890888304257149726633,
   unpack 113 1 1116204391418207722923698933279549,
   unpack 105 1 36533770030188120972331185769495,
   unpack 102 1 731687134379742990139869837709,
   unpack 109 1 147119632702065109102661800854208,
   unpack 103 1 9516905474345110240254370865198,
   unpack 97 1 130881609564646046430834035194,
   unpack 95 1 29713499388051490534904703307,
   unpack 106 1 8830199110832863347439480590859,
   unpack 99 1 5405557418330801316734581649,
   unpack 95 1 7021342353980957749427545596,
   unpack 89 1 508087869235988586878277184,
   unpack 87 1 31321687018339288242093233,
   unpack 102 1 1082904254603866849426461184505,
   unpack 96 1 60007358177640676810330276139,
   unpack 92 1 1028147525797069673223354858,
   unpack 87 1 141688144531242154096063542,
   unpack 84 1 3725446554298785199738096,
   unpack 79 1 521808609243809547948525,
   unpack 101 1 554950460878148410044777873236,
   unpack 93 1 9545869266405902276730209474,
   unpack 90 1 217451502975719993856750709,
   unpack 82 1 4793617875676377607527627,
   unpack 82 1 314052184311042958865455,
   unpack 77 1 33836561516739177961122,
   unpack 73 1 552429497845597377115,
   unpack 97 1 34621077722460550731233095437,
   unpack 92 1 4556272123772528342956139578,
   unpack 87 1 15900180723248347249698979,
   unpack 83 1 8340215089435118282389249,
   unpack 79 1 88369562519071860875104,
   unpack 75 1 29345960181397375157844,
   unpack 73 1 7544972221254754507361,
   unpack 71 1 2310600920257274833316,
   unpack 95 1 9570882904868638297413382609,
   unpack 89 1 580797400196369530516421949,
   unpack 85 1 5379517481455948413557099,
   unpack 81 1 1815822663944431899319695,
   unpack 77 1 22975728750642055889971,
   unpack 73 1 1682962211221123361659,
   unpack 70 1 85505656471106016990,
   unpack 68 1 225747991992785471427,
   unpack 67 1 34231256081325166900,
   unpack 93 1 1618892119068732654740779763,
   unpack 88 1 237759705872459189473176286,
   unpack 79 1 3829577019597964106367,
   unpack 79 1 565796641392893936024779,
   unpack 74 1 16186025148553962019680,
   unpack 71 1 2072225143304382069502,
   unpack 64 1 3835639426257240277,
   unpack 67 1 132532305963416254097,
   unpack 63 1 628180449805754173,
   unpack 62 1 3986750638528042011,
   unpack 91 1 111663622942970540656023247,
   unpack 84 1 18935989071498196980075589,
   unpack 80 1 155906992001054867122163,
   unpack 74 1 14548635403734873695090,
   unpack 73 1 1725009241744129271915,
   unpack 70 1 258756675755158908367,
   unpack 68 1 71757437326127728790,
   unpack 63 1 7909604596099861459,
   unpack 63 1 1841533734719565178,
   unpack 58 1 274509651760216357,
   unpack 58 1 46287565104189021,
   unpack 89 1 51175228792030995015460298,
   unpack 84 1 16000936058437635948660799,
   unpack 77 1 144313677077561819810126,
   unpack 75 1 31318674674333060910966,
   unpack 71 1 1959413940575240285740,
   unpack 68 1 252228075378785662159,
   unpack 63 1 7414304362517116252,
   unpack 63 1 8301732804363521911,
   unpack 58 1 55837063905556059,
   unpack 58 1 283122380519319462,
   unpack 55 1 28042778441151722,
   unpack 54 1 17811276416647323,
   unpack 87 1 27194268801205986290701364,
   unpack 83 1 7308812385022715412165344,
   unpack 75 1 7971704106064613799421,
   unpack 71 1 321606578793989893240,
   unpack 70 1 282768600220445761795,
   unpack 66 1 13239038303899561711,
   unpack 64 1 3334631105385552832,
   unpack 59 1 22072209890444521,
   unpack 60 1 257613294169395035,
   unpack 55 1 6008637247131123,
   unpack 56 1 17825730297717868,
   unpack 52 1 669101811015483,
   unpack 52 1 777285264268048,
   unpack 84 1 2239447691325151369281176,
   unpack 80 1 917358635406082759826053,
   unpack 74 1 992426307681429933812,
   unpack 70 1 1076936932254521836803,
   unpack 67 1 34244001091202627250,
   unpack 64 1 14563880735684373421,
   unpack 60 1 96198256342671300,
   unpack 60 1 936372346351742987,
   unpack 57 1 28539642519053679,
   unpack 56 1 60136746600523794,
   unpack 53 1 1375428504557613,
   unpack 52 1 3788731990099155,
   unpack 50 1 269564535042360,
   unpack 49 1 469267801746985,
   unpack 85 1 4960134770549457005710628,
   unpack 78 1 73455802964118520490953,
   unpack 74 1 1245752717113496547210,
   unpack 70 1 992670734812554130080,
   unpack 68 1 73167753679098620211,
   unpack 63 1 8422182396286115153,
   unpack 60 1 34941362357164124,
   unpack 58 1 244361880884923630,
   unpack 57 1 14828921094309599,
   unpack 55 1 31344694465806628,
   unpack 53 1 1429079412660737,
   unpack 50 1 1088482266554413,
   unpack 49 1 119681698768645,
   unpack 47 1 107624248364155,
   unpack 46 1 10513109601700,
   unpack 85 1 6273817016375145484684581,
   unpack 74 1 1798927351536435364859,
   unpack 73 1 1594114120569162812991,
   unpack 70 1 931830489711069900314,
   unpack 66 1 6318704444239870049,
   unpack 63 1 8422099269251466013,
   unpack 59 1 121590044224189559,
   unpack 59 1 444974393236181509,
   unpack 56 1 9780324408559255,
   unpack 55 1 28323276073710754,
   unpack 52 1 898142485082480,
   unpack 50 1 1094943803699994,
   unpack 48 1 67689453953077,
   unpack 46 1 65030727574140,
   unpack 42 1 855559618739,
   unpack 42 1 4335812147849,
   unpack 84 1 2990732877011918368162257,
   unpack 76 1 59345853466732156144886,
   unpack 73 1 1027317731183650724832,
   unpack 68 1 276884820052663196140,
   unpack 66 1 5272420790356133555,
   unpack 59 1 483478793733236976,
   unpack 60 1 48100165820547205,
   unpack 57 1 138498443507318678,
   unpack 56 1 1559073762763551,
   unpack 54 1 14049477129346303,
   unpack 52 1 552819264783922,
   unpack 48 1 278503316843779,
   unpack 48 1 51706961572874,
   unpack 45 1 29442786159941,
   unpack 45 1 3138661941463,
   unpack 39 1 68970814173,
   unpack 44 1 3599571592879,
   unpack 81 1 546089397422300315948452,
   unpack 76 1 69543622711726081938474,
   unpack 72 1 519848408899798658441,
   unpack 69 1 444767745051324678214,
   unpack 65 1 7623847874354326672,
   unpack 62 1 3994301948229549574,
   unpack 59 1 13914088363073740,
   unpack 58 1 227573716026029445,
   unpack 56 1 16142196994721106,
   unpack 54 1 13624911227345198,
   unpack 51 1 333425148071693,
   unpack 49 1 515372207424276,
   unpack 45 1 5879856987604,
   unpack 46 1 53480575361738,
   unpack 43 1 7294976777243,
   unpack 43 1 8548473263431,
   unpack 39 1 84587616176,
   unpack 43 1 8047116018844,
   unpack 81 1 435158439752108328086713,
   unpack 76 1 59669240358427602919503,
   unpack 72 1 755928578549928430360,
   unpack 68 1 254962980526307732170,
   unpack 65 1 8993877829554135812,
   unpack 61 1 2236199131823955609,
   unpack 59 1 7196903883496109,
   unpack 57 1 138944844294646275,
   unpack 55 1 974018284946293,
   unpack 53 1 8015368827052526,
   unpack 51 1 446208254069026,
   unpack 48 1 227158073657223,
   unpack 46 1 5592728309515,
   unpack 43 1 7640452896716,
   unpack 44 1 3139199571963,
   unpack 41 1 230105216801,
   unpack 42 1 607099150839,
   unpack 37 1 125132485618,
   unpack 42 1 678889555625,
   unpack 79 1 129512091831759664759050,
   unpack 75 1 35285870406800056743196,
   unpack 72 1 878864051934097645879,
   unpack 68 1 240692952505499135688,
   unpack 64 1 4584664625437105014,
   unpack 61 1 2103241660983537664,
   unpack 59 1 45415698317116842,
   unpack 57 1 124516830166856625,
   unpack 55 1 4561539834763946,
   unpack 53 1 7327405727860413,
   unpack 50 1 122847637184316,
   unpack 48 1 251038934415797,
   unpack 45 1 6936269486919,
   unpack 45 1 27805668744404,
   unpack 42 1 3368931401988,
   unpack 43 1 7865395310112,
   unpack 41 1 470968738972,
   unpack 42 1 4342905558721,
   unpack 40 1 222563263902,
   unpack 41 1 1780157332764,
   unpack 81 1 277703360853592550254864,
   unpack 76 1 60544149819259843637359,
   unpack 72 1 925245353690322372903,
   unpack 67 1 130267984578583229592,
   unpack 64 1 4235792727612278395,
   unpack 61 1 1844909539390682158,
   unpack 59 1 118275908048448446,
   unpack 57 1 108306857063024938,
   unpack 55 1 7459786729642024,
   unpack 52 1 3874923907949874,
   unpack 50 1 195491468155340,
   unpack 43 1 1372193665045,
   unpack 46 1 9673687686051,
   unpack 40 1 1075929949346,
   unpack 45 1 8574624569699,
   unpack 42 1 4365748080889,
   unpack 43 1 1586163872384,
   unpack 42 1 3711793405947,
   unpack 42 1 242053952687,
   unpack 41 1 1817165391267,
   unpack 42 1 1035151217390,
   unpack 80 1 187932191393560621906020,
   unpack 76 1 71660348075206595026002,
   unpack 72 1 754297489833597995889,
   unpack 67 1 132793109777411606192,
   unpack 64 1 425279397140076216,
   unpack 60 1 988520986816532342,
   unpack 58 1 60621671560392491,
   unpack 57 1 111228284109733610,
   unpack 53 1 1410679070383193,
   unpack 52 1 3911681830270938,
   unpack 48 1 241331327951028,
   unpack 48 1 247352839037101,
   unpack 46 1 56509404526099,
   unpack 45 1 32794585606347,
   unpack 44 1 14473565564063,
   unpack 44 1 16545506312731,
   unpack 41 1 1845866516657,
   unpack 43 1 7286054766120,
   unpack 39 1 133698131776,
   unpack 42 1 3592547675752,
   unpack 39 1 455831949592,
   unpack 42 1 3414580355584,
   unpack 83 1 2255057493556378620926310,
   unpack 76 1 75357400716412120073971,
   unpack 72 1 745717708943212315924,
   unpack 68 1 256822049685266456940,
   unpack 64 1 3132219951798059422,
   unpack 61 1 1931663504897313639,
   unpack 58 1 13774408456821408,
   unpack 55 1 30596402664415912,
   unpack 54 1 1529083663356212,
   unpack 51 1 1721410923322555,
   unpack 49 1 53410265937164,
   unpack 46 1 3410288281533,
   unpack 45 1 331677220503,
   unpack 43 1 589891670308,
   unpack 44 1 1542629472516,
   unpack 43 1 7891878221403,
   unpack 43 1 1823379189702,
   unpack 42 1 4054183728851,
   unpack 42 1 72278895591,
   unpack 41 1 2163563419652,
   unpack 42 1 717991773080,
   unpack 42 1 3532040879345,
   unpack 41 1 110162721173,
   unpack 83 1 1150392680958574600829011,
   unpack 76 1 74943180785765742002005,
   unpack 72 1 1092320934346270903414,
   unpack 68 1 271753118774274045492,
   unpack 64 1 2680228880191816363,
   unpack 61 1 2267815005208540104,
   unpack 58 1 8225290533931658,
   unpack 55 1 34981987603762621,
   unpack 54 1 1051926807532113,
   unpack 51 1 1856984458284591,
   unpack 50 1 189902739143484,
   unpack 44 1 4303587122086,
   unpack 45 1 1873005604852,
   unpack 41 1 1725030780146,
   unpack 43 1 170179920692,
   unpack 44 1 15851725276543,
   unpack 42 1 559144732030,
   unpack 42 1 3440178404627,
   unpack 42 1 1078367445409,
   unpack 41 1 1889294455825,
   unpack 40 1 859218116684,
   unpack 41 1 294955755131,
   unpack 40 1 232583263960,
   unpack 41 1 1712755687411,
   unpack 84 1 2089835630897369570965207,
   unpack 77 1 134942943563900437639592,
   unpack 72 1 666071105208013674141,
   unpack 68 1 254448745429473932852,
   unpack 65 1 1713574664440706380,
   unpack 61 1 1876197187990663263,
   unpack 59 1 32198685247040478,
   unpack 57 1 117479737421982939,
   unpack 54 1 436906958504918,
   unpack 53 1 7088676865966181,
   unpack 50 1 70074872567440,
   unpack 48 1 246198396923107,
   unpack 46 1 2318529786431,
   unpack 45 1 30842477703401,
   unpack 38 1 42694172701,
   unpack 42 1 3772549886814,
   unpack 41 1 166398927185,
   unpack 42 1 3355148844637,
   unpack 42 1 689408572204,
   unpack 41 1 1853565999441,
   unpack 41 1 105472267342,
   unpack 38 1 244415470715,
   unpack 42 1 1003355652602,
   unpack 42 1 737699079588,
   unpack 42 1 3792168559754,
   unpack 85 1 7706737980393191528114501,
   unpack 79 1 468805771577842328597677,
   unpack 73 1 1366807052722629750622,
   unpack 70 1 919406251699854171256,
   unpack 66 1 15595432413135717872,
   unpack 63 1 8116720917490984790,
   unpack 60 1 2327516844537667,
   unpack 59 1 438313783771870260,
   unpack 56 1 6131227130558724,
   unpack 54 1 17716587863121741,
   unpack 53 1 1688166177221607,
   unpack 51 1 1850377990038963,
   unpack 49 1 48505210463997,
   unpack 47 1 139949588466842,
   unpack 46 1 12833207614141,
   unpack 46 1 53192267365776,
   unpack 45 1 4180253629044,
   unpack 45 1 33371420255928,
   unpack 46 1 15432072389815,
   unpack 46 1 58221657053540,
   unpack 46 1 17132177707996,
   unpack 46 1 54203892609807,
   unpack 46 1 13103969289529,
   unpack 46 1 58113333303081,
   unpack 45 1 5067775205610,
   unpack 44 1 898151645478,
   unpack 86 1 11341035929480027508215794,
   unpack 80 1 1053981334546000135203750,
   unpack 75 1 4960548719348283332374,
   unpack 72 1 3852984687313584798904,
   unpack 68 1 58389010062279259371,
   unpack 66 1 57110241078939114059,
   unpack 63 1 1571792543346631301,
   unpack 61 1 1954789739286930843,
   unpack 59 1 121477674852705195,
   unpack 57 1 117748367893783699,
   unpack 55 1 682116419331070,
   unpack 54 1 14170800352818111,
   unpack 52 1 511885898336918,
   unpack 51 1 2134878928489809,
   unpack 51 1 215299048929088,
   unpack 51 1 1946529126251535,
   unpack 51 1 454536713313955,
   unpack 51 1 1747025162882544,
   unpack 50 1 17548116772733,
   unpack 50 1 1086346732612305,
   unpack 50 1 69014473607391,
   unpack 50 1 967067527904010,
   unpack 50 1 261703175116671,
   unpack 50 1 878308683163334,
   unpack 50 1 178336881185360,
   unpack 50 1 1111283276443365,
   unpack 51 1 150703446816891]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 66 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 66 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 66 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 66 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 66 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 66 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 66 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 66 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 66 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 66 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 66 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 66 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 66 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 66 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 66 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 66 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 66 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 66 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 66 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 66 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 66 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 66 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 66 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 66 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 66 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 66 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 66 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 66 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 66 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s66

namespace FermionOffset.Pt27s67

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 124 1 20633823966279326983230456482242756608

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 119 1 78715012795310186905190430358721693,
   unpack 113 1 1623137509290662231410297267157593,
   unpack 108 1 266392489373497278715800143936086,
   unpack 110 1 232350084265014255374004126019056,
   unpack 102 1 3936580888517846870682900463744,
   unpack 99 1 107264902331115821533315493824,
   unpack 105 1 2443439342880394775706105283150,
   unpack 100 1 1123741791555751835701930685277,
   unpack 93 1 8586541744855458096520176179,
   unpack 91 1 2010727995292854492660053298,
   unpack 103 1 1962328616608355285270000450683,
   unpack 96 1 9604459071601587988941857579,
   unpack 91 1 61871498491894899309895217,
   unpack 85 1 35837737672885006649536451,
   unpack 83 1 262076328382975679491201,
   unpack 98 1 11373396257777925751193150418,
   unpack 92 1 4270909568689041756346065874,
   unpack 88 1 40276396725812531479942906,
   unpack 84 1 14844405859729487116889311,
   unpack 81 1 525287553795442835729333,
   unpack 75 1 34184040305919642961785,
   unpack 97 1 15422459422292373754772548868,
   unpack 91 1 1871681961757235219276686574,
   unpack 86 1 4595971448550942434653545,
   unpack 78 1 56728125311619078865105,
   unpack 79 1 84448510542697428898781,
   unpack 73 1 1410714686099364529613,
   unpack 70 1 102413203739418909125,
   unpack 93 1 1029140063537108464887810596,
   unpack 89 1 491820240067097257675715457,
   unpack 84 1 4374086658092036043462287,
   unpack 80 1 931665983330263303756330,
   unpack 76 1 12767629211633593239568,
   unpack 72 1 3575419296484705265100,
   unpack 69 1 578141105049882530174,
   unpack 68 1 244535240170497733713,
   unpack 91 1 378960231542491893800531301,
   unpack 86 1 62868634217583353607382428,
   unpack 81 1 95909505631400095913693,
   unpack 77 1 143766588081750828243631,
   unpack 74 1 3115475218812911037082,
   unpack 70 1 291238804211865345446,
   unpack 67 1 23138179443290388411,
   unpack 64 1 14270109605225645433,
   unpack 63 1 1352234263295741642,
   unpack 89 1 19691011796671266129141937,
   unpack 84 1 16652447517012476106442113,
   unpack 74 1 2355531976508634651630,
   unpack 76 1 66706911755502558551138,
   unpack 70 1 1100275329207675120044,
   unpack 68 1 225297310393729885513,
   unpack 62 1 3719988168744032441,
   unpack 63 1 8999448111930141709,
   unpack 60 1 153892016772589353,
   unpack 58 1 241136173743292445,
   unpack 88 1 36354778112106751480949967,
   unpack 81 1 2126462039140813201947836,
   unpack 77 1 35848723045579606966242,
   unpack 72 1 3825584631201648277699,
   unpack 69 1 28413806957197380560,
   unpack 66 1 11156509198805870749,
   unpack 64 1 3745380065035839108,
   unpack 59 1 566702620567063988,
   unpack 59 1 73089863066915568,
   unpack 53 1 8075919890417173,
   unpack 54 1 1211433792671700,
   unpack 86 1 17513633120444114327575983,
   unpack 80 1 1158158495381421483849350,
   unpack 73 1 9014018635177978392361,
   unpack 71 1 2137482339505665522141,
   unpack 67 1 119931114167752611654,
   unpack 64 1 17027456955530009624,
   unpack 60 1 989565033990667083,
   unpack 60 1 889170464941423609,
   unpack 51 1 1872013061688426,
   unpack 55 1 29699959646850523,
   unpack 51 1 2033115315699540,
   unpack 51 1 1860851436135974,
   unpack 83 1 831104967150497685862686,
   unpack 79 1 499398765648338072927583,
   unpack 71 1 374433942568558085327,
   unpack 67 1 16718892178853350240,
   unpack 66 1 6941709113573297157,
   unpack 62 1 725089101750189940,
   unpack 60 1 183542520035156913,
   unpack 56 1 11390098586906948,
   unpack 56 1 10436531218257330,
   unpack 52 1 1022545297549995,
   unpack 52 1 901807517685876,
   unpack 48 1 23823283458257,
   unpack 48 1 30160589790732,
   unpack 80 1 18168224909694739605559,
   unpack 76 1 67121198345318410077950,
   unpack 71 1 256556832532557554901,
   unpack 67 1 120552741513259401295,
   unpack 64 1 2540626085454433815,
   unpack 60 1 933152027472958546,
   unpack 54 1 15186054571506678,
   unpack 56 1 65281932208652056,
   unpack 53 1 2241039158880655,
   unpack 52 1 4013403125159227,
   unpack 49 1 130662779493002,
   unpack 48 1 256313191807267,
   unpack 46 1 17448125635008,
   unpack 45 1 29007052268893,
   unpack 82 1 1138055414064081624835549,
   unpack 73 1 494114724344239203212,
   unpack 71 1 338334387705816032162,
   unpack 67 1 121952518411986331726,
   unpack 64 1 2152917706100381748,
   unpack 59 1 523235033468825689,
   unpack 56 1 3159359544409709,
   unpack 54 1 14257663119785881,
   unpack 53 1 186200139131161,
   unpack 51 1 2044527419722944,
   unpack 49 1 65057206111045,
   unpack 47 1 114525107941539,
   unpack 45 1 5127704029962,
   unpack 41 1 2033673488917,
   unpack 42 1 393998589892,
   unpack 82 1 1127267675829695586857236,
   unpack 72 1 544139394162350256954,
   unpack 70 1 205068124831712911107,
   unpack 66 1 68417330031908104723,
   unpack 63 1 1951927499269134814,
   unpack 59 1 574421649798940018,
   unpack 55 1 6218235936930336,
   unpack 55 1 30294309917718668,
   unpack 52 1 314261890714080,
   unpack 51 1 1962505487891021,
   unpack 48 1 7923247425111,
   unpack 47 1 117263447248442,
   unpack 44 1 3469084363895,
   unpack 42 1 4306833319803,
   unpack 35 1 6988739763,
   unpack 40 1 1034518702030,
   unpack 81 1 576533805940076471169075,
   unpack 69 1 531471620335271979888,
   unpack 70 1 216859200915571496428,
   unpack 65 1 28445514084488332119,
   unpack 63 1 2172307410482446094,
   unpack 56 1 67684174897461173,
   unpack 57 1 31895573881694203,
   unpack 54 1 14150457630069604,
   unpack 53 1 1881747559068622,
   unpack 50 1 1006888881666787,
   unpack 49 1 140505831663130,
   unpack 45 1 33977468348645,
   unpack 44 1 1542658752153,
   unpack 39 1 542541961999,
   unpack 42 1 1002286226807,
   unpack 35 1 2700937810,
   unpack 40 1 77198581818,
   unpack 76 1 7658377962990129143489,
   unpack 72 1 4463730890130421345814,
   unpack 69 1 133457117319523383203,
   unpack 65 1 28077287480526457414,
   unpack 61 1 440624625052578673,
   unpack 58 1 285194295504149035,
   unpack 56 1 11536223611490403,
   unpack 54 1 14833089392985361,
   unpack 52 1 511512834036578,
   unpack 50 1 937038278799773,
   unpack 48 1 67463178465633,
   unpack 46 1 55878875732142,
   unpack 41 1 296473040583,
   unpack 42 1 3544174628424,
   unpack 40 1 831732108078,
   unpack 40 1 939195214955,
   unpack 35 1 6163018098,
   unpack 39 1 528618757847,
   unpack 78 1 69133374593448060859601,
   unpack 72 1 4205269097402832377629,
   unpack 68 1 17300358074596637346,
   unpack 64 1 15304407039554243831,
   unpack 61 1 480090973611390387,
   unpack 58 1 241650109349203989,
   unpack 56 1 13899859313314366,
   unpack 54 1 14302376884270688,
   unpack 52 1 850154073165720,
   unpack 50 1 863123999375010,
   unpack 47 1 4217390789502,
   unpack 44 1 16848144316783,
   unpack 43 1 1487520634198,
   unpack 38 1 271247431282,
   unpack 41 1 450050800393,
   unpack 36 1 57112201735,
   unpack 39 1 76265533398,
   unpack 35 1 26797398555,
   unpack 38 1 29116555273,
   unpack 76 1 18455297287522797367548,
   unpack 72 1 3994901763181744024905,
   unpack 68 1 30831114036707835115,
   unpack 64 1 15152564781357662060,
   unpack 60 1 175956251385457457,
   unpack 58 1 230302782576521897,
   unpack 56 1 16566287272876689,
   unpack 54 1 13541909794935693,
   unpack 52 1 1060930686709233,
   unpack 49 1 544580449658945,
   unpack 47 1 22343660904392,
   unpack 45 1 29236357300301,
   unpack 41 1 397975811898,
   unpack 42 1 3505231120183,
   unpack 39 1 509029657510,
   unpack 40 1 998325855282,
   unpack 36 1 14872658814,
   unpack 39 1 480465386106,
   unpack 36 1 11147362347,
   unpack 37 1 125732200671,
   unpack 78 1 57304555543835522999132,
   unpack 72 1 4609293832671890928820,
   unpack 68 1 20149865986547202048,
   unpack 63 1 8380019075281855058,
   unpack 60 1 148492278925581746,
   unpack 57 1 134530865509378122,
   unpack 55 1 2429543465989396,
   unpack 53 1 7392611436696232,
   unpack 51 1 142865919197417,
   unpack 49 1 456167720063072,
   unpack 47 1 33870765131304,
   unpack 43 1 7111090273688,
   unpack 43 1 1883416198827,
   unpack 37 1 34298907319,
   unpack 41 1 311552926184,
   unpack 38 1 248999884131,
   unpack 39 1 59459036586,
   unpack 37 1 129126220880,
   unpack 38 1 13920811291,
   unpack 36 1 61964070735,
   unpack 38 1 61739598478,
   unpack 76 1 778460273365812098952,
   unpack 73 1 7731749446901453808282,
   unpack 68 1 8447581822482630819,
   unpack 63 1 8875281117439595764,
   unpack 61 1 464372447030305941,
   unpack 56 1 71969378930894724,
   unpack 54 1 2550552604666453,
   unpack 53 1 7739109828462417,
   unpack 50 1 257943195511766,
   unpack 49 1 444027954376580,
   unpack 44 1 13318020276339,
   unpack 45 1 26588628526420,
   unpack 42 1 3833954848445,
   unpack 42 1 3587339346138,
   unpack 40 1 1087107551969,
   unpack 41 1 1724344261267,
   unpack 38 1 216880261327,
   unpack 39 1 503489730738,
   unpack 35 1 27207505896,
   unpack 38 1 220816607995,
   unpack 36 1 57558472896,
   unpack 38 1 220537194588,
   unpack 79 1 39610844071380153052747,
   unpack 73 1 7607159005239990038295,
   unpack 68 1 6969991854776273614,
   unpack 64 1 16567916534269553658,
   unpack 60 1 106359938682472383,
   unpack 57 1 122489294315712551,
   unpack 55 1 8670726601752676,
   unpack 51 1 2211908196671792,
   unpack 51 1 515992094153235,
   unpack 47 1 135155406391183,
   unpack 46 1 16759773253914,
   unpack 42 1 366399864938,
   unpack 42 1 477171108525,
   unpack 40 1 273010764879,
   unpack 41 1 413268829857,
   unpack 39 1 548971254384,
   unpack 40 1 222329379489,
   unpack 39 1 431245659355,
   unpack 39 1 88126228527,
   unpack 38 1 247858210486,
   unpack 38 1 4680082359,
   unpack 38 1 241955438556,
   unpack 38 1 42706412785,
   unpack 80 1 299478431887815943987201,
   unpack 72 1 4643787792164606316191,
   unpack 68 1 26526297095770939911,
   unpack 65 1 27835289499015249665,
   unpack 59 1 13457666955850843,
   unpack 58 1 224640511210754452,
   unpack 55 1 7119037946655003,
   unpack 52 1 3779956958154784,
   unpack 51 1 420879519639691,
   unpack 48 1 224271102425802,
   unpack 46 1 2305681682970,
   unpack 42 1 4027578667071,
   unpack 41 1 134115896176,
   unpack 40 1 1096594926358,
   unpack 38 1 11690230404,
   unpack 41 1 1710096916992,
   unpack 38 1 19463385702,
   unpack 39 1 422451105106,
   unpack 37 1 13751188377,
   unpack 35 1 30019735883,
   unpack 36 1 68563722978,
   unpack 37 1 7246561280,
   unpack 34 1 1423310971,
   unpack 37 1 129508295004,
   unpack 80 1 66593511861975653007403,
   unpack 73 1 7994544652466346622348,
   unpack 68 1 11853694851496335242,
   unpack 65 1 29020404134140619255,
   unpack 61 1 139596592545580340,
   unpack 58 1 216945070933099013,
   unpack 56 1 17662875166036669,
   unpack 53 1 8529078812632021,
   unpack 51 1 263620684856331,
   unpack 49 1 507126419678700,
   unpack 47 1 14150771175026,
   unpack 45 1 26984932136877,
   unpack 43 1 1052836969493,
   unpack 41 1 2114170762312,
   unpack 40 1 149665679497,
   unpack 32 1 760528859,
   unpack 37 1 16705908430,
   unpack 36 1 59078254103,
   unpack 37 1 11275714385,
   unpack 37 1 134519599124,
   unpack 38 1 65795233076,
   unpack 37 1 127202608602,
   unpack 38 1 64012189882,
   unpack 39 1 136319064953,
   unpack 38 1 221777702814,
   unpack 81 1 379055146996874665891908,
   unpack 75 1 29118441805520002753927,
   unpack 69 1 26625877720674025533,
   unpack 66 1 64988969811870341894,
   unpack 62 1 120777379360625088,
   unpack 59 1 542202894122391954,
   unpack 57 1 15815543038545927,
   unpack 55 1 28989179379907248,
   unpack 53 1 1616204469949556,
   unpack 51 1 1791153000800341,
   unpack 49 1 34944541502715,
   unpack 47 1 128024392401485,
   unpack 45 1 2133899194252,
   unpack 44 1 13966532863714,
   unpack 41 1 101281445192,
   unpack 42 1 3339851526758,
   unpack 40 1 56029055841,
   unpack 41 1 1947229453114,
   unpack 42 1 961173320323,
   unpack 42 1 3537662781136,
   unpack 41 1 128213265248,
   unpack 41 1 2090458925663,
   unpack 42 1 874951408575,
   unpack 42 1 3645597012494,
   unpack 40 1 9870013859,
   unpack 41 1 228235986086,
   unpack 83 1 2278283141553420020752530,
   unpack 76 1 66397263537887790958460,
   unpack 71 1 129874110565733580623,
   unpack 68 1 272337668108308101297,
   unpack 65 1 8684208504991584876,
   unpack 62 1 3874009373804274056,
   unpack 59 1 24887177890917381,
   unpack 57 1 133171580099264526,
   unpack 55 1 6006574439723877,
   unpack 53 1 7713336845814746,
   unpack 52 1 1031940818421926,
   unpack 50 1 943072869626135,
   unpack 48 1 15350078761358,
   unpack 47 1 138399757182035,
   unpack 47 1 17429363542503,
   unpack 47 1 120055172955672,
   unpack 47 1 23460470626567,
   unpack 47 1 113366825662543,
   unpack 47 1 32262470774720,
   unpack 47 1 107334132577703,
   unpack 47 1 32894462386621,
   unpack 46 1 67125068602319,
   unpack 46 1 12466187833876,
   unpack 46 1 56854672740635,
   unpack 46 1 4983923551708,
   unpack 47 1 117883659489445,
   unpack 48 1 52236496054943]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 67 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 67 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 67 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 67 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 67 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 67 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 67 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 67 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 67 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 67 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 67 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 67 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 67 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 67 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 67 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 67 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 67 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 67 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 67 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 67 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 67 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 67 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 67 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 67 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 67 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 67 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 67 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 67 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 67 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s67

namespace FermionOffset.Pt27s68

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 128 1 270141183460469231731687303715884105728

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 123 1 2647648337937390716312860817645381941,
   unpack 116 1 827473652550719916578646549714096,
   unpack 111 1 2487337823374098582522124955021293,
   unpack 112 1 288656355967883473804861012178297,
   unpack 104 1 19618879303888280512660293880195,
   unpack 102 1 1054035869195894305540558619574,
   unpack 108 1 20728122154316507795536467626889,
   unpack 103 1 9757657869843163610739487374629,
   unpack 94 1 3595701432311636689862106999,
   unpack 93 1 8009901002184154289258196756,
   unpack 106 1 8844136122424721818522667356889,
   unpack 99 1 97314462154617213804487408118,
   unpack 95 1 8876902080140303144291870277,
   unpack 87 1 38173101337699966853735789,
   unpack 87 1 35875799921834886132101766,
   unpack 103 1 2001635215994702953335802190623,
   unpack 92 1 1102873474622288829295119311,
   unpack 92 1 722673242176223660353685307,
   unpack 82 1 634436757338319317735517,
   unpack 84 1 3764534367589233017931225,
   unpack 80 1 908387490727221746606118,
   unpack 101 1 463471152412933166083848797572,
   unpack 93 1 9618076896452380351821072275,
   unpack 90 1 233167815584495167300314813,
   unpack 83 1 1464255478137729738636078,
   unpack 82 1 362370232478589894888833,
   unpack 76 1 2079398125606442593893,
   unpack 74 1 1978450531049735850905,
   unpack 97 1 8762925542237241082356874123,
   unpack 92 1 4792036915123566402662189155,
   unpack 86 1 5994751521167085071989043,
   unpack 83 1 7613523990758885272644340,
   unpack 79 1 115056057004092374457964,
   unpack 76 1 62644745513613584788227,
   unpack 73 1 8665760662168552186010,
   unpack 71 1 2339050149954951935437,
   unpack 95 1 9057834889036932903419351951,
   unpack 90 1 957778599416988032182597221,
   unpack 84 1 128980624724481697201262,
   unpack 80 1 1146772805132797675697801,
   unpack 77 1 1261541089202648116294,
   unpack 73 1 1581481870711570329679,
   unpack 70 1 209492781319418676776,
   unpack 64 1 18211946403508149127,
   unpack 67 1 28493278623902887583,
   unpack 92 1 872395496854791940915494157,
   unpack 87 1 139543970241241568301552857,
   unpack 82 1 476461534969498191983085,
   unpack 79 1 492368683542791441406460,
   unpack 73 1 1867585572789773148227,
   unpack 71 1 1796037929550408147881,
   unpack 66 1 59268458598191129759,
   unpack 66 1 68869018010377761837,
   unpack 64 1 3249590907769484074,
   unpack 62 1 3799463924861528397,
   unpack 88 1 11242097958569584546539454,
   unpack 85 1 30271334841333542587341990,
   unpack 81 1 603759694403925911642586,
   unpack 76 1 61128947783182183646629,
   unpack 72 1 950021634070873580143,
   unpack 68 1 225372909341287726866,
   unpack 63 1 243885945331525670,
   unpack 64 1 16761987669072249029,
   unpack 63 1 2199566696281407844,
   unpack 58 1 240037001634534159,
   unpack 58 1 11919543552911343,
   unpack 87 1 37492135666699923354503189,
   unpack 83 1 7794636767639271256165157,
   unpack 78 1 26865838033406606423825,
   unpack 72 1 4357066121004499755335,
   unpack 70 1 255372073493224174378,
   unpack 65 1 34490609034774221033,
   unpack 61 1 284574039592080524,
   unpack 63 1 7187056855174427893,
   unpack 59 1 49613404112273408,
   unpack 58 1 277610460918429108,
   unpack 54 1 2161538718618064,
   unpack 54 1 17234645988891413,
   unpack 86 1 17870052923630314420380834,
   unpack 82 1 3633449178212358302146915,
   unpack 76 1 13979116360387007558646,
   unpack 69 1 12544536305517045009,
   unpack 69 1 134680049779604602246,
   unpack 64 1 15876539764331588219,
   unpack 61 1 560471436787845975,
   unpack 59 1 553226200353732642,
   unpack 59 1 67189549226872497,
   unpack 53 1 370394919729403,
   unpack 55 1 3721274246885058,
   unpack 51 1 302286212463036,
   unpack 51 1 280958943134682,
   unpack 84 1 966379933394377601383193,
   unpack 80 1 1004470256869203035656836,
   unpack 74 1 3930359315606094917813,
   unpack 68 1 253731348422167355149,
   unpack 68 1 62918599454671300686,
   unpack 64 1 14417236886414771451,
   unpack 61 1 1897664859834435922,
   unpack 60 1 889317778440661001,
   unpack 54 1 3027551752593670,
   unpack 56 1 56718191336436364,
   unpack 49 1 58165835383512,
   unpack 52 1 3472345460254472,
   unpack 47 1 10553686488437,
   unpack 47 1 121067670117995,
   unpack 84 1 3365224045930303209305018,
   unpack 78 1 253271697206263130453742,
   unpack 73 1 381405525358200639111,
   unpack 69 1 463563675286856895636,
   unpack 67 1 30147833005812927555,
   unpack 58 1 280846966448107151,
   unpack 59 1 72808196400178634,
   unpack 57 1 111333812087518272,
   unpack 57 1 36023359700272085,
   unpack 53 1 7608763107082366,
   unpack 53 1 2058282953652548,
   unpack 49 1 491737930739713,
   unpack 48 1 2176397366210,
   unpack 43 1 7036346674976,
   unpack 44 1 2326600075261,
   unpack 83 1 1098125546593363509948006,
   unpack 77 1 145328047855962145329165,
   unpack 72 1 543786923141174795368,
   unpack 69 1 476229011479556802567,
   unpack 65 1 8719481600374624129,
   unpack 62 1 3626285616389492921,
   unpack 49 1 126484785838825,
   unpack 58 1 227256009672302271,
   unpack 55 1 7278563813633280,
   unpack 54 1 15215005810854446,
   unpack 51 1 146780157623418,
   unpack 50 1 990626711289980,
   unpack 46 1 5248105154092,
   unpack 46 1 56610736235197,
   unpack 42 1 3872942754617,
   unpack 43 1 8547205064740,
   unpack 82 1 681510649652258239155058,
   unpack 77 1 126150597955031269561507,
   unpack 72 1 407529355549084075711,
   unpack 67 1 138561073782419276761,
   unpack 64 1 36721079652707046,
   unpack 60 1 906639516243651902,
   unpack 59 1 56071201546502660,
   unpack 57 1 108490619576130709,
   unpack 56 1 17315171975057435,
   unpack 53 1 7830804520929989,
   unpack 52 1 1029282965685544,
   unpack 49 1 432719431436249,
   unpack 48 1 55515345932184,
   unpack 42 1 860253897053,
   unpack 45 1 6681992844380,
   unpack 40 1 72854317499,
   unpack 43 1 802525085304,
   unpack 80 1 47904739258856637318529,
   unpack 76 1 67100897438421956667090,
   unpack 71 1 3908679535806367590,
   unpack 67 1 121411461822851104672,
   unpack 64 1 3578348924816619008,
   unpack 61 1 2139216137579923869,
   unpack 59 1 132068271717817577,
   unpack 57 1 128893006155932764,
   unpack 55 1 5492599054531872,
   unpack 53 1 8267079660295323,
   unpack 51 1 519497101764921,
   unpack 49 1 510495780421377,
   unpack 45 1 5901542138254,
   unpack 45 1 31362340722851,
   unpack 43 1 6680575875860,
   unpack 43 1 7960567057249,
   unpack 40 1 189878504907,
   unpack 42 1 3778459158546,
   unpack 79 1 22941455239592599644358,
   unpack 75 1 31642679182546505766834,
   unpack 71 1 357332555349710361039,
   unpack 66 1 72682656722972682867,
   unpack 63 1 321276347510168836,
   unpack 61 1 1978346980287446738,
   unpack 59 1 106488006789292199,
   unpack 57 1 122791992926546563,
   unpack 55 1 5699079153280240,
   unpack 53 1 7346567360746918,
   unpack 51 1 419990517077186,
   unpack 48 1 259310792065839,
   unpack 46 1 3373600137706,
   unpack 42 1 4250890428792,
   unpack 43 1 807921121626,
   unpack 40 1 919165426224,
   unpack 42 1 850548056406,
   unpack 39 1 515168988489,
   unpack 41 1 336805761301,
   unpack 78 1 36019090068461516163857,
   unpack 74 1 17845431491446285392860,
   unpack 70 1 97842237681439485839,
   unpack 66 1 61918080297777119053,
   unpack 63 1 1724562265444661055,
   unpack 60 1 1139085596742773817,
   unpack 58 1 4369009609335419,
   unpack 57 1 110626993308848594,
   unpack 55 1 8091072718008716,
   unpack 53 1 6987488078269546,
   unpack 50 1 42178217773108,
   unpack 48 1 264956476044183,
   unpack 45 1 23677695359,
   unpack 45 1 28052371408340,
   unpack 41 1 481178635153,
   unpack 43 1 7319279062583,
   unpack 41 1 253867434834,
   unpack 42 1 3390217668088,
   unpack 40 1 177470005250,
   unpack 40 1 832113582877,
   unpack 79 1 142734233069950759426274,
   unpack 75 1 28678420587692082064447,
   unpack 70 1 185884865993040873818,
   unpack 65 1 31179873792646046175,
   unpack 63 1 2297036990162189124,
   unpack 60 1 942018485325576166,
   unpack 58 1 64554657644966797,
   unpack 56 1 61135082534710909,
   unpack 54 1 2652316380612085,
   unpack 52 1 3888358641266926,
   unpack 50 1 189730830735591,
   unpack 47 1 129581364742750,
   unpack 46 1 13016755337709,
   unpack 43 1 6963168938577,
   unpack 43 1 86919392703,
   unpack 41 1 1967985638227,
   unpack 42 1 875910101484,
   unpack 40 1 1040571641607,
   unpack 41 1 394850931093,
   unpack 39 1 522448114147,
   unpack 40 1 273692330979,
   unpack 80 1 242635948059785436948995,
   unpack 75 1 32052475327771705757085,
   unpack 70 1 282757894754687461583,
   unpack 65 1 32297669278496258817,
   unpack 62 1 169980776383317067,
   unpack 59 1 561439080310568702,
   unpack 57 1 23591366738822833,
   unpack 55 1 34338673782281638,
   unpack 53 1 1078738737131320,
   unpack 52 1 3395633113955008,
   unpack 48 1 5163337350026,
   unpack 47 1 134900887592036,
   unpack 37 1 126228153283,
   unpack 44 1 16291330456512,
   unpack 42 1 3995073583941,
   unpack 42 1 4262392089263,
   unpack 35 1 944771349,
   unpack 41 1 1935406008738,
   unpack 36 1 860621809,
   unpack 37 1 130429406773,
   unpack 38 1 212461116640,
   unpack 39 1 514248559583,
   unpack 81 1 159086204103532246334662,
   unpack 75 1 35498554725715017619439,
   unpack 70 1 254971165188580935906,
   unpack 65 1 34298986263580475201,
   unpack 62 1 28409912308069345,
   unpack 59 1 489323560859259422,
   unpack 57 1 23916259985987216,
   unpack 54 1 17143164567271744,
   unpack 53 1 1596480035604818,
   unpack 51 1 1691235812309834,
   unpack 49 1 109370016637726,
   unpack 45 1 33532493963025,
   unpack 45 1 774417648110,
   unpack 39 1 25562687663,
   unpack 44 1 3520007741483,
   unpack 42 1 3641138991402,
   unpack 43 1 1956754608166,
   unpack 42 1 3402885160714,
   unpack 42 1 911062548965,
   unpack 41 1 1858544680654,
   unpack 41 1 423077114554,
   unpack 40 1 1015532415349,
   unpack 40 1 152145700330,
   unpack 82 1 287074071085212357328759,
   unpack 76 1 62568028715896789949526,
   unpack 70 1 22132793098681956341,
   unpack 66 1 64758224230819185670,
   unpack 62 1 369602528583210245,
   unpack 60 1 960068991687063137,
   unpack 57 1 1596479887046581,
   unpack 55 1 28489032805217750,
   unpack 54 1 4325046560168632,
   unpack 51 1 1713428131946058,
   unpack 49 1 74415582549247,
   unpack 47 1 116877448815688,
   unpack 43 1 7397266927027,
   unpack 43 1 7692491133645,
   unpack 38 1 38517287104,
   unpack 43 1 7136715375362,
   unpack 40 1 1665982925,
   unpack 37 1 114107193247,
   unpack 39 1 43204410107,
   unpack 38 1 243837366933,
   unpack 40 1 887719767761,
   unpack 39 1 2767818385,
   unpack 39 1 95303602685,
   unpack 41 1 1663971012080,
   unpack 83 1 811387427581576593399280,
   unpack 77 1 118975160036169372508432,
   unpack 72 1 833915692720116344022,
   unpack 67 1 147005338633506233440,
   unpack 64 1 2174781008989892631,
   unpack 61 1 1985242428438378896,
   unpack 59 1 61471725635375098,
   unpack 56 1 64948681360099063,
   unpack 55 1 5478313607376703,
   unpack 52 1 3538549534717378,
   unpack 50 1 56154984629777,
   unpack 48 1 229762481416358,
   unpack 46 1 9702143321458,
   unpack 44 1 13636881510697,
   unpack 42 1 879264644999,
   unpack 42 1 505423772102,
   unpack 41 1 1927131159385,
   unpack 40 1 1002012085336,
   unpack 40 1 178109019799,
   unpack 40 1 962368208567,
   unpack 36 1 57135294667,
   unpack 39 1 74557825465,
   unpack 30 1 32666410,
   unpack 39 1 544287271909,
   unpack 39 1 40674722059,
   unpack 84 1 3427663706548343707876467,
   unpack 78 1 232337805610451807283111,
   unpack 73 1 1155854452960464083650,
   unpack 69 1 535449185095071848576,
   unpack 66 1 11384636994211425620,
   unpack 63 1 8577130740294296589,
   unpack 60 1 28132238532429865,
   unpack 58 1 262175277192358403,
   unpack 56 1 6526823174933517,
   unpack 54 1 15294747026406779,
   unpack 52 1 243658662872694,
   unpack 51 1 1764666521968936,
   unpack 48 1 7070559428559,
   unpack 47 1 119290577486352,
   unpack 43 1 2151539516906,
   unpack 42 1 177362898709,
   unpack 44 1 17398829707792,
   unpack 44 1 3457636790929,
   unpack 43 1 1053602140575,
   unpack 44 1 13977166224382,
   unpack 40 1 970367342791,
   unpack 43 1 1487326687659,
   unpack 41 1 2115262061757,
   unpack 38 1 19123169799,
   unpack 42 1 1075772077273,
   unpack 45 1 34531474850007,
   unpack 84 1 233879774561112041615812,
   unpack 78 1 302093458416111976769525,
   unpack 74 1 1750621382828311956300,
   unpack 71 1 1878235913923293153398,
   unpack 68 1 62051938008931725318,
   unpack 65 1 30431588486677041856,
   unpack 62 1 455415357579763329,
   unpack 60 1 1040088058785646421,
   unpack 58 1 22032017323116766,
   unpack 56 1 71377171950643835,
   unpack 55 1 4810837580677967,
   unpack 54 1 14798427768654420,
   unpack 53 1 2228041172553751,
   unpack 51 1 1982806878371241,
   unpack 50 1 126342792136170,
   unpack 50 1 873641447676655,
   unpack 50 1 280074789777253,
   unpack 50 1 845336231138620,
   unpack 50 1 279726174228652,
   unpack 50 1 861236397710333,
   unpack 49 1 112836453694,
   unpack 49 1 494515057650442,
   unpack 49 1 131333535780067,
   unpack 48 1 257415435243418,
   unpack 49 1 101735949328902,
   unpack 50 1 1084049747760214,
   unpack 52 1 746149699069715]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 68 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 68 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 68 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 68 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 68 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 68 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 68 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 68 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 68 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 68 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 68 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 68 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 68 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 68 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 68 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 68 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 68 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 68 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 68 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 68 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 68 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 68 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 68 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 68 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 68 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 68 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 68 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 68 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 68 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s68

namespace FermionOffset.Pt27s69

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 128 1 270141183460469231731687303715884105728

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 123 1 2648340506496931572179323627071162388,
   unpack 116 1 1179524639218881964825344490102404,
   unpack 111 1 2377065383346000804600576459243812,
   unpack 112 1 250060109914544969678223295269032,
   unpack 104 1 19902579018863658359481669716770,
   unpack 102 1 755788472900115462643168662979,
   unpack 108 1 14209219527689306935326589370828,
   unpack 103 1 10017005303655428406655918130071,
   unpack 93 1 8495994941895313823814955652,
   unpack 92 1 3853690708577252035743901290,
   unpack 106 1 8469655545437021366131023877384,
   unpack 99 1 152109738750328613771605715386,
   unpack 94 1 851363526380241692962178515,
   unpack 89 1 145665313208312102229377399,
   unpack 87 1 27113020972619412045208231,
   unpack 103 1 2018703416021111834314576899558,
   unpack 95 1 30112993018349497704277141868,
   unpack 92 1 685365378590521624354052474,
   unpack 85 1 3384831125122341736368740,
   unpack 84 1 2876581891979220000957790,
   unpack 80 1 985300367926102118272566,
   unpack 101 1 533959103113438785808176270039,
   unpack 93 1 8826452360971115216516905256,
   unpack 90 1 283458403086097847327703963,
   unpack 83 1 2393388614936998590613271,
   unpack 82 1 280696222602281561847385,
   unpack 76 1 17982077985648610690156,
   unpack 74 1 2125128825173063258806,
   unpack 97 1 24565516241916610816973001441,
   unpack 92 1 4375523585989753802735234786,
   unpack 85 1 566059763098431250244279,
   unpack 83 1 7870543529698000110894551,
   unpack 79 1 133079601887875120426340,
   unpack 76 1 66272335251421965202502,
   unpack 73 1 7809280501524932527624,
   unpack 71 1 1875650446416349980968,
   unpack 94 1 1689833411545170216847504226,
   unpack 90 1 932575990985688376370380792,
   unpack 84 1 1479064287835732058990158,
   unpack 80 1 1101595558296576091458442,
   unpack 78 1 70962490106059823771108,
   unpack 73 1 2159870192758520612358,
   unpack 70 1 138291805464065738362,
   unpack 67 1 34988105084023515466,
   unpack 66 1 4478965358195710046,
   unpack 92 1 927688934523911630162723003,
   unpack 87 1 127917257239538621636066463,
   unpack 82 1 1006849634157202154471011,
   unpack 79 1 519422060760624577426018,
   unpack 73 1 1936553724768387212873,
   unpack 71 1 2012808623464647280744,
   unpack 66 1 58652481481069631725,
   unpack 65 1 30167978512922993227,
   unpack 64 1 4418871692527410610,
   unpack 61 1 2071978427113788854,
   unpack 89 1 117855954565278681900097253,
   unpack 85 1 30980006707984201101681503,
   unpack 80 1 24494566007920068211879,
   unpack 76 1 61780079431904718080112,
   unpack 72 1 429033758871238641939,
   unpack 67 1 136230974847695341636,
   unpack 62 1 392665750416716904,
   unpack 63 1 7738188143511171302,
   unpack 62 1 430869156717511531,
   unpack 57 1 120380692140060202,
   unpack 58 1 36542857788254248,
   unpack 86 1 12437962716579562032536368,
   unpack 82 1 4602332085942583077746185,
   unpack 78 1 45898627066932031118518,
   unpack 73 1 7971041580931287231606,
   unpack 70 1 121877762432104554362,
   unpack 65 1 28261785593527393495,
   unpack 59 1 21587539972094507,
   unpack 62 1 4590873372894540091,
   unpack 59 1 116520922717950954,
   unpack 58 1 253009845495976224,
   unpack 55 1 5857381507140335,
   unpack 54 1 15332966710517013,
   unpack 79 1 135607129642923119563711,
   unpack 76 1 68682847154846549780583,
   unpack 74 1 3353021694675798313163,
   unpack 71 1 2129335766181051694590,
   unpack 68 1 45098056427190389886,
   unpack 64 1 15252085848497699266,
   unpack 61 1 530761519132363069,
   unpack 60 1 962171244072059853,
   unpack 58 1 28161732209935621,
   unpack 56 1 59698385361144370,
   unpack 54 1 2838991513943631,
   unpack 52 1 3687054712531471,
   unpack 49 1 126046683612150,
   unpack 81 1 82477825359503994446198,
   unpack 78 1 244226617916089604264326,
   unpack 74 1 4517990422476870696800,
   unpack 70 1 888275555058447498389,
   unpack 67 1 31826126461780511073,
   unpack 61 1 2198934006151572303,
   unpack 55 1 5498527905594975,
   unpack 59 1 446299847784164801,
   unpack 56 1 10043974280170466,
   unpack 55 1 28400799666166971,
   unpack 52 1 187635157474844,
   unpack 51 1 1866554760690393,
   unpack 48 1 41254261305263,
   unpack 43 1 7932416255046,
   unpack 84 1 4712405061169546541665877,
   unpack 79 1 474236855107874758962085,
   unpack 74 1 4442887313796345800248,
   unpack 69 1 514038275856927779634,
   unpack 66 1 3801950622649139660,
   unpack 61 1 87886745980928510,
   unpack 59 1 35685653710608788,
   unpack 54 1 1307012363941092,
   unpack 56 1 8840565310096052,
   unpack 52 1 4130946802527679,
   unpack 52 1 419153497507318,
   unpack 48 1 250311863984858,
   unpack 48 1 22255807154480,
   unpack 46 1 3129010715370,
   unpack 45 1 5186722434602,
   unpack 83 1 757478283785825506011306,
   unpack 78 1 285409718873197398921522,
   unpack 72 1 384627017876897190304,
   unpack 69 1 489123125237365398957,
   unpack 64 1 3777314447711773442,
   unpack 62 1 3477117149977611426,
   unpack 58 1 285273132587856290,
   unpack 58 1 223027088641271135,
   unpack 53 1 7064836175711825,
   unpack 54 1 14383279621537954,
   unpack 50 1 170446430384548,
   unpack 50 1 932444888135438,
   unpack 41 1 375204317444,
   unpack 45 1 33420005662592,
   unpack 45 1 28595806036199,
   unpack 44 1 16414561169052,
   unpack 82 1 527213388055345433270718,
   unpack 77 1 143121535840327369797060,
   unpack 72 1 31108108405416171582,
   unpack 67 1 144261382305222083808,
   unpack 64 1 2491245741913673498,
   unpack 58 1 72011145401115386,
   unpack 59 1 97128560450277381,
   unpack 55 1 33063194503059259,
   unpack 55 1 5015851739652406,
   unpack 52 1 4002990440852242,
   unpack 51 1 122743673301134,
   unpack 48 1 255856566194442,
   unpack 48 1 59881847024917,
   unpack 45 1 6798771361345,
   unpack 45 1 6399653392199,
   unpack 42 1 811245913220,
   unpack 43 1 466510962464,
   unpack 80 1 20867604508423592487554,
   unpack 76 1 72154296520956957340439,
   unpack 72 1 738315556159902921005,
   unpack 67 1 123276476117115777543,
   unpack 63 1 1605160723655212468,
   unpack 61 1 1845694008352345186,
   unpack 59 1 142617440314345212,
   unpack 57 1 119809083081722389,
   unpack 55 1 8952274274130162,
   unpack 53 1 7551009259066777,
   unpack 50 1 72800614649081,
   unpack 49 1 492385026430471,
   unpack 45 1 4280723998859,
   unpack 45 1 33687814485165,
   unpack 43 1 7335181428181,
   unpack 44 1 14023986666019,
   unpack 40 1 244810748532,
   unpack 42 1 4322370916780,
   unpack 79 1 104045820075282890829296,
   unpack 75 1 35534281873244163529383,
   unpack 71 1 139943555250804185027,
   unpack 66 1 71583080840736013608,
   unpack 63 1 2149784243260990849,
   unpack 61 1 1836238302814699115,
   unpack 59 1 132607706478480351,
   unpack 57 1 117009498774740870,
   unpack 55 1 7710979428318978,
   unpack 53 1 6992542161792381,
   unpack 51 1 523037467314797,
   unpack 48 1 241702622405819,
   unpack 46 1 2830908440663,
   unpack 43 1 2142217307643,
   unpack 44 1 3729095350502,
   unpack 39 1 426086622976,
   unpack 42 1 398740613202,
   unpack 39 1 472613805190,
   unpack 41 1 119214457716,
   unpack 78 1 44832373651334594926557,
   unpack 74 1 18087154628679093537036,
   unpack 70 1 108510889324234237210,
   unpack 65 1 35584538695034562565,
   unpack 63 1 2283055319586353357,
   unpack 60 1 1102964214838120712,
   unpack 58 1 25877489305767866,
   unpack 56 1 68023388557983207,
   unpack 54 1 666609636311935,
   unpack 52 1 4495853777493733,
   unpack 50 1 129317310670904,
   unpack 48 1 257862362810676,
   unpack 45 1 2035470157763,
   unpack 44 1 16932287645134,
   unpack 41 1 89973863806,
   unpack 43 1 7694610232445,
   unpack 41 1 201588363458,
   unpack 42 1 3360668003001,
   unpack 40 1 192429745390,
   unpack 40 1 1038845379653,
   unpack 78 1 15304327592434291881029,
   unpack 74 1 15830994653241576956972,
   unpack 70 1 260257895192876487117,
   unpack 65 1 29751513725645035979,
   unpack 62 1 618137217207396147,
   unpack 60 1 891782268931940587,
   unpack 58 1 65306502277047800,
   unpack 56 1 59479245787460118,
   unpack 54 1 3254455443950982,
   unpack 52 1 3668426530226695,
   unpack 50 1 188600696866611,
   unpack 47 1 137677583712037,
   unpack 45 1 781254192231,
   unpack 40 1 893302659025,
   unpack 43 1 1810825537215,
   unpack 41 1 1859856020737,
   unpack 41 1 15350935894,
   unpack 40 1 911477510649,
   unpack 40 1 23192250976,
   unpack 37 1 133588173139,
   unpack 39 1 39193572089,
   unpack 80 1 264479295425093866665458,
   unpack 74 1 16896236062494363592257,
   unpack 70 1 284720437573152741039,
   unpack 65 1 33308064365419007811,
   unpack 62 1 775531241476322987,
   unpack 59 1 500632514924887623,
   unpack 57 1 2887336307661204,
   unpack 55 1 34042399253424783,
   unpack 53 1 255339408295605,
   unpack 51 1 2152548209074678,
   unpack 49 1 24743145794352,
   unpack 47 1 138640776426028,
   unpack 43 1 761459473808,
   unpack 44 1 14131037264991,
   unpack 41 1 2148647633092,
   unpack 42 1 3519060924823,
   unpack 39 1 510203302980,
   unpack 40 1 880921747830,
   unpack 38 1 223771219631,
   unpack 38 1 250895548075,
   unpack 36 1 68329092649,
   unpack 37 1 22426492700,
   unpack 81 1 301464641286558162334004,
   unpack 75 1 29766484411007238275229,
   unpack 69 1 67436428727849642578,
   unpack 65 1 30411233694691902282,
   unpack 62 1 833162809036897604,
   unpack 59 1 567266086875359387,
   unpack 57 1 15783354353940681,
   unpack 55 1 32241756449886552,
   unpack 53 1 794572627193859,
   unpack 51 1 1895752592069902,
   unpack 49 1 45571163680726,
   unpack 47 1 127117337634952,
   unpack 46 1 13294824615802,
   unpack 44 1 14475032040999,
   unpack 44 1 3460249931480,
   unpack 43 1 7399910195464,
   unpack 43 1 1607854922744,
   unpack 42 1 3504270407911,
   unpack 41 1 129355241719,
   unpack 41 1 1700513297486,
   unpack 41 1 442927652562,
   unpack 40 1 931261840957,
   unpack 38 1 54684757707,
   unpack 82 1 521098107341489346129330,
   unpack 75 1 35913695095063732023443,
   unpack 69 1 17992479370482848629,
   unpack 64 1 15168830365542530292,
   unpack 62 1 464682260581159951,
   unpack 60 1 1008278295130879416,
   unpack 57 1 15249615882214372,
   unpack 56 1 57046315101526146,
   unpack 53 1 656929869107881,
   unpack 51 1 1924349244549038,
   unpack 49 1 105994745602571,
   unpack 47 1 109084180833852,
   unpack 44 1 668881581389,
   unpack 42 1 138387208219,
   unpack 40 1 1084943186853,
   unpack 40 1 1056652676049,
   unpack 41 1 359783486129,
   unpack 40 1 926386569387,
   unpack 39 1 126616018117,
   unpack 38 1 15986163607,
   unpack 39 1 525472062740,
   unpack 38 1 244845069686,
   unpack 40 1 169620812867,
   unpack 38 1 458206514,
   unpack 83 1 1434827825671957930689034,
   unpack 76 1 62493497626090483294132,
   unpack 71 1 217472657926459328190,
   unpack 66 1 62266422558012828350,
   unpack 64 1 2073039907450149787,
   unpack 61 1 1801797485561004912,
   unpack 59 1 51057656945625151,
   unpack 56 1 62337920535043383,
   unpack 55 1 6718940194505673,
   unpack 51 1 2220831036078617,
   unpack 50 1 160044300254758,
   unpack 48 1 223524115787752,
   unpack 46 1 7152735479886,
   unpack 44 1 13772899931476,
   unpack 41 1 1891304170693,
   unpack 42 1 213400629992,
   unpack 42 1 3688958612587,
   unpack 40 1 1078453036504,
   unpack 41 1 75067026680,
   unpack 39 1 479133509232,
   unpack 38 1 249486778162,
   unpack 41 1 451948894533,
   unpack 38 1 263776768278,
   unpack 42 1 3775799295786,
   unpack 40 1 974875674054,
   unpack 84 1 4370670743878133110388558,
   unpack 77 1 114107561898697044916162,
   unpack 73 1 2180933370121288404282,
   unpack 69 1 479580503139388919798,
   unpack 66 1 15112799999955928539,
   unpack 63 1 7994575295066766251,
   unpack 60 1 69304232844486036,
   unpack 58 1 250391296234565591,
   unpack 56 1 14160158383073366,
   unpack 54 1 13784889050936794,
   unpack 52 1 923583537711349,
   unpack 50 1 982344260916015,
   unpack 48 1 14172505795154,
   unpack 47 1 123257199172261,
   unpack 43 1 890712436912,
   unpack 41 1 314713605741,
   unpack 44 1 14045012900952,
   unpack 44 1 2458575028058,
   unpack 42 1 748982702005,
   unpack 44 1 13656481556263,
   unpack 40 1 127306624297,
   unpack 42 1 958305747700,
   unpack 43 1 6694809056523,
   unpack 43 1 488310133036,
   unpack 44 1 3754072960368,
   unpack 46 1 55444250255305,
   unpack 84 1 1938233536977112574010799,
   unpack 77 1 134907435101564905287741,
   unpack 74 1 3280896001342145439461,
   unpack 71 1 1808516252153699540932,
   unpack 67 1 6292862819251440351,
   unpack 65 1 28363127509846314260,
   unpack 62 1 846489310811153293,
   unpack 60 1 903788009087139839,
   unpack 58 1 67964084163081800,
   unpack 56 1 55735122249953063,
   unpack 54 1 2198342726288784,
   unpack 53 1 7661106907065279,
   unpack 52 1 849980563951813,
   unpack 51 1 1730289989411199,
   unpack 50 1 275443774518590,
   unpack 49 1 453201658716000,
   unpack 49 1 134494512120300,
   unpack 49 1 446868465117821,
   unpack 49 1 84528847669678,
   unpack 49 1 499372969173621,
   unpack 49 1 75671420302193,
   unpack 49 1 448780903043858,
   unpack 49 1 137032323337795,
   unpack 49 1 425095958656793,
   unpack 49 1 108529483553123,
   unpack 50 1 968613230578124,
   unpack 51 1 888642353483]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 69 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 69 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 69 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 69 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 69 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 69 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 69 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 69 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 69 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 69 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 69 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 69 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 69 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 69 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 69 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 69 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 69 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 69 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 69 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 69 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 69 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 69 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 69 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 69 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 69 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 69 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 69 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 69 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 69 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s69

namespace FermionOffset.Pt27s70

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 134 1 20889035741470030830827987437816582766592

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 129 1 78977456891243681233957340794489842082,
   unpack 123 1 1895555877830522442835706573482005087,
   unpack 118 1 261592288462468801932672088158748794,
   unpack 120 1 295651199426787325139861411123357924,
   unpack 111 1 2537503541863482720386952933993967,
   unpack 109 1 81216697279322111278734591080103,
   unpack 115 1 4708227274206550484642082620750958,
   unpack 110 1 1144711327625701101052431074744573,
   unpack 102 1 4934218913966577487314465206802,
   unpack 99 1 594415290566050476953046400531,
   unpack 113 1 1395125756062351720278470497058781,
   unpack 105 1 3178465365364985808226081695652,
   unpack 101 1 116611854498869769872156266219,
   unpack 95 1 431024626396507082674346965,
   unpack 94 1 4294830198121288945952671480,
   unpack 107 1 16126526801090257815361637424928,
   unpack 102 1 4045911840868889189782076031960,
   unpack 97 1 9825242995897261431810096319,
   unpack 93 1 8145227341236784419476883104,
   unpack 91 1 573588137180120781281666527,
   unpack 86 1 66826484235958479575638654,
   unpack 107 1 39219128472401774614111056882623,
   unpack 101 1 1967492132914980160076556514500,
   unpack 96 1 18771892362695246053993665099,
   unpack 89 1 27162265268809920711019156,
   unpack 89 1 108466606571396245423004783,
   unpack 79 1 543495769249160220093704,
   unpack 81 1 392091116886084277627877,
   unpack 103 1 1043420388124154864949909684613,
   unpack 98 1 310487615206437736613025494234,
   unpack 93 1 2032961382351628001971738290,
   unpack 90 1 934827255725974766965692473,
   unpack 85 1 3026192994170991056028009,
   unpack 83 1 7459101204508467387269238,
   unpack 78 1 295517977863850868598427,
   unpack 77 1 119572144182508665866994,
   unpack 101 1 207209238921483609755434312612,
   unpack 95 1 36344050047112556931475131335,
   unpack 91 1 363366324050761100397119615,
   unpack 87 1 128906691071756061878583057,
   unpack 84 1 2021713088949768630940518,
   unpack 77 1 36315505107913620881035,
   unpack 77 1 33223659282864268255854,
   unpack 72 1 744080878090054101161,
   unpack 72 1 299355948281344546026,
   unpack 100 1 224628236682228882933952666821,
   unpack 94 1 15384021076022568474626988906,
   unpack 83 1 1483060408121167036958739,
   unpack 86 1 69442889252690761493643289,
   unpack 80 1 911290583020098416329497,
   unpack 78 1 272197111392725450979011,
   unpack 73 1 7352943682287979653722,
   unpack 72 1 3607750154867608596092,
   unpack 70 1 224450007538821563804,
   unpack 67 1 132650058968440192409,
   unpack 98 1 6560312327422863204042937727,
   unpack 90 1 1140807157612145713754211004,
   unpack 87 1 21330770069513616046194644,
   unpack 82 1 3673974264672271270949798,
   unpack 80 1 259760400558526337910071,
   unpack 74 1 516348155489527142235,
   unpack 73 1 2250808312482244165455,
   unpack 66 1 1265281058647292424,
   unpack 69 1 116190831586239266409,
   unpack 61 1 384946249985736221,
   unpack 64 1 1097458337982872,
   unpack 96 1 18088132322460728332434460466,
   unpack 90 1 1080375895681621313699846585,
   unpack 84 1 17964462906247842927463414,
   unpack 82 1 4023244535109752239312408,
   unpack 76 1 67554609437338078019143,
   unpack 74 1 16057879875736294385506,
   unpack 71 1 1815917922076748868100,
   unpack 69 1 522125358243121459632,
   unpack 65 1 6568435934887355995,
   unpack 64 1 17625203453042031769,
   unpack 61 1 466893908166116999,
   unpack 60 1 1137086064968356154,
   unpack 92 1 659331939956244330452257167,
   unpack 88 1 243875299416098511554285056,
   unpack 81 1 421819970441843081104377,
   unpack 78 1 243858045087616389509248,
   unpack 76 1 13777254249541205820563,
   unpack 71 1 233272550381452208029,
   unpack 69 1 116307448757540077605,
   unpack 61 1 117096234677851518,
   unpack 65 1 4383107843970894246,
   unpack 61 1 1934417068437115998,
   unpack 61 1 435464776391071555,
   unpack 57 1 119916401344859528,
   unpack 56 1 11715304451703860,
   unpack 88 1 25655852541544163015096534,
   unpack 85 1 29633262906169993097410101,
   unpack 80 1 202468098621182326735708,
   unpack 73 1 7786319694889469201903,
   unpack 73 1 2228647171357879956720,
   unpack 69 1 549597769390628746600,
   unpack 61 1 296030027751270707,
   unpack 65 1 28343613093638077772,
   unpack 63 1 1837996244610266244,
   unpack 61 1 2055078982574471297,
   unpack 58 1 26020425546022696,
   unpack 58 1 216635983646364755,
   unpack 50 1 79538014547732,
   unpack 53 1 7000034702806803,
   unpack 91 1 338742908386346664381456031,
   unpack 83 1 7374772752149866633169398,
   unpack 80 1 114018036070391333390816,
   unpack 74 1 18248340464707207942089,
   unpack 73 1 1880357574152961077852,
   unpack 67 1 128783131738120057786,
   unpack 65 1 6489497211412876704,
   unpack 62 1 3686922009649855876,
   unpack 62 1 50800765843978470,
   unpack 59 1 558801672970847532,
   unpack 59 1 127709439557884492,
   unpack 55 1 29353491912704236,
   unpack 54 1 322658134845735,
   unpack 51 1 16053600585833,
   unpack 50 1 204276073850131,
   unpack 90 1 220040193430483244672114314,
   unpack 82 1 4141500012008377508035389,
   unpack 79 1 6486551507392840240160,
   unpack 75 1 28650736109474691333849,
   unpack 71 1 480769780958795744425,
   unpack 68 1 229000775032597308072,
   unpack 64 1 897883288128931673,
   unpack 63 1 7707068495280703121,
   unpack 61 1 337008483914436036,
   unpack 60 1 948203689853542161,
   unpack 58 1 70778896963960055,
   unpack 56 1 64006562202897148,
   unpack 53 1 1875484553886292,
   unpack 52 1 4047008074839521,
   unpack 51 1 1794010302840111,
   unpack 50 1 919052110372455,
   unpack 90 1 289429116830634409362739934,
   unpack 81 1 2155579660874045439151192,
   unpack 79 1 57965076849000740399156,
   unpack 69 1 555263474182703009200,
   unpack 71 1 552622819643533930357,
   unpack 67 1 147480567949921079960,
   unpack 65 1 3562501927381898128,
   unpack 63 1 7055669829248819511,
   unpack 61 1 99294683355841647,
   unpack 59 1 471999097619046095,
   unpack 58 1 52475541639519363,
   unpack 55 1 27100090938323163,
   unpack 54 1 2534039737944879,
   unpack 47 1 17911369339273,
   unpack 51 1 415283928784238,
   unpack 48 1 57199204207877,
   unpack 49 1 31485259620595,
   unpack 86 1 2454194567103440302603304,
   unpack 82 1 4709215036677464705555927,
   unpack 78 1 37486802731770522304270,
   unpack 72 1 4479104613830966604456,
   unpack 69 1 78671938134684065670,
   unpack 68 1 224862669148728596294,
   unpack 65 1 3790752369187812331,
   unpack 63 1 7834457004947752501,
   unpack 61 1 341804076893564729,
   unpack 59 1 527821356487754572,
   unpack 57 1 32466983796628217,
   unpack 55 1 34684675708590553,
   unpack 52 1 355132383825998,
   unpack 52 1 3688833460390597,
   unpack 50 1 948283491453691,
   unpack 49 1 546259350162746,
   unpack 47 1 119239186326623,
   unpack 47 1 140372338618764,
   unpack 86 1 4524239068891193283194560,
   unpack 82 1 4459265934881470227626771,
   unpack 77 1 9099196485792099200692,
   unpack 72 1 4030515953231501803206,
   unpack 70 1 271995069931284297771,
   unpack 67 1 124874856934066223859,
   unpack 65 1 4658052228717000684,
   unpack 63 1 7292299979374990602,
   unpack 61 1 329036224274062800,
   unpack 59 1 475950706692937160,
   unpack 57 1 19789174223307876,
   unpack 54 1 16041969844497806,
   unpack 53 1 818546668769238,
   unpack 48 1 279713258331548,
   unpack 50 1 139453986077222,
   unpack 45 1 8746993665009,
   unpack 48 1 5025300778695,
   unpack 44 1 3602696025233,
   unpack 46 1 6889781637568,
   unpack 86 1 13702027994328844117433876,
   unpack 82 1 3868716729494068441914310,
   unpack 77 1 15216767438597286120487,
   unpack 70 1 987579409905939816003,
   unpack 68 1 41005784503680221643,
   unpack 67 1 128760024589634202391,
   unpack 65 1 8708727368921460891,
   unpack 62 1 4507219795455509140,
   unpack 61 1 516317158419125031,
   unpack 59 1 476559265134264295,
   unpack 56 1 4840987377400735,
   unpack 55 1 28934145705003197,
   unpack 51 1 462777568299114,
   unpack 51 1 2240734696421744,
   unpack 49 1 462687184749583,
   unpack 49 1 527043576255064,
   unpack 44 1 1515249673213,
   unpack 48 1 218160849162759,
   unpack 46 1 16289970727282,
   unpack 46 1 58976739647788,
   unpack 88 1 50797467196650616663133681,
   unpack 82 1 3743623592311673523376988,
   unpack 78 1 66416343898392058239309,
   unpack 71 1 2059823719768915690803,
   unpack 70 1 268290488317040336468,
   unpack 66 1 67678097902404449789,
   unpack 64 1 2037592478792837082,
   unpack 62 1 4096631157245875012,
   unpack 60 1 14020387599218783,
   unpack 58 1 271175789560793931,
   unpack 57 1 35683437555554445,
   unpack 53 1 8158136114065332,
   unpack 53 1 1666386473147824,
   unpack 47 1 6965176232269,
   unpack 50 1 119856104879834,
   unpack 46 1 9348367679340,
   unpack 48 1 5741720790770,
   unpack 46 1 17088602687095,
   unpack 46 1 4328033576997,
   unpack 44 1 607755348069,
   unpack 46 1 9604226045124,
   unpack 89 1 153503829396867606065032273,
   unpack 82 1 3965091825685665340963686,
   unpack 77 1 1085552618877720372312,
   unpack 73 1 8174330488117160131497,
   unpack 70 1 284312751379084024800,
   unpack 66 1 60130582159638321133,
   unpack 64 1 4084775268790522512,
   unpack 62 1 4248149577304796734,
   unpack 60 1 166355522703382141,
   unpack 58 1 262599717980186956,
   unpack 55 1 87870173534771,
   unpack 54 1 17849153658622220,
   unpack 49 1 535105141131407,
   unpack 52 1 3427155173921009,
   unpack 50 1 874496253234180,
   unpack 49 1 502073906497996,
   unpack 47 1 118374179060548,
   unpack 48 1 222382527990906,
   unpack 43 1 6712164773449,
   unpack 46 1 53352341018481,
   unpack 43 1 7474058218816,
   unpack 46 1 67748047856902,
   unpack 89 1 73864417350427415286969802,
   unpack 82 1 3871905539611614343996942,
   unpack 78 1 69932457004945162672878,
   unpack 73 1 8778261579716307226571,
   unpack 66 1 11559856738215908994,
   unpack 66 1 61051487924778994321,
   unpack 64 1 1306477381873685419,
   unpack 62 1 4000168607420024509,
   unpack 60 1 143534920137545679,
   unpack 58 1 224827521960333640,
   unpack 56 1 11294239565889953,
   unpack 53 1 8208694052362398,
   unpack 52 1 232704712842562,
   unpack 46 1 14539263521548,
   unpack 50 1 69808571465759,
   unpack 46 1 66720773850909,
   unpack 49 1 96383031697777,
   unpack 47 1 107333869792177,
   unpack 47 1 32488984739122,
   unpack 46 1 54328597592838,
   unpack 47 1 32375096855324,
   unpack 45 1 32256817075828,
   unpack 46 1 9950681178431,
   unpack 89 1 108380554277697747809499367,
   unpack 81 1 2065196025975541459878417,
   unpack 77 1 1487816441266864904674,
   unpack 74 1 14169987329787843326860,
   unpack 69 1 80737836332483529398,
   unpack 67 1 120395464003305490787,
   unpack 64 1 217670366774575780,
   unpack 62 1 4189978026219968845,
   unpack 60 1 65751305184912987,
   unpack 58 1 248789982332132365,
   unpack 56 1 17843650452651170,
   unpack 54 1 14961153150290229,
   unpack 50 1 176871765070641,
   unpack 50 1 1113551017211211,
   unpack 49 1 541194593226409,
   unpack 49 1 469162043263325,
   unpack 47 1 22491538688959,
   unpack 48 1 227644007757119,
   unpack 47 1 22414433447742,
   unpack 45 1 6430119705281,
   unpack 41 1 131657235150,
   unpack 45 1 34919969296688,
   unpack 46 1 12766462594711,
   unpack 44 1 13707172648818,
   unpack 90 1 241319248886870815984679556,
   unpack 80 1 1165698821816450920327748,
   unpack 77 1 22456160677247828374244,
   unpack 74 1 16536787948780683723016,
   unpack 70 1 100641745692190480110,
   unpack 67 1 133308983247597015148,
   unpack 65 1 7351987872253031064,
   unpack 63 1 7387080894139568103,
   unpack 61 1 375833610024794898,
   unpack 58 1 273522544409894565,
   unpack 56 1 332737305993689,
   unpack 54 1 17351047171924583,
   unpack 53 1 1477096051557574,
   unpack 48 1 248767487082248,
   unpack 50 1 237984787096228,
   unpack 49 1 19429342249482,
   unpack 48 1 215225372277978,
   unpack 47 1 133277317810406,
   unpack 48 1 43345945644568,
   unpack 47 1 121675608734505,
   unpack 46 1 61276150251783,
   unpack 46 1 12554313154697,
   unpack 47 1 31560222802876,
   unpack 47 1 133252576845956,
   unpack 44 1 16402061689993,
   unpack 90 1 272595468847867031385636205,
   unpack 83 1 8267606711659313672748045,
   unpack 78 1 3483545299451531680608,
   unpack 75 1 37735136722224826341396,
   unpack 72 1 505743034155974339590,
   unpack 69 1 522891717747058787576,
   unpack 66 1 1116932194605070066,
   unpack 64 1 15420603133531205727,
   unpack 62 1 901519391123848033,
   unpack 60 1 922874634752131868,
   unpack 58 1 48156786997473410,
   unpack 56 1 64059905903280639,
   unpack 54 1 1736165989534920,
   unpack 53 1 7265370307909956,
   unpack 48 1 37914573912253,
   unpack 50 1 958915146063693,
   unpack 50 1 939307374899096,
   unpack 49 1 116021201363457,
   unpack 48 1 2294575155606,
   unpack 48 1 248958785157912,
   unpack 47 1 32346155011112,
   unpack 47 1 15702275241073,
   unpack 47 1 132306153522510,
   unpack 47 1 136234813900471,
   unpack 50 1 117324993408703,
   unpack 49 1 546367884385383,
   unpack 92 1 974856752900484232183213798,
   unpack 85 1 33256624082843053722198096,
   unpack 81 1 318534966068336321727060,
   unpack 78 1 240226105818321662497562,
   unpack 75 1 8109915177885531321480,
   unpack 72 1 3580406563876628229549,
   unpack 69 1 129084941288523446989,
   unpack 66 1 61216086512913816030,
   unpack 64 1 4085869187875609168,
   unpack 62 1 3641568004410388421,
   unpack 60 1 90577353994295727,
   unpack 59 1 472713693776312274,
   unpack 58 1 69288419475818985,
   unpack 56 1 67118493879752740,
   unpack 55 1 1365834176607013,
   unpack 55 1 30682121271194629,
   unpack 55 1 5034770447213663,
   unpack 55 1 31275864525005805,
   unpack 55 1 4276190713923085,
   unpack 55 1 32308845219843477,
   unpack 55 1 4374359486272443,
   unpack 55 1 30800634730306908,
   unpack 55 1 5587508660330281,
   unpack 55 1 31148192772469999,
   unpack 55 1 1813716844794624,
   unpack 56 1 56785850423946203,
   unpack 56 1 5269731475674967]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 70 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 70 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 70 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 70 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 70 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 70 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 70 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 70 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 70 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 70 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 70 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 70 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 70 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 70 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 70 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 70 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 70 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 70 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 70 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 70 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 70 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 70 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 70 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 70 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 70 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 70 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 70 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 70 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 70 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s70

namespace FermionOffset.Pt27s71

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 128 1 270141183460469231731687303715884105728

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 123 1 2651701756747900158875353318746498091,
   unpack 116 1 8133224553447341638654352995103623,
   unpack 111 1 2232618154064813224898498346969877,
   unpack 113 1 1831556466493850939919768907923529,
   unpack 105 1 30738647669389444390447292625271,
   unpack 102 1 275293140978315527867032638234,
   unpack 108 1 4549312234545053601660064768391,
   unpack 104 1 15232208716512333619865833142029,
   unpack 95 1 32084695014340369636091534957,
   unpack 92 1 4265811474340183134856177390,
   unpack 106 1 6222538834592398739904305509248,
   unpack 98 1 69617763774134623681164091712,
   unpack 95 1 9309653453435557812451881825,
   unpack 88 1 7602785551921606189299393,
   unpack 87 1 16433169834292755351266921,
   unpack 101 1 288358967631261822219379800547,
   unpack 95 1 33791195985203250450000456969,
   unpack 91 1 531772224113677226636191305,
   unpack 85 1 32441994832691651897699252,
   unpack 84 1 3057831115772764164012108,
   unpack 80 1 1024330816851255083457928,
   unpack 100 1 147245835108977493346535154688,
   unpack 94 1 15433405995484772304548322971,
   unpack 89 1 89322959879574336668836862,
   unpack 82 1 625357282098496005000425,
   unpack 82 1 464823147078022404344730,
   unpack 74 1 1101911117682848110421,
   unpack 75 1 9000499038778333251108,
   unpack 97 1 29796810229900827111985533027,
   unpack 92 1 4069101776238052629593196640,
   unpack 85 1 6152361369189487151018446,
   unpack 83 1 7818825340505217455906269,
   unpack 78 1 47523684264200534726968,
   unpack 76 1 66925116945911809256198,
   unpack 72 1 3813724825860833048227,
   unpack 70 1 1020524660785865155811,
   unpack 95 1 5688525298400218561794141694,
   unpack 89 1 487017002507048881098046244,
   unpack 84 1 2152254394390310470943736,
   unpack 80 1 1049962512367332452725393,
   unpack 78 1 66194076477704290546551,
   unpack 71 1 222711544421031519965,
   unpack 70 1 125278603139482092482,
   unpack 65 1 6026430282857789821,
   unpack 66 1 11359640409882876220,
   unpack 93 1 1336504991703446964911432657,
   unpack 87 1 131442843244945281810584514,
   unpack 79 1 82817149255096539167310,
   unpack 79 1 579703878663760505210597,
   unpack 69 1 527121327606872671760,
   unpack 72 1 3644584792531853878092,
   unpack 64 1 14034645540079658751,
   unpack 65 1 31062816765381428309,
   unpack 63 1 1773739642568882817,
   unpack 61 1 1978169005409483838,
   unpack 91 1 227332427493064268830681526,
   unpack 82 1 4404453773419147367968794,
   unpack 80 1 8521350134300349094926,
   unpack 75 1 34395891881215830136826,
   unpack 73 1 1772392653729358093880,
   unpack 66 1 7800315785974520239,
   unpack 65 1 3530899888948052958,
   unpack 61 1 2012508174840062996,
   unpack 62 1 977222047166063399,
   unpack 54 1 16524964301848034,
   unpack 57 1 11672878527218804,
   unpack 88 1 53011125778133535007012331,
   unpack 83 1 7547218657662498402532842,
   unpack 76 1 16956341949513817306338,
   unpack 75 1 30030712775615358318382,
   unpack 67 1 18942889971490663336,
   unpack 66 1 64352692553338035756,
   unpack 63 1 7569649082797992771,
   unpack 62 1 3604362191498648689,
   unpack 58 1 11957799183417052,
   unpack 57 1 121797146246257172,
   unpack 54 1 4264087898521351,
   unpack 53 1 8313854666645640,
   unpack 85 1 4411547116382133183014196,
   unpack 81 1 1991483851998470709286095,
   unpack 75 1 8841276575498100997994,
   unpack 70 1 1033381568638560406357,
   unpack 69 1 116757258844992919801,
   unpack 63 1 153339200593232092,
   unpack 61 1 488109735858072138,
   unpack 58 1 217232796629036520,
   unpack 58 1 21116431244911388,
   unpack 52 1 289924160202295,
   unpack 54 1 1264162545298131,
   unpack 50 1 953794235474328,
   unpack 49 1 67297748943633,
   unpack 76 1 5951130717735949434929,
   unpack 74 1 15290258007846274732066,
   unpack 72 1 1054148914469362941349,
   unpack 69 1 531560385834578108757,
   unpack 66 1 5944377143532782041,
   unpack 62 1 4479314608811721347,
   unpack 57 1 25598613618930190,
   unpack 57 1 141951772718917084,
   unpack 56 1 1815190826188196,
   unpack 54 1 16561807321470041,
   unpack 52 1 434364072670315,
   unpack 51 1 1712785633006237,
   unpack 47 1 13128290576137,
   unpack 45 1 6208477100192,
   unpack 80 1 32603470490509296968377,
   unpack 77 1 134105983167138205493561,
   unpack 73 1 1142423831862994791773,
   unpack 68 1 222115692780025570258,
   unpack 65 1 7966160471538995371,
   unpack 62 1 4544240627656154355,
   unpack 58 1 260990235629910187,
   unpack 57 1 125897332371167009,
   unpack 56 1 16432013467497409,
   unpack 52 1 3965608806623854,
   unpack 52 1 485788223192501,
   unpack 48 1 250039590157849,
   unpack 48 1 62938337466642,
   unpack 43 1 51650569110,
   unpack 43 1 6642355344434,
   unpack 82 1 64809013214336083494923,
   unpack 77 1 150314960623015989517246,
   unpack 71 1 357140024984541329603,
   unpack 67 1 121928190459490319309,
   unpack 63 1 1674399395206854688,
   unpack 62 1 3546552323992320783,
   unpack 55 1 4498868379559646,
   unpack 57 1 120263694038204263,
   unpack 50 1 851562851468929,
   unpack 53 1 8657370279322166,
   unpack 50 1 76336905102121,
   unpack 49 1 504400920520731,
   unpack 46 1 6574479114152,
   unpack 46 1 53248471290390,
   unpack 44 1 14963416520458,
   unpack 43 1 8384229828856,
   unpack 82 1 1115507686080798964679120,
   unpack 76 1 68943873726153638902373,
   unpack 72 1 766366647064939771412,
   unpack 66 1 61592892726757654302,
   unpack 63 1 538431860703393668,
   unpack 60 1 997585941046301590,
   unpack 58 1 3166618270090567,
   unpack 55 1 35502220646101592,
   unpack 54 1 1574102434117189,
   unpack 52 1 3853470030619083,
   unpack 51 1 535238739513672,
   unpack 48 1 254720145988399,
   unpack 47 1 7176541628291,
   unpack 43 1 1589324463817,
   unpack 44 1 3646928289823,
   unpack 42 1 833419779159,
   unpack 42 1 804617182129,
   unpack 79 1 11062265857277706916561,
   unpack 76 1 62229049498213260063484,
   unpack 71 1 88224183579613052975,
   unpack 64 1 14951294620337779051,
   unpack 63 1 2105861596297767820,
   unpack 61 1 1773787022083915350,
   unpack 58 1 37557210919660672,
   unpack 56 1 63995319303973181,
   unpack 54 1 3903148025952786,
   unpack 52 1 4468096077977825,
   unpack 50 1 222163103130851,
   unpack 49 1 427414034190283,
   unpack 45 1 3422000473326,
   unpack 45 1 31616847468012,
   unpack 43 1 6702163164674,
   unpack 42 1 4216330328471,
   unpack 41 1 1747297251265,
   unpack 41 1 1713790030802,
   unpack 80 1 170181992747500247821680,
   unpack 76 1 61667690249019123065600,
   unpack 71 1 557209976680205425693,
   unpack 61 1 84834473313890613,
   unpack 63 1 989648319828701896,
   unpack 60 1 1113558031797783348,
   unpack 58 1 43439210862575211,
   unpack 56 1 59686896716545138,
   unpack 54 1 1898168886283306,
   unpack 52 1 3619207255710439,
   unpack 50 1 89877324121990,
   unpack 47 1 122620361696689,
   unpack 46 1 518280825340,
   unpack 39 1 42091919615,
   unpack 43 1 1030245461468,
   unpack 38 1 26597411181,
   unpack 41 1 425101981148,
   unpack 37 1 117246442081,
   unpack 39 1 49749144569,
   unpack 80 1 193029366939465073573546,
   unpack 75 1 36370794720305786924539,
   unpack 70 1 183352071667986789433,
   unpack 65 1 31791232110319230639,
   unpack 62 1 92959075962232555,
   unpack 60 1 1120823168158636052,
   unpack 58 1 69601441915952836,
   unpack 56 1 57021151777910095,
   unpack 53 1 1725383361405,
   unpack 52 1 4045109641056458,
   unpack 49 1 19410300968126,
   unpack 48 1 235423213045828,
   unpack 44 1 1322780439233,
   unpack 45 1 26578935134374,
   unpack 41 1 1830828507428,
   unpack 42 1 3999656661015,
   unpack 39 1 468230296581,
   unpack 40 1 1071481869769,
   unpack 34 1 452265678,
   unpack 38 1 269135613945,
   unpack 80 1 59548875160366207947290,
   unpack 75 1 31617515405269640375528,
   unpack 71 1 519316662824753455551,
   unpack 65 1 32708790177882419734,
   unpack 63 1 2291882641839428366,
   unpack 60 1 867327191763610278,
   unpack 57 1 5751026982679555,
   unpack 55 1 32682403461125861,
   unpack 54 1 4475001583241019,
   unpack 51 1 2251123896035277,
   unpack 50 1 218283795798966,
   unpack 47 1 115407768252629,
   unpack 46 1 12048088695030,
   unpack 43 1 1981461656926,
   unpack 43 1 1066205418748,
   unpack 40 1 178557243830,
   unpack 41 1 404157105552,
   unpack 35 1 7859947817,
   unpack 40 1 267827055424,
   unpack 35 1 30033442306,
   unpack 38 1 34844165247,
   unpack 81 1 292194696474998038862938,
   unpack 75 1 33974959102169122993890,
   unpack 71 1 416071779111206131428,
   unpack 65 1 32260811120641501811,
   unpack 61 1 329290373940920436,
   unpack 59 1 549720136749021475,
   unpack 57 1 14535469637939956,
   unpack 55 1 33705031309012377,
   unpack 53 1 1359472492163743,
   unpack 51 1 2138421369121969,
   unpack 49 1 51343017247331,
   unpack 47 1 133721199615384,
   unpack 39 1 426373454930,
   unpack 44 1 15937159910576,
   unpack 42 1 3750273397422,
   unpack 41 1 1943072056360,
   unpack 39 1 504898085725,
   unpack 39 1 481073101561,
   unpack 36 1 1327351667,
   unpack 38 1 244214566678,
   unpack 38 1 23354375693,
   unpack 38 1 251262463369,
   unpack 82 1 780084968421649340484867,
   unpack 75 1 35925019154877739237370,
   unpack 71 1 582101373586622179152,
   unpack 65 1 35018372675105167432,
   unpack 62 1 994364935713125277,
   unpack 60 1 882860859409007329,
   unpack 57 1 4559384697127978,
   unpack 55 1 31492415468576384,
   unpack 53 1 865531462789504,
   unpack 51 1 1820484315737578,
   unpack 49 1 55413521846093,
   unpack 46 1 61107795144664,
   unpack 45 1 1312756736270,
   unpack 38 1 55359153793,
   unpack 43 1 811919584949,
   unpack 41 1 1864825700995,
   unpack 42 1 1057569995533,
   unpack 39 1 469951523293,
   unpack 39 1 872258670,
   unpack 37 1 133432086988,
   unpack 39 1 52449974562,
   unpack 39 1 526344595273,
   unpack 38 1 450818813,
   unpack 82 1 524799109906644331710760,
   unpack 75 1 32250106204341385740370,
   unpack 70 1 170006883772130502277,
   unpack 66 1 62540157910286905711,
   unpack 62 1 785101482111752882,
   unpack 60 1 1010321431351229097,
   unpack 57 1 1376100129290814,
   unpack 55 1 35164276426108911,
   unpack 53 1 1186952720639627,
   unpack 51 1 1928459384877329,
   unpack 49 1 133541738492669,
   unpack 47 1 125674338629435,
   unpack 43 1 1499099158547,
   unpack 44 1 13239018606643,
   unpack 42 1 3416752384855,
   unpack 41 1 1951245051426,
   unpack 40 1 133428062057,
   unpack 41 1 1994453226863,
   unpack 40 1 192934572514,
   unpack 39 1 460222175342,
   unpack 38 1 2250512225,
   unpack 40 1 864663343592,
   unpack 40 1 204681548423,
   unpack 36 1 13136824546,
   unpack 82 1 203561094676409389281341,
   unpack 74 1 18736675109785757325951,
   unpack 71 1 201076772404800872956,
   unpack 66 1 68800657759794991682,
   unpack 64 1 3989562045417923811,
   unpack 61 1 1754276039969492896,
   unpack 58 1 22023349369280278,
   unpack 56 1 61716143271007437,
   unpack 54 1 3014835888341226,
   unpack 52 1 3622654050449416,
   unpack 50 1 131106807883691,
   unpack 48 1 234265875002668,
   unpack 46 1 10318904828355,
   unpack 42 1 743635949753,
   unpack 40 1 144532025085,
   unpack 42 1 167254419253,
   unpack 39 1 483104734547,
   unpack 40 1 927783755211,
   unpack 41 1 532694135490,
   unpack 39 1 536800188879,
   unpack 35 1 26680551253,
   unpack 40 1 267206332576,
   unpack 39 1 462375095189,
   unpack 41 1 1746896189627,
   unpack 41 1 321576132439,
   unpack 83 1 955623623850918026443474,
   unpack 76 1 64295976706711336925947,
   unpack 73 1 1597553460670005692115,
   unpack 68 1 286931609592257022366,
   unpack 66 1 14613115469269685998,
   unpack 63 1 7284243756189420240,
   unpack 60 1 186924647619482524,
   unpack 57 1 141210687252235227,
   unpack 55 1 2691468233777710,
   unpack 53 1 8264439378441221,
   unpack 51 1 96912571592359,
   unpack 49 1 517958505245811,
   unpack 47 1 30298286621282,
   unpack 46 1 56223307285632,
   unpack 44 1 2299335771430,
   unpack 43 1 8215013079779,
   unpack 43 1 6873267002595,
   unpack 42 1 57035150917,
   unpack 38 1 250171272606,
   unpack 42 1 3949115008177,
   unpack 41 1 544659028955,
   unpack 41 1 98004257992,
   unpack 41 1 1706710569266,
   unpack 41 1 2161697189545,
   unpack 43 1 1491377725483,
   unpack 42 1 1014079384614,
   unpack 85 1 7536636368380662830267778,
   unpack 78 1 254007583475130712212266,
   unpack 75 1 8460972766243391897979,
   unpack 71 1 1991081943269150293567,
   unpack 68 1 44070710138019337925,
   unpack 65 1 31081429427505834296,
   unpack 62 1 918612517679076353,
   unpack 59 1 496236868201045830,
   unpack 57 1 19191823249135374,
   unpack 55 1 32229042718741537,
   unpack 53 1 301277525867869,
   unpack 52 1 3462177476741359,
   unpack 50 1 170872009334048,
   unpack 49 1 469668063350230,
   unpack 49 1 139174800761589,
   unpack 48 1 251175565910218,
   unpack 48 1 48203062337284,
   unpack 48 1 230740931596323,
   unpack 48 1 43475420282988,
   unpack 48 1 242440087266730,
   unpack 48 1 39640769738430,
   unpack 48 1 237120890642751,
   unpack 48 1 48984297559167,
   unpack 48 1 235223864839036,
   unpack 48 1 38404502507998,
   unpack 49 1 441280093471475,
   unpack 49 1 27438972312502]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 71 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 71 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 71 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 71 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 71 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 71 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 71 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 71 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 71 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 71 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 71 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 71 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 71 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 71 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 71 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 71 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 71 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 71 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 71 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 71 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 71 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 71 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 71 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 71 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 71 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 71 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 71 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 71 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 71 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s71

namespace FermionOffset.Pt27s72

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 128 1 270141183460469231731687303715884105728

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 122 1 27257059790138872002640367204518806,
   unpack 116 1 7865502056054686622395206119620991,
   unpack 111 1 2225101298292129811499815665622350,
   unpack 113 1 1457018381584831320990500675438472,
   unpack 104 1 18545283618871476416806235749951,
   unpack 102 1 154336557210294625733617614274,
   unpack 108 1 12435710531693775203673813486225,
   unpack 103 1 10141187537332048691493115380157,
   unpack 94 1 276527397724544879139886061,
   unpack 92 1 4560286209843074362228094977,
   unpack 106 1 5015945753022547549360849193105,
   unpack 98 1 59177828071734440850909811786,
   unpack 94 1 27671833076695121941608983,
   unpack 89 1 115765934241273251382824360,
   unpack 87 1 16428268800049238008257456,
   unpack 100 1 38012551633989491578158967193,
   unpack 95 1 34765447599042367876449357572,
   unpack 90 1 145414469090702559750131164,
   unpack 86 1 60479879136405525039068489,
   unpack 84 1 3978700825791931444458931,
   unpack 80 1 1055037734582443848107469,
   unpack 100 1 265190624930119976335620416788,
   unpack 93 1 9840581242804349192362596229,
   unpack 89 1 153799522643264821655478541,
   unpack 81 1 535685560968106905412871,
   unpack 82 1 683825897226921663456737,
   unpack 74 1 3909504298873052054397,
   unpack 75 1 8997804167586843929791,
   unpack 97 1 29443242166040506031314804618,
   unpack 92 1 4020119038726545553324820472,
   unpack 84 1 221140688713432858320186,
   unpack 83 1 8050003983400713030138599,
   unpack 78 1 56839515115614007428543,
   unpack 76 1 64879068723807151122834,
   unpack 72 1 3620558431102608252618,
   unpack 70 1 918470144838961858517,
   unpack 95 1 7176124338032511019920874945,
   unpack 89 1 492156041451438659420127055,
   unpack 84 1 2446393309385010747114693,
   unpack 80 1 969447374237883251179866,
   unpack 78 1 71205619440963428635398,
   unpack 70 1 145317414628755726587,
   unpack 70 1 110682812581683935884,
   unpack 67 1 33926819121721875802,
   unpack 66 1 17424665210211884906,
   unpack 93 1 2242336456451553605849839414,
   unpack 87 1 129860595221808403257532866,
   unpack 78 1 67546784912819838344862,
   unpack 79 1 559345864204766382230093,
   unpack 68 1 22568427238893155803,
   unpack 71 1 2223795797208799302452,
   unpack 65 1 35683108745770640105,
   unpack 64 1 18020720638112295898,
   unpack 63 1 2179455067298448089,
   unpack 61 1 1822698751318732466,
   unpack 91 1 27520082028965011445183511,
   unpack 79 1 90916548827026558120649,
   unpack 80 1 7490712761043633321323,
   unpack 75 1 30372203820667828230316,
   unpack 73 1 1690172890340970175627,
   unpack 67 1 33311409235310045971,
   unpack 65 1 8246805577859019445,
   unpack 58 1 264770896904917553,
   unpack 62 1 914928792361119319,
   unpack 55 1 32177313270230394,
   unpack 57 1 20819260956794366,
   unpack 87 1 10826414044917715550523266,
   unpack 82 1 4812417382055011832633921,
   unpack 77 1 12906828574435813442151,
   unpack 74 1 17782248371039452716922,
   unpack 69 1 40693667630109315178,
   unpack 66 1 68499807074746295438,
   unpack 62 1 4244182752869145438,
   unpack 61 1 2052144637735919629,
   unpack 58 1 16834591158479783,
   unpack 57 1 133030804489832425,
   unpack 53 1 1247870077479457,
   unpack 53 1 8326321193473728,
   unpack 84 1 1270936221014256276960617,
   unpack 80 1 1114262940106451982215319,
   unpack 76 1 18510708905126320292952,
   unpack 72 1 4001679411276466294863,
   unpack 69 1 127559020504173731490,
   unpack 63 1 1908356977494306514,
   unpack 60 1 127544150542163878,
   unpack 58 1 225268694419879160,
   unpack 58 1 60565891551637623,
   unpack 54 1 17331922572583549,
   unpack 53 1 103950088004807,
   unpack 51 1 1698294075278626,
   unpack 49 1 51830031908492,
   unpack 79 1 148939906916462829325086,
   unpack 76 1 67782134308915652584765,
   unpack 74 1 4461317853797515119671,
   unpack 71 1 1800355797483275954682,
   unpack 67 1 27190798583663584753,
   unpack 61 1 1921158596993471177,
   unpack 57 1 15269395107869162,
   unpack 58 1 227103956622239378,
   unpack 56 1 14253738512287489,
   unpack 54 1 17486155299791968,
   unpack 53 1 2065828008227158,
   unpack 50 1 943176284997324,
   unpack 49 1 132449600687139,
   unpack 45 1 30906294762935,
   unpack 82 1 423249500854899358362933,
   unpack 78 1 283353198838492038306760,
   unpack 74 1 4371960286668257453704,
   unpack 69 1 522679124786932501119,
   unpack 66 1 10505995511595997771,
   unpack 61 1 1733334614056846495,
   unpack 56 1 10091224636877858,
   unpack 56 1 54918640262810827,
   unpack 56 1 16378526964705804,
   unpack 51 1 2245645068332574,
   unpack 52 1 462916278499910,
   unpack 48 1 242784278893157,
   unpack 48 1 56242653940456,
   unpack 43 1 7840201832245,
   unpack 44 1 739293612625,
   unpack 82 1 40762651131851729059876,
   unpack 78 1 229711572563052161885383,
   unpack 72 1 886524426994734746107,
   unpack 69 1 518823608583265355003,
   unpack 61 1 406356350868568566,
   unpack 61 1 2290142918489687532,
   unpack 57 1 113464269883614565,
   unpack 56 1 55715698143669973,
   unpack 50 1 1007349505091723,
   unpack 52 1 3536303182252413,
   unpack 48 1 275561436089342,
   unpack 48 1 228547985425051,
   unpack 42 1 3890317995578,
   unpack 46 1 57598853472764,
   unpack 39 1 486497076002,
   unpack 44 1 15498391065548,
   unpack 82 1 1152649489199276741646163,
   unpack 75 1 37176565464349210720858,
   unpack 72 1 678827070006879390216,
   unpack 67 1 133721777377627320772,
   unpack 64 1 3939922279754629662,
   unpack 60 1 1027264238603229456,
   unpack 58 1 33741147914565047,
   unpack 56 1 54814252059334068,
   unpack 54 1 747559230874088,
   unpack 52 1 4199968268915834,
   unpack 51 1 472131260959767,
   unpack 48 1 259252033728143,
   unpack 47 1 20400140723958,
   unpack 37 1 136109742028,
   unpack 44 1 3292962599073,
   unpack 38 1 217254341459,
   unpack 42 1 249579772298,
   unpack 79 1 54789388668966185839865,
   unpack 76 1 59426478863700877822379,
   unpack 71 1 88176346941310612187,
   unpack 66 1 56893548360738037387,
   unpack 63 1 1496639923768466368,
   unpack 61 1 1811128198850732120,
   unpack 58 1 50653544906687772,
   unpack 56 1 59622110972624261,
   unpack 54 1 3306147796269849,
   unpack 52 1 4315069054491889,
   unpack 50 1 215955915485427,
   unpack 49 1 427113532935293,
   unpack 45 1 6022653350001,
   unpack 45 1 30223361553492,
   unpack 41 1 1685576053074,
   unpack 43 1 6937885922214,
   unpack 36 1 9040882902,
   unpack 41 1 1768627450685,
   unpack 80 1 180564691231010561936856,
   unpack 76 1 61552076223079616080786,
   unpack 71 1 560484183985951405996,
   unpack 65 1 31967155344296254232,
   unpack 63 1 631671742088844426,
   unpack 60 1 972878268619820023,
   unpack 58 1 51858263215917779,
   unpack 55 1 34132760665672114,
   unpack 54 1 3317918607508362,
   unpack 51 1 2172612737910425,
   unpack 50 1 114574627324205,
   unpack 47 1 117966811671487,
   unpack 46 1 3956693645217,
   unpack 43 1 7057166340538,
   unpack 43 1 529931402384,
   unpack 40 1 984457964651,
   unpack 42 1 873946180615,
   unpack 39 1 421860984345,
   unpack 40 1 273690900477,
   unpack 80 1 163414326468465629386308,
   unpack 75 1 34283750495686352491139,
   unpack 70 1 130091003836506252712,
   unpack 66 1 66228392144895236844,
   unpack 62 1 507344076734891044,
   unpack 60 1 989975064870421184,
   unpack 57 1 16259637069889765,
   unpack 55 1 34677934359938032,
   unpack 53 1 774580877843504,
   unpack 52 1 3479469150462398,
   unpack 49 1 95768739081336,
   unpack 48 1 213965437708844,
   unpack 44 1 1214819401403,
   unpack 45 1 26865396369169,
   unpack 40 1 894038098447,
   unpack 42 1 3880401100224,
   unpack 38 1 236708350145,
   unpack 40 1 1066808614481,
   unpack 37 1 5881500050,
   unpack 39 1 459982402962,
   unpack 81 1 142961176229738251642505,
   unpack 75 1 29469328998026269627495,
   unpack 71 1 511125288323240668816,
   unpack 65 1 35607533858782136331,
   unpack 63 1 1975905617403227055,
   unpack 59 1 468321720402653029,
   unpack 57 1 12337904560658952,
   unpack 55 1 30212466135370133,
   unpack 53 1 1210350312926330,
   unpack 51 1 2122826168327481,
   unpack 49 1 71192291777263,
   unpack 47 1 113136737449696,
   unpack 46 1 14205080413673,
   unpack 40 1 908373743343,
   unpack 43 1 1341386879099,
   unpack 40 1 249040704473,
   unpack 41 1 294852602653,
   unpack 38 1 53518675297,
   unpack 39 1 113552868599,
   unpack 37 1 31573830377,
   unpack 39 1 117562974702,
   unpack 82 1 1155337589723770216484545,
   unpack 75 1 33810481754190746431853,
   unpack 71 1 565905303953141641703,
   unpack 65 1 30380036361941564338,
   unpack 61 1 284762693973531559,
   unpack 60 1 878975713282945253,
   unpack 57 1 19616559525496679,
   unpack 55 1 30989147283390667,
   unpack 53 1 888629046281497,
   unpack 51 1 2162265173294463,
   unpack 49 1 61705963810638,
   unpack 47 1 126251824964961,
   unpack 44 1 3474042183896,
   unpack 44 1 14487161890596,
   unpack 37 1 30797990812,
   unpack 42 1 3432260009467,
   unpack 39 1 20444215660,
   unpack 40 1 971225497854,
   unpack 39 1 122350219588,
   unpack 39 1 469470895629,
   unpack 38 1 58889756030,
   unpack 39 1 442492640602,
   unpack 82 1 655378273651270172321842,
   unpack 75 1 36877206932860258309757,
   unpack 70 1 236690330853813694673,
   unpack 65 1 35553251373815310638,
   unpack 62 1 556212262260564886,
   unpack 59 1 555619247848772610,
   unpack 57 1 20215721890214332,
   unpack 55 1 28838693664289675,
   unpack 53 1 1045540266347748,
   unpack 51 1 1772582433899802,
   unpack 49 1 86082712386643,
   unpack 44 1 16364906441366,
   unpack 45 1 3844604898913,
   unpack 42 1 3761576049574,
   unpack 43 1 1644688158951,
   unpack 41 1 1793063119707,
   unpack 39 1 4590897503,
   unpack 40 1 867825087284,
   unpack 40 1 222542972904,
   unpack 39 1 471280465912,
   unpack 37 1 5625355912,
   unpack 37 1 114391648754,
   unpack 40 1 264383298910,
   unpack 82 1 1120605119175348181548665,
   unpack 75 1 32180967337831139720509,
   unpack 69 1 88117926171981544940,
   unpack 66 1 65654408133941747972,
   unpack 62 1 874724635924440174,
   unpack 60 1 954143513590902196,
   unpack 57 1 21016329230065887,
   unpack 55 1 32752751367168496,
   unpack 53 1 2146295016429124,
   unpack 51 1 2011643394579723,
   unpack 48 1 11113486802180,
   unpack 47 1 112887962111243,
   unpack 44 1 1469604541844,
   unpack 43 1 8423911578229,
   unpack 38 1 67490851750,
   unpack 40 1 851068339720,
   unpack 37 1 946006848,
   unpack 39 1 508815948357,
   unpack 39 1 124712414856,
   unpack 39 1 458409846661,
   unpack 38 1 67031806516,
   unpack 39 1 415207752421,
   unpack 38 1 212895757752,
   unpack 39 1 93829696231,
   unpack 81 1 204899463071954004416240,
   unpack 74 1 17103102143724950016008,
   unpack 71 1 520940548905560814575,
   unpack 67 1 115694749366222698399,
   unpack 64 1 4139306212866979505,
   unpack 61 1 1798458530333782105,
   unpack 58 1 20924163102530800,
   unpack 56 1 55923048992569423,
   unpack 53 1 208167920537409,
   unpack 51 1 2126484194659690,
   unpack 49 1 7559471896982,
   unpack 47 1 109667447187751,
   unpack 46 1 17277894751423,
   unpack 41 1 1991454608710,
   unpack 42 1 3310410849764,
   unpack 41 1 231037010328,
   unpack 43 1 2113265762740,
   unpack 38 1 64054990798,
   unpack 40 1 174616034720,
   unpack 40 1 1091525355991,
   unpack 40 1 88357165696,
   unpack 40 1 900190174167,
   unpack 37 1 105194883529,
   unpack 40 1 956094066358,
   unpack 40 1 145713887501,
   unpack 83 1 2289659753571831424493837,
   unpack 76 1 61015078910039572287743,
   unpack 73 1 2349636261196555406253,
   unpack 69 1 451524535221527504261,
   unpack 66 1 16441927814602741903,
   unpack 63 1 7285387725898668634,
   unpack 60 1 167172251802469561,
   unpack 57 1 128445296932155463,
   unpack 55 1 8411782060201861,
   unpack 53 1 6913347944407807,
   unpack 51 1 345333264761654,
   unpack 49 1 484881725161974,
   unpack 47 1 22459359355593,
   unpack 45 1 32328804023797,
   unpack 43 1 2124162232552,
   unpack 40 1 201576314276,
   unpack 37 1 122205092013,
   unpack 42 1 1071779020338,
   unpack 40 1 253687070522,
   unpack 39 1 518197362976,
   unpack 41 1 402738951843,
   unpack 40 1 17668317422,
   unpack 41 1 1716066505725,
   unpack 42 1 3368863910320,
   unpack 36 1 978461629,
   unpack 43 1 8117451269157,
   unpack 85 1 3407848601639150689054845,
   unpack 78 1 244871276696113521452697,
   unpack 75 1 8450504437537368890355,
   unpack 71 1 1954257641881792011068,
   unpack 68 1 67518689030567233901,
   unpack 65 1 28658797222285124844,
   unpack 62 1 905801320682637428,
   unpack 59 1 491551646632767580,
   unpack 57 1 26832202106708897,
   unpack 55 1 27643952832729748,
   unpack 53 1 1676596317939117,
   unpack 51 1 2155278181228720,
   unpack 49 1 37514657814247,
   unpack 48 1 280622977000497,
   unpack 49 1 136832319679164,
   unpack 48 1 235361393142944,
   unpack 45 1 1844130916208,
   unpack 48 1 225307044873884,
   unpack 48 1 59473752140133,
   unpack 48 1 213465971615753,
   unpack 47 1 4880154389762,
   unpack 47 1 135719274892357,
   unpack 48 1 62418495459502,
   unpack 47 1 139984491400021,
   unpack 48 1 64707612365058,
   unpack 48 1 239036475460071,
   unpack 49 1 114181364637328]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 72 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 72 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 72 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 72 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 72 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 72 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 72 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 72 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 72 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 72 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 72 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 72 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 72 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 72 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 72 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 72 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 72 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 72 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 72 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 72 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 72 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 72 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 72 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 72 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 72 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 72 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 72 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 72 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 72 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s72

namespace FermionOffset.Pt27s73

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 124 1 20633823966279326983230456482242756608

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 119 1 59287217561037174518027105016285279,
   unpack 113 1 1844062850446055867317191260725575,
   unpack 108 1 255726246474141550961504110297930,
   unpack 109 1 41300359722197179921712889508943,
   unpack 101 1 2470371871802629989468036642450,
   unpack 99 1 106018623611752219440785219288,
   unpack 105 1 7199717424286852014677051144613,
   unpack 100 1 1106383121595104350248249360538,
   unpack 92 1 379956297093353383978039048,
   unpack 86 1 72595186346397400034149406,
   unpack 103 1 1400602644293751420170483126611,
   unpack 94 1 2045974673291825163201053087,
   unpack 91 1 184114888843728358694392588,
   unpack 86 1 15254819386354581518267631,
   unpack 84 1 3896533877426614689249502,
   unpack 98 1 38521703953295679318093718224,
   unpack 92 1 4310292005936621588822741401,
   unpack 86 1 13149599940548286532830523,
   unpack 82 1 4738895680959808742623736,
   unpack 80 1 160335632680571796003279,
   unpack 77 1 123241578247480751684015,
   unpack 97 1 30763967754943881839648776402,
   unpack 90 1 1069651772601021487081253788,
   unpack 85 1 2416433350563102221352038,
   unpack 79 1 27387771978497843449416,
   unpack 79 1 115082009572435239490012,
   unpack 71 1 298352056322403542365,
   unpack 71 1 23134841948948765668,
   unpack 94 1 4793262934927919552252491131,
   unpack 88 1 304125571046762118729556439,
   unpack 80 1 235083328982881928211621,
   unpack 80 1 929825787456040944078492,
   unpack 74 1 2885094876254408532700,
   unpack 73 1 7618927116156082729225,
   unpack 68 1 242957675499629658770,
   unpack 66 1 68276402484961233577,
   unpack 92 1 1185806579993509942246507657,
   unpack 85 1 38210441131569367200311124,
   unpack 81 1 421905321200064220914257,
   unpack 76 1 66556915878101530082693,
   unpack 74 1 2145973993062130928331,
   unpack 65 1 9151936449877589567,
   unpack 67 1 26235688596097018797,
   unpack 63 1 675188531745095097,
   unpack 62 1 325407626166367308,
   unpack 89 1 100753375607082786803091270,
   unpack 84 1 14717400228134121639981477,
   unpack 77 1 23993621755450228529247,
   unpack 76 1 59540492935326400773363,
   unpack 69 1 87032907351033104248,
   unpack 68 1 247199758488294419505,
   unpack 61 1 2134386870154762636,
   unpack 61 1 1843970930613794346,
   unpack 59 1 80652827288517849,
   unpack 58 1 219265745793267906,
   unpack 88 1 68970253313984823004818834,
   unpack 78 1 244963378066840033239791,
   unpack 77 1 18025572015240185930743,
   unpack 72 1 4055724075303726210372,
   unpack 69 1 62356764791468836252,
   unpack 63 1 7249576559569453277,
   unpack 61 1 166404778417060088,
   unpack 57 1 110849018980178412,
   unpack 58 1 41407834833115480,
   unpack 54 1 17006822195402714,
   unpack 54 1 3869325579915514,
   unpack 84 1 3499142948623142138291862,
   unpack 79 1 509367302300129743485048,
   unpack 74 1 3007663108903072539858,
   unpack 71 1 2123154185699570660219,
   unpack 66 1 8962664998246903336,
   unpack 63 1 6969538119914333576,
   unpack 59 1 446162106781521523,
   unpack 58 1 229325219598109816,
   unpack 55 1 3263071505538536,
   unpack 54 1 14609176496124278,
   unpack 51 1 414904650984111,
   unpack 50 1 902749765126214,
   unpack 81 1 197695028666153020376292,
   unpack 77 1 130132447340534754773735,
   unpack 72 1 1001691936811240295631,
   unpack 68 1 287084812843933952034,
   unpack 65 1 828734204822339956,
   unpack 61 1 524879194746955933,
   unpack 58 1 60135976125100722,
   unpack 54 1 16543158675120442,
   unpack 54 1 561465754764481,
   unpack 51 1 2043907267968370,
   unpack 50 1 77977957720839,
   unpack 48 1 226655218892496,
   unpack 46 1 16394915721087,
   unpack 77 1 26624411092367139096848,
   unpack 69 1 547494312942296416275,
   unpack 68 1 28776613470151697975,
   unpack 66 1 57724177659627867950,
   unpack 63 1 1430653910532054824,
   unpack 59 1 568884626637249214,
   unpack 55 1 8089573533941942,
   unpack 53 1 7702561150472643,
   unpack 53 1 2113007556369892,
   unpack 51 1 1805560040641976,
   unpack 49 1 125165005916171,
   unpack 47 1 114741911620091,
   unpack 44 1 259336303799,
   unpack 40 1 978597581209,
   unpack 77 1 16449020074452700483159,
   unpack 74 1 15765925292331006963614,
   unpack 70 1 130494363249112258806,
   unpack 65 1 35875702457636332748,
   unpack 61 1 119424381387303726,
   unpack 59 1 475922749846647671,
   unpack 54 1 14261033534381886,
   unpack 53 1 7169611822428308,
   unpack 52 1 911104633422620,
   unpack 49 1 461916929191476,
   unpack 48 1 17785101485112,
   unpack 45 1 26923202059474,
   unpack 45 1 8349262004089,
   unpack 37 1 104471150977,
   unpack 40 1 223526349676,
   unpack 78 1 68498559714299521582240,
   unpack 74 1 16535587370803108395725,
   unpack 70 1 237479562313938753762,
   unpack 64 1 15090782230330418629,
   unpack 61 1 535458201683610234,
   unpack 57 1 137069416856957933,
   unpack 53 1 893100530646464,
   unpack 53 1 7135266019927093,
   unpack 48 1 23177253980410,
   unpack 50 1 853582079651745,
   unpack 46 1 7878772173645,
   unpack 46 1 56340145195546,
   unpack 41 1 5622937768,
   unpack 43 1 6601669278603,
   unpack 41 1 1812148880627,
   unpack 40 1 1084037047936,
   unpack 78 1 40640038032518655946181,
   unpack 73 1 8098550992231331134142,
   unpack 68 1 1271007113367425243,
   unpack 62 1 3914737167172758972,
   unpack 60 1 219386426857707342,
   unpack 57 1 111952947394245410,
   unpack 55 1 8914145486207271,
   unpack 51 1 2156722074723996,
   unpack 51 1 488192033712306,
   unpack 48 1 211883747045700,
   unpack 47 1 13752166668084,
   unpack 44 1 14539493430318,
   unpack 44 1 3757366638119,
   unpack 36 1 439712650,
   unpack 40 1 211714588415,
   unpack 38 1 25514612495,
   unpack 39 1 127778886696,
   unpack 77 1 19357254472911863820085,
   unpack 73 1 7169927764069096869795,
   unpack 67 1 4969575082911813523,
   unpack 63 1 7230740095294156008,
   unpack 57 1 12368996895110933,
   unpack 57 1 131533282952413012,
   unpack 54 1 3325636311762855,
   unpack 52 1 4000037941785732,
   unpack 50 1 247739372552957,
   unpack 49 1 433915407912355,
   unpack 46 1 16078650443155,
   unpack 45 1 28156892175173,
   unpack 42 1 928175968141,
   unpack 42 1 3315412213338,
   unpack 39 1 457347784928,
   unpack 39 1 494701240166,
   unpack 33 1 7405245378,
   unpack 36 1 61473498865,
   unpack 77 1 37101861264077745937962,
   unpack 72 1 4389202273240336741709,
   unpack 67 1 9785928223826389220,
   unpack 60 1 1081738959287431316,
   unpack 59 1 35934297025165793,
   unpack 56 1 69179507088458990,
   unpack 54 1 2427071254266205,
   unpack 52 1 3853453124489778,
   unpack 50 1 31525610440594,
   unpack 48 1 236504487652723,
   unpack 47 1 31831276964212,
   unpack 43 1 8501421265871,
   unpack 43 1 1415734724972,
   unpack 39 1 481667408317,
   unpack 39 1 11642842452,
   unpack 34 1 14534811903,
   unpack 38 1 32623711714,
   unpack 36 1 52577383018,
   unpack 36 1 10802467793,
   unpack 76 1 7960345044499532978225,
   unpack 72 1 3873558126520111051786,
   unpack 67 1 25415356465791562243,
   unpack 56 1 59088245430161758,
   unpack 59 1 142046675515588535,
   unpack 56 1 68372545261524601,
   unpack 54 1 4063140834700412,
   unpack 52 1 3831404870206922,
   unpack 50 1 272386319565109,
   unpack 48 1 258975522480451,
   unpack 45 1 3175564099107,
   unpack 44 1 16214923549361,
   unpack 40 1 61941334708,
   unpack 41 1 1848718211593,
   unpack 37 1 116427010649,
   unpack 39 1 428332394706,
   unpack 33 1 149197540,
   unpack 37 1 105104729946,
   unpack 33 1 470073058,
   unpack 36 1 52340185640,
   unpack 77 1 14803211014742912162297,
   unpack 72 1 3597167105969393389488,
   unpack 67 1 26565034357494611519,
   unpack 60 1 1122667928990912156,
   unpack 58 1 37088903833076944,
   unpack 56 1 56322259004809292,
   unpack 53 1 6254434997100,
   unpack 52 1 3419728217645336,
   unpack 50 1 163880911372850,
   unpack 48 1 227078353109616,
   unpack 46 1 4162331608979,
   unpack 43 1 7852601853450,
   unpack 42 1 71229799845,
   unpack 37 1 5099295598,
   unpack 39 1 71236660040,
   unpack 37 1 19155924383,
   unpack 37 1 11245564293,
   unpack 34 1 3758247774,
   unpack 35 1 4137769380,
   unpack 31 1 1996260105,
   unpack 35 1 8487395218,
   unpack 78 1 68571263118054019298025,
   unpack 72 1 3770041006138715990350,
   unpack 67 1 29725179782295563538,
   unpack 62 1 3668889839469189003,
   unpack 57 1 23196794975714709,
   unpack 56 1 57724902909709540,
   unpack 53 1 1340105939949043,
   unpack 51 1 2160342632448246,
   unpack 49 1 91901042787104,
   unpack 47 1 138529371222593,
   unpack 45 1 7983334753733,
   unpack 44 1 13206906521057,
   unpack 40 1 165661903936,
   unpack 40 1 1010841522577,
   unpack 34 1 3098569506,
   unpack 37 1 124061437347,
   unpack 33 1 316809948,
   unpack 35 1 33502983264,
   unpack 34 1 2660564190,
   unpack 33 1 7533722693,
   unpack 33 1 1789252829,
   unpack 34 1 14168194778,
   unpack 78 1 39802379145226067229837,
   unpack 72 1 3873743781086692054066,
   unpack 67 1 34139036190382593911,
   unpack 61 1 2055334372069080560,
   unpack 59 1 138415145360479142,
   unpack 55 1 34976544553469255,
   unpack 54 1 4341824250858275,
   unpack 51 1 2130944182228967,
   unpack 50 1 250817151003444,
   unpack 47 1 132190046748081,
   unpack 46 1 14843710977349,
   unpack 43 1 6978178842187,
   unpack 42 1 802041316779,
   unpack 39 1 421778959219,
   unpack 39 1 91449554100,
   unpack 37 1 115047928401,
   unpack 38 1 64661226796,
   unpack 36 1 55909400725,
   unpack 36 1 17056971620,
   unpack 34 1 16306503995,
   unpack 34 1 936675820,
   unpack 33 1 8259644747,
   unpack 29 1 476463452,
   unpack 78 1 41960249257212899246604,
   unpack 72 1 3686586812552146014003,
   unpack 67 1 32496430138515668355,
   unpack 62 1 3599551398825691240,
   unpack 59 1 59975331372456045,
   unpack 56 1 65504124433884848,
   unpack 54 1 3744060640285443,
   unpack 52 1 3472268500896235,
   unpack 49 1 80066675732345,
   unpack 47 1 128889257155894,
   unpack 44 1 2405385138768,
   unpack 43 1 7404347965043,
   unpack 38 1 21495633991,
   unpack 39 1 547257136490,
   unpack 33 1 598635465,
   unpack 36 1 62592209003,
   unpack 36 1 8377347325,
   unpack 37 1 116868032865,
   unpack 36 1 16308843213,
   unpack 34 1 15066589722,
   unpack 32 1 434614603,
   unpack 35 1 27289592552,
   unpack 33 1 1986960104,
   unpack 35 1 5371110835,
   unpack 79 1 145579909164460829622752,
   unpack 72 1 3606754149622942000929,
   unpack 68 1 52146697596857322999,
   unpack 64 1 14777296973459914885,
   unpack 61 1 545626383688946838,
   unpack 57 1 136314826780369366,
   unpack 55 1 7207155328123447,
   unpack 52 1 4390510845989328,
   unpack 50 1 75695840834215,
   unpack 48 1 238711181200055,
   unpack 46 1 7982477028469,
   unpack 44 1 13687259211728,
   unpack 42 1 585658928695,
   unpack 35 1 4149773501,
   unpack 37 1 21967771818,
   unpack 37 1 541041001,
   unpack 35 1 29161400960,
   unpack 35 1 26753586793,
   unpack 37 1 24518610462,
   unpack 35 1 28958723018,
   unpack 36 1 14739646937,
   unpack 37 1 24293309628,
   unpack 36 1 6107472381,
   unpack 34 1 16963564355,
   unpack 36 1 9839505131,
   unpack 80 1 293392412377854706132496,
   unpack 73 1 7220710413205814650233,
   unpack 69 1 13127689723751512020,
   unpack 66 1 59544145998828117737,
   unpack 62 1 103545655280542837,
   unpack 59 1 519343190590064947,
   unpack 56 1 4341160577238378,
   unpack 54 1 14349860989162722,
   unpack 51 1 122380950493133,
   unpack 49 1 513094112672106,
   unpack 47 1 10470448337000,
   unpack 45 1 33588784380660,
   unpack 43 1 176753035656,
   unpack 42 1 3475345050675,
   unpack 40 1 92668621822,
   unpack 38 1 216446684845,
   unpack 38 1 243316035388,
   unpack 38 1 46180469258,
   unpack 35 1 27398170256,
   unpack 37 1 119981943909,
   unpack 38 1 63515885307,
   unpack 38 1 58766011748,
   unpack 34 1 17046011636,
   unpack 37 1 12832843139,
   unpack 39 1 7766162938,
   unpack 38 1 254619320959,
   unpack 81 1 315147637232128067970453,
   unpack 74 1 16315040281650533802094,
   unpack 71 1 393214298642404501924,
   unpack 67 1 142734080752026007878,
   unpack 64 1 1952097858135045493,
   unpack 61 1 1913714821619121276,
   unpack 58 1 41861887916903757,
   unpack 55 1 32847859618398576,
   unpack 53 1 1526043034684318,
   unpack 51 1 1838738283157773,
   unpack 49 1 48052311211265,
   unpack 48 1 214156286109298,
   unpack 46 1 7891672843976,
   unpack 45 1 31192724388170,
   unpack 44 1 820635782077,
   unpack 44 1 15226238420408,
   unpack 44 1 3743905277087,
   unpack 44 1 13691486841778,
   unpack 44 1 4038204350669,
   unpack 44 1 14396316750018,
   unpack 44 1 3825295627686,
   unpack 44 1 14685971255966,
   unpack 43 1 268795237887,
   unpack 44 1 14537669574233,
   unpack 44 1 4285323332659,
   unpack 45 1 26589345640999,
   unpack 45 1 6639195093224]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 27 73 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 27 73 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 27 73 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 27 73 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 27 73 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 27 73 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 27 73 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 27 73 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 27 73 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 27 73 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 27 73 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 27 73 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 27 73 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 27 73 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 27 73 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 27 73 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 27 73 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 27 73 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 27 73 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 27 73 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 27 73 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 27 73 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 27 73 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 27 73 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 27 73 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 27 73 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 27 73 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 27 73 d t 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 27 73 := by
  refine FermionOffset.Series.certify (D:=d) (T:=t) (by decide +kernel) ?_
  intro c
  fin_cases c
  · exact line0
  · exact line1
  · exact line2
  · exact line3
  · exact line4
  · exact line5
  · exact line6
  · exact line7
  · exact line8
  · exact line9
  · exact line10
  · exact line11
  · exact line12
  · exact line13
  · exact line14
  · exact line15
  · exact line16
  · exact line17
  · exact line18
  · exact line19
  · exact line20
  · exact line21
  · exact line22
  · exact line23
  · exact line24
  · exact line25
  · exact line26
  · exact line27

end FermionOffset.Pt27s73

