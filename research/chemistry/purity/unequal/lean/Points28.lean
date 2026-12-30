import Series

namespace FermionOffset.Pt28s30

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 88 1 254742504910672534362390528

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 82 1 966628788626867835714332,
   unpack 76 1 14882180492509074886754,
   unpack 71 1 2333778130717831474355,
   unpack 74 1 3462435769063495547291,
   unpack 68 1 235694392583999808290,
   unpack 61 1 1876594554846505697,
   unpack 70 1 118749444548465033498,
   unpack 64 1 16291719315703826350,
   unpack 60 1 878768961815102968,
   unpack 56 1 66618918527141572,
   unpack 68 1 5264772452654653014,
   unpack 59 1 8320832356938568,
   unpack 56 1 54522797219947097,
   unpack 52 1 4192516790537140,
   unpack 49 1 74382814464254,
   unpack 64 1 1365821248199648243,
   unpack 55 1 34855129926467875,
   unpack 53 1 8989269073350212,
   unpack 51 1 1832251192733364,
   unpack 46 1 68478773263002,
   unpack 45 1 32570514197332,
   unpack 63 1 2149875523535229090,
   unpack 56 1 7820653067543766,
   unpack 52 1 1124383040406602,
   unpack 45 1 2883942320395,
   unpack 45 1 440963919557,
   unpack 41 1 2010322930895,
   unpack 40 1 50122477111,
   unpack 59 1 127378949713739743,
   unpack 51 1 1778570460302173,
   unpack 43 1 95077321700,
   unpack 46 1 67098747639127,
   unpack 43 1 1779133992328,
   unpack 41 1 1891445330286,
   unpack 36 1 1909493129,
   unpack 35 1 31018437533,
   unpack 58 1 57252408547968344,
   unpack 51 1 353969384372877,
   unpack 48 1 57313916007189,
   unpack 43 1 8360727158749,
   unpack 42 1 754386272360,
   unpack 38 1 272005073496,
   unpack 36 1 10691877445,
   unpack 32 1 3455563980,
   unpack 31 1 138013930,
   unpack 55 1 2934539418182727,
   unpack 48 1 248440977831980,
   unpack 45 1 6327978156681,
   unpack 43 1 7990532526804,
   unpack 40 1 260817873960,
   unpack 38 1 212906513334,
   unpack 33 1 1874788943,
   unpack 32 1 3641940498,
   unpack 27 1 113454548,
   unpack 28 1 208704694,
   unpack 54 1 3396454956624559,
   unpack 48 1 222902042135685,
   unpack 44 1 1956650149694,
   unpack 42 1 3325002242543,
   unpack 39 1 123295966460,
   unpack 35 1 34004132148,
   unpack 33 1 2037035502,
   unpack 29 1 419595556,
   unpack 27 1 832384,
   unpack 20 1 15243,
   unpack 25 1 7801679,
   unpack 52 1 361040543420444,
   unpack 47 1 114075302273642,
   unpack 43 1 103529850782,
   unpack 41 1 1769322976888,
   unpack 37 1 10643043434,
   unpack 35 1 27206498021,
   unpack 30 1 68027728,
   unpack 29 1 432922926,
   unpack 21 1 54218,
   unpack 25 1 26099761,
   unpack 19 1 516405,
   unpack 22 1 3830576,
   unpack 52 1 1055006397908796,
   unpack 47 1 105924099683873,
   unpack 43 1 1509729506137,
   unpack 40 1 874646361555,
   unpack 36 1 2217638048,
   unpack 33 1 7971939882,
   unpack 30 1 206717324,
   unpack 26 1 62150424,
   unpack 25 1 598226,
   unpack 22 1 527183,
   unpack 22 1 409785,
   unpack 17 1 127034,
   unpack 20 1 193205,
   unpack 51 1 443084912933135,
   unpack 46 1 59108070254884,
   unpack 42 1 474846485978,
   unpack 39 1 477338996577,
   unpack 35 1 182805500,
   unpack 33 1 6557362073,
   unpack 27 1 20055316,
   unpack 27 1 113924832,
   unpack 22 1 3308936,
   unpack 22 1 3585249,
   unpack 19 1 466992,
   unpack 20 1 1027540,
   unpack 15 1 32268,
   unpack 19 1 397483,
   unpack 50 1 17002128377716,
   unpack 45 1 32369716128125,
   unpack 41 1 111859516038,
   unpack 38 1 257084195307,
   unpack 35 1 8087241510,
   unpack 31 1 1948817471,
   unpack 28 1 33379243,
   unpack 23 1 8220961,
   unpack 24 1 3682716,
   unpack 21 1 304484,
   unpack 20 1 46677,
   unpack 15 1 32281,
   unpack 19 1 105200,
   unpack 14 1 1642,
   unpack 18 1 53582,
   unpack 50 1 145351669984249,
   unpack 45 1 28792307746652,
   unpack 40 1 32741420381,
   unpack 38 1 220186186291,
   unpack 33 1 236564710,
   unpack 31 1 1667076868,
   unpack 27 1 31047248,
   unpack 25 1 29278651,
   unpack 22 1 3900948,
   unpack 22 1 3277172,
   unpack 19 1 489704,
   unpack 20 1 809647,
   unpack 17 1 103116,
   unpack 18 1 231346,
   unpack 14 1 15656,
   unpack 17 1 114161,
   unpack 50 1 189941410743681,
   unpack 44 1 16932414108388,
   unpack 39 1 8287599339,
   unpack 37 1 113767767424,
   unpack 32 1 311971601,
   unpack 29 1 525283148,
   unpack 26 1 1720856,
   unpack 23 1 7324000,
   unpack 22 1 858516,
   unpack 19 1 98630,
   unpack 20 1 154647,
   unpack 16 1 59596,
   unpack 18 1 44676,
   unpack 15 1 32173,
   unpack 17 1 19352,
   unpack 10 1 33,
   unpack 16 1 1353,
   unpack 50 1 250229627025178,
   unpack 44 1 14362082651727,
   unpack 38 1 26563207976,
   unpack 35 1 34088711987,
   unpack 31 1 1804790697,
   unpack 30 1 853066803,
   unpack 26 1 58379529,
   unpack 25 1 27119287,
   unpack 19 1 480708,
   unpack 21 1 2016397,
   unpack 18 1 199928,
   unpack 19 1 478843,
   unpack 17 1 110936,
   unpack 18 1 208003,
   unpack 14 1 15291,
   unpack 16 1 63988,
   unpack 10 1 218,
   unpack 16 1 51347,
   unpack 50 1 257006820936043,
   unpack 43 1 8656108403098,
   unpack 38 1 29860889921,
   unpack 32 1 3933255393,
   unpack 30 1 926492292,
   unpack 29 1 414206009,
   unpack 25 1 2564058,
   unpack 23 1 1284778,
   unpack 23 1 469932,
   unpack 20 1 824166,
   unpack 20 1 191922,
   unpack 18 1 199659,
   unpack 17 1 31292,
   unpack 12 1 3851,
   unpack 16 1 5495,
   unpack 13 1 1722,
   unpack 16 1 7411,
   unpack 10 1 936,
   unpack 15 1 4816,
   unpack 49 1 9832541341147,
   unpack 43 1 8286305641606,
   unpack 39 1 124110603717,
   unpack 33 1 487452487,
   unpack 30 1 34085875,
   unpack 28 1 231977838,
   unpack 17 1 103842,
   unpack 22 1 3464822,
   unpack 22 1 962535,
   unpack 21 1 2016163,
   unpack 18 1 14974,
   unpack 19 1 487787,
   unpack 14 1 12662,
   unpack 17 1 124881,
   unpack 11 1 1727,
   unpack 16 1 51268,
   unpack 14 1 2020,
   unpack 16 1 53649,
   unpack 15 1 7574,
   unpack 16 1 51461,
   unpack 49 1 45806515839488,
   unpack 43 1 7791313579566,
   unpack 39 1 106736993661,
   unpack 34 1 1669776791,
   unpack 32 1 595138583,
   unpack 25 1 4504629,
   unpack 25 1 4237880,
   unpack 22 1 3999272,
   unpack 21 1 1684528,
   unpack 21 1 1915978,
   unpack 19 1 43809,
   unpack 19 1 412897,
   unpack 18 1 43481,
   unpack 16 1 60095,
   unpack 18 1 62194,
   unpack 15 1 31591,
   unpack 16 1 8648,
   unpack 16 1 57205,
   unpack 16 1 10127,
   unpack 16 1 52658,
   unpack 16 1 9531,
   unpack 49 1 103782207719398,
   unpack 43 1 7235131162725,
   unpack 39 1 80852257200,
   unpack 33 1 7751550079,
   unpack 33 1 2133388380,
   unpack 29 1 435501700,
   unpack 25 1 4071009,
   unpack 24 1 15457549,
   unpack 24 1 12990358,
   unpack 22 1 3382725,
   unpack 20 1 214803,
   unpack 20 1 813326,
   unpack 18 1 37815,
   unpack 18 1 209940,
   unpack 18 1 7211,
   unpack 18 1 220236,
   unpack 16 1 13275,
   unpack 18 1 205762,
   unpack 17 1 31578,
   unpack 16 1 61367,
   unpack 15 1 26125,
   unpack 18 1 211170,
   unpack 49 1 126733224831261,
   unpack 43 1 6686042782907,
   unpack 40 1 166465117125,
   unpack 36 1 55292964006,
   unpack 34 1 3907758217,
   unpack 30 1 808001877,
   unpack 27 1 31335641,
   unpack 21 1 467213,
   unpack 22 1 3753532,
   unpack 17 1 26598,
   unpack 21 1 426016,
   unpack 20 1 976098,
   unpack 20 1 256086,
   unpack 18 1 204398,
   unpack 19 1 51240,
   unpack 19 1 446590,
   unpack 17 1 10446,
   unpack 18 1 221877,
   unpack 18 1 18348,
   unpack 17 1 126468,
   unpack 18 1 234096,
   unpack 19 1 400627,
   unpack 19 1 125266,
   unpack 50 1 241337836988133,
   unpack 42 1 3647570268925,
   unpack 41 1 310150604059,
   unpack 37 1 109858232134,
   unpack 35 1 7665329607,
   unpack 29 1 421509594,
   unpack 26 1 7592980,
   unpack 23 1 433786,
   unpack 24 1 3337974,
   unpack 22 1 887265,
   unpack 20 1 59348,
   unpack 21 1 1983672,
   unpack 21 1 423908,
   unpack 19 1 502162,
   unpack 20 1 90775,
   unpack 20 1 1008035,
   unpack 19 1 7215,
   unpack 19 1 518625,
   unpack 20 1 97266,
   unpack 20 1 886930,
   unpack 16 1 61925,
   unpack 19 1 440080,
   unpack 21 1 44418,
   unpack 20 1 230594,
   unpack 51 1 174487142343813,
   unpack 43 1 8462067951588,
   unpack 42 1 895182762285,
   unpack 38 1 222790945876,
   unpack 36 1 16432737701,
   unpack 23 1 2087729,
   unpack 28 1 51948572,
   unpack 22 1 3365510,
   unpack 25 1 3280935,
   unpack 20 1 246729,
   unpack 22 1 730595,
   unpack 23 1 7374112,
   unpack 23 1 1462853,
   unpack 22 1 4168762,
   unpack 23 1 1824022,
   unpack 23 1 6546509,
   unpack 23 1 1951126,
   unpack 23 1 6314095,
   unpack 23 1 2073753,
   unpack 23 1 6562534,
   unpack 22 1 8930,
   unpack 23 1 6343979,
   unpack 23 1 1544182,
   unpack 23 1 7721992,
   unpack 25 1 25407385,
   unpack 53 1 1800689835299546,
   unpack 46 1 62095254078390,
   unpack 42 1 248116173711,
   unpack 39 1 544909071281,
   unpack 36 1 179553416,
   unpack 32 1 4082261307,
   unpack 29 1 23324422,
   unpack 26 1 61706025,
   unpack 27 1 31099335,
   unpack 26 1 55981918,
   unpack 25 1 922841,
   unpack 26 1 51873766,
   unpack 26 1 14559360,
   unpack 26 1 52462661,
   unpack 26 1 15023008,
   unpack 26 1 51877636,
   unpack 26 1 15186210,
   unpack 26 1 52374865,
   unpack 26 1 15154408,
   unpack 26 1 50884847,
   unpack 26 1 16441456,
   unpack 26 1 54963876,
   unpack 25 1 2107917,
   unpack 26 1 53487269,
   unpack 27 1 27860048,
   unpack 29 1 446956342,
   unpack 55 1 4545772126897916,
   unpack 48 1 254816033099642,
   unpack 44 1 948409401450,
   unpack 41 1 2138186290737,
   unpack 39 1 137035900057,
   unpack 35 1 31360828661,
   unpack 33 1 2135343573,
   unpack 29 1 441981809,
   unpack 29 1 127026142,
   unpack 29 1 403432445,
   unpack 28 1 48843594,
   unpack 28 1 210191526,
   unpack 28 1 56926057,
   unpack 28 1 220706089,
   unpack 28 1 48113608,
   unpack 28 1 216256356,
   unpack 28 1 55965497,
   unpack 28 1 217016932,
   unpack 28 1 42361423,
   unpack 28 1 222947964,
   unpack 28 1 51088536,
   unpack 27 1 124107585,
   unpack 27 1 115404520,
   unpack 29 1 118859373,
   unpack 28 1 238842717,
   unpack 29 1 76293576,
   unpack 33 1 6994294807,
   unpack 58 1 475489299886380,
   unpack 51 1 1805750723688093,
   unpack 47 1 1135873031195,
   unpack 45 1 26770561335968,
   unpack 42 1 582981789716,
   unpack 40 1 855146846570,
   unpack 38 1 61423325312,
   unpack 37 1 107171223582,
   unpack 36 1 6210058382,
   unpack 36 1 53467821455,
   unpack 35 1 6660167086,
   unpack 34 1 14357699744,
   unpack 34 1 4215174936,
   unpack 33 1 7761016507,
   unpack 33 1 1051974429,
   unpack 33 1 7255871260,
   unpack 33 1 1299494862,
   unpack 33 1 7091864303,
   unpack 32 1 305897747,
   unpack 32 1 3602914834,
   unpack 33 1 1735527774,
   unpack 33 1 8188377354,
   unpack 34 1 3362744513,
   unpack 34 1 13159322726,
   unpack 32 1 558669704,
   unpack 32 1 694485381,
   unpack 37 1 5841162167,
   unpack 42 1 3425958889930]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 30 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 30 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 30 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 30 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 30 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 30 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 30 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 30 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 30 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 30 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 30 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 30 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 30 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 30 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 30 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 30 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 30 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 30 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 30 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 30 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 30 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 30 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 30 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 30 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 30 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 30 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 30 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 30 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 30 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 30 := by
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
  · exact line28

end FermionOffset.Pt28s30

namespace FermionOffset.Pt28s31

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 91 1 2237940039285380274899124224

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 85 1 3464248635387574064238395,
   unpack 79 1 8615600277515566278204,
   unpack 75 1 31461002307561024337379,
   unpack 77 1 33676600337653474193534,
   unpack 71 1 2137930803147159793559,
   unpack 64 1 16042744927154409410,
   unpack 74 1 4091379227593501278920,
   unpack 67 1 142597036791185033879,
   unpack 63 1 7720072920780530691,
   unpack 60 1 943331369049236261,
   unpack 72 1 1144330005005144208102,
   unpack 63 1 793279278958761295,
   unpack 59 1 93066672660989883,
   unpack 55 1 4697525318553681,
   unpack 54 1 2573249777281176,
   unpack 68 1 46699117857401101676,
   unpack 60 1 1005990173888872880,
   unpack 57 1 133078273523139389,
   unpack 54 1 17278597895222497,
   unpack 49 1 541730199000560,
   unpack 49 1 445746168983135,
   unpack 66 1 11372286860205936501,
   unpack 60 1 186499089749800775,
   unpack 55 1 267245534024838,
   unpack 51 1 483038455661760,
   unpack 49 1 93363255801187,
   unpack 44 1 16271629463116,
   unpack 43 1 340974178707,
   unpack 61 1 407059721301421406,
   unpack 56 1 58723906686658571,
   unpack 48 1 252778601774379,
   unpack 49 1 424917922385209,
   unpack 47 1 32079780012200,
   unpack 43 1 8052545337178,
   unpack 41 1 323088814425,
   unpack 34 1 13783880530,
   unpack 60 1 6779249846790295,
   unpack 54 1 1169968048289883,
   unpack 50 1 4782771317030,
   unpack 46 1 59113768751384,
   unpack 45 1 7549435737315,
   unpack 41 1 2061243717999,
   unpack 39 1 74032538741,
   unpack 35 1 27068138635,
   unpack 33 1 369422655,
   unpack 57 1 15150187364716304,
   unpack 52 1 3430656200174914,
   unpack 49 1 139075610171091,
   unpack 46 1 59753779137427,
   unpack 43 1 1818104788429,
   unpack 40 1 1072893556059,
   unpack 37 1 19416268104,
   unpack 34 1 15461157849,
   unpack 30 1 80658948,
   unpack 30 1 855916034,
   unpack 56 1 8731685990852838,
   unpack 51 1 2042681365584661,
   unpack 47 1 4656210723563,
   unpack 45 1 28177397125302,
   unpack 41 1 17711505927,
   unpack 39 1 443085395660,
   unpack 36 1 11199103107,
   unpack 31 1 1739783144,
   unpack 31 1 321683981,
   unpack 26 1 9959065,
   unpack 27 1 22290937,
   unpack 55 1 1821284553837707,
   unpack 50 1 1045789495692595,
   unpack 47 1 33318973305525,
   unpack 44 1 14002533934101,
   unpack 40 1 130296390789,
   unpack 38 1 212256829788,
   unpack 34 1 1875547124,
   unpack 31 1 1844280348,
   unpack 29 1 98352802,
   unpack 27 1 128574988,
   unpack 24 1 15080426,
   unpack 25 1 32937535,
   unpack 56 1 16126383198059298,
   unpack 50 1 922024159515217,
   unpack 46 1 10055964428683,
   unpack 43 1 6830730216676,
   unpack 39 1 2492787267,
   unpack 36 1 63279544864,
   unpack 34 1 3202722599,
   unpack 29 1 67342794,
   unpack 30 1 266406764,
   unpack 26 1 6621558,
   unpack 26 1 14442484,
   unpack 23 1 1788870,
   unpack 24 1 1637468,
   unpack 55 1 8385276768897997,
   unpack 49 1 529787654156302,
   unpack 45 1 4036042464873,
   unpack 42 1 3962900639660,
   unpack 38 1 35950331806,
   unpack 36 1 58469918143,
   unpack 31 1 157467320,
   unpack 30 1 914607517,
   unpack 26 1 11716229,
   unpack 26 1 56934181,
   unpack 25 1 25198020,
   unpack 24 1 14927989,
   unpack 22 1 3604929,
   unpack 23 1 7320712,
   unpack 54 1 962334623186805,
   unpack 49 1 423654750991889,
   unpack 45 1 8167523848665,
   unpack 41 1 2069672988177,
   unpack 38 1 66396477904,
   unpack 35 1 27216312478,
   unpack 32 1 886023811,
   unpack 26 1 51590037,
   unpack 28 1 56204541,
   unpack 25 1 4706288,
   unpack 24 1 3380786,
   unpack 22 1 359168,
   unpack 22 1 27272,
   unpack 17 1 21972,
   unpack 21 1 204430,
   unpack 53 1 59991571775229,
   unpack 48 1 241186257538994,
   unpack 44 1 3094951473238,
   unpack 41 1 1726788213594,
   unpack 36 1 6797316356,
   unpack 34 1 16877624578,
   unpack 28 1 54650055,
   unpack 29 1 442795594,
   unpack 25 1 26554699,
   unpack 25 1 27888203,
   unpack 24 1 13031749,
   unpack 23 1 6441977,
   unpack 21 1 2065888,
   unpack 22 1 3470858,
   unpack 20 1 864638,
   unpack 20 1 924689,
   unpack 53 1 665389797444501,
   unpack 48 1 218360259529286,
   unpack 43 1 1209753018691,
   unpack 40 1 855571370252,
   unpack 36 1 8639958924,
   unpack 33 1 6846386059,
   unpack 31 1 504232500,
   unpack 27 1 28687569,
   unpack 27 1 33484719,
   unpack 24 1 2223554,
   unpack 23 1 1714984,
   unpack 22 1 755191,
   unpack 21 1 264211,
   unpack 19 1 128127,
   unpack 19 1 16346,
   unpack 18 1 40495,
   unpack 18 1 3778,
   unpack 53 1 2036388581959871,
   unpack 47 1 122976604995416,
   unpack 42 1 344087624319,
   unpack 38 1 260613588167,
   unpack 34 1 1865811566,
   unpack 33 1 7219137360,
   unpack 27 1 130897656,
   unpack 28 1 212224352,
   unpack 22 1 3308010,
   unpack 24 1 13672557,
   unpack 22 1 4083266,
   unpack 21 1 1826043,
   unpack 20 1 986468,
   unpack 21 1 1582920,
   unpack 19 1 499255,
   unpack 19 1 440099,
   unpack 18 1 207073,
   unpack 17 1 115563,
   unpack 53 1 1949141175081115,
   unpack 46 1 66969225981588,
   unpack 42 1 664010114611,
   unpack 32 1 684019296,
   unpack 34 1 3496578500,
   unpack 32 1 3491874029,
   unpack 28 1 32013200,
   unpack 25 1 6300030,
   unpack 26 1 8030068,
   unpack 23 1 1021248,
   unpack 22 1 261900,
   unpack 21 1 389177,
   unpack 20 1 41213,
   unpack 18 1 4781,
   unpack 19 1 31654,
   unpack 14 1 15263,
   unpack 19 1 107203,
   unpack 16 1 54438,
   unpack 18 1 46364,
   unpack 52 1 485317894698908,
   unpack 46 1 62368631512362,
   unpack 42 1 1069071220752,
   unpack 34 1 65748237,
   unpack 32 1 795396165,
   unpack 32 1 3854967399,
   unpack 29 1 415120699,
   unpack 26 1 58366524,
   unpack 24 1 3796814,
   unpack 23 1 6720508,
   unpack 21 1 2062982,
   unpack 21 1 1892166,
   unpack 18 1 10388,
   unpack 20 1 796840,
   unpack 19 1 124381,
   unpack 19 1 445316,
   unpack 19 1 97554,
   unpack 19 1 404095,
   unpack 19 1 108144,
   unpack 19 1 462410,
   unpack 52 1 950411351927677,
   unpack 46 1 66002297304777,
   unpack 41 1 375766768329,
   unpack 35 1 31143769287,
   unpack 34 1 2061220174,
   unpack 30 1 987373971,
   unpack 29 1 100855149,
   unpack 26 1 11933809,
   unpack 24 1 2461292,
   unpack 21 1 53324,
   unpack 22 1 767986,
   unpack 21 1 1985262,
   unpack 20 1 151411,
   unpack 20 1 797885,
   unpack 20 1 245409,
   unpack 19 1 481399,
   unpack 18 1 10607,
   unpack 17 1 102174,
   unpack 18 1 6048,
   unpack 16 1 7056,
   unpack 16 1 8483,
   unpack 51 1 158592724994371,
   unpack 46 1 64705635336148,
   unpack 41 1 359237282138,
   unpack 37 1 108037740398,
   unpack 35 1 4839374128,
   unpack 32 1 3380912129,
   unpack 30 1 205697157,
   unpack 26 1 57182481,
   unpack 26 1 54333228,
   unpack 22 1 4133160,
   unpack 24 1 3125005,
   unpack 23 1 7975770,
   unpack 22 1 100434,
   unpack 22 1 3593012,
   unpack 22 1 420592,
   unpack 22 1 3375533,
   unpack 21 1 377467,
   unpack 20 1 908387,
   unpack 20 1 150725,
   unpack 19 1 516244,
   unpack 21 1 1641529,
   unpack 20 1 103977,
   unpack 51 1 74560188540017,
   unpack 46 1 56180637408497,
   unpack 42 1 871498834072,
   unpack 38 1 214918686020,
   unpack 35 1 1758396996,
   unpack 32 1 3762891814,
   unpack 30 1 176811475,
   unpack 27 1 130061345,
   unpack 26 1 51046254,
   unpack 23 1 310986,
   unpack 25 1 5399408,
   unpack 24 1 15814041,
   unpack 24 1 3515784,
   unpack 24 1 12895372,
   unpack 24 1 3755300,
   unpack 23 1 8294518,
   unpack 23 1 885922,
   unpack 23 1 6865361,
   unpack 23 1 1617104,
   unpack 23 1 6446957,
   unpack 22 1 996838,
   unpack 19 1 479441,
   unpack 22 1 37587,
   unpack 52 1 811063585774945,
   unpack 45 1 32409063991129,
   unpack 43 1 2076446349424,
   unpack 39 1 440304689646,
   unpack 36 1 10209627812,
   unpack 31 1 1873038507,
   unpack 29 1 70873949,
   unpack 28 1 225376840,
   unpack 24 1 2848024,
   unpack 25 1 6898705,
   unpack 25 1 923073,
   unpack 25 1 28668830,
   unpack 24 1 138792,
   unpack 25 1 25367176,
   unpack 25 1 7348694,
   unpack 25 1 25493246,
   unpack 24 1 253297,
   unpack 24 1 16597476,
   unpack 24 1 209602,
   unpack 24 1 16405780,
   unpack 24 1 799082,
   unpack 24 1 13677920,
   unpack 25 1 6626544,
   unpack 25 1 26364869,
   unpack 53 1 1681660666870521,
   unpack 45 1 28897524258131,
   unpack 44 1 3698146959432,
   unpack 40 1 882364049705,
   unpack 37 1 7875525069,
   unpack 31 1 1797850452,
   unpack 31 1 531536294,
   unpack 29 1 462102758,
   unpack 27 1 6171890,
   unpack 26 1 13806969,
   unpack 27 1 32320670,
   unpack 27 1 103700732,
   unpack 26 1 5899908,
   unpack 26 1 60928098,
   unpack 26 1 3449565,
   unpack 26 1 62677291,
   unpack 26 1 5222086,
   unpack 26 1 62582679,
   unpack 26 1 4936545,
   unpack 26 1 61774630,
   unpack 26 1 3227067,
   unpack 26 1 64187703,
   unpack 26 1 16515399,
   unpack 27 1 121072839,
   unpack 24 1 1170980,
   unpack 54 1 1037925051154860,
   unpack 46 1 56086156974714,
   unpack 45 1 4475590754043,
   unpack 41 1 1817845789399,
   unpack 39 1 85671748560,
   unpack 34 1 14317446526,
   unpack 33 1 1361688852,
   unpack 30 1 909435452,
   unpack 29 1 1673152,
   unpack 28 1 203252524,
   unpack 29 1 94345097,
   unpack 29 1 459176838,
   unpack 29 1 94479151,
   unpack 29 1 434358906,
   unpack 29 1 93901304,
   unpack 29 1 444644089,
   unpack 29 1 97385002,
   unpack 29 1 439420381,
   unpack 29 1 94664071,
   unpack 29 1 442781051,
   unpack 29 1 93516654,
   unpack 29 1 426954205,
   unpack 29 1 118932411,
   unpack 29 1 442730298,
   unpack 31 1 457136920,
   unpack 31 1 1950200729,
   unpack 57 1 31353918027695111,
   unpack 50 1 1101633762181338,
   unpack 46 1 455243529433,
   unpack 44 1 15280799802368,
   unpack 41 1 400763326503,
   unpack 38 1 244034422928,
   unpack 35 1 7402887088,
   unpack 32 1 3478603082,
   unpack 31 1 185730338,
   unpack 28 1 236427281,
   unpack 31 1 515164188,
   unpack 30 1 1037511228,
   unpack 30 1 26240592,
   unpack 30 1 1005395050,
   unpack 30 1 51862562,
   unpack 30 1 1030127069,
   unpack 30 1 34847019,
   unpack 30 1 1017262615,
   unpack 30 1 66817387,
   unpack 30 1 1032311245,
   unpack 31 1 520934693,
   unpack 31 1 1659807285,
   unpack 29 1 23656573,
   unpack 30 1 186785151,
   unpack 33 1 6989013684,
   unpack 34 1 2896874251,
   unpack 35 1 32700725791,
   unpack 61 1 502153558511881237,
   unpack 55 1 28030342240478641,
   unpack 47 1 9008633237413,
   unpack 48 1 238350096997528,
   unpack 45 1 7374296164080,
   unpack 43 1 6988860610430,
   unpack 40 1 42553832962,
   unpack 39 1 435447931152,
   unpack 38 1 873000095,
   unpack 38 1 232820540941,
   unpack 37 1 9630728681,
   unpack 37 1 103158712378,
   unpack 36 1 11709881908,
   unpack 36 1 53115399755,
   unpack 35 1 208524690,
   unpack 35 1 33256795387,
   unpack 35 1 1478945963,
   unpack 35 1 32509405872,
   unpack 35 1 4154832626,
   unpack 35 1 28548794409,
   unpack 35 1 3695725023,
   unpack 36 1 56168243004,
   unpack 36 1 4682840127,
   unpack 36 1 65330136314,
   unpack 37 1 32604129558,
   unpack 37 1 109373699055,
   unpack 39 1 90407467157,
   unpack 41 1 80170189454]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 31 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 31 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 31 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 31 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 31 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 31 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 31 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 31 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 31 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 31 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 31 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 31 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 31 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 31 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 31 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 31 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 31 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 31 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 31 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 31 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 31 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 31 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 31 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 31 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 31 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 31 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 31 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 31 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 31 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 31 := by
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
  · exact line28

end FermionOffset.Pt28s31

namespace FermionOffset.Pt28s32

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 95 1 29807040628566084398385987584

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 88 1 10867852876033849291795928,
   unpack 83 1 678611863900957152040573,
   unpack 78 1 265155982876129083422104,
   unpack 80 1 153396486024768748347410,
   unpack 74 1 16757462637310011392148,
   unpack 67 1 72264001400602751,
   unpack 77 1 30054258525326092165308,
   unpack 71 1 1892407871507395421639,
   unpack 64 1 15911255530686023535,
   unpack 63 1 7717204535813867573,
   unpack 75 1 5280747485810383922234,
   unpack 66 1 16706737949334733548,
   unpack 64 1 3277196625936982688,
   unpack 60 1 97912525866531808,
   unpack 58 1 62150011933121072,
   unpack 70 1 33156560504330625281,
   unpack 61 1 2087029445549473069,
   unpack 55 1 30162578644613766,
   unpack 57 1 136204759008452651,
   unpack 54 1 4107252895391731,
   unpack 51 1 2203728651955157,
   unpack 70 1 271431997121281713269,
   unpack 63 1 461320813489381841,
   unpack 59 1 74265506398402068,
   unpack 55 1 4726185244132359,
   unpack 52 1 602414965736303,
   unpack 48 1 37433091340640,
   unpack 45 1 6293680614158,
   unpack 64 1 3925467871271394767,
   unpack 59 1 483103562516474853,
   unpack 54 1 14387004315100577,
   unpack 48 1 281062796574816,
   unpack 48 1 39449128203452,
   unpack 44 1 1556410549479,
   unpack 42 1 371141805679,
   unpack 38 1 7452469282,
   unpack 63 1 1874107796528578100,
   unpack 56 1 10135711751341494,
   unpack 51 1 118888700784086,
   unpack 45 1 27328338297478,
   unpack 46 1 12867024042192,
   unpack 42 1 3344926730258,
   unpack 41 1 501035598766,
   unpack 36 1 11753923278,
   unpack 36 1 13808653304,
   unpack 59 1 109201299943868782,
   unpack 55 1 28008679730707860,
   unpack 50 1 90779263060721,
   unpack 47 1 122776346451323,
   unpack 44 1 879359156694,
   unpack 42 1 3879135318003,
   unpack 40 1 178941096173,
   unpack 36 1 59856989062,
   unpack 34 1 704224450,
   unpack 32 1 4132258426,
   unpack 59 1 41740013383205165,
   unpack 54 1 16800798099856256,
   unpack 49 1 18748919365428,
   unpack 47 1 127788138208963,
   unpack 43 1 995609822766,
   unpack 41 1 2152857164364,
   unpack 39 1 104986099941,
   unpack 33 1 7114271582,
   unpack 34 1 811346700,
   unpack 30 1 182486071,
   unpack 30 1 58772369,
   unpack 60 1 285862444741817077,
   unpack 54 1 13907045060639987,
   unpack 49 1 38580877073492,
   unpack 47 1 107433055199742,
   unpack 40 1 891770987819,
   unpack 41 1 2001730892626,
   unpack 35 1 29492261693,
   unpack 35 1 30294830794,
   unpack 31 1 463341419,
   unpack 31 1 1667740096,
   unpack 28 1 234701368,
   unpack 29 1 405301909,
   unpack 59 1 139681381764028641,
   unpack 53 1 8340588548180501,
   unpack 49 1 128211334516767,
   unpack 46 1 53675037371267,
   unpack 40 1 210306272231,
   unpack 40 1 1051792972935,
   unpack 35 1 8457627519,
   unpack 33 1 6771795355,
   unpack 32 1 214040640,
   unpack 30 1 216794075,
   unpack 29 1 125108833,
   unpack 20 1 955414,
   unpack 26 1 9048143,
   unpack 58 1 57974878169051229,
   unpack 52 1 4430366632678554,
   unpack 48 1 42144409502040,
   unpack 45 1 28904744798522,
   unpack 41 1 290454789877,
   unpack 40 1 868472580112,
   unpack 33 1 1765050375,
   unpack 34 1 14224434119,
   unpack 27 1 130070804,
   unpack 29 1 487877706,
   unpack 27 1 119482126,
   unpack 27 1 101456006,
   unpack 24 1 15966385,
   unpack 24 1 15036628,
   unpack 58 1 68504144725665067,
   unpack 52 1 3434258702617167,
   unpack 48 1 64123061351105,
   unpack 44 1 16000956440495,
   unpack 41 1 199384574542,
   unpack 39 1 436154092295,
   unpack 35 1 4352196616,
   unpack 31 1 2025382951,
   unpack 31 1 297515080,
   unpack 29 1 131807046,
   unpack 27 1 15537152,
   unpack 25 1 4980891,
   unpack 24 1 3155410,
   unpack 24 1 3745877,
   unpack 23 1 514899,
   unpack 57 1 28399692251133850,
   unpack 51 1 1981055656308902,
   unpack 47 1 18128588761695,
   unpack 44 1 13772870089778,
   unpack 40 1 53704602817,
   unpack 38 1 257678731676,
   unpack 31 1 530627186,
   unpack 33 1 6459657122,
   unpack 28 1 222202686,
   unpack 28 1 232410626,
   unpack 26 1 66674927,
   unpack 25 1 31085179,
   unpack 24 1 16593675,
   unpack 23 1 7866128,
   unpack 22 1 3170616,
   unpack 21 1 1892987,
   unpack 56 1 13997414813972145,
   unpack 50 1 1085701657279384,
   unpack 47 1 31720026157695,
   unpack 43 1 6889048656208,
   unpack 40 1 190594410977,
   unpack 37 1 126515831921,
   unpack 31 1 276640706,
   unpack 31 1 1771798367,
   unpack 29 1 46458732,
   unpack 27 1 11176164,
   unpack 26 1 12120790,
   unpack 25 1 6367028,
   unpack 23 1 1714237,
   unpack 22 1 945818,
   unpack 22 1 468444,
   unpack 17 1 130868,
   unpack 17 1 2112,
   unpack 55 1 3031565472946263,
   unpack 49 1 515726615991995,
   unpack 46 1 8290570354833,
   unpack 42 1 3422710428282,
   unpack 39 1 39980630461,
   unpack 37 1 104342955089,
   unpack 32 1 3563908775,
   unpack 31 1 2022667292,
   unpack 27 1 113642236,
   unpack 26 1 63415969,
   unpack 26 1 51425508,
   unpack 24 1 13459967,
   unpack 22 1 3358596,
   unpack 21 1 1815604,
   unpack 16 1 57764,
   unpack 17 1 117040,
   unpack 18 1 57316,
   unpack 17 1 10053,
   unpack 55 1 3490202673792297,
   unpack 48 1 260667384541277,
   unpack 45 1 2864370371277,
   unpack 40 1 1027228578660,
   unpack 39 1 102699056928,
   unpack 35 1 32787593662,
   unpack 29 1 48360935,
   unpack 30 1 960054857,
   unpack 29 1 130481757,
   unpack 25 1 1732167,
   unpack 25 1 7004694,
   unpack 24 1 1436389,
   unpack 22 1 201460,
   unpack 21 1 488564,
   unpack 22 1 712002,
   unpack 19 1 111770,
   unpack 21 1 404230,
   unpack 18 1 12824,
   unpack 19 1 51466,
   unpack 55 1 8926601581383099,
   unpack 49 1 427602552354535,
   unpack 42 1 959033086483,
   unpack 40 1 970879168139,
   unpack 37 1 9456768341,
   unpack 35 1 27199483838,
   unpack 28 1 262664219,
   unpack 30 1 828788888,
   unpack 27 1 25014893,
   unpack 24 1 924097,
   unpack 22 1 710920,
   unpack 25 1 26404107,
   unpack 24 1 3512175,
   unpack 23 1 8318628,
   unpack 23 1 412917,
   unpack 23 1 7868565,
   unpack 23 1 1684943,
   unpack 23 1 6576730,
   unpack 21 1 147945,
   unpack 23 1 6318873,
   unpack 54 1 4247005799334096,
   unpack 49 1 464213015858745,
   unpack 43 1 6616018767150,
   unpack 37 1 131712522039,
   unpack 37 1 19255551584,
   unpack 33 1 934950019,
   unpack 31 1 23386249,
   unpack 27 1 29221994,
   unpack 27 1 32098833,
   unpack 26 1 51263103,
   unpack 26 1 10927956,
   unpack 25 1 33497085,
   unpack 25 1 2751373,
   unpack 25 1 29285360,
   unpack 25 1 7109991,
   unpack 25 1 25203055,
   unpack 24 1 2261802,
   unpack 24 1 13796654,
   unpack 23 1 1495032,
   unpack 23 1 7279110,
   unpack 20 1 48066,
   unpack 53 1 1054813935660344,
   unpack 49 1 498271149950473,
   unpack 44 1 3146205643735,
   unpack 37 1 122732130235,
   unpack 37 1 9345713525,
   unpack 30 1 959426789,
   unpack 31 1 31529382,
   unpack 30 1 855508865,
   unpack 28 1 214733015,
   unpack 25 1 30761108,
   unpack 27 1 27918168,
   unpack 26 1 62554740,
   unpack 26 1 13553442,
   unpack 26 1 52174230,
   unpack 26 1 14871771,
   unpack 25 1 32312769,
   unpack 25 1 3624878,
   unpack 25 1 29001062,
   unpack 25 1 6688539,
   unpack 25 1 26171409,
   unpack 25 1 7563470,
   unpack 23 1 7940414,
   unpack 53 1 1079225136758514,
   unpack 50 1 846161246156897,
   unpack 46 1 14601391295217,
   unpack 41 1 1819434330065,
   unpack 35 1 31773683586,
   unpack 28 1 44181697,
   unpack 32 1 562485917,
   unpack 30 1 962676177,
   unpack 27 1 109737725,
   unpack 22 1 3529146,
   unpack 27 1 11195296,
   unpack 27 1 119437008,
   unpack 27 1 30750462,
   unpack 27 1 106089315,
   unpack 27 1 26752046,
   unpack 27 1 103793105,
   unpack 27 1 30701327,
   unpack 27 1 103072338,
   unpack 26 1 1497042,
   unpack 27 1 103141567,
   unpack 26 1 1100119,
   unpack 26 1 54309681,
   unpack 27 1 16358652,
   unpack 53 1 314855130601521,
   unpack 50 1 888776682617208,
   unpack 46 1 4832810773833,
   unpack 42 1 4012678234071,
   unpack 35 1 32805437579,
   unpack 35 1 7581843725,
   unpack 32 1 752470702,
   unpack 32 1 3416974217,
   unpack 22 1 3891323,
   unpack 27 1 8392587,
   unpack 28 1 1461938,
   unpack 28 1 238798302,
   unpack 28 1 62700223,
   unpack 28 1 221130423,
   unpack 28 1 49688707,
   unpack 28 1 210456649,
   unpack 28 1 52490155,
   unpack 28 1 211148562,
   unpack 28 1 64845122,
   unpack 28 1 215363301,
   unpack 28 1 61167732,
   unpack 27 1 120606710,
   unpack 28 1 53386758,
   unpack 28 1 221236296,
   unpack 54 1 496164826227028,
   unpack 50 1 908560436727633,
   unpack 46 1 2208505577786,
   unpack 43 1 6803999671145,
   unpack 38 1 37566953680,
   unpack 34 1 14973066714,
   unpack 33 1 586882704,
   unpack 33 1 6996768320,
   unpack 29 1 18284401,
   unpack 29 1 73039695,
   unpack 29 1 72426679,
   unpack 29 1 485818750,
   unpack 29 1 110195303,
   unpack 29 1 441501616,
   unpack 29 1 101421382,
   unpack 29 1 430885497,
   unpack 29 1 88490887,
   unpack 29 1 436235350,
   unpack 29 1 111554392,
   unpack 29 1 434588098,
   unpack 29 1 79143782,
   unpack 29 1 462883742,
   unpack 27 1 6247331,
   unpack 28 1 218427655,
   unpack 31 1 533148597,
   unpack 56 1 5756586437383718,
   unpack 51 1 1817698010089688,
   unpack 47 1 8639748271654,
   unpack 44 1 13379018190443,
   unpack 40 1 30949304427,
   unpack 39 1 417525545754,
   unpack 37 1 27233101347,
   unpack 35 1 28506095006,
   unpack 32 1 1010186005,
   unpack 30 1 253653256,
   unpack 30 1 141710796,
   unpack 31 1 2050370570,
   unpack 31 1 175775010,
   unpack 31 1 1818980201,
   unpack 31 1 320132511,
   unpack 31 1 1859324922,
   unpack 31 1 261159748,
   unpack 31 1 1889508663,
   unpack 31 1 349423500,
   unpack 31 1 1832066691,
   unpack 31 1 204306430,
   unpack 31 1 1969760105,
   unpack 31 1 476061332,
   unpack 28 1 31177639,
   unpack 32 1 873105919,
   unpack 35 1 30546083368,
   unpack 59 1 55283711226018576,
   unpack 53 1 7977315790130590,
   unpack 50 1 200231364889791,
   unpack 46 1 57647768052479,
   unpack 43 1 1216087346942,
   unpack 41 1 2073228943168,
   unpack 40 1 138316931590,
   unpack 38 1 236420902526,
   unpack 35 1 380913879,
   unpack 27 1 5057018,
   unpack 34 1 13360180738,
   unpack 31 1 304826060,
   unpack 32 1 668020905,
   unpack 31 1 1970852807,
   unpack 28 1 23449971,
   unpack 27 1 4743784,
   unpack 30 1 195646284,
   unpack 31 1 1926462399,
   unpack 30 1 90277844,
   unpack 30 1 203984994,
   unpack 31 1 1622298398,
   unpack 33 1 7022055327,
   unpack 33 1 517757533,
   unpack 33 1 816201409,
   unpack 36 1 64843657615,
   unpack 38 1 56858822881,
   unpack 35 1 4403936012,
   unpack 63 1 1266149681507353918,
   unpack 56 1 62224743709302101,
   unpack 53 1 616494468303830,
   unpack 49 1 424864028158273,
   unpack 48 1 67644406443974,
   unpack 45 1 30679411942236,
   unpack 43 1 526554802251,
   unpack 41 1 1759746345386,
   unpack 39 1 129187021560,
   unpack 38 1 267359153447,
   unpack 39 1 129221496345,
   unpack 38 1 260039671574,
   unpack 38 1 49371999573,
   unpack 38 1 220148954991,
   unpack 38 1 45653416745,
   unpack 38 1 238650670068,
   unpack 38 1 35148840479,
   unpack 38 1 236247561513,
   unpack 38 1 40541826353,
   unpack 38 1 227758033451,
   unpack 37 1 2977689504,
   unpack 37 1 113037963351,
   unpack 38 1 22964553335,
   unpack 38 1 64107183356,
   unpack 41 1 1682467736899,
   unpack 41 1 235326383395,
   unpack 42 1 4123723499608,
   unpack 45 1 8188423599206]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 32 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 32 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 32 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 32 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 32 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 32 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 32 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 32 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 32 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 32 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 32 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 32 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 32 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 32 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 32 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 32 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 32 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 32 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 32 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 32 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 32 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 32 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 32 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 32 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 32 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 32 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 32 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 32 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 32 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 32 := by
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
  · exact line28

end FermionOffset.Pt28s32

namespace FermionOffset.Pt28s33

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 91 1 2237940039285380274899124224

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 85 1 5768137022626923140271170,
   unpack 80 1 197104688566264252545669,
   unpack 75 1 29006032791841249838062,
   unpack 77 1 19958885919915116169321,
   unpack 70 1 961567531816297570335,
   unpack 65 1 5854340485846653606,
   unpack 73 1 28486380755768196503,
   unpack 68 1 244194312875773734197,
   unpack 60 1 990519907733808860,
   unpack 59 1 478288312832758153,
   unpack 72 1 1073100287221552125304,
   unpack 62 1 597270051296640609,
   unpack 61 1 499995283462736007,
   unpack 57 1 28835815646807026,
   unpack 54 1 987290057579079,
   unpack 67 1 8711955207793139991,
   unpack 60 1 250129550465907407,
   unpack 55 1 5134695973438722,
   unpack 53 1 7142265689956743,
   unpack 50 1 164435342650683,
   unpack 47 1 121272288913877,
   unpack 66 1 11805539297953923216,
   unpack 60 1 276143073032278111,
   unpack 56 1 17850510606264946,
   unpack 51 1 276833324877991,
   unpack 49 1 121164807979998,
   unpack 44 1 3058741791748,
   unpack 37 1 2415142690,
   unpack 60 1 41673621850184902,
   unpack 56 1 56615829863703003,
   unpack 50 1 1115961516765663,
   unpack 42 1 3464281235171,
   unpack 44 1 385649351587,
   unpack 41 1 129742565333,
   unpack 39 1 128092088519,
   unpack 34 1 1402169640,
   unpack 60 1 221367672074564204,
   unpack 51 1 1754386320927130,
   unpack 47 1 123125909032610,
   unpack 43 1 6899772493672,
   unpack 42 1 637285867712,
   unpack 39 1 112349271821,
   unpack 37 1 7111269505,
   unpack 35 1 8586651932,
   unpack 33 1 1590075163,
   unpack 56 1 10516655096677096,
   unpack 51 1 1916103311345261,
   unpack 46 1 8428319110510,
   unpack 43 1 7539960919061,
   unpack 39 1 69909581917,
   unpack 38 1 244005559937,
   unpack 35 1 2140100471,
   unpack 31 1 1696029001,
   unpack 31 1 446478568,
   unpack 29 1 481753840,
   unpack 57 1 33467633808904321,
   unpack 51 1 1918204763304774,
   unpack 44 1 1118483214062,
   unpack 43 1 8599545858664,
   unpack 35 1 391102852,
   unpack 38 1 250319148976,
   unpack 35 1 6386635168,
   unpack 30 1 833879132,
   unpack 31 1 405458954,
   unpack 27 1 26312124,
   unpack 27 1 25537416,
   unpack 56 1 16980717476453463,
   unpack 50 1 1018436081773518,
   unpack 46 1 12826823677217,
   unpack 42 1 4182241012047,
   unpack 38 1 54258337369,
   unpack 38 1 222636017774,
   unpack 31 1 419974249,
   unpack 32 1 3298960979,
   unpack 28 1 31314276,
   unpack 26 1 63923752,
   unpack 23 1 7034948,
   unpack 24 1 15221022,
   unpack 55 1 8230178826983060,
   unpack 50 1 926289881308895,
   unpack 45 1 803612648902,
   unpack 41 1 1781613541307,
   unpack 38 1 4781451309,
   unpack 37 1 109882883131,
   unpack 32 1 839047943,
   unpack 29 1 525404406,
   unpack 29 1 110948546,
   unpack 26 1 15181069,
   unpack 24 1 1953257,
   unpack 21 1 341268,
   unpack 22 1 883124,
   unpack 54 1 1944795905371707,
   unpack 49 1 508324662527451,
   unpack 44 1 1520866609337,
   unpack 41 1 1709736418351,
   unpack 38 1 39267053525,
   unpack 36 1 60213568770,
   unpack 28 1 226977651,
   unpack 30 1 938360734,
   unpack 24 1 724335,
   unpack 24 1 16282764,
   unpack 23 1 6522277,
   unpack 21 1 2044242,
   unpack 19 1 76076,
   unpack 19 1 476430,
   unpack 54 1 3734993570431097,
   unpack 48 1 234329455744426,
   unpack 44 1 3915062024373,
   unpack 40 1 1049369127865,
   unpack 38 1 51013824835,
   unpack 35 1 31199239762,
   unpack 31 1 340632154,
   unpack 28 1 212858210,
   unpack 27 1 21054216,
   unpack 24 1 871380,
   unpack 22 1 533288,
   unpack 20 1 178173,
   unpack 20 1 125365,
   unpack 19 1 10187,
   unpack 19 1 35214,
   unpack 53 1 1479808698008685,
   unpack 47 1 109090679864134,
   unpack 43 1 393830731401,
   unpack 40 1 910669360511,
   unpack 37 1 11817711450,
   unpack 35 1 27182613441,
   unpack 23 1 1875059,
   unpack 29 1 437996487,
   unpack 22 1 3455946,
   unpack 23 1 7981987,
   unpack 22 1 4056640,
   unpack 21 1 1881604,
   unpack 19 1 451127,
   unpack 19 1 427728,
   unpack 17 1 18350,
   unpack 17 1 115408,
   unpack 52 1 329734830848340,
   unpack 46 1 56193677558530,
   unpack 43 1 1344454097876,
   unpack 39 1 460692481076,
   unpack 37 1 26509341071,
   unpack 33 1 8588354120,
   unpack 29 1 103376865,
   unpack 27 1 113211357,
   unpack 26 1 14919793,
   unpack 23 1 231474,
   unpack 21 1 362962,
   unpack 15 1 6292,
   unpack 18 1 43924,
   unpack 17 1 15401,
   unpack 18 1 40869,
   unpack 15 1 28705,
   unpack 16 1 14931,
   unpack 52 1 983078387553544,
   unpack 45 1 30220685437072,
   unpack 42 1 349313972908,
   unpack 38 1 255124040003,
   unpack 36 1 10101605637,
   unpack 33 1 6743064338,
   unpack 28 1 221591877,
   unpack 28 1 212015024,
   unpack 21 1 2081234,
   unpack 22 1 3730543,
   unpack 21 1 1761570,
   unpack 20 1 840887,
   unpack 18 1 211362,
   unpack 17 1 110613,
   unpack 16 1 6366,
   unpack 14 1 12718,
   unpack 13 1 1167,
   unpack 13 1 6742,
   unpack 51 1 193446620576460,
   unpack 44 1 16803816720126,
   unpack 41 1 4830067875,
   unpack 38 1 218585784257,
   unpack 36 1 16117482237,
   unpack 31 1 1715482976,
   unpack 28 1 55978271,
   unpack 25 1 31694224,
   unpack 24 1 316608,
   unpack 22 1 161379,
   unpack 21 1 322821,
   unpack 18 1 262102,
   unpack 16 1 10812,
   unpack 16 1 53690,
   unpack 18 1 28527,
   unpack 16 1 55753,
   unpack 17 1 1862,
   unpack 13 1 1379,
   unpack 17 1 22587,
   unpack 51 1 481566489220797,
   unpack 45 1 26705659449982,
   unpack 40 1 33221409706,
   unpack 38 1 218673178161,
   unpack 35 1 7220673291,
   unpack 31 1 1634596469,
   unpack 25 1 30934282,
   unpack 26 1 52149924,
   unpack 20 1 864953,
   unpack 19 1 416835,
   unpack 21 1 243804,
   unpack 21 1 1709801,
   unpack 20 1 106496,
   unpack 20 1 887879,
   unpack 20 1 246811,
   unpack 19 1 522539,
   unpack 19 1 55608,
   unpack 19 1 406567,
   unpack 18 1 25162,
   unpack 18 1 234635,
   unpack 50 1 69508709439549,
   unpack 45 1 27516531724712,
   unpack 39 1 44110685146,
   unpack 37 1 135902516745,
   unpack 34 1 2071047241,
   unpack 28 1 243044772,
   unpack 25 1 6060796,
   unpack 24 1 16777093,
   unpack 22 1 964091,
   unpack 21 1 1833965,
   unpack 23 1 1932403,
   unpack 22 1 3324917,
   unpack 21 1 143340,
   unpack 21 1 1842560,
   unpack 21 1 396439,
   unpack 20 1 1042798,
   unpack 20 1 122381,
   unpack 20 1 864216,
   unpack 20 1 249236,
   unpack 19 1 512494,
   unpack 19 1 83867,
   unpack 50 1 220249306041388,
   unpack 44 1 16832614077008,
   unpack 40 1 198246896160,
   unpack 37 1 130678525839,
   unpack 34 1 4105992234,
   unpack 30 1 268015663,
   unpack 21 1 1860162,
   unpack 26 1 59616601,
   unpack 20 1 220438,
   unpack 21 1 2089865,
   unpack 23 1 1757217,
   unpack 22 1 4089672,
   unpack 22 1 750435,
   unpack 22 1 3382985,
   unpack 22 1 903719,
   unpack 21 1 2033300,
   unpack 21 1 157708,
   unpack 21 1 1862117,
   unpack 21 1 327280,
   unpack 21 1 1707287,
   unpack 21 1 455554,
   unpack 21 1 1806702,
   unpack 50 1 215264900135286,
   unpack 45 1 27419820495937,
   unpack 41 1 277654675928,
   unpack 38 1 217796890927,
   unpack 33 1 534920252,
   unpack 30 1 145866123,
   unpack 27 1 17723300,
   unpack 27 1 103143688,
   unpack 22 1 3656887,
   unpack 21 1 1644264,
   unpack 23 1 390359,
   unpack 23 1 6911705,
   unpack 23 1 2065697,
   unpack 23 1 6330136,
   unpack 22 1 51024,
   unpack 22 1 3931794,
   unpack 22 1 401063,
   unpack 22 1 3696672,
   unpack 22 1 602508,
   unpack 22 1 3456899,
   unpack 22 1 945634,
   unpack 22 1 3220083,
   unpack 22 1 592594,
   unpack 51 1 377324468224394,
   unpack 46 1 55017844087443,
   unpack 42 1 697811303755,
   unpack 38 1 251629691971,
   unpack 33 1 1336062810,
   unpack 30 1 230016118,
   unpack 28 1 24448036,
   unpack 27 1 102518708,
   unpack 24 1 2017113,
   unpack 20 1 879378,
   unpack 23 1 787387,
   unpack 23 1 7851246,
   unpack 23 1 1324245,
   unpack 23 1 6722239,
   unpack 23 1 1642896,
   unpack 23 1 6531851,
   unpack 22 1 51105,
   unpack 22 1 4133161,
   unpack 22 1 234488,
   unpack 22 1 3640325,
   unpack 22 1 472186,
   unpack 22 1 3774140,
   unpack 19 1 87119,
   unpack 22 1 3464485,
   unpack 52 1 247214477794384,
   unpack 46 1 66471332454833,
   unpack 43 1 2070789467550,
   unpack 39 1 462577244293,
   unpack 35 1 8447742826,
   unpack 31 1 1668533301,
   unpack 23 1 345765,
   unpack 28 1 263938451,
   unpack 26 1 11983430,
   unpack 23 1 1127054,
   unpack 24 1 1939450,
   unpack 24 1 15098244,
   unpack 24 1 3175871,
   unpack 24 1 12973780,
   unpack 24 1 3693810,
   unpack 23 1 8153797,
   unpack 23 1 711716,
   unpack 23 1 7691697,
   unpack 23 1 1348249,
   unpack 22 1 4131798,
   unpack 23 1 1212443,
   unpack 23 1 6476672,
   unpack 17 1 100449,
   unpack 23 1 7847902,
   unpack 25 1 7994869,
   unpack 54 1 3178522656653420,
   unpack 48 1 232639440678475,
   unpack 44 1 1483064847534,
   unpack 41 1 1663011934482,
   unpack 37 1 29970857619,
   unpack 33 1 7919995052,
   unpack 33 1 1945042499,
   unpack 32 1 3286055625,
   unpack 28 1 4636546,
   unpack 23 1 783173,
   unpack 25 1 6716575,
   unpack 25 1 29972240,
   unpack 26 1 9650709,
   unpack 26 1 57536040,
   unpack 26 1 14819133,
   unpack 25 1 30520572,
   unpack 25 1 2001210,
   unpack 26 1 50872125,
   unpack 25 1 1801581,
   unpack 25 1 26363615,
   unpack 24 1 3387210,
   unpack 23 1 6307810,
   unpack 26 1 9350398,
   unpack 28 1 208026893,
   unpack 28 1 35657123,
   unpack 27 1 129806370,
   unpack 57 1 12610722766990056,
   unpack 51 1 1876723668426329,
   unpack 47 1 24189301748900,
   unpack 43 1 7836995165101,
   unpack 39 1 28337376563,
   unpack 38 1 210440603844,
   unpack 36 1 6921788650,
   unpack 34 1 15880981863,
   unpack 31 1 467832055,
   unpack 29 1 530398583,
   unpack 25 1 25221865,
   unpack 28 1 12690169,
   unpack 25 1 28933249,
   unpack 25 1 32470729,
   unpack 26 1 10826085,
   unpack 23 1 88651,
   unpack 25 1 30609271,
   unpack 21 1 2022021,
   unpack 25 1 4185542,
   unpack 24 1 2851161,
   unpack 26 1 51270821,
   unpack 27 1 105255628,
   unpack 29 1 103617960,
   unpack 25 1 27364217,
   unpack 29 1 474050914,
   unpack 31 1 263872573,
   unpack 33 1 1350389378,
   unpack 60 1 16637153077208368,
   unpack 54 1 13747705720111519,
   unpack 50 1 247261534942873,
   unpack 46 1 58522198825052,
   unpack 43 1 850780346395,
   unpack 41 1 2086039514125,
   unpack 39 1 84880326175,
   unpack 37 1 103636666863,
   unpack 33 1 1114474846,
   unpack 33 1 6626418978,
   unpack 34 1 4006536683,
   unpack 34 1 14537257072,
   unpack 34 1 2859690791,
   unpack 34 1 13642543375,
   unpack 34 1 3733750655,
   unpack 34 1 13850356242,
   unpack 34 1 3117381500,
   unpack 34 1 13833568082,
   unpack 34 1 3688159954,
   unpack 34 1 13737147889,
   unpack 34 1 2812128036,
   unpack 34 1 14763917387,
   unpack 33 1 840054914,
   unpack 28 1 221868770,
   unpack 35 1 31789623993,
   unpack 35 1 7226797233,
   unpack 36 1 55244279357,
   unpack 39 1 36956282686]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 33 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 33 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 33 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 33 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 33 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 33 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 33 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 33 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 33 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 33 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 33 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 33 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 33 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 33 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 33 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 33 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 33 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 33 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 33 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 33 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 33 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 33 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 33 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 33 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 33 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 33 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 33 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 33 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 33 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 33 := by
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
  · exact line28

end FermionOffset.Pt28s33

namespace FermionOffset.Pt28s34

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 95 1 29807040628566084398385987584

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 88 1 24836530344571356626741296,
   unpack 83 1 847110924195485156776457,
   unpack 78 1 229838877356710966926967,
   unpack 81 1 562735201606406438847859,
   unpack 73 1 7717406617473904788258,
   unpack 69 1 32237930841708677686,
   unpack 77 1 29445080653035295139819,
   unpack 71 1 2202606459576488786641,
   unpack 55 1 3293506364690275,
   unpack 62 1 4015970246951719948,
   unpack 75 1 5589245073467052469750,
   unpack 67 1 13195567292217795250,
   unpack 64 1 2065262114786387566,
   unpack 60 1 167048460404751186,
   unpack 58 1 65074246299280300,
   unpack 70 1 252606675933125036411,
   unpack 65 1 27680889092377182120,
   unpack 56 1 16169858820663836,
   unpack 55 1 32568578871660817,
   unpack 54 1 4391522677319076,
   unpack 50 1 924067994364530,
   unpack 69 1 46773831114976557782,
   unpack 63 1 1217706689004393120,
   unpack 59 1 114456546684038942,
   unpack 54 1 735181578990967,
   unpack 52 1 1032382867282247,
   unpack 47 1 12100182250854,
   unpack 43 1 710397328770,
   unpack 64 1 3355949620851474066,
   unpack 59 1 501059905408918815,
   unpack 54 1 14012057646489980,
   unpack 45 1 2208078569187,
   unpack 48 1 58887379582838,
   unpack 44 1 168961089298,
   unpack 42 1 831507240407,
   unpack 36 1 65731100851,
   unpack 63 1 1681476604404646397,
   unpack 54 1 13537398885316480,
   unpack 50 1 1010612895903321,
   unpack 47 1 119010543545807,
   unpack 44 1 1019831006893,
   unpack 41 1 508043410887,
   unpack 40 1 52001304332,
   unpack 37 1 19603768817,
   unpack 36 1 2087832641,
   unpack 61 1 443102497879613897,
   unpack 54 1 17257675055494936,
   unpack 48 1 9704164103892,
   unpack 47 1 131337996246928,
   unpack 44 1 13441641875447,
   unpack 42 1 4023572061750,
   unpack 37 1 11640657752,
   unpack 36 1 60622440407,
   unpack 33 1 156856217,
   unpack 33 1 7857553257,
   unpack 59 1 1631229237333674,
   unpack 54 1 17508620470139709,
   unpack 49 1 136387919496373,
   unpack 46 1 58950413134298,
   unpack 40 1 72566353721,
   unpack 41 1 2146297361100,
   unpack 38 1 24283291201,
   unpack 32 1 3232447682,
   unpack 34 1 2303903481,
   unpack 28 1 33449700,
   unpack 30 1 63693594,
   unpack 58 1 16562076406034256,
   unpack 53 1 8132342441380321,
   unpack 48 1 800464320636,
   unpack 45 1 28716724796025,
   unpack 41 1 118363235213,
   unpack 41 1 1720221083504,
   unpack 36 1 5148902293,
   unpack 34 1 15741573813,
   unpack 31 1 16641946,
   unpack 30 1 992196824,
   unpack 25 1 6949216,
   unpack 27 1 101332306,
   unpack 58 1 52563371593130910,
   unpack 53 1 6874599144864247,
   unpack 48 1 49255389588254,
   unpack 44 1 13761110277340,
   unpack 42 1 950402958416,
   unpack 39 1 521096028339,
   unpack 36 1 10919671315,
   unpack 31 1 1693931041,
   unpack 32 1 1009007386,
   unpack 27 1 31880095,
   unpack 27 1 6106489,
   unpack 26 1 7083424,
   unpack 26 1 16685867,
   unpack 57 1 29478502614814515,
   unpack 52 1 3763359647161744,
   unpack 47 1 20171349927246,
   unpack 44 1 14296117309804,
   unpack 41 1 116508440719,
   unpack 39 1 465137990042,
   unpack 34 1 1178946341,
   unpack 33 1 6544365258,
   unpack 29 1 92700713,
   unpack 28 1 227387827,
   unpack 26 1 66730652,
   unpack 24 1 15758089,
   unpack 22 1 3586614,
   unpack 24 1 13072567,
   unpack 56 1 3947656829179388,
   unpack 51 1 1723997282248975,
   unpack 47 1 34083034878483,
   unpack 43 1 8292972264832,
   unpack 41 1 279974769198,
   unpack 38 1 239129898568,
   unpack 35 1 8059733360,
   unpack 31 1 1727189392,
   unpack 30 1 243254423,
   unpack 26 1 14369627,
   unpack 19 1 33092,
   unpack 23 1 714579,
   unpack 24 1 3967142,
   unpack 20 1 896680,
   unpack 22 1 806735,
   unpack 56 1 13581391762124698,
   unpack 49 1 525278914689082,
   unpack 46 1 14720988533709,
   unpack 43 1 7794523694884,
   unpack 40 1 45407919936,
   unpack 38 1 212670458131,
   unpack 34 1 4206957659,
   unpack 32 1 3271141778,
   unpack 25 1 3142462,
   unpack 27 1 101422025,
   unpack 25 1 33313811,
   unpack 24 1 15375499,
   unpack 22 1 3199134,
   unpack 23 1 6528455,
   unpack 15 1 1257,
   unpack 21 1 1848195,
   unpack 55 1 1156379576746143,
   unpack 49 1 430241695006817,
   unpack 45 1 3218645336652,
   unpack 43 1 6602037439338,
   unpack 40 1 190342064807,
   unpack 36 1 59151442748,
   unpack 34 1 3998461813,
   unpack 29 1 429266659,
   unpack 28 1 280689,
   unpack 25 1 1706265,
   unpack 24 1 3532735,
   unpack 22 1 3278187,
   unpack 22 1 554421,
   unpack 20 1 887543,
   unpack 21 1 273685,
   unpack 17 1 123817,
   unpack 20 1 21817,
   unpack 55 1 8047159421134309,
   unpack 48 1 227057028456373,
   unpack 45 1 5463610085337,
   unpack 42 1 3887765386743,
   unpack 39 1 49401712628,
   unpack 35 1 33140989093,
   unpack 32 1 421663405,
   unpack 30 1 884967791,
   unpack 23 1 7536572,
   unpack 25 1 32587090,
   unpack 22 1 4070742,
   unpack 24 1 14001443,
   unpack 21 1 1679065,
   unpack 22 1 3803914,
   unpack 19 1 22702,
   unpack 21 1 1824648,
   unpack 17 1 31447,
   unpack 20 1 962144,
   unpack 54 1 1300156850199671,
   unpack 46 1 53515962187869,
   unpack 45 1 7184698565403,
   unpack 41 1 2086385272825,
   unpack 39 1 110092221398,
   unpack 33 1 8199392663,
   unpack 32 1 420419341,
   unpack 27 1 15622851,
   unpack 27 1 16342475,
   unpack 25 1 7203825,
   unpack 25 1 7192421,
   unpack 23 1 7024305,
   unpack 22 1 444849,
   unpack 21 1 1905314,
   unpack 22 1 884390,
   unpack 20 1 1022414,
   unpack 21 1 371231,
   unpack 19 1 462533,
   unpack 20 1 200244,
   unpack 53 1 167884844143456,
   unpack 44 1 13216205515816,
   unpack 44 1 3084707066357,
   unpack 41 1 1750693453044,
   unpack 38 1 65496412271,
   unpack 34 1 15245611746,
   unpack 30 1 233576839,
   unpack 28 1 253785416,
   unpack 25 1 27168786,
   unpack 25 1 25504021,
   unpack 24 1 361203,
   unpack 24 1 13519660,
   unpack 22 1 335947,
   unpack 23 1 6338486,
   unpack 22 1 749911,
   unpack 22 1 3257539,
   unpack 21 1 408105,
   unpack 21 1 1764958,
   unpack 20 1 38533,
   unpack 19 1 499975,
   unpack 54 1 3788811664080776,
   unpack 46 1 65238321968714,
   unpack 43 1 1869948587862,
   unpack 40 1 1012346023244,
   unpack 37 1 31196826965,
   unpack 34 1 13379228303,
   unpack 31 1 311362930,
   unpack 27 1 132342116,
   unpack 24 1 1458281,
   unpack 22 1 4193982,
   unpack 26 1 15245470,
   unpack 25 1 26027019,
   unpack 24 1 3467162,
   unpack 23 1 7924949,
   unpack 23 1 1214625,
   unpack 22 1 4045608,
   unpack 22 1 812956,
   unpack 21 1 1818308,
   unpack 21 1 261276,
   unpack 21 1 2023393,
   unpack 20 1 57216,
   unpack 54 1 4320836187138147,
   unpack 47 1 131665369082763,
   unpack 43 1 2074995924355,
   unpack 40 1 1060047653444,
   unpack 36 1 11703938629,
   unpack 34 1 16087115950,
   unpack 32 1 855230694,
   unpack 28 1 257191110,
   unpack 24 1 1306857,
   unpack 25 1 30783419,
   unpack 26 1 519272,
   unpack 26 1 54536874,
   unpack 25 1 3189030,
   unpack 25 1 26729865,
   unpack 24 1 1209135,
   unpack 24 1 13447026,
   unpack 23 1 1235941,
   unpack 22 1 3949529,
   unpack 22 1 1002167,
   unpack 21 1 2007724,
   unpack 21 1 10932,
   unpack 23 1 6702503,
   unpack 54 1 3078534963682839,
   unpack 48 1 240089543473889,
   unpack 44 1 2875018909615,
   unpack 40 1 1088810749203,
   unpack 36 1 2286398176,
   unpack 35 1 26946918188,
   unpack 32 1 383744953,
   unpack 28 1 252110727,
   unpack 26 1 7742687,
   unpack 26 1 51873229,
   unpack 27 1 28782687,
   unpack 26 1 59929371,
   unpack 26 1 15308797,
   unpack 25 1 30115808,
   unpack 25 1 7092169,
   unpack 24 1 14737543,
   unpack 23 1 163841,
   unpack 22 1 3633336,
   unpack 19 1 15416,
   unpack 19 1 71707,
   unpack 22 1 3489317,
   unpack 23 1 1824400,
   unpack 23 1 863343,
   unpack 54 1 832102041792351,
   unpack 49 1 512189043589064,
   unpack 45 1 5091658265926,
   unpack 41 1 1831648586807,
   unpack 37 1 11296257237,
   unpack 35 1 31700369019,
   unpack 32 1 281133047,
   unpack 30 1 869356026,
   unpack 27 1 8343021,
   unpack 24 1 3647747,
   unpack 26 1 5991285,
   unpack 25 1 29997090,
   unpack 25 1 7073866,
   unpack 25 1 25502205,
   unpack 24 1 4145653,
   unpack 23 1 6387715,
   unpack 20 1 89585,
   unpack 22 1 709487,
   unpack 23 1 7179852,
   unpack 24 1 3647196,
   unpack 23 1 7987995,
   unpack 24 1 1033375,
   unpack 26 1 52236874,
   unpack 23 1 1516379,
   unpack 56 1 14168334912729905,
   unpack 50 1 1120868009312475,
   unpack 46 1 7875565895828,
   unpack 42 1 4095264721964,
   unpack 39 1 105388863146,
   unpack 36 1 66495544253,
   unpack 34 1 2510912245,
   unpack 33 1 6491806435,
   unpack 29 1 95528341,
   unpack 24 1 1064678,
   unpack 27 1 16980510,
   unpack 23 1 8292240,
   unpack 24 1 1693402,
   unpack 25 1 31550776,
   unpack 25 1 5927556,
   unpack 24 1 14659979,
   unpack 23 1 359347,
   unpack 22 1 3242611,
   unpack 21 1 2063028,
   unpack 22 1 504890,
   unpack 21 1 1790688,
   unpack 23 1 8124194,
   unpack 24 1 12612344,
   unpack 27 1 16270479,
   unpack 28 1 244788000,
   unpack 57 1 23260105721533741,
   unpack 52 1 3892526702596549,
   unpack 48 1 35425215665522,
   unpack 44 1 15456455595586,
   unpack 41 1 260417288555,
   unpack 39 1 469202430415,
   unpack 37 1 10850605057,
   unpack 35 1 30300405458,
   unpack 32 1 1028200990,
   unpack 28 1 245409098,
   unpack 25 1 29198468,
   unpack 28 1 55240498,
   unpack 27 1 27350130,
   unpack 28 1 214157564,
   unpack 27 1 11414595,
   unpack 26 1 61441302,
   unpack 26 1 12125871,
   unpack 27 1 125729009,
   unpack 27 1 13406478,
   unpack 24 1 16622728,
   unpack 25 1 30547112,
   unpack 28 1 204206945,
   unpack 29 1 60144922,
   unpack 28 1 241208726,
   unpack 30 1 862652058,
   unpack 31 1 450981527,
   unpack 60 1 229436284684939552,
   unpack 55 1 28332677132926188,
   unpack 51 1 359502059419994,
   unpack 47 1 111140962148334,
   unpack 44 1 3143936523510,
   unpack 42 1 3809528461439,
   unpack 40 1 140444987939,
   unpack 37 1 118916535204,
   unpack 33 1 1152912284,
   unpack 31 1 2140269551,
   unpack 29 1 29042628,
   unpack 31 1 430881341,
   unpack 30 1 864434586,
   unpack 28 1 247502852,
   unpack 29 1 34541166,
   unpack 27 1 130047323,
   unpack 29 1 524767274,
   unpack 25 1 5449296,
   unpack 29 1 97447544,
   unpack 29 1 472887632,
   unpack 29 1 494383226,
   unpack 30 1 145101751,
   unpack 28 1 239323534,
   unpack 31 1 1875734132,
   unpack 26 1 61448320,
   unpack 28 1 37832135,
   unpack 37 1 15255965380,
   unpack 64 1 4392940899990646998,
   unpack 58 1 222500961691416155,
   unpack 54 1 3396469082292692,
   unpack 50 1 882873255967520,
   unpack 47 1 22927470256192,
   unpack 45 1 28102350631402,
   unpack 42 1 175475195317,
   unpack 39 1 470689163164,
   unpack 36 1 16112766911,
   unpack 35 1 28730745126,
   unpack 36 1 7665241563,
   unpack 37 1 105601164827,
   unpack 36 1 3289223710,
   unpack 36 1 59769040376,
   unpack 36 1 6357156239,
   unpack 36 1 63253794812,
   unpack 36 1 4687647527,
   unpack 36 1 61871384623,
   unpack 36 1 5009712963,
   unpack 36 1 64382394933,
   unpack 36 1 8003907656,
   unpack 36 1 57128031567,
   unpack 36 1 10060808900,
   unpack 36 1 62949329328,
   unpack 37 1 26310865879,
   unpack 38 1 220328764301,
   unpack 39 1 455464578857,
   unpack 41 1 1725636982119]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 34 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 34 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 34 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 34 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 34 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 34 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 34 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 34 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 34 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 34 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 34 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 34 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 34 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 34 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 34 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 34 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 34 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 34 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 34 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 34 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 34 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 34 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 34 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 34 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 34 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 34 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 34 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 34 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 34 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 34 := by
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
  · exact line28

end FermionOffset.Pt28s34

namespace FermionOffset.Pt28s35

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 95 1 29807040628566084398385987584

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 88 1 33474896162092655437100387,
   unpack 83 1 708541072890546309874044,
   unpack 77 1 143759389287548192415988,
   unpack 81 1 472821205672011732268131,
   unpack 72 1 3618347424915196980112,
   unpack 70 1 224661621859069286931,
   unpack 77 1 30901355784933698138666,
   unpack 71 1 2209773471267281913129,
   unpack 61 1 52016723162859287,
   unpack 62 1 3959762870855165225,
   unpack 75 1 5855671589000491296901,
   unpack 67 1 883292726659106528,
   unpack 64 1 1082322413056257921,
   unpack 60 1 174223810188711426,
   unpack 57 1 3940931089267260,
   unpack 70 1 285519178687890239696,
   unpack 65 1 31234331014804523944,
   unpack 58 1 33184150606166373,
   unpack 52 1 4365560573161293,
   unpack 54 1 3721085576954480,
   unpack 48 1 252873402134004,
   unpack 69 1 69802112636960891926,
   unpack 63 1 2164803444962781515,
   unpack 58 1 18070256506222679,
   unpack 54 1 1989693502953965,
   unpack 51 1 203163638236800,
   unpack 47 1 13171095965689,
   unpack 44 1 3347041314736,
   unpack 64 1 3586581337189441871,
   unpack 58 1 278679731870862327,
   unpack 53 1 8604172104047006,
   unpack 48 1 258025904285621,
   unpack 46 1 639558788190,
   unpack 42 1 562116963407,
   unpack 40 1 7261743788,
   unpack 38 1 270769272284,
   unpack 63 1 2192088627788850834,
   unpack 55 1 29207839317123484,
   unpack 49 1 489485916245088,
   unpack 45 1 27429367324451,
   unpack 44 1 1470088358643,
   unpack 39 1 135328626222,
   unpack 40 1 179723904495,
   unpack 33 1 5954705,
   unpack 36 1 9002258864,
   unpack 61 1 418679849872497689,
   unpack 55 1 30792542073731279,
   unpack 48 1 37165841939251,
   unpack 47 1 109595792973034,
   unpack 42 1 4000205270275,
   unpack 42 1 3974929799446,
   unpack 38 1 64215294344,
   unpack 37 1 106578770044,
   unpack 33 1 1653554245,
   unpack 33 1 6556453803,
   unpack 59 1 96073433874436666,
   unpack 54 1 15043921918211578,
   unpack 49 1 123177178402432,
   unpack 44 1 17443616451797,
   unpack 43 1 1927582501181,
   unpack 41 1 1885486567701,
   unpack 38 1 15663022302,
   unpack 34 1 16028851902,
   unpack 33 1 702050074,
   unpack 27 1 118509137,
   unpack 30 1 241129123,
   unpack 58 1 67671699389493717,
   unpack 53 1 6865090521730654,
   unpack 47 1 12104084855990,
   unpack 44 1 15480559959744,
   unpack 41 1 37969796642,
   unpack 40 1 901466140468,
   unpack 37 1 29892926169,
   unpack 34 1 14716708146,
   unpack 31 1 501317763,
   unpack 30 1 868435345,
   unpack 22 1 3181843,
   unpack 26 1 54480788,
   unpack 57 1 7666644174473093,
   unpack 52 1 3838940422673176,
   unpack 47 1 19104017362077,
   unpack 44 1 13406806584943,
   unpack 42 1 1091379100157,
   unpack 39 1 424195431686,
   unpack 36 1 10907053506,
   unpack 32 1 3594737043,
   unpack 31 1 449967742,
   unpack 19 1 397568,
   unpack 27 1 17319544,
   unpack 25 1 509601,
   unpack 25 1 5705046,
   unpack 56 1 1170754440796887,
   unpack 51 1 2121524499937507,
   unpack 46 1 1564875992044,
   unpack 44 1 14436142198221,
   unpack 41 1 202170295402,
   unpack 39 1 428537941821,
   unpack 35 1 5954050446,
   unpack 33 1 6470061520,
   unpack 28 1 56291772,
   unpack 28 1 214347965,
   unpack 25 1 32008295,
   unpack 24 1 16478449,
   unpack 22 1 4170685,
   unpack 23 1 8239400,
   unpack 56 1 6551916525193626,
   unpack 50 1 901505554218435,
   unpack 46 1 10233709688805,
   unpack 43 1 7346488949268,
   unpack 41 1 443027842439,
   unpack 38 1 211233807702,
   unpack 35 1 7738603881,
   unpack 31 1 1777928498,
   unpack 29 1 87771366,
   unpack 25 1 8039651,
   unpack 25 1 3643807,
   unpack 23 1 1492746,
   unpack 23 1 1138009,
   unpack 20 1 1042429,
   unpack 22 1 804382,
   unpack 55 1 4632104633325449,
   unpack 49 1 423446616597558,
   unpack 45 1 3458654360379,
   unpack 43 1 7227876896116,
   unpack 40 1 161634785279,
   unpack 37 1 128042018451,
   unpack 34 1 3083983343,
   unpack 31 1 2031231877,
   unpack 25 1 26183445,
   unpack 26 1 65757885,
   unpack 24 1 14044504,
   unpack 24 1 14396465,
   unpack 20 1 801975,
   unpack 22 1 3946779,
   unpack 18 1 12659,
   unpack 21 1 1720494,
   unpack 55 1 7683667882861852,
   unpack 48 1 232984191207333,
   unpack 45 1 4282086718931,
   unpack 42 1 4263268326042,
   unpack 40 1 229070879398,
   unpack 36 1 60915344783,
   unpack 34 1 3604129238,
   unpack 29 1 476974729,
   unpack 27 1 3180992,
   unpack 24 1 2930500,
   unpack 25 1 6912297,
   unpack 21 1 2045763,
   unpack 22 1 248644,
   unpack 21 1 1607439,
   unpack 21 1 191880,
   unpack 18 1 245443,
   unpack 20 1 139858,
   unpack 54 1 2040204329135658,
   unpack 47 1 112019449187938,
   unpack 45 1 6840750185182,
   unpack 42 1 3623055748389,
   unpack 39 1 89298829118,
   unpack 35 1 31534736740,
   unpack 33 1 2118656153,
   unpack 29 1 458153826,
   unpack 23 1 6438886,
   unpack 25 1 31106305,
   unpack 23 1 402441,
   unpack 24 1 13176304,
   unpack 20 1 126140,
   unpack 22 1 3487642,
   unpack 20 1 107627,
   unpack 21 1 1674357,
   unpack 16 1 12010,
   unpack 20 1 808326,
   unpack 54 1 2763881043623041,
   unpack 41 1 1801355997888,
   unpack 44 1 886710562185,
   unpack 41 1 1986082948405,
   unpack 38 1 21387770515,
   unpack 34 1 15826278753,
   unpack 32 1 822019009,
   unpack 25 1 31504639,
   unpack 26 1 7798659,
   unpack 22 1 831330,
   unpack 25 1 5951279,
   unpack 23 1 6481843,
   unpack 22 1 184361,
   unpack 21 1 1810750,
   unpack 21 1 114646,
   unpack 20 1 969223,
   unpack 20 1 147231,
   unpack 19 1 397728,
   unpack 18 1 4265,
   unpack 54 1 4398439166773574,
   unpack 45 1 28407126168543,
   unpack 43 1 381830140439,
   unpack 41 1 1668658918083,
   unpack 37 1 5884709091,
   unpack 34 1 13754536484,
   unpack 30 1 75241130,
   unpack 27 1 118822891,
   unpack 19 1 416402,
   unpack 25 1 26160464,
   unpack 24 1 2447582,
   unpack 24 1 13101696,
   unpack 21 1 20249,
   unpack 22 1 3395494,
   unpack 21 1 265216,
   unpack 21 1 1644608,
   unpack 19 1 112636,
   unpack 20 1 895754,
   unpack 19 1 17411,
   unpack 18 1 220234,
   unpack 54 1 4353134245370767,
   unpack 46 1 66762962856608,
   unpack 42 1 718378422002,
   unpack 40 1 1037427552922,
   unpack 36 1 8461739329,
   unpack 34 1 16889109655,
   unpack 30 1 37129673,
   unpack 27 1 126378577,
   unpack 24 1 2332879,
   unpack 23 1 6435376,
   unpack 25 1 3133283,
   unpack 24 1 14137133,
   unpack 23 1 1163125,
   unpack 22 1 3669446,
   unpack 22 1 778031,
   unpack 21 1 1626663,
   unpack 19 1 9126,
   unpack 17 1 18520,
   unpack 18 1 15456,
   unpack 20 1 930589,
   unpack 20 1 245183,
   unpack 53 1 872650931969532,
   unpack 47 1 113422058452250,
   unpack 42 1 811128217216,
   unpack 40 1 882033281672,
   unpack 35 1 7688214797,
   unpack 35 1 26297410028,
   unpack 31 1 215537657,
   unpack 29 1 412422312,
   unpack 25 1 5986360,
   unpack 25 1 27498572,
   unpack 26 1 12948277,
   unpack 25 1 29971419,
   unpack 24 1 1425600,
   unpack 24 1 12764822,
   unpack 23 1 1472151,
   unpack 22 1 3416424,
   unpack 20 1 109429,
   unpack 18 1 55025,
   unpack 20 1 832560,
   unpack 19 1 4587,
   unpack 20 1 137684,
   unpack 22 1 3224069,
   unpack 54 1 4289276776858359,
   unpack 48 1 227255449000868,
   unpack 43 1 435978622439,
   unpack 40 1 888861201539,
   unpack 37 1 8145519328,
   unpack 35 1 30833065072,
   unpack 33 1 1863726025,
   unpack 29 1 441206265,
   unpack 25 1 31665005,
   unpack 24 1 13603242,
   unpack 26 1 7060647,
   unpack 26 1 51455799,
   unpack 25 1 7978582,
   unpack 24 1 14117783,
   unpack 23 1 683954,
   unpack 22 1 3683201,
   unpack 17 1 4426,
   unpack 21 1 91443,
   unpack 22 1 3475610,
   unpack 22 1 342551,
   unpack 22 1 3906815,
   unpack 23 1 1688584,
   unpack 20 1 209879,
   unpack 55 1 8449073560303297,
   unpack 49 1 503787677314706,
   unpack 45 1 6276645840459,
   unpack 41 1 1938479699492,
   unpack 38 1 1276633327,
   unpack 37 1 106253413177,
   unpack 34 1 3620042415,
   unpack 30 1 881624121,
   unpack 24 1 14130855,
   unpack 24 1 1569492,
   unpack 25 1 5035457,
   unpack 24 1 16320004,
   unpack 24 1 3266072,
   unpack 24 1 13669360,
   unpack 22 1 300207,
   unpack 20 1 990326,
   unpack 18 1 51735,
   unpack 19 1 72691,
   unpack 21 1 1614055,
   unpack 22 1 1027909,
   unpack 21 1 1588302,
   unpack 21 1 333713,
   unpack 24 1 14519842,
   unpack 23 1 7652812,
   unpack 56 1 16179216994496390,
   unpack 50 1 1075586429668835,
   unpack 46 1 4085535473935,
   unpack 43 1 6863783478464,
   unpack 40 1 158385561224,
   unpack 38 1 229540258967,
   unpack 35 1 528255317,
   unpack 32 1 3966841413,
   unpack 29 1 87022915,
   unpack 26 1 65257922,
   unpack 26 1 50929964,
   unpack 26 1 16652445,
   unpack 24 1 3654171,
   unpack 25 1 29022621,
   unpack 24 1 3717255,
   unpack 17 1 12648,
   unpack 22 1 403399,
   unpack 23 1 7815360,
   unpack 23 1 1336292,
   unpack 20 1 816035,
   unpack 23 1 6588349,
   unpack 25 1 30399315,
   unpack 25 1 6475215,
   unpack 26 1 142804,
   unpack 27 1 131351398,
   unpack 58 1 57600417962540649,
   unpack 53 1 6993820833908070,
   unpack 49 1 138200097713625,
   unpack 45 1 29114156272328,
   unpack 42 1 83560609293,
   unpack 40 1 936174475686,
   unpack 38 1 62523744403,
   unpack 34 1 16099490640,
   unpack 30 1 110916716,
   unpack 28 1 267584121,
   unpack 25 1 5851293,
   unpack 28 1 43808939,
   unpack 22 1 3623538,
   unpack 27 1 119189165,
   unpack 26 1 3148270,
   unpack 25 1 25353500,
   unpack 24 1 1648360,
   unpack 26 1 56922669,
   unpack 26 1 3674631,
   unpack 25 1 29334158,
   unpack 25 1 28301622,
   unpack 26 1 55736127,
   unpack 28 1 19974030,
   unpack 25 1 4226322,
   unpack 30 1 845660468,
   unpack 32 1 901544196,
   unpack 61 1 487400996053425432,
   unpack 56 1 55027658833977594,
   unpack 51 1 168871219138081,
   unpack 48 1 213058003287754,
   unpack 44 1 1807355998866,
   unpack 42 1 4114416163592,
   unpack 40 1 229479811274,
   unpack 36 1 54592023997,
   unpack 31 1 89607177,
   unpack 29 1 417912971,
   unpack 30 1 9416177,
   unpack 30 1 215792877,
   unpack 30 1 846357049,
   unpack 28 1 231407397,
   unpack 29 1 87253574,
   unpack 26 1 64287590,
   unpack 29 1 424417127,
   unpack 25 1 7550414,
   unpack 29 1 130025849,
   unpack 28 1 249401388,
   unpack 26 1 51022372,
   unpack 30 1 53326529,
   unpack 30 1 997976110,
   unpack 31 1 1990968013,
   unpack 34 1 4054828736,
   unpack 35 1 31947503187,
   unpack 37 1 13961333770,
   unpack 63 1 316836256553704696,
   unpack 58 1 263792687707280362,
   unpack 54 1 2806041726367810,
   unpack 50 1 949164150087712,
   unpack 47 1 31731353551590,
   unpack 44 1 16632400774593,
   unpack 42 1 843109651484,
   unpack 38 1 230017597642,
   unpack 35 1 6171199989,
   unpack 34 1 13648480336,
   unpack 35 1 450101325,
   unpack 36 1 59196434233,
   unpack 35 1 1572308149,
   unpack 35 1 30847422013,
   unpack 35 1 15374483,
   unpack 35 1 32324654670,
   unpack 35 1 1337190620,
   unpack 35 1 33937638200,
   unpack 35 1 1394829701,
   unpack 35 1 32401655274,
   unpack 35 1 3353087393,
   unpack 35 1 31364235282,
   unpack 35 1 7157679385,
   unpack 34 1 16567899493,
   unpack 34 1 14034953641,
   unpack 38 1 63345550889,
   unpack 40 1 987553313713,
   unpack 41 1 277437486856]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 35 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 35 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 35 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 35 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 35 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 35 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 35 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 35 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 35 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 35 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 35 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 35 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 35 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 35 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 35 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 35 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 35 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 35 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 35 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 35 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 35 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 35 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 35 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 35 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 35 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 35 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 35 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 35 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 35 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 35 := by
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
  · exact line28

end FermionOffset.Pt28s35

namespace FermionOffset.Pt28s36

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 95 1 29807040628566084398385987584

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 88 1 26774836986580807883962957,
   unpack 83 1 538073732098706719423474,
   unpack 77 1 139407830050553247891137,
   unpack 81 1 492304516222183998570527,
   unpack 69 1 576621102049789376677,
   unpack 70 1 160753799268495908910,
   unpack 77 1 35660668088138410333241,
   unpack 71 1 2179951245236492671204,
   unpack 63 1 1221462226174662298,
   unpack 62 1 3617028007108028163,
   unpack 75 1 6500551464957192126968,
   unpack 67 1 12376645727249371420,
   unpack 64 1 346899664001887651,
   unpack 60 1 218963810749567249,
   unpack 57 1 16519893356128241,
   unpack 70 1 270840130178354558814,
   unpack 65 1 31860296921177692675,
   unpack 58 1 260342187560648,
   unpack 55 1 5850781895187544,
   unpack 53 1 434101968865464,
   unpack 46 1 2216901651268,
   unpack 69 1 98311849805977121416,
   unpack 62 1 830732855052197670,
   unpack 58 1 62565293593497873,
   unpack 54 1 3528206866912089,
   unpack 51 1 416204389650876,
   unpack 47 1 19127144925641,
   unpack 44 1 1709434510044,
   unpack 64 1 2712504244340133933,
   unpack 58 1 246336020283246762,
   unpack 53 1 8571414401650169,
   unpack 49 1 547560759636957,
   unpack 43 1 572757729469,
   unpack 43 1 8314940474505,
   unpack 39 1 72489687299,
   unpack 39 1 530249787851,
   unpack 63 1 2272480273040616566,
   unpack 56 1 57271355930692655,
   unpack 51 1 107887763273108,
   unpack 48 1 62171837073514,
   unpack 45 1 6130805565960,
   unpack 41 1 2169270087791,
   unpack 40 1 263562959363,
   unpack 37 1 116943247212,
   unpack 36 1 15829609025,
   unpack 60 1 11881286906018674,
   unpack 55 1 31920701746896135,
   unpack 48 1 18220150489378,
   unpack 45 1 30381190835488,
   unpack 42 1 383169121792,
   unpack 42 1 3596004088643,
   unpack 38 1 40419963222,
   unpack 37 1 106855753236,
   unpack 33 1 1510096460,
   unpack 32 1 3225562656,
   unpack 59 1 54176070119170460,
   unpack 54 1 14986104942219685,
   unpack 48 1 69242749495814,
   unpack 41 1 142790169274,
   unpack 43 1 1578670335064,
   unpack 40 1 1019234649504,
   unpack 38 1 44390282498,
   unpack 35 1 26596179942,
   unpack 32 1 11327763,
   unpack 27 1 115812783,
   unpack 28 1 4340301,
   unpack 58 1 63412667689585808,
   unpack 53 1 7106788803996884,
   unpack 45 1 4112550680388,
   unpack 44 1 13836699055505,
   unpack 42 1 726748355682,
   unpack 40 1 833759583158,
   unpack 37 1 26570035715,
   unpack 34 1 15490123474,
   unpack 29 1 44130465,
   unpack 29 1 519946061,
   unpack 26 1 52746870,
   unpack 26 1 61123327,
   unpack 58 1 66810869284312025,
   unpack 52 1 3391125601904470,
   unpack 46 1 2552529591834,
   unpack 43 1 7623278980441,
   unpack 41 1 55694940103,
   unpack 38 1 231236028498,
   unpack 36 1 10915422119,
   unpack 32 1 4104692440,
   unpack 30 1 47340399,
   unpack 26 1 13887088,
   unpack 27 1 20396007,
   unpack 25 1 7127614,
   unpack 25 1 4398559,
   unpack 56 1 7996935697689339,
   unpack 51 1 1733481297125449,
   unpack 45 1 1348245535656,
   unpack 43 1 8624739377743,
   unpack 41 1 514364420699,
   unpack 38 1 242048227955,
   unpack 35 1 7648022659,
   unpack 33 1 6451175352,
   unpack 24 1 1153753,
   unpack 28 1 201355795,
   unpack 22 1 3349331,
   unpack 24 1 15961694,
   unpack 21 1 299395,
   unpack 23 1 7770693,
   unpack 56 1 14852614419438782,
   unpack 49 1 488019785689878,
   unpack 46 1 16822736476188,
   unpack 43 1 7167643880686,
   unpack 40 1 57998803490,
   unpack 37 1 130852771229,
   unpack 35 1 8440973025,
   unpack 31 1 1610637659,
   unpack 28 1 679806,
   unpack 22 1 892026,
   unpack 25 1 300264,
   unpack 21 1 1627490,
   unpack 23 1 623540,
   unpack 21 1 1905245,
   unpack 22 1 926961,
   unpack 55 1 4305344958027566,
   unpack 48 1 216010129025984,
   unpack 45 1 2898387415056,
   unpack 43 1 7011474063469,
   unpack 40 1 202884428946,
   unpack 37 1 126839999948,
   unpack 34 1 2602407738,
   unpack 31 1 1837982474,
   unpack 26 1 54264023,
   unpack 27 1 101121021,
   unpack 21 1 410905,
   unpack 24 1 14851642,
   unpack 21 1 380345,
   unpack 22 1 4008728,
   unpack 20 1 203124,
   unpack 20 1 968284,
   unpack 55 1 6671628757363940,
   unpack 47 1 108406697259796,
   unpack 45 1 4737135888862,
   unpack 42 1 3693103500028,
   unpack 39 1 42258905496,
   unpack 36 1 58037219411,
   unpack 34 1 4014660048,
   unpack 29 1 409437058,
   unpack 27 1 13612839,
   unpack 23 1 8381697,
   unpack 25 1 5471605,
   unpack 22 1 4049487,
   unpack 23 1 1774061,
   unpack 21 1 1799046,
   unpack 21 1 302485,
   unpack 18 1 204212,
   unpack 19 1 91309,
   unpack 54 1 4332968047928956,
   unpack 47 1 105685466995346,
   unpack 45 1 8762657796270,
   unpack 42 1 3365418540431,
   unpack 38 1 879863961,
   unpack 36 1 51563194902,
   unpack 32 1 261199924,
   unpack 29 1 508752137,
   unpack 24 1 14829947,
   unpack 26 1 51178219,
   unpack 23 1 771785,
   unpack 23 1 7732170,
   unpack 21 1 178944,
   unpack 22 1 3154028,
   unpack 20 1 95115,
   unpack 20 1 909317,
   unpack 17 1 10060,
   unpack 18 1 258471,
   unpack 53 1 617766862321722,
   unpack 46 1 61644428327503,
   unpack 44 1 2422878919420,
   unpack 41 1 1988878070196,
   unpack 38 1 26314457134,
   unpack 35 1 27939483207,
   unpack 32 1 1051047027,
   unpack 24 1 12634065,
   unpack 26 1 12414545,
   unpack 24 1 12645658,
   unpack 24 1 1364556,
   unpack 22 1 3567817,
   unpack 22 1 972430,
   unpack 20 1 984790,
   unpack 20 1 15893,
   unpack 19 1 456962,
   unpack 19 1 84944,
   unpack 18 1 207094,
   unpack 17 1 8182,
   unpack 53 1 1220251789570654,
   unpack 46 1 60671880721957,
   unpack 43 1 878207240204,
   unpack 41 1 1690282341033,
   unpack 37 1 12773618024,
   unpack 34 1 16148131313,
   unpack 29 1 92030238,
   unpack 27 1 110732887,
   unpack 23 1 7720991,
   unpack 25 1 30580764,
   unpack 24 1 4156945,
   unpack 23 1 7225723,
   unpack 21 1 260485,
   unpack 21 1 1675943,
   unpack 19 1 7533,
   unpack 19 1 439449,
   unpack 16 1 53509,
   unpack 18 1 223889,
   unpack 17 1 12794,
   unpack 18 1 199722,
   unpack 53 1 1907565438845218,
   unpack 46 1 64582142411352,
   unpack 42 1 402147650633,
   unpack 39 1 532467843848,
   unpack 36 1 9161635785,
   unpack 33 1 8551815811,
   unpack 30 1 84417099,
   unpack 26 1 64039656,
   unpack 25 1 5470931,
   unpack 25 1 26425014,
   unpack 25 1 8035806,
   unpack 24 1 12631774,
   unpack 22 1 102577,
   unpack 21 1 1920358,
   unpack 20 1 24143,
   unpack 19 1 413237,
   unpack 16 1 52960,
   unpack 18 1 24549,
   unpack 17 1 98787,
   unpack 18 1 236441,
   unpack 18 1 36298,
   unpack 52 1 101805840331969,
   unpack 47 1 112664136488631,
   unpack 42 1 633680843858,
   unpack 39 1 420723446837,
   unpack 35 1 954440458,
   unpack 33 1 7879682919,
   unpack 31 1 422731877,
   unpack 28 1 232199826,
   unpack 25 1 5666611,
   unpack 25 1 28812338,
   unpack 25 1 6874866,
   unpack 24 1 14947546,
   unpack 23 1 987330,
   unpack 22 1 3786608,
   unpack 21 1 161044,
   unpack 20 1 894448,
   unpack 14 1 3211,
   unpack 19 1 72044,
   unpack 20 1 871923,
   unpack 20 1 238112,
   unpack 18 1 205434,
   unpack 19 1 475062,
   unpack 53 1 193617872532964,
   unpack 48 1 220384029888984,
   unpack 43 1 1170113308132,
   unpack 40 1 841815969400,
   unpack 37 1 22656682562,
   unpack 35 1 27306159891,
   unpack 32 1 581072429,
   unpack 29 1 448037480,
   unpack 26 1 53026673,
   unpack 22 1 662515,
   unpack 25 1 7852684,
   unpack 24 1 13782901,
   unpack 23 1 1767671,
   unpack 22 1 3544546,
   unpack 21 1 163463,
   unpack 20 1 948330,
   unpack 19 1 123071,
   unpack 17 1 111086,
   unpack 19 1 441340,
   unpack 20 1 227974,
   unpack 20 1 991445,
   unpack 21 1 35060,
   unpack 20 1 896377,
   unpack 54 1 1975846735788166,
   unpack 49 1 459473997449354,
   unpack 45 1 8609235855556,
   unpack 41 1 1883026694671,
   unpack 39 1 115626794478,
   unpack 36 1 65739762503,
   unpack 33 1 42251163,
   unpack 30 1 964472997,
   unpack 25 1 6250031,
   unpack 24 1 12662677,
   unpack 21 1 1769259,
   unpack 17 1 129141,
   unpack 23 1 661822,
   unpack 24 1 12701516,
   unpack 22 1 385677,
   unpack 21 1 1816383,
   unpack 22 1 774824,
   unpack 22 1 3755742,
   unpack 21 1 121418,
   unpack 21 1 1780560,
   unpack 22 1 541551,
   unpack 22 1 3399673,
   unpack 21 1 2088809,
   unpack 20 1 1012356,
   unpack 56 1 14822236449059963,
   unpack 50 1 1092353715538667,
   unpack 46 1 7729605259679,
   unpack 43 1 7039464280147,
   unpack 40 1 23062273528,
   unpack 38 1 231370174355,
   unpack 35 1 5315609327,
   unpack 31 1 2047360316,
   unpack 29 1 133810807,
   unpack 27 1 120372496,
   unpack 26 1 53053757,
   unpack 25 1 1443581,
   unpack 19 1 50326,
   unpack 25 1 27121620,
   unpack 23 1 144616,
   unpack 22 1 755886,
   unpack 19 1 426794,
   unpack 23 1 7954746,
   unpack 23 1 973750,
   unpack 22 1 658456,
   unpack 22 1 3769889,
   unpack 24 1 14437128,
   unpack 24 1 4019207,
   unpack 21 1 1942153,
   unpack 24 1 950119,
   unpack 58 1 54543114250490727,
   unpack 53 1 7351141161778103,
   unpack 48 1 8262036117133,
   unpack 45 1 29380766952521,
   unpack 42 1 293046485701,
   unpack 40 1 868487907612,
   unpack 36 1 1895959128,
   unpack 32 1 3853716804,
   unpack 28 1 5376744,
   unpack 28 1 213425923,
   unpack 27 1 24052545,
   unpack 26 1 10075137,
   unpack 27 1 102519734,
   unpack 26 1 59369553,
   unpack 26 1 16555051,
   unpack 20 1 951816,
   unpack 25 1 26062225,
   unpack 25 1 26919664,
   unpack 26 1 14817143,
   unpack 24 1 3528316,
   unpack 26 1 51450240,
   unpack 25 1 26142363,
   unpack 27 1 8741139,
   unpack 27 1 110145542,
   unpack 29 1 415706883,
   unpack 31 1 382668247,
   unpack 60 1 46414688434970647,
   unpack 55 1 35389850224619049,
   unpack 51 1 309623791756543,
   unpack 47 1 121903220805574,
   unpack 44 1 1703900109583,
   unpack 42 1 3308586839309,
   unpack 38 1 31334132689,
   unpack 34 1 13645616168,
   unpack 30 1 965920147,
   unpack 29 1 112487282,
   unpack 30 1 74988538,
   unpack 26 1 57793572,
   unpack 29 1 408443520,
   unpack 26 1 54299270,
   unpack 27 1 8128560,
   unpack 28 1 203873953,
   unpack 27 1 101707777,
   unpack 19 1 42410,
   unpack 27 1 32491724,
   unpack 28 1 218552732,
   unpack 27 1 20173064,
   unpack 29 1 132663708,
   unpack 29 1 436918192,
   unpack 27 1 9578947,
   unpack 32 1 692357590,
   unpack 34 1 15692181380,
   unpack 33 1 585550598,
   unpack 63 1 1089642614935095524,
   unpack 58 1 236480436908491708,
   unpack 54 1 4499962302742530,
   unpack 49 1 517906262155018,
   unpack 46 1 7549601137294,
   unpack 44 1 13257153039476,
   unpack 40 1 15899306087,
   unpack 37 1 125659684800,
   unpack 35 1 67911413,
   unpack 35 1 26749081925,
   unpack 35 1 7495408186,
   unpack 35 1 28154882511,
   unpack 35 1 6264823349,
   unpack 34 1 16518908984,
   unpack 34 1 297703616,
   unpack 34 1 17049111656,
   unpack 35 1 7094065587,
   unpack 35 1 25852660018,
   unpack 35 1 8584075951,
   unpack 35 1 26878507895,
   unpack 35 1 8445887772,
   unpack 34 1 14649512762,
   unpack 33 1 41982627,
   unpack 34 1 15756541767,
   unpack 31 1 233913877,
   unpack 37 1 33013867904,
   unpack 39 1 413018884306,
   unpack 39 1 479420152068]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 36 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 36 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 36 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 36 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 36 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 36 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 36 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 36 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 36 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 36 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 36 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 36 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 36 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 36 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 36 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 36 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 36 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 36 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 36 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 36 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 36 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 36 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 36 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 36 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 36 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 36 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 36 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 36 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 36 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 36 := by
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
  · exact line28

end FermionOffset.Pt28s36

namespace FermionOffset.Pt28s37

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 98 1 258456325028528675187087900672

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 92 1 1106444479253414723103856431,
   unpack 87 1 34166253893485725781243125,
   unpack 81 1 1863642138001810473263188,
   unpack 84 1 2593670380733518545276532,
   unpack 73 1 610457655709791024400,
   unpack 73 1 492090464769017836308,
   unpack 80 1 275832781956475397868977,
   unpack 75 1 28340778939665694216602,
   unpack 67 1 6654649054674403588,
   unpack 64 1 16718412349106104267,
   unpack 78 1 32943722459238022112516,
   unpack 70 1 75112597705062716890,
   unpack 68 1 64231919759467551486,
   unpack 63 1 1407581935813202510,
   unpack 60 1 150282660427170682,
   unpack 73 1 1858694407170353315953,
   unpack 68 1 287480161317331477478,
   unpack 62 1 480893183006068759,
   unpack 59 1 104404932053924315,
   unpack 56 1 7176395272263067,
   unpack 51 1 2087760879135256,
   unpack 72 1 611399985063461789232,
   unpack 64 1 406483194303602595,
   unpack 60 1 43888880254423024,
   unpack 57 1 34820184885746051,
   unpack 54 1 2974575087459600,
   unpack 50 1 134148929381554,
   unpack 48 1 49684614053199,
   unpack 68 1 57293114339965149854,
   unpack 61 1 1993036235309935479,
   unpack 57 1 119291469970154806,
   unpack 54 1 14182549509669866,
   unpack 50 1 930758928303282,
   unpack 48 1 253988553875928,
   unpack 43 1 8665352457104,
   unpack 43 1 8232756351533,
   unpack 66 1 17690567250441067512,
   unpack 60 1 908909163651838004,
   unpack 56 1 17857936735516090,
   unpack 52 1 947432050686466,
   unpack 48 1 29023938472054,
   unpack 46 1 55679675653038,
   unpack 42 1 777656323889,
   unpack 41 1 1871609489494,
   unpack 38 1 8445873984,
   unpack 64 1 2532467556822680678,
   unpack 59 1 492632687560967208,
   unpack 52 1 1071160487847752,
   unpack 46 1 71751221352,
   unpack 46 1 11246050877943,
   unpack 45 1 30732242959349,
   unpack 40 1 64709612905,
   unpack 40 1 938991835349,
   unpack 35 1 563545083,
   unpack 34 1 15172271742,
   unpack 63 1 1842616851885008077,
   unpack 58 1 222272147790950642,
   unpack 51 1 334696587849541,
   unpack 48 1 47996120402950,
   unpack 46 1 4577721592911,
   unpack 43 1 8052592920155,
   unpack 41 1 422084748346,
   unpack 38 1 234108682280,
   unpack 35 1 5820457154,
   unpack 30 1 1013744772,
   unpack 31 1 160389200,
   unpack 61 1 205360823264107435,
   unpack 56 1 67356168872118252,
   unpack 47 1 138548281988969,
   unpack 46 1 57425342602603,
   unpack 45 1 5585900509010,
   unpack 42 1 4021075154589,
   unpack 39 1 22509929393,
   unpack 37 1 132259041958,
   unpack 32 1 3704615087,
   unpack 32 1 4137762198,
   unpack 29 1 425108029,
   unpack 29 1 525820988,
   unpack 61 1 370267423926040290,
   unpack 55 1 29466569337566258,
   unpack 49 1 95890784641256,
   unpack 46 1 64825830509153,
   unpack 45 1 7927559078404,
   unpack 41 1 1756074380699,
   unpack 39 1 54644713981,
   unpack 35 1 33578590229,
   unpack 33 1 711430095,
   unpack 29 1 113526459,
   unpack 30 1 101673609,
   unpack 27 1 28973378,
   unpack 28 1 35713732,
   unpack 59 1 14784129448929105,
   unpack 54 1 13609925182124772,
   unpack 48 1 19663369854477,
   unpack 47 1 109875721548224,
   unpack 44 1 4101650892242,
   unpack 41 1 1945060018391,
   unpack 38 1 37510020197,
   unpack 35 1 34194050440,
   unpack 30 1 199865697,
   unpack 30 1 911105048,
   unpack 28 1 4422719,
   unpack 27 1 129665227,
   unpack 26 1 7222521,
   unpack 26 1 56288461,
   unpack 59 1 50102147758035133,
   unpack 50 1 1116316274127429,
   unpack 49 1 68410620810820,
   unpack 46 1 57180620866211,
   unpack 43 1 161648016325,
   unpack 40 1 1074960779763,
   unpack 38 1 43433246140,
   unpack 34 1 13970079941,
   unpack 31 1 42126853,
   unpack 26 1 53179112,
   unpack 29 1 76623444,
   unpack 26 1 62409772,
   unpack 27 1 29289910,
   unpack 25 1 26113307,
   unpack 24 1 364114,
   unpack 58 1 30588746916863337,
   unpack 50 1 865322588454264,
   unpack 49 1 136824974825593,
   unpack 46 1 54338923480849,
   unpack 43 1 1987675129855,
   unpack 40 1 972320550536,
   unpack 37 1 19288688473,
   unpack 34 1 14230534459,
   unpack 29 1 424265194,
   unpack 30 1 817412353,
   unpack 27 1 11918694,
   unpack 27 1 124006266,
   unpack 25 1 3982748,
   unpack 25 1 30320208,
   unpack 23 1 1422785,
   unpack 23 1 6346552,
   unpack 57 1 2136216065127428,
   unpack 50 1 1117922882279870,
   unpack 48 1 29211676451015,
   unpack 45 1 30995760430441,
   unpack 42 1 355430708980,
   unpack 39 1 507755905111,
   unpack 37 1 28649423887,
   unpack 32 1 3302581802,
   unpack 30 1 82727045,
   unpack 27 1 108050950,
   unpack 28 1 17841187,
   unpack 26 1 54048661,
   unpack 26 1 11503583,
   unpack 24 1 13404888,
   unpack 24 1 4172256,
   unpack 21 1 1702225,
   unpack 21 1 193191,
   unpack 57 1 34633294148158394,
   unpack 50 1 1099098213846868,
   unpack 48 1 69757812961629,
   unpack 45 1 27982359539541,
   unpack 42 1 1019743054988,
   unpack 39 1 441363007380,
   unpack 36 1 16275563527,
   unpack 32 1 3621886090,
   unpack 25 1 8016307,
   unpack 29 1 406310410,
   unpack 27 1 23735074,
   unpack 26 1 65350118,
   unpack 24 1 1402630,
   unpack 24 1 15775132,
   unpack 22 1 53657,
   unpack 22 1 4098031,
   unpack 20 1 125503,
   unpack 21 1 1779001,
   unpack 57 1 35036053557616793,
   unpack 50 1 922393131006236,
   unpack 47 1 22734436685084,
   unpack 44 1 15670546737011,
   unpack 41 1 256424040453,
   unpack 38 1 231848337431,
   unpack 35 1 4856211489,
   unpack 29 1 26168383,
   unpack 29 1 25294107,
   unpack 26 1 63893581,
   unpack 28 1 60255990,
   unpack 25 1 27613021,
   unpack 25 1 5754748,
   unpack 21 1 1634410,
   unpack 22 1 20354,
   unpack 18 1 247949,
   unpack 21 1 368933,
   unpack 20 1 232442,
   unpack 20 1 16184,
   unpack 56 1 13751402720796866,
   unpack 50 1 911507670369038,
   unpack 46 1 4386906840197,
   unpack 43 1 8778475872957,
   unpack 40 1 90239064933,
   unpack 37 1 129780481717,
   unpack 33 1 797819907,
   unpack 29 1 508729042,
   unpack 18 1 209918,
   unpack 29 1 402806603,
   unpack 27 1 20874087,
   unpack 26 1 63193247,
   unpack 24 1 1755745,
   unpack 23 1 7600946,
   unpack 21 1 500530,
   unpack 21 1 1630453,
   unpack 21 1 1838616,
   unpack 20 1 909284,
   unpack 18 1 1731,
   unpack 20 1 891387,
   unpack 56 1 15051425638598103,
   unpack 50 1 962603120023122,
   unpack 46 1 13404634260328,
   unpack 42 1 4263052968281,
   unpack 39 1 37445053154,
   unpack 36 1 67092680243,
   unpack 33 1 1379315897,
   unpack 30 1 832335904,
   unpack 29 1 123929768,
   unpack 28 1 227414924,
   unpack 28 1 59602146,
   unpack 27 1 101271705,
   unpack 25 1 1368483,
   unpack 24 1 13452858,
   unpack 23 1 1739195,
   unpack 19 1 422363,
   unpack 20 1 828599,
   unpack 21 1 395586,
   unpack 18 1 246289,
   unpack 21 1 1631440,
   unpack 21 1 243054,
   unpack 56 1 15043447923803051,
   unpack 50 1 1059018609382656,
   unpack 46 1 14047893562279,
   unpack 42 1 3593937428155,
   unpack 39 1 79523694901,
   unpack 36 1 64914192396,
   unpack 33 1 1256027960,
   unpack 31 1 1888083540,
   unpack 27 1 31768461,
   unpack 28 1 206135865,
   unpack 27 1 13254019,
   unpack 26 1 62891763,
   unpack 25 1 6472987,
   unpack 24 1 14032464,
   unpack 23 1 1435267,
   unpack 22 1 3318718,
   unpack 20 1 261611,
   unpack 18 1 52013,
   unpack 19 1 434562,
   unpack 21 1 251296,
   unpack 19 1 488896,
   unpack 23 1 6943178,
   unpack 56 1 2522880355888193,
   unpack 51 1 1968946970717174,
   unpack 46 1 2865203849004,
   unpack 43 1 6636915972770,
   unpack 40 1 184851356306,
   unpack 37 1 126527294129,
   unpack 34 1 1005990117,
   unpack 32 1 3953697467,
   unpack 28 1 206970308,
   unpack 23 1 6609635,
   unpack 27 1 27013041,
   unpack 26 1 56813745,
   unpack 25 1 839856,
   unpack 25 1 27112448,
   unpack 24 1 2416252,
   unpack 23 1 7906007,
   unpack 22 1 177109,
   unpack 22 1 3454549,
   unpack 22 1 3163841,
   unpack 22 1 352838,
   unpack 23 1 7348601,
   unpack 24 1 696604,
   unpack 23 1 8088017,
   unpack 57 1 2717934700347509,
   unpack 52 1 4141297469257693,
   unpack 48 1 62033684454320,
   unpack 44 1 15791269335569,
   unpack 42 1 1092180660491,
   unpack 39 1 457498563527,
   unpack 36 1 10270271894,
   unpack 34 1 13046179257,
   unpack 28 1 897796,
   unpack 23 1 1331574,
   unpack 23 1 1420520,
   unpack 26 1 57045725,
   unpack 27 1 27075908,
   unpack 27 1 108325905,
   unpack 26 1 3878270,
   unpack 26 1 56488884,
   unpack 26 1 8337348,
   unpack 26 1 60498003,
   unpack 26 1 10361533,
   unpack 26 1 54051897,
   unpack 26 1 11593687,
   unpack 26 1 58663716,
   unpack 25 1 1585722,
   unpack 24 1 16698954,
   unpack 59 1 98509271604752959,
   unpack 54 1 14355750030483212,
   unpack 49 1 2797425725817,
   unpack 46 1 60103018325119,
   unpack 43 1 650539056047,
   unpack 40 1 1083815112539,
   unpack 37 1 21117099368,
   unpack 34 1 15067814732,
   unpack 30 1 34535358,
   unpack 30 1 810852304,
   unpack 27 1 116109747,
   unpack 28 1 52661983,
   unpack 19 1 29932,
   unpack 27 1 112265735,
   unpack 26 1 16630386,
   unpack 24 1 2149613,
   unpack 21 1 298725,
   unpack 25 1 31572320,
   unpack 25 1 7691127,
   unpack 22 1 297926,
   unpack 23 1 7369977,
   unpack 25 1 27806213,
   unpack 26 1 8789696,
   unpack 26 1 65255969,
   unpack 25 1 28474479,
   unpack 61 1 147358167713525925,
   unpack 56 1 60782668382942206,
   unpack 52 1 1094513133338765,
   unpack 48 1 224093623141413,
   unpack 45 1 6264354448295,
   unpack 42 1 3875410096904,
   unpack 38 1 41831699545,
   unpack 34 1 15171066978,
   unpack 31 1 298068134,
   unpack 32 1 3384744778,
   unpack 30 1 30496905,
   unpack 29 1 778687,
   unpack 29 1 408027434,
   unpack 29 1 439131961,
   unpack 28 1 17668499,
   unpack 25 1 26784913,
   unpack 25 1 3064895,
   unpack 28 1 205573883,
   unpack 28 1 39145355,
   unpack 26 1 54439543,
   unpack 26 1 62889426,
   unpack 28 1 227335179,
   unpack 29 1 73977796,
   unpack 27 1 126260801,
   unpack 31 1 1753298514,
   unpack 31 1 198282773,
   unpack 64 1 2795777045257322624,
   unpack 58 1 280177627788923560,
   unpack 54 1 3493369383049438,
   unpack 50 1 850357393434195,
   unpack 47 1 31917452497974,
   unpack 44 1 14790597552897,
   unpack 40 1 132377216183,
   unpack 36 1 68697298517,
   unpack 34 1 3073826581,
   unpack 32 1 4228603075,
   unpack 32 1 413932654,
   unpack 29 1 425479284,
   unpack 29 1 445646472,
   unpack 31 1 1623630719,
   unpack 31 1 422213851,
   unpack 30 1 1040705613,
   unpack 30 1 219730400,
   unpack 30 1 902310845,
   unpack 31 1 515664622,
   unpack 30 1 1071562502,
   unpack 31 1 471570615,
   unpack 29 1 412773010,
   unpack 29 1 531857046,
   unpack 28 1 17985677,
   unpack 33 1 518316721,
   unpack 36 1 62880017205,
   unpack 36 1 7695934193,
   unpack 66 1 5839406593306123686,
   unpack 61 1 1830617979188869583,
   unpack 56 1 8521828707509724,
   unpack 52 1 3388011684918988,
   unpack 49 1 109649205059222,
   unpack 46 1 62444241718699,
   unpack 43 1 1030413838280,
   unpack 40 1 1096165747759,
   unpack 38 1 21914624352,
   unpack 37 1 118084187091,
   unpack 38 1 66266620736,
   unpack 38 1 213087537000,
   unpack 37 1 14343883581,
   unpack 37 1 117406087070,
   unpack 37 1 19087981909,
   unpack 37 1 120689693564,
   unpack 37 1 17690164035,
   unpack 37 1 119719177848,
   unpack 37 1 17837245203,
   unpack 37 1 118925500108,
   unpack 37 1 23617620949,
   unpack 37 1 104489029222,
   unpack 37 1 31850499728,
   unpack 37 1 125546959428,
   unpack 38 1 67949783565,
   unpack 39 1 49908378516,
   unpack 42 1 3566239647704,
   unpack 44 1 3999462087228]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 37 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 37 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 37 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 37 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 37 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 37 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 37 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 37 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 37 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 37 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 37 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 37 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 37 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 37 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 37 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 37 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 37 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 37 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 37 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 37 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 37 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 37 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 37 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 37 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 37 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 37 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 37 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 37 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 37 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 37 := by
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
  · exact line28

end FermionOffset.Pt28s37

namespace FermionOffset.Pt28s38

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 98 1 258456325028528675187087900672

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 92 1 930378007837960738811185532,
   unpack 87 1 35361862609443732240219659,
   unpack 81 1 1873157337860282899457913,
   unpack 84 1 3186296423303456167021809,
   unpack 74 1 501743014027972900744,
   unpack 73 1 875919761552240163624,
   unpack 79 1 34412039988995565094309,
   unpack 74 1 18553403281724729195236,
   unpack 68 1 31790449510946343716,
   unpack 63 1 7747227273053805014,
   unpack 78 1 45116381974878066405727,
   unpack 69 1 7419766046829865735,
   unpack 67 1 2544582965421664608,
   unpack 63 1 2113224265824716066,
   unpack 60 1 268315369798019801,
   unpack 73 1 2072942474537368349993,
   unpack 68 1 288685729803752160844,
   unpack 63 1 2017879268515705190,
   unpack 59 1 132433856914507404,
   unpack 56 1 12424547283445435,
   unpack 53 1 7209497541823247,
   unpack 72 1 795410042908390200479,
   unpack 63 1 874477197815932524,
   unpack 60 1 263707912271430036,
   unpack 56 1 12047135423036358,
   unpack 54 1 3566860556648056,
   unpack 50 1 229052594866079,
   unpack 48 1 28333236967063,
   unpack 68 1 9149653924750341482,
   unpack 61 1 2257542618724082946,
   unpack 57 1 133573447405619804,
   unpack 54 1 17178384395937487,
   unpack 51 1 1991356718359253,
   unpack 49 1 484923643050815,
   unpack 45 1 30662039188827,
   unpack 44 1 14058912979049,
   unpack 66 1 17262731353176806656,
   unpack 60 1 997196848618951064,
   unpack 56 1 13631640056569872,
   unpack 52 1 569126182598319,
   unpack 48 1 20760786559969,
   unpack 46 1 60299191164631,
   unpack 39 1 76076729545,
   unpack 41 1 1933111440442,
   unpack 38 1 50922277816,
   unpack 64 1 944278732147342494,
   unpack 59 1 494356001551716796,
   unpack 49 1 103921434246794,
   unpack 45 1 32733750034278,
   unpack 45 1 2947263549432,
   unpack 45 1 30286944195061,
   unpack 38 1 214885050617,
   unpack 40 1 924895458916,
   unpack 33 1 7280080825,
   unpack 35 1 27862477687,
   unpack 63 1 665267720926907806,
   unpack 58 1 228852849059930204,
   unpack 51 1 116960845937180,
   unpack 49 1 106538033921513,
   unpack 46 1 1566005713076,
   unpack 42 1 4318746757657,
   unpack 40 1 74296717414,
   unpack 38 1 230416169785,
   unpack 34 1 2633114580,
   unpack 32 1 3578256815,
   unpack 31 1 284187282,
   unpack 62 1 1063348980323304802,
   unpack 56 1 72043893708855392,
   unpack 50 1 857877742127754,
   unpack 46 1 54004983275267,
   unpack 45 1 6727299736909,
   unpack 42 1 3710776979646,
   unpack 39 1 121171175832,
   unpack 37 1 131767260468,
   unpack 33 1 8181434119,
   unpack 33 1 6614669554,
   unpack 29 1 516491222,
   unpack 30 1 832470665,
   unpack 61 1 401611681287294458,
   unpack 54 1 17599147814649032,
   unpack 48 1 1019051857332,
   unpack 46 1 62394554461609,
   unpack 44 1 547041440824,
   unpack 40 1 948800408703,
   unpack 39 1 68773872973,
   unpack 35 1 27396975878,
   unpack 33 1 205028840,
   unpack 29 1 6046676,
   unpack 30 1 179577011,
   unpack 24 1 2893617,
   unpack 28 1 51059541,
   unpack 59 1 73954723473165259,
   unpack 52 1 4053898472579584,
   unpack 49 1 103537676573104,
   unpack 46 1 62073676735135,
   unpack 43 1 326634008049,
   unpack 41 1 1726083385827,
   unpack 38 1 41362975593,
   unpack 35 1 32547367912,
   unpack 30 1 242777439,
   unpack 30 1 928976027,
   unpack 27 1 4778415,
   unpack 28 1 214807870,
   unpack 26 1 15236577,
   unpack 26 1 54426596,
   unpack 59 1 55829079563754607,
   unpack 49 1 31541345321192,
   unpack 49 1 65717723071041,
   unpack 45 1 34030139794310,
   unpack 43 1 1045893025435,
   unpack 40 1 961586195535,
   unpack 38 1 50129510286,
   unpack 33 1 8102845129,
   unpack 32 1 850909453,
   unpack 27 1 30852112,
   unpack 29 1 119143671,
   unpack 26 1 60512663,
   unpack 26 1 1663663,
   unpack 24 1 13126809,
   unpack 24 1 2140448,
   unpack 58 1 39104266823455618,
   unpack 49 1 485090838357709,
   unpack 48 1 10590144987594,
   unpack 45 1 33253578277161,
   unpack 42 1 123863674132,
   unpack 40 1 902645218487,
   unpack 37 1 22502173926,
   unpack 34 1 13213919888,
   unpack 27 1 12528833,
   unpack 29 1 476483836,
   unpack 26 1 4451747,
   unpack 27 1 111473950,
   unpack 24 1 583167,
   unpack 24 1 15686343,
   unpack 22 1 836256,
   unpack 21 1 2049049,
   unpack 58 1 67989907187708323,
   unpack 50 1 1070425785505221,
   unpack 48 1 47187431267444,
   unpack 45 1 28483725112473,
   unpack 42 1 628856234289,
   unpack 39 1 479333938910,
   unpack 37 1 33080573898,
   unpack 31 1 1707954393,
   unpack 31 1 453206078,
   unpack 26 1 2475376,
   unpack 28 1 51135156,
   unpack 25 1 30890531,
   unpack 25 1 1213398,
   unpack 23 1 6351935,
   unpack 23 1 1707997,
   unpack 18 1 223392,
   unpack 20 1 23338,
   unpack 56 1 10282810242153814,
   unpack 51 1 1703970532185154,
   unpack 47 1 14495896597856,
   unpack 44 1 16862927229288,
   unpack 41 1 100590084026,
   unpack 39 1 420805314922,
   unpack 36 1 17114636001,
   unpack 32 1 3296514099,
   unpack 28 1 5554317,
   unpack 28 1 205836417,
   unpack 26 1 8322738,
   unpack 26 1 58276541,
   unpack 23 1 219725,
   unpack 24 1 12711031,
   unpack 21 1 510728,
   unpack 21 1 1756373,
   unpack 18 1 59142,
   unpack 19 1 462421,
   unpack 56 1 11790391434049306,
   unpack 50 1 1023913982178672,
   unpack 47 1 33559834367029,
   unpack 44 1 13844998123529,
   unpack 41 1 462050792424,
   unpack 38 1 224029957832,
   unpack 35 1 7724994535,
   unpack 27 1 23840307,
   unpack 29 1 7103730,
   unpack 22 1 3341778,
   unpack 27 1 14141829,
   unpack 25 1 25606181,
   unpack 24 1 317916,
   unpack 20 1 901286,
   unpack 21 1 276815,
   unpack 17 1 16086,
   unpack 20 1 166068,
   unpack 19 1 10098,
   unpack 20 1 239444,
   unpack 55 1 703251695884720,
   unpack 50 1 948392446609688,
   unpack 46 1 8509712280334,
   unpack 43 1 7238798168733,
   unpack 40 1 193305857848,
   unpack 37 1 115946872327,
   unpack 33 1 1251081066,
   unpack 28 1 240913961,
   unpack 28 1 12400466,
   unpack 28 1 214235532,
   unpack 27 1 27085155,
   unpack 26 1 54299804,
   unpack 24 1 3312436,
   unpack 22 1 4155613,
   unpack 18 1 233536,
   unpack 20 1 893587,
   unpack 20 1 944821,
   unpack 19 1 468658,
   unpack 15 1 7350,
   unpack 19 1 403007,
   unpack 56 1 16971408124807358,
   unpack 50 1 977289650520026,
   unpack 46 1 13492534730018,
   unpack 42 1 3452060567306,
   unpack 39 1 53552910229,
   unpack 36 1 61152585334,
   unpack 32 1 576706307,
   unpack 30 1 813139306,
   unpack 28 1 5123653,
   unpack 27 1 119201373,
   unpack 27 1 20372390,
   unpack 26 1 52405378,
   unpack 24 1 479776,
   unpack 23 1 6436187,
   unpack 21 1 162891,
   unpack 21 1 1606149,
   unpack 20 1 118204,
   unpack 20 1 1046063,
   unpack 21 1 344216,
   unpack 21 1 2059302,
   unpack 21 1 172108,
   unpack 56 1 13407721458352230,
   unpack 51 1 1705924809832911,
   unpack 46 1 14201776743471,
   unpack 41 1 2053710805199,
   unpack 39 1 74226817832,
   unpack 36 1 54220823263,
   unpack 32 1 687163177,
   unpack 30 1 1029785350,
   unpack 27 1 1438621,
   unpack 26 1 52140201,
   unpack 26 1 10917351,
   unpack 25 1 28001681,
   unpack 23 1 296685,
   unpack 23 1 6757000,
   unpack 21 1 275196,
   unpack 22 1 3240433,
   unpack 20 1 48253,
   unpack 21 1 2018321,
   unpack 21 1 400615,
   unpack 20 1 948281,
   unpack 20 1 260058,
   unpack 22 1 3394062,
   unpack 57 1 31837093749583644,
   unpack 51 1 2049261166546147,
   unpack 46 1 5902199284070,
   unpack 42 1 3761189939774,
   unpack 40 1 224388923931,
   unpack 36 1 57986347358,
   unpack 34 1 4024201221,
   unpack 32 1 3537703853,
   unpack 27 1 24449536,
   unpack 25 1 3927503,
   unpack 25 1 2364006,
   unpack 25 1 26207140,
   unpack 24 1 195086,
   unpack 24 1 14865358,
   unpack 23 1 1101826,
   unpack 23 1 6366912,
   unpack 22 1 455034,
   unpack 22 1 3962769,
   unpack 19 1 32917,
   unpack 20 1 947874,
   unpack 16 1 2156,
   unpack 22 1 198017,
   unpack 21 1 486465,
   unpack 57 1 98627267832264,
   unpack 52 1 4114951171193245,
   unpack 47 1 1257953266840,
   unpack 44 1 13825129768920,
   unpack 41 1 425038725570,
   unpack 37 1 137056026754,
   unpack 35 1 1455597977,
   unpack 33 1 7639771460,
   unpack 28 1 24689333,
   unpack 27 1 32859144,
   unpack 26 1 15886777,
   unpack 26 1 61654262,
   unpack 26 1 4685345,
   unpack 26 1 63279726,
   unpack 26 1 10602574,
   unpack 26 1 53221320,
   unpack 26 1 15169583,
   unpack 26 1 52770441,
   unpack 25 1 1235721,
   unpack 25 1 30510443,
   unpack 25 1 2819245,
   unpack 25 1 30678767,
   unpack 24 1 443281,
   unpack 22 1 3470469,
   unpack 59 1 113210113428468371,
   unpack 54 1 14679254580733026,
   unpack 49 1 26319667010944,
   unpack 45 1 33359719296551,
   unpack 42 1 173203957784,
   unpack 39 1 492816169527,
   unpack 37 1 24775517303,
   unpack 34 1 13711585663,
   unpack 28 1 19556385,
   unpack 29 1 417168759,
   unpack 25 1 1674363,
   unpack 27 1 12609052,
   unpack 25 1 32332434,
   unpack 26 1 66990950,
   unpack 25 1 6557009,
   unpack 24 1 3164596,
   unpack 23 1 7359743,
   unpack 24 1 16012483,
   unpack 24 1 3249418,
   unpack 23 1 1182064,
   unpack 24 1 15891390,
   unpack 23 1 7839111,
   unpack 25 1 1311250,
   unpack 25 1 25417191,
   unpack 27 1 29510014,
   unpack 61 1 346389832642125239,
   unpack 56 1 60163635057921290,
   unpack 51 1 240899006879471,
   unpack 47 1 107711607488385,
   unpack 44 1 3980841056621,
   unpack 41 1 1843352609422,
   unpack 38 1 27732250068,
   unpack 34 1 13630139801,
   unpack 31 1 257517035,
   unpack 31 1 1706864638,
   unpack 29 1 121806913,
   unpack 28 1 20345913,
   unpack 25 1 31360225,
   unpack 28 1 260330810,
   unpack 27 1 3625707,
   unpack 26 1 65977547,
   unpack 27 1 28493662,
   unpack 27 1 132897526,
   unpack 27 1 5391156,
   unpack 27 1 101578647,
   unpack 26 1 5710474,
   unpack 27 1 126745878,
   unpack 28 1 35116347,
   unpack 28 1 253492260,
   unpack 29 1 502937964,
   unpack 32 1 119968465,
   unpack 63 1 286476234618112028,
   unpack 58 1 248222071172891746,
   unpack 53 1 1131665495257379,
   unpack 48 1 236975215690717,
   unpack 45 1 3905068550554,
   unpack 43 1 7289131332882,
   unpack 40 1 143401159454,
   unpack 36 1 61661104424,
   unpack 33 1 122281931,
   unpack 30 1 841193165,
   unpack 31 1 465180079,
   unpack 29 1 506392363,
   unpack 30 1 199265330,
   unpack 30 1 1039975498,
   unpack 30 1 165751879,
   unpack 30 1 916194379,
   unpack 30 1 150273481,
   unpack 30 1 950893397,
   unpack 30 1 158864633,
   unpack 30 1 924224117,
   unpack 30 1 50314077,
   unpack 30 1 855965295,
   unpack 30 1 164743397,
   unpack 30 1 826263353,
   unpack 29 1 535494229,
   unpack 34 1 14978411355,
   unpack 34 1 13543093125,
   unpack 66 1 17831040021443399151,
   unpack 60 1 989535354770218722,
   unpack 55 1 1868938397676633,
   unpack 51 1 1926311036239036,
   unpack 48 1 51749841882685,
   unpack 45 1 32922123850195,
   unpack 43 1 1380692247282,
   unpack 40 1 1084532949284,
   unpack 39 1 134327527542,
   unpack 38 1 217195394254,
   unpack 37 1 1844755032,
   unpack 37 1 114773876653,
   unpack 36 1 1774678513,
   unpack 36 1 63184596338,
   unpack 36 1 5475404422,
   unpack 36 1 64211178888,
   unpack 36 1 4039272857,
   unpack 36 1 64177977552,
   unpack 36 1 5571323212,
   unpack 36 1 60585151333,
   unpack 36 1 12415529510,
   unpack 36 1 53511508768,
   unpack 36 1 11291782501,
   unpack 37 1 109595168670,
   unpack 38 1 53177316378,
   unpack 37 1 125947975813,
   unpack 39 1 486399443141,
   unpack 41 1 122712107653]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 38 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 38 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 38 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 38 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 38 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 38 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 38 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 38 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 38 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 38 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 38 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 38 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 38 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 38 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 38 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 38 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 38 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 38 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 38 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 38 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 38 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 38 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 38 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 38 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 38 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 38 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 38 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 38 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 38 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 38 := by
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
  · exact line28

end FermionOffset.Pt28s38

namespace FermionOffset.Pt28s39

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 101 1 2267650600228229401496703205376

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 95 1 2804633232482542017667551170,
   unpack 90 1 199916587822868218376492183,
   unpack 84 1 16543846927564229808562074,
   unpack 87 1 16353195824716944421930284,
   unpack 78 1 22672582956905670038265,
   unpack 76 1 3135028432410074114600,
   unpack 82 1 749253792508946407886838,
   unpack 78 1 227853970452788305664700,
   unpack 72 1 278911295222067392792,
   unpack 64 1 14806826826534474661,
   unpack 81 1 249712981390864855971040,
   unpack 69 1 1059299210786095809,
   unpack 70 1 15946588254814733533,
   unpack 66 1 17058117329481576651,
   unpack 62 1 459701267113659940,
   unpack 76 1 11030915565046092990171,
   unpack 72 1 3638075395727406846507,
   unpack 66 1 11131051903948303423,
   unpack 62 1 945741915484349209,
   unpack 58 1 44308310361083636,
   unpack 57 1 119351932744436928,
   unpack 75 1 5993178159724398880575,
   unpack 67 1 147281548105978862023,
   unpack 63 1 1654546623856603622,
   unpack 59 1 88867162983606317,
   unpack 57 1 29695533344179070,
   unpack 51 1 2160310914739339,
   unpack 52 1 857648103893053,
   unpack 72 1 193365882358435612528,
   unpack 66 1 60436167741254397772,
   unpack 61 1 1880775779018258437,
   unpack 58 1 253618629784999069,
   unpack 55 1 31818910849679732,
   unpack 53 1 7684549975229197,
   unpack 49 1 540705142133912,
   unpack 47 1 137319710567355,
   unpack 69 1 10612679735100852586,
   unpack 63 1 8752224354180596484,
   unpack 59 1 3099560414426054,
   unpack 56 1 13663848728794090,
   unpack 52 1 797720079004280,
   unpack 49 1 506624257327828,
   unpack 44 1 17290556750800,
   unpack 44 1 16298039062391,
   unpack 39 1 85676734008,
   unpack 68 1 55100253655764129094,
   unpack 62 1 4432046770347747536,
   unpack 55 1 34024733506585303,
   unpack 50 1 973744983634467,
   unpack 47 1 31056849268992,
   unpack 48 1 242361397528608,
   unpack 44 1 16076931931988,
   unpack 43 1 7399391353592,
   unpack 39 1 526683152309,
   unpack 38 1 251728997104,
   unpack 67 1 26419296294177195909,
   unpack 61 1 1900194187368579024,
   unpack 55 1 6013742597918302,
   unpack 52 1 144769896098262,
   unpack 50 1 264130899437269,
   unpack 44 1 14318679505954,
   unpack 43 1 1267912668923,
   unpack 40 1 1085974289854,
   unpack 36 1 1129935154,
   unpack 36 1 51853428604,
   unpack 35 1 8156494219,
   unpack 65 1 4219457892767384429,
   unpack 59 1 568537580278719863,
   unpack 53 1 7784097792192041,
   unpack 50 1 894223670898850,
   unpack 47 1 16400817867217,
   unpack 45 1 29732343567031,
   unpack 41 1 191468148818,
   unpack 41 1 1654889934601,
   unpack 36 1 58471581649,
   unpack 36 1 61220494693,
   unpack 32 1 4019381841,
   unpack 33 1 7193520487,
   unpack 64 1 1419516212370070808,
   unpack 57 1 122513362296225952,
   unpack 52 1 648300604299044,
   unpack 49 1 494605184928535,
   unpack 47 1 9831464486986,
   unpack 43 1 6623996030262,
   unpack 42 1 277664468017,
   unpack 38 1 219256366873,
   unpack 37 1 15435481334,
   unpack 31 1 448320052,
   unpack 33 1 355391559,
   unpack 29 1 116891134,
   unpack 31 1 222518218,
   unpack 62 1 395689630553275796,
   unpack 55 1 32967331758701752,
   unpack 52 1 783928872565854,
   unpack 49 1 521740904273531,
   unpack 46 1 11178217030645,
   unpack 44 1 13618336625475,
   unpack 41 1 305666880534,
   unpack 39 1 417601975471,
   unpack 35 1 7143364079,
   unpack 34 1 15208770884,
   unpack 30 1 156155316,
   unpack 31 1 1810710944,
   unpack 29 1 59343505,
   unpack 29 1 427932032,
   unpack 62 1 312268742935151953,
   unpack 53 1 9004319239636469,
   unpack 52 1 375794876624046,
   unpack 48 1 275069839532648,
   unpack 46 1 13080384515972,
   unpack 43 1 7581044553497,
   unpack 41 1 383433736056,
   unpack 37 1 106665707098,
   unpack 36 1 12479342576,
   unpack 30 1 960925543,
   unpack 32 1 754650268,
   unpack 29 1 514771472,
   unpack 29 1 15000974,
   unpack 26 1 61750528,
   unpack 27 1 23385976,
   unpack 61 1 367265727880941551,
   unpack 54 1 14590925750180677,
   unpack 52 1 1090105141683263,
   unpack 48 1 257805578427672,
   unpack 45 1 1878129356755,
   unpack 43 1 7194087814187,
   unpack 40 1 149338360932,
   unpack 37 1 119988569377,
   unpack 34 1 1605657963,
   unpack 33 1 6692243428,
   unpack 29 1 26078937,
   unpack 30 1 903665172,
   unpack 28 1 56222055,
   unpack 27 1 113713231,
   unpack 24 1 3361672,
   unpack 23 1 6348592,
   unpack 61 1 517620481525317229,
   unpack 54 1 15347354840712120,
   unpack 51 1 271323567632895,
   unpack 48 1 216276039241887,
   unpack 45 1 4404441155619,
   unpack 42 1 4074710906572,
   unpack 40 1 255258935617,
   unpack 36 1 59545899276,
   unpack 35 1 8059944298,
   unpack 29 1 452515663,
   unpack 31 1 474229095,
   unpack 28 1 247069592,
   unpack 28 1 41198348,
   unpack 25 1 27351046,
   unpack 24 1 2280862,
   unpack 22 1 801279,
   unpack 22 1 635787,
   unpack 59 1 58935064984365322,
   unpack 54 1 15988569693397013,
   unpack 50 1 37366461999208,
   unpack 47 1 129464836423131,
   unpack 44 1 21324255236,
   unpack 42 1 3634848229227,
   unpack 39 1 130696473411,
   unpack 36 1 60961124751,
   unpack 33 1 467470476,
   unpack 31 1 1850360738,
   unpack 29 1 77131918,
   unpack 29 1 410311729,
   unpack 26 1 5507682,
   unpack 25 1 26626262,
   unpack 23 1 7370954,
   unpack 24 1 15622038,
   unpack 21 1 502875,
   unpack 23 1 7847452,
   unpack 59 1 121420197194603387,
   unpack 54 1 14616003686428832,
   unpack 50 1 196913996541020,
   unpack 47 1 107114675130118,
   unpack 44 1 2793013080843,
   unpack 41 1 1967168907993,
   unpack 38 1 46362877633,
   unpack 35 1 32118982181,
   unpack 33 1 740353718,
   unpack 30 1 864175511,
   unpack 30 1 236029900,
   unpack 28 1 207615951,
   unpack 27 1 22987086,
   unpack 22 1 3733921,
   unpack 22 1 773543,
   unpack 23 1 6326085,
   unpack 23 1 1864531,
   unpack 21 1 1942404,
   unpack 22 1 111382,
   unpack 58 1 20880658655015533,
   unpack 53 1 8503996421564032,
   unpack 49 1 16984638418084,
   unpack 46 1 57265037239512,
   unpack 43 1 915982382621,
   unpack 40 1 1054661926765,
   unpack 37 1 21312597713,
   unpack 35 1 27753986801,
   unpack 33 1 1499461075,
   unpack 31 1 1740932530,
   unpack 30 1 251214811,
   unpack 29 1 424506482,
   unpack 27 1 23764423,
   unpack 25 1 31649055,
   unpack 21 1 1679041,
   unpack 24 1 15460657,
   unpack 20 1 44367,
   unpack 24 1 14387418,
   unpack 24 1 3392241,
   unpack 23 1 7290697,
   unpack 59 1 115579060181869494,
   unpack 53 1 8093483035339177,
   unpack 49 1 79687766863825,
   unpack 45 1 31351069317405,
   unpack 43 1 2093313755814,
   unpack 39 1 530085116330,
   unpack 36 1 5737852643,
   unpack 34 1 15130733700,
   unpack 32 1 464960410,
   unpack 30 1 1005668038,
   unpack 29 1 30186102,
   unpack 29 1 403491764,
   unpack 27 1 696924,
   unpack 26 1 56387096,
   unpack 25 1 1629929,
   unpack 25 1 28334029,
   unpack 25 1 3039427,
   unpack 25 1 29978624,
   unpack 25 1 3402599,
   unpack 25 1 28772401,
   unpack 24 1 842729,
   unpack 59 1 72260135477800151,
   unpack 54 1 14025171837802830,
   unpack 49 1 78620512170523,
   unpack 45 1 30784613376364,
   unpack 42 1 52606610960,
   unpack 39 1 489168303371,
   unpack 36 1 7036121108,
   unpack 34 1 14098689503,
   unpack 31 1 315827454,
   unpack 28 1 221147220,
   unpack 27 1 11845155,
   unpack 28 1 202467038,
   unpack 26 1 1568831,
   unpack 26 1 57542152,
   unpack 23 1 962059,
   unpack 24 1 16749911,
   unpack 24 1 3253377,
   unpack 24 1 14870093,
   unpack 23 1 1002635,
   unpack 24 1 13076340,
   unpack 24 1 3905037,
   unpack 24 1 15135362,
   unpack 60 1 286061804163530072,
   unpack 54 1 17692930959211108,
   unpack 50 1 249664434289505,
   unpack 46 1 58829773361486,
   unpack 43 1 1808235478743,
   unpack 39 1 542649852747,
   unpack 37 1 27278279058,
   unpack 35 1 26893606675,
   unpack 31 1 233742390,
   unpack 27 1 101206425,
   unpack 25 1 25815443,
   unpack 27 1 118323473,
   unpack 27 1 4893265,
   unpack 27 1 113044746,
   unpack 26 1 11443943,
   unpack 25 1 33488503,
   unpack 25 1 2949969,
   unpack 25 1 31479437,
   unpack 25 1 6748956,
   unpack 24 1 14193685,
   unpack 24 1 3037554,
   unpack 22 1 3657505,
   unpack 25 1 4109361,
   unpack 60 1 88073541549766,
   unpack 56 1 55687963587850794,
   unpack 51 1 426130963350718,
   unpack 47 1 125959683042954,
   unpack 43 1 929221512688,
   unpack 40 1 857985559147,
   unpack 38 1 41920323563,
   unpack 36 1 51749235089,
   unpack 33 1 928007210,
   unpack 30 1 839147949,
   unpack 26 1 4859056,
   unpack 29 1 416749707,
   unpack 29 1 55753928,
   unpack 29 1 498497776,
   unpack 29 1 128029444,
   unpack 28 1 254293901,
   unpack 28 1 26745551,
   unpack 28 1 221671754,
   unpack 27 1 6481340,
   unpack 27 1 117249317,
   unpack 26 1 15439754,
   unpack 25 1 29640351,
   unpack 26 1 54531157,
   unpack 27 1 30390635,
   unpack 62 1 145095185983727175,
   unpack 57 1 128437808801961895,
   unpack 52 1 464866885474350,
   unpack 48 1 245173026106671,
   unpack 44 1 2622203881167,
   unpack 40 1 920869997514,
   unpack 40 1 268488194119,
   unpack 36 1 59450988356,
   unpack 34 1 869702693,
   unpack 30 1 813856527,
   unpack 28 1 23544612,
   unpack 30 1 160336592,
   unpack 24 1 13410375,
   unpack 29 1 451029168,
   unpack 27 1 17193322,
   unpack 25 1 3212435,
   unpack 24 1 12903119,
   unpack 26 1 66362485,
   unpack 26 1 13989061,
   unpack 26 1 14959391,
   unpack 26 1 64960566,
   unpack 25 1 2650954,
   unpack 28 1 36186595,
   unpack 27 1 124915741,
   unpack 30 1 866091262,
   unpack 64 1 226999829318045932,
   unpack 59 1 470429142402928538,
   unpack 53 1 233538701849579,
   unpack 48 1 275411153016339,
   unpack 44 1 864818927378,
   unpack 43 1 7821085303170,
   unpack 40 1 160870816510,
   unpack 38 1 207132166950,
   unpack 34 1 3808254032,
   unpack 33 1 6595521569,
   unpack 33 1 1662297496,
   unpack 31 1 1671056242,
   unpack 31 1 281447055,
   unpack 32 1 3429016365,
   unpack 32 1 1045461925,
   unpack 32 1 3278626184,
   unpack 31 1 16999801,
   unpack 32 1 3240224461,
   unpack 32 1 1043867015,
   unpack 32 1 3230406163,
   unpack 31 1 4998087,
   unpack 31 1 2122306171,
   unpack 31 1 88500788,
   unpack 32 1 3376311343,
   unpack 31 1 55997129,
   unpack 32 1 298741304,
   unpack 66 1 2413137710859020760,
   unpack 61 1 1746646732175749136,
   unpack 55 1 3731748737911609,
   unpack 50 1 886627817672222,
   unpack 46 1 5616591411256,
   unpack 45 1 32585798359799,
   unpack 42 1 625052941337,
   unpack 40 1 891864290902,
   unpack 37 1 26361629648,
   unpack 35 1 33784382962,
   unpack 35 1 6936584058,
   unpack 33 1 6855494785,
   unpack 31 1 1816560511,
   unpack 30 1 53045587,
   unpack 30 1 1018316399,
   unpack 29 1 415392328,
   unpack 30 1 68970552,
   unpack 29 1 504549893,
   unpack 28 1 25173740,
   unpack 30 1 218613765,
   unpack 30 1 957102445,
   unpack 31 1 1658992506,
   unpack 32 1 916415657,
   unpack 33 1 7843939092,
   unpack 35 1 3285134609,
   unpack 35 1 34261680284,
   unpack 35 1 32544550915,
   unpack 68 1 30833776474496336093,
   unpack 62 1 4191167298556892926,
   unpack 58 1 67465321732136848,
   unpack 54 1 13853245315472826,
   unpack 50 1 79950118676111,
   unpack 47 1 138482810708345,
   unpack 46 1 9922985839643,
   unpack 44 1 15669661765390,
   unpack 42 1 448356540036,
   unpack 41 1 1675495967739,
   unpack 39 1 871494951,
   unpack 39 1 474906049458,
   unpack 39 1 98598580972,
   unpack 39 1 444875737462,
   unpack 39 1 113291272205,
   unpack 39 1 440520597781,
   unpack 39 1 101604304158,
   unpack 39 1 452996663539,
   unpack 39 1 97933114076,
   unpack 39 1 440171015159,
   unpack 39 1 131497649392,
   unpack 38 1 268460896329,
   unpack 39 1 98826103346,
   unpack 40 1 881069908738,
   unpack 41 1 461690577839,
   unpack 41 1 1850669432259,
   unpack 40 1 234482411275,
   unpack 42 1 743513320407]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 39 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 39 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 39 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 39 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 39 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 39 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 39 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 39 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 39 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 39 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 39 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 39 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 39 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 39 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 39 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 39 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 39 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 39 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 39 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 39 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 39 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 39 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 39 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 39 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 39 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 39 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 39 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 39 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 39 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 39 := by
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
  · exact line28

end FermionOffset.Pt28s39

namespace FermionOffset.Pt28s40

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 101 1 2267650600228229401496703205376

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 95 1 1849329495044442277298803817,
   unpack 90 1 191517166389701060421127400,
   unpack 84 1 16814905251146093818637933,
   unpack 87 1 21090882396093791572816521,
   unpack 79 1 127940283426251376627748,
   unpack 76 1 3026200424366790408792,
   unpack 82 1 1112234682762817775430701,
   unpack 77 1 145858542742745097063526,
   unpack 73 1 2298243237700286400915,
   unpack 63 1 7322329343206300421,
   unpack 81 1 328553681717212568001995,
   unpack 72 1 3696882033114235385555,
   unpack 70 1 71713821284321581952,
   unpack 65 1 3644881841643627744,
   unpack 62 1 1046538519683558671,
   unpack 76 1 3171557535096872724296,
   unpack 72 1 3626883456206014569974,
   unpack 66 1 14530807922236227579,
   unpack 60 1 191297814495487854,
   unpack 53 1 8273912512299397,
   unpack 57 1 130055087740711249,
   unpack 75 1 7859313057415005335790,
   unpack 68 1 265342513327267345729,
   unpack 63 1 1788006537756394812,
   unpack 59 1 118867025151787016,
   unpack 56 1 1994159969019422,
   unpack 53 1 7193793023451646,
   unpack 52 1 966972582927054,
   unpack 72 1 308379604568825359743,
   unpack 66 1 62529662668364022164,
   unpack 61 1 1780381607709515618,
   unpack 58 1 248270617137324974,
   unpack 55 1 29550066991880774,
   unpack 53 1 7572700100914824,
   unpack 49 1 497684740285887,
   unpack 47 1 124985042511536,
   unpack 70 1 266485839829876448698,
   unpack 63 1 8136136203520092337,
   unpack 59 1 14421425118033505,
   unpack 56 1 15640054957930701,
   unpack 52 1 554264552336233,
   unpack 49 1 504701817327838,
   unpack 41 1 1666137145735,
   unpack 44 1 15546270256055,
   unpack 36 1 57563454042,
   unpack 68 1 51293134531929780057,
   unpack 62 1 4520598897603089591,
   unpack 55 1 35918472833673767,
   unpack 50 1 872715647297860,
   unpack 48 1 16368742701203,
   unpack 48 1 232218463908683,
   unpack 44 1 13683542660993,
   unpack 43 1 6994083730048,
   unpack 39 1 545107989482,
   unpack 38 1 258403806480,
   unpack 67 1 22562033014887627300,
   unpack 60 1 1093752823749841689,
   unpack 55 1 6607217929890323,
   unpack 52 1 550780529538155,
   unpack 49 1 16133940798485,
   unpack 38 1 262811268515,
   unpack 43 1 912289106535,
   unpack 40 1 876420570537,
   unpack 37 1 14776198932,
   unpack 35 1 29077701034,
   unpack 35 1 2779655803,
   unpack 65 1 5340269137203709530,
   unpack 59 1 494290770262071502,
   unpack 53 1 6787269055939180,
   unpack 50 1 874237153501865,
   unpack 47 1 34033212784740,
   unpack 44 1 17106453976667,
   unpack 41 1 224245330680,
   unpack 40 1 1001777690974,
   unpack 35 1 33487826909,
   unpack 36 1 62126764176,
   unpack 31 1 2020279169,
   unpack 33 1 7939125765,
   unpack 64 1 1290579412532696078,
   unpack 57 1 109939532683599884,
   unpack 52 1 755622223927376,
   unpack 48 1 252030693010810,
   unpack 47 1 25970063634754,
   unpack 42 1 3385981551242,
   unpack 42 1 619002017958,
   unpack 38 1 212474651733,
   unpack 37 1 18790325427,
   unpack 31 1 1682732163,
   unpack 34 1 4094286865,
   unpack 26 1 62340409,
   unpack 31 1 228141516,
   unpack 63 1 2106218582940063533,
   unpack 54 1 16966263419270329,
   unpack 51 1 8421603411783,
   unpack 49 1 479041795624133,
   unpack 45 1 1853967003417,
   unpack 43 1 8583602811706,
   unpack 41 1 506521472386,
   unpack 39 1 415283096602,
   unpack 35 1 6550444846,
   unpack 34 1 15767921227,
   unpack 31 1 536692457,
   unpack 31 1 1878570229,
   unpack 29 1 103524336,
   unpack 29 1 419496360,
   unpack 62 1 427638015530826654,
   unpack 52 1 4343597252019312,
   unpack 52 1 547840021594260,
   unpack 48 1 236019887946586,
   unpack 46 1 16876850389008,
   unpack 43 1 6981141869762,
   unpack 41 1 478113670874,
   unpack 37 1 105710254669,
   unpack 36 1 14149586764,
   unpack 31 1 1855948021,
   unpack 32 1 818879611,
   unpack 29 1 495353312,
   unpack 29 1 79977981,
   unpack 26 1 63307828,
   unpack 26 1 6164800,
   unpack 61 1 529778404832061772,
   unpack 54 1 15359387869519128,
   unpack 51 1 90593500920240,
   unpack 48 1 236980738104826,
   unpack 45 1 5374871539360,
   unpack 43 1 6861596335471,
   unpack 40 1 219822475155,
   unpack 37 1 115667096136,
   unpack 34 1 2015298306,
   unpack 32 1 4175008344,
   unpack 30 1 211153813,
   unpack 30 1 806127386,
   unpack 28 1 66622564,
   unpack 26 1 64668991,
   unpack 24 1 2657203,
   unpack 23 1 6317579,
   unpack 60 1 145952280885053253,
   unpack 54 1 16298311389890504,
   unpack 51 1 333216316936764,
   unpack 47 1 128064151279883,
   unpack 45 1 6839808600884,
   unpack 42 1 3893311254622,
   unpack 39 1 43360116737,
   unpack 36 1 61772017865,
   unpack 34 1 1792962028,
   unpack 30 1 991070026,
   unpack 30 1 113421753,
   unpack 28 1 231151787,
   unpack 27 1 15983827,
   unpack 25 1 30091570,
   unpack 23 1 729845,
   unpack 22 1 3973224,
   unpack 22 1 84135,
   unpack 59 1 121891928429251575,
   unpack 54 1 15812572957376316,
   unpack 50 1 71702469156324,
   unpack 47 1 114748984082966,
   unpack 44 1 1628789676682,
   unpack 42 1 3453022349852,
   unpack 38 1 9779329194,
   unpack 36 1 58296103468,
   unpack 33 1 487082614,
   unpack 31 1 1625197038,
   unpack 29 1 47079925,
   unpack 28 1 218565962,
   unpack 26 1 15272666,
   unpack 25 1 25963336,
   unpack 22 1 3787544,
   unpack 24 1 14922894,
   unpack 20 1 253261,
   unpack 23 1 7452143,
   unpack 58 1 13830386688686003,
   unpack 54 1 14092558617035058,
   unpack 50 1 249052097177443,
   unpack 46 1 63151736236144,
   unpack 44 1 3813836467895,
   unpack 41 1 1833780055737,
   unpack 38 1 52589697019,
   unpack 35 1 33204340148,
   unpack 33 1 1321353827,
   unpack 30 1 1023176736,
   unpack 29 1 37976411,
   unpack 27 1 124836100,
   unpack 26 1 2649865,
   unpack 23 1 6621588,
   unpack 23 1 483122,
   unpack 22 1 3806120,
   unpack 23 1 1635374,
   unpack 22 1 3321336,
   unpack 22 1 35538,
   unpack 58 1 35061422280778372,
   unpack 53 1 8524685810055404,
   unpack 49 1 61060343576245,
   unpack 45 1 35158680971287,
   unpack 43 1 1325451235699,
   unpack 40 1 1002997692000,
   unpack 37 1 16292380207,
   unpack 35 1 27429196051,
   unpack 33 1 1948789840,
   unpack 30 1 1003807930,
   unpack 29 1 65842292,
   unpack 28 1 238705637,
   unpack 26 1 9035433,
   unpack 25 1 32281345,
   unpack 22 1 923597,
   unpack 24 1 16275175,
   unpack 23 1 1822535,
   unpack 24 1 13555592,
   unpack 23 1 692827,
   unpack 23 1 7056496,
   unpack 58 1 15791259423595002,
   unpack 53 1 8593925048429801,
   unpack 49 1 118685608113167,
   unpack 45 1 31979442868266,
   unpack 43 1 1936148263054,
   unpack 39 1 534110519898,
   unpack 37 1 31250429647,
   unpack 34 1 14820005561,
   unpack 32 1 1066781661,
   unpack 29 1 506583285,
   unpack 29 1 117107186,
   unpack 28 1 202725704,
   unpack 27 1 27843407,
   unpack 25 1 29337538,
   unpack 25 1 6678621,
   unpack 24 1 15023022,
   unpack 24 1 1763926,
   unpack 24 1 14733679,
   unpack 24 1 3150410,
   unpack 24 1 12593920,
   unpack 23 1 429540,
   unpack 58 1 13717116478451665,
   unpack 54 1 13985004369925197,
   unpack 49 1 104032521798398,
   unpack 46 1 53044419549684,
   unpack 43 1 1746784419945,
   unpack 39 1 477922702670,
   unpack 36 1 1028713214,
   unpack 34 1 13614770655,
   unpack 29 1 73603623,
   unpack 28 1 265057303,
   unpack 27 1 19469062,
   unpack 27 1 128309040,
   unpack 26 1 5044580,
   unpack 26 1 55078978,
   unpack 23 1 389205,
   unpack 24 1 13825168,
   unpack 23 1 285281,
   unpack 23 1 7243887,
   unpack 20 1 1003303,
   unpack 22 1 3516195,
   unpack 20 1 1015359,
   unpack 23 1 6779405,
   unpack 59 1 99800763062237430,
   unpack 54 1 16601674154305657,
   unpack 50 1 233958139529171,
   unpack 46 1 66131341420886,
   unpack 43 1 1070453499577,
   unpack 39 1 462255202864,
   unpack 37 1 27702236338,
   unpack 34 1 16283043057,
   unpack 31 1 460505208,
   unpack 27 1 126304155,
   unpack 26 1 8198196,
   unpack 27 1 123170767,
   unpack 28 1 62706069,
   unpack 27 1 115213201,
   unpack 26 1 9386255,
   unpack 26 1 57073678,
   unpack 25 1 575993,
   unpack 25 1 28760427,
   unpack 25 1 7546418,
   unpack 23 1 7272625,
   unpack 21 1 279842,
   unpack 24 1 3914970,
   unpack 23 1 7351125,
   unpack 60 1 97152777360521661,
   unpack 56 1 54552242251259719,
   unpack 51 1 426431053744697,
   unpack 47 1 129386597624584,
   unpack 43 1 268560729289,
   unpack 38 1 228926903405,
   unpack 38 1 48510709596,
   unpack 35 1 34273180934,
   unpack 33 1 1839680209,
   unpack 29 1 485847447,
   unpack 28 1 267196849,
   unpack 27 1 131772442,
   unpack 28 1 18783135,
   unpack 28 1 254683025,
   unpack 27 1 7405533,
   unpack 27 1 117164352,
   unpack 27 1 19554249,
   unpack 27 1 108158389,
   unpack 26 1 9315939,
   unpack 26 1 51620299,
   unpack 25 1 8127377,
   unpack 25 1 29458592,
   unpack 25 1 26014709,
   unpack 27 1 27981058,
   unpack 63 1 2291938162269192416,
   unpack 57 1 123715282823370021,
   unpack 52 1 709238655313580,
   unpack 48 1 222842588723805,
   unpack 44 1 4372489408081,
   unpack 37 1 112811456841,
   unpack 40 1 267571359775,
   unpack 34 1 16268202476,
   unpack 34 1 754612859,
   unpack 28 1 41454829,
   unpack 29 1 112711804,
   unpack 29 1 45888450,
   unpack 27 1 9190822,
   unpack 28 1 208016363,
   unpack 27 1 5211772,
   unpack 23 1 1576813,
   unpack 25 1 3071864,
   unpack 26 1 52999168,
   unpack 26 1 8611641,
   unpack 23 1 1165060,
   unpack 25 1 31762883,
   unpack 25 1 33068440,
   unpack 28 1 63297922,
   unpack 26 1 58548974,
   unpack 29 1 456310283,
   unpack 64 1 691046213006022360,
   unpack 58 1 280712893312236791,
   unpack 53 1 1166297237635242,
   unpack 48 1 212701219831250,
   unpack 44 1 2268630267931,
   unpack 43 1 6688134146498,
   unpack 40 1 118791028357,
   unpack 36 1 63614216371,
   unpack 35 1 1322400391,
   unpack 32 1 4046212688,
   unpack 32 1 453829947,
   unpack 30 1 1013564227,
   unpack 30 1 79707496,
   unpack 31 1 1728727013,
   unpack 31 1 389609311,
   unpack 31 1 1763740089,
   unpack 31 1 455847925,
   unpack 31 1 1707214052,
   unpack 31 1 439291027,
   unpack 31 1 1742402489,
   unpack 31 1 433012804,
   unpack 31 1 1637100195,
   unpack 30 1 73866769,
   unpack 31 1 1879037690,
   unpack 31 1 231795525,
   unpack 32 1 3661055537,
   unpack 66 1 12095013774430571858,
   unpack 60 1 935011528844177228,
   unpack 55 1 8036381602387618,
   unpack 50 1 870781790713329,
   unpack 46 1 4323371178069,
   unpack 45 1 28994333833753,
   unpack 42 1 721065189074,
   unpack 40 1 939676027037,
   unpack 38 1 24817735925,
   unpack 37 1 105936296635,
   unpack 35 1 61443125,
   unpack 34 1 13062245049,
   unpack 30 1 858218289,
   unpack 32 1 666235394,
   unpack 31 1 2007287464,
   unpack 28 1 16256501,
   unpack 31 1 425180964,
   unpack 30 1 1069122391,
   unpack 28 1 36145075,
   unpack 31 1 438988539,
   unpack 31 1 2100327810,
   unpack 28 1 3996347,
   unpack 32 1 202896870,
   unpack 34 1 16688061971,
   unpack 36 1 12993117735,
   unpack 36 1 62542592371,
   unpack 37 1 31764429469,
   unpack 68 1 72372344513364373257,
   unpack 61 1 2207754110992700604,
   unpack 57 1 24633895510943188,
   unpack 53 1 8850771298907008,
   unpack 50 1 163855001810981,
   unpack 47 1 135676526807651,
   unpack 45 1 254121444969,
   unpack 44 1 13722084264836,
   unpack 42 1 1047266951029,
   unpack 40 1 956576603746,
   unpack 39 1 94538910846,
   unpack 38 1 253183034560,
   unpack 38 1 39414271360,
   unpack 38 1 231730243670,
   unpack 38 1 42629279465,
   unpack 38 1 236556146842,
   unpack 38 1 34436584879,
   unpack 38 1 242597559367,
   unpack 38 1 34421508030,
   unpack 38 1 231963480082,
   unpack 38 1 52616769959,
   unpack 38 1 225359760299,
   unpack 38 1 9026378680,
   unpack 39 1 509096225963,
   unpack 40 1 183894130217,
   unpack 40 1 938242984277,
   unpack 39 1 36689682981,
   unpack 39 1 48234601939]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 40 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 40 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 40 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 40 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 40 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 40 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 40 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 40 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 40 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 40 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 40 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 40 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 40 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 40 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 40 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 40 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 40 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 40 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 40 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 40 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 40 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 40 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 40 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 40 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 40 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 40 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 40 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 40 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 40 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 40 := by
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
  · exact line28

end FermionOffset.Pt28s40

namespace FermionOffset.Pt28s41

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 104 1 20141204801825835211973625643008

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 99 1 117163134642257607805970994320,
   unpack 93 1 581278926944130861397237888,
   unpack 87 1 151325152496477899428504568,
   unpack 90 1 212586576323388411210971386,
   unpack 82 1 260228869920397476536776,
   unpack 80 1 239902189651809478000532,
   unpack 85 1 5786065180424438096147392,
   unpack 81 1 1891328501277343497733013,
   unpack 76 1 12875318034367499431425,
   unpack 70 1 1089676922760801850622,
   unpack 84 1 2193245362241327638734638,
   unpack 76 1 71301086885798865588562,
   unpack 73 1 89057967231028941397,
   unpack 67 1 15433560595133676322,
   unpack 65 1 8894130890325828580,
   unpack 80 1 174216990008285806144515,
   unpack 75 1 32870970620716776173540,
   unpack 69 1 41837474713602165334,
   unpack 64 1 16541955599086795962,
   unpack 57 1 126223027395099374,
   unpack 61 1 1789320727333331095,
   unpack 78 1 43777757446769987470904,
   unpack 72 1 3814252808468013978940,
   unpack 66 1 7533087469136539191,
   unpack 61 1 164111503643291991,
   unpack 60 1 262660637027953854,
   unpack 57 1 110164902597077602,
   unpack 55 1 7297226662034345,
   unpack 76 1 18470814900631267786215,
   unpack 69 1 554110058362467931623,
   unpack 64 1 15773663798634499747,
   unpack 61 1 2229655293969204399,
   unpack 58 1 232791133377526335,
   unpack 56 1 64521495702757235,
   unpack 52 1 3849916157554635,
   unpack 50 1 1016773650225780,
   unpack 73 1 535912209196291502965,
   unpack 66 1 68426847154316194830,
   unpack 62 1 29366341920702083,
   unpack 59 1 120402031847743637,
   unpack 56 1 16793785169194446,
   unpack 52 1 4153029250943468,
   unpack 48 1 12886617467171,
   unpack 47 1 122707732367690,
   unpack 44 1 3656658714416,
   unpack 71 1 141138082699600427614,
   unpack 66 1 61364071045481953496,
   unpack 59 1 477634723197786018,
   unpack 51 1 1916912371786400,
   unpack 53 1 1980912462924428,
   unpack 51 1 1899070163394274,
   unpack 44 1 17215311423000,
   unpack 46 1 60696497884148,
   unpack 43 1 6889431318912,
   unpack 42 1 3865740322803,
   unpack 70 1 163465671393053181279,
   unpack 64 1 14438475333990725874,
   unpack 57 1 11235943478558955,
   unpack 54 1 341774097860067,
   unpack 52 1 74453711338584,
   unpack 45 1 424376985632,
   unpack 47 1 23811763091507,
   unpack 43 1 6686305877360,
   unpack 41 1 100779794562,
   unpack 38 1 245882209839,
   unpack 39 1 48201242982,
   unpack 69 1 122700307196489556602,
   unpack 62 1 3826070752987384473,
   unpack 52 1 784644341955458,
   unpack 51 1 1698585334214174,
   unpack 50 1 114067489213317,
   unpack 47 1 109872704645183,
   unpack 45 1 6608993604155,
   unpack 43 1 8327588202898,
   unpack 38 1 250720513666,
   unpack 40 1 851261467048,
   unpack 33 1 7935997304,
   unpack 37 1 115634343046,
   unpack 68 1 66671234492010123323,
   unpack 58 1 268442373766498847,
   unpack 56 1 8212580536641377,
   unpack 48 1 60551683146783,
   unpack 50 1 240827598510650,
   unpack 43 1 7370275661291,
   unpack 45 1 3946528975058,
   unpack 41 1 1821970335377,
   unpack 40 1 76065632073,
   unpack 34 1 16687165991,
   unpack 37 1 21524509276,
   unpack 32 1 3984887689,
   unpack 34 1 99322033,
   unpack 66 1 9459018967093052194,
   unpack 57 1 108246365895084289,
   unpack 55 1 8080916311299958,
   unpack 52 1 3822458913649499,
   unpack 47 1 2827110753447,
   unpack 47 1 106930092899135,
   unpack 43 1 105706162990,
   unpack 42 1 3550712326028,
   unpack 38 1 51187117491,
   unpack 37 1 131155881588,
   unpack 34 1 257425204,
   unpack 34 1 16177775913,
   unpack 32 1 576682005,
   unpack 32 1 3364330582,
   unpack 65 1 2538804814007340352,
   unpack 54 1 14216172738217912,
   unpack 55 1 2707807897901077,
   unpack 50 1 1062651217453149,
   unpack 49 1 126520122201895,
   unpack 46 1 56548466723443,
   unpack 44 1 3693463145381,
   unpack 40 1 986606544872,
   unpack 39 1 121980800363,
   unpack 34 1 16832014448,
   unpack 35 1 6634828504,
   unpack 33 1 6590301824,
   unpack 32 1 698378383,
   unpack 30 1 848997431,
   unpack 29 1 127531596,
   unpack 64 1 4286214770051438933,
   unpack 57 1 116247739075797015,
   unpack 54 1 653985419213973,
   unpack 51 1 1805886739564555,
   unpack 48 1 38770716113061,
   unpack 46 1 55284476483248,
   unpack 43 1 1395419267348,
   unpack 40 1 971678692371,
   unpack 37 1 19845173156,
   unpack 35 1 30965367022,
   unpack 33 1 601091926,
   unpack 32 1 3795862709,
   unpack 31 1 397605086,
   unpack 29 1 497497450,
   unpack 27 1 12660834,
   unpack 26 1 61039001,
   unpack 63 1 1434880860165837756,
   unpack 57 1 136131911991670468,
   unpack 54 1 2805893665787045,
   unpack 50 1 991843938988025,
   unpack 48 1 53520174654695,
   unpack 45 1 31826513580984,
   unpack 43 1 2183362838093,
   unpack 39 1 522797877234,
   unpack 37 1 21446994107,
   unpack 33 1 7053322159,
   unpack 33 1 1095639428,
   unpack 31 1 1618432678,
   unpack 30 1 67837322,
   unpack 28 1 221466477,
   unpack 27 1 105301,
   unpack 25 1 29972354,
   unpack 26 1 4121687,
   unpack 61 1 92749426535225969,
   unpack 57 1 141462269420287104,
   unpack 53 1 252824928429119,
   unpack 50 1 882939628893885,
   unpack 47 1 11919332779430,
   unpack 45 1 28699816717125,
   unpack 42 1 909824444399,
   unpack 39 1 481938614274,
   unpack 36 1 3866808736,
   unpack 33 1 7245879553,
   unpack 32 1 239915492,
   unpack 31 1 1680229806,
   unpack 28 1 1031448,
   unpack 28 1 262297563,
   unpack 26 1 56960242,
   unpack 27 1 123947886,
   unpack 24 1 14511660,
   unpack 26 1 63848555,
   unpack 61 1 206621676670689416,
   unpack 57 1 132507540244687739,
   unpack 53 1 1808728059867299,
   unpack 49 1 465310209995442,
   unpack 47 1 27068611936377,
   unpack 44 1 15346646623527,
   unpack 41 1 282254895745,
   unpack 39 1 423863778565,
   unpack 36 1 13565052357,
   unpack 33 1 7733733016,
   unpack 32 1 137431564,
   unpack 30 1 890687478,
   unpack 30 1 230917054,
   unpack 26 1 55154800,
   unpack 27 1 24842077,
   unpack 25 1 26028808,
   unpack 26 1 11623964,
   unpack 24 1 13553746,
   unpack 26 1 13969370,
   unpack 61 1 354474916395277261,
   unpack 57 1 121718597921106303,
   unpack 52 1 476614174079877,
   unpack 48 1 265489225977025,
   unpack 46 1 6243490412690,
   unpack 43 1 8339666806631,
   unpack 40 1 10776244401,
   unpack 38 1 221413110986,
   unpack 35 1 2855005159,
   unpack 33 1 7046421161,
   unpack 32 1 772837564,
   unpack 31 1 1844070079,
   unpack 29 1 105772487,
   unpack 29 1 444717549,
   unpack 25 1 5792048,
   unpack 28 1 205739051,
   unpack 25 1 2638091,
   unpack 27 1 106121896,
   unpack 25 1 3848059,
   unpack 26 1 56816760,
   unpack 61 1 379079674656222859,
   unpack 57 1 115330128333368855,
   unpack 52 1 846874581626572,
   unpack 48 1 266598305673565,
   unpack 46 1 12486575207263,
   unpack 43 1 7021179799844,
   unpack 40 1 156885777567,
   unpack 37 1 112291981648,
   unpack 34 1 3353570217,
   unpack 31 1 1980917213,
   unpack 32 1 982744958,
   unpack 31 1 1739682600,
   unpack 30 1 254128370,
   unpack 28 1 252348284,
   unpack 27 1 207910,
   unpack 27 1 112512090,
   unpack 27 1 30958770,
   unpack 26 1 62900626,
   unpack 26 1 12604437,
   unpack 25 1 31487166,
   unpack 26 1 15060829,
   unpack 61 1 247466130723140218,
   unpack 57 1 122308532579025182,
   unpack 52 1 439858534623550,
   unpack 49 1 461479100930721,
   unpack 46 1 9430965322507,
   unpack 42 1 4171532460562,
   unpack 40 1 181452369731,
   unpack 37 1 111431339413,
   unpack 30 1 186072836,
   unpack 31 1 1734239511,
   unpack 30 1 58513156,
   unpack 31 1 1798466656,
   unpack 30 1 262512343,
   unpack 29 1 482335036,
   unpack 27 1 4808607,
   unpack 27 1 117528389,
   unpack 27 1 21749790,
   unpack 26 1 63413569,
   unpack 20 1 973874,
   unpack 24 1 15004893,
   unpack 24 1 15498842,
   unpack 22 1 4134930,
   unpack 62 1 1064233977219012085,
   unpack 58 1 216739886820178900,
   unpack 53 1 730384584986773,
   unpack 50 1 938505613365572,
   unpack 46 1 3174776325160,
   unpack 42 1 3827308777481,
   unpack 40 1 48980347946,
   unpack 38 1 221793756854,
   unpack 34 1 3864228572,
   unpack 29 1 53991851,
   unpack 31 1 371543964,
   unpack 31 1 1886040754,
   unpack 31 1 363958863,
   unpack 30 1 1045076702,
   unpack 30 1 248474419,
   unpack 29 1 492144152,
   unpack 29 1 108187029,
   unpack 28 1 249393517,
   unpack 27 1 3031741,
   unpack 26 1 57639688,
   unpack 21 1 1621450,
   unpack 27 1 6932586,
   unpack 28 1 232328964,
   unpack 62 1 232110452767645356,
   unpack 59 1 436604147484073755,
   unpack 54 1 429195615473064,
   unpack 51 1 1734380110026145,
   unpack 47 1 31667663402150,
   unpack 41 1 2143428927005,
   unpack 41 1 105683538062,
   unpack 39 1 471675135499,
   unpack 36 1 16933467600,
   unpack 30 1 34044362,
   unpack 30 1 858507876,
   unpack 30 1 814989495,
   unpack 31 1 239783706,
   unpack 31 1 1760392178,
   unpack 30 1 149138906,
   unpack 30 1 817788225,
   unpack 29 1 32832749,
   unpack 29 1 492496783,
   unpack 29 1 124664261,
   unpack 28 1 216129564,
   unpack 27 1 8706178,
   unpack 28 1 267947362,
   unpack 25 1 7051549,
   unpack 30 1 202356827,
   unpack 64 1 1968533585445641797,
   unpack 60 1 1019068153250503439,
   unpack 55 1 3118035010585078,
   unpack 51 1 1718386650915112,
   unpack 47 1 21691097620885,
   unpack 43 1 6920035987973,
   unpack 43 1 1665798708210,
   unpack 39 1 480940168767,
   unpack 37 1 22579488835,
   unpack 35 1 27486337171,
   unpack 33 1 6662425891,
   unpack 30 1 1060476411,
   unpack 30 1 867817841,
   unpack 31 1 1934562815,
   unpack 30 1 135940740,
   unpack 29 1 519183648,
   unpack 29 1 88720743,
   unpack 29 1 490275958,
   unpack 29 1 12278240,
   unpack 28 1 252460624,
   unpack 27 1 10396976,
   unpack 29 1 473867805,
   unpack 30 1 59092594,
   unpack 29 1 514090034,
   unpack 24 1 631106,
   unpack 66 1 8112628425371088255,
   unpack 62 1 3496041494126785575,
   unpack 55 1 4571983504548957,
   unpack 52 1 3563410115092740,
   unpack 47 1 6072987759125,
   unpack 45 1 32826844207849,
   unpack 44 1 1347185160351,
   unpack 39 1 445773907511,
   unpack 40 1 232479990298,
   unpack 33 1 6474796371,
   unpack 36 1 13210262244,
   unpack 32 1 326536686,
   unpack 32 1 81576078,
   unpack 29 1 519866382,
   unpack 33 1 1517883140,
   unpack 33 1 6653647625,
   unpack 32 1 252526331,
   unpack 32 1 3799059673,
   unpack 32 1 264274433,
   unpack 33 1 6579319876,
   unpack 32 1 267722459,
   unpack 31 1 1703914386,
   unpack 32 1 897776234,
   unpack 33 1 7751831349,
   unpack 33 1 127388129,
   unpack 35 1 25911578208,
   unpack 68 1 42074028171228480825,
   unpack 62 1 4377436273791216064,
   unpack 57 1 5962783997725160,
   unpack 53 1 8262557862476290,
   unpack 50 1 250314036054898,
   unpack 48 1 250040729522594,
   unpack 46 1 14813876586300,
   unpack 44 1 13664231296677,
   unpack 42 1 773378875018,
   unpack 40 1 966705349153,
   unpack 39 1 120697922457,
   unpack 37 1 124416968255,
   unpack 34 1 14883041095,
   unpack 35 1 2688349262,
   unpack 35 1 26930467187,
   unpack 30 1 964114144,
   unpack 34 1 3191857894,
   unpack 33 1 8231652436,
   unpack 26 1 59485959,
   unpack 34 1 3579784004,
   unpack 34 1 14539679525,
   unpack 27 1 12894664,
   unpack 35 1 3939186973,
   unpack 37 1 114617749684,
   unpack 38 1 49671105765,
   unpack 38 1 223007620111,
   unpack 39 1 110181305776,
   unpack 70 1 233803951309387413935,
   unpack 64 1 14000977997212900456,
   unpack 60 1 220632774149064547,
   unpack 56 1 64863964084918014,
   unpack 53 1 1241842120916212,
   unpack 51 1 1891398804036269,
   unpack 48 1 14211750247978,
   unpack 47 1 109644223134298,
   unpack 45 1 8528531600225,
   unpack 43 1 7549748892344,
   unpack 42 1 714956521632,
   unpack 41 1 1943850464635,
   unpack 41 1 508814597885,
   unpack 40 1 1081855086679,
   unpack 40 1 5833472014,
   unpack 41 1 1690489414423,
   unpack 41 1 487855355641,
   unpack 41 1 1725095382321,
   unpack 41 1 480738989538,
   unpack 41 1 1661941234109,
   unpack 40 1 42872433601,
   unpack 40 1 1082905612941,
   unpack 41 1 328977300481,
   unpack 42 1 3544661471450,
   unpack 42 1 421097031163,
   unpack 42 1 3685567112341,
   unpack 41 1 521350841506,
   unpack 42 1 3862133689427]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 41 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 41 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 41 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 41 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 41 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 41 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 41 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 41 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 41 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 41 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 41 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 41 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 41 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 41 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 41 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 41 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 41 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 41 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 41 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 41 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 41 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 41 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 41 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 41 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 41 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 41 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 41 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 41 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 41 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 41 := by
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
  · exact line28

end FermionOffset.Pt28s41

namespace FermionOffset.Pt28s42

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 108 1 262259276829213363391578010288128

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 102 1 488531557499990526645314518788,
   unpack 97 1 35795318595559257112035368490,
   unpack 91 1 1969571771620752005832271862,
   unpack 93 1 908786195958397112169422015,
   unpack 86 1 16142906660398960344626907,
   unpack 83 1 914546458266440259994434,
   unpack 88 1 40830901585335980069112660,
   unpack 84 1 15796357110966783511691638,
   unpack 79 1 71514692131404652251643,
   unpack 73 1 9136861392830664373288,
   unpack 87 1 11132741691478957665842079,
   unpack 80 1 1039414509883792042453537,
   unpack 77 1 34934005756974002698637,
   unpack 70 1 282829860150659432401,
   unpack 68 1 66360198781874083670,
   unpack 83 1 317653851141531719215231,
   unpack 78 1 291724779035453524089828,
   unpack 72 1 103511454618193193988,
   unpack 68 1 281094211094601148706,
   unpack 65 1 27731410788583816353,
   unpack 64 1 15245225636216649179,
   unpack 81 1 187514909620406378036797,
   unpack 75 1 35016580243135742892685,
   unpack 70 1 211894956511674108004,
   unpack 65 1 7209864086030106079,
   unpack 63 1 1975358521685783529,
   unpack 60 1 1053371354900005540,
   unpack 58 1 58683377108872197,
   unpack 79 1 105662085874838453395893,
   unpack 73 1 8024677270134334083825,
   unpack 67 1 127682237709175544771,
   unpack 64 1 17587124902064413436,
   unpack 60 1 1133531519163471896,
   unpack 59 1 543017800903251848,
   unpack 55 1 30207580615257474,
   unpack 53 1 8556562586864651,
   unpack 77 1 25357094486036190251643,
   unpack 69 1 541471420711478017144,
   unpack 65 1 3416768225206956632,
   unpack 62 1 996052189604958636,
   unpack 59 1 44707484655725261,
   unpack 55 1 27478386506620896,
   unpack 53 1 1178061316684069,
   unpack 49 1 500238390195937,
   unpack 48 1 54295002666721,
   unpack 75 1 7924739117549884299339,
   unpack 69 1 464940933202492171154,
   unpack 62 1 4330901145552502414,
   unpack 58 1 232943045461850678,
   unpack 56 1 17275825329894430,
   unpack 54 1 15520567769062856,
   unpack 48 1 35131240303383,
   unpack 49 1 504478710680833,
   unpack 45 1 33533340360996,
   unpack 45 1 34290572697167,
   unpack 73 1 142900032503807755529,
   unpack 66 1 65875898013963456287,
   unpack 61 1 159461815153479969,
   unpack 58 1 51143746489603051,
   unpack 56 1 17223162390985978,
   unpack 49 1 54708647526812,
   unpack 50 1 145538047530185,
   unpack 46 1 52785923732934,
   unpack 45 1 3720332356331,
   unpack 41 1 2121677061695,
   unpack 42 1 119116362368,
   unpack 71 1 70834519026482777608,
   unpack 65 1 31912523331859497708,
   unpack 56 1 12955289282510250,
   unpack 55 1 35961264500562491,
   unpack 52 1 628893002659087,
   unpack 51 1 1750300715508758,
   unpack 48 1 63332891649748,
   unpack 47 1 108246056361939,
   unpack 42 1 578848878747,
   unpack 43 1 6813789474885,
   unpack 39 1 103802778620,
   unpack 40 1 853495190965,
   unpack 71 1 516475443656949728235,
   unpack 60 1 1118743744543650528,
   unpack 59 1 10639682246632728,
   unpack 50 1 873465936815591,
   unpack 53 1 2228436500521361,
   unpack 48 1 244241315572115,
   unpack 48 1 36526611816452,
   unpack 44 1 16925001012917,
   unpack 44 1 4173765370960,
   unpack 40 1 829207323146,
   unpack 40 1 193114603263,
   unpack 37 1 104964701065,
   unpack 37 1 23971944906,
   unpack 69 1 76544858533481489246,
   unpack 56 1 11963674201192085,
   unpack 58 1 35566602763947663,
   unpack 55 1 28789549738658914,
   unpack 51 1 391315915253483,
   unpack 49 1 562741819403739,
   unpack 47 1 33427583558608,
   unpack 45 1 28948659187855,
   unpack 42 1 844812324551,
   unpack 40 1 1031303798874,
   unpack 38 1 56281249368,
   unpack 37 1 118753040652,
   unpack 35 1 7087874438,
   unpack 34 1 13939524935,
   unpack 68 1 13167428320391826899,
   unpack 59 1 558239978185047034,
   unpack 58 1 26275644681228866,
   unpack 54 1 13777645366133550,
   unpack 52 1 971526536066078,
   unpack 49 1 467622108982418,
   unpack 47 1 27597876337253,
   unpack 44 1 13607303368455,
   unpack 42 1 761320338929,
   unpack 38 1 230241605131,
   unpack 38 1 56687954035,
   unpack 35 1 33517153894,
   unpack 35 1 8380736825,
   unpack 32 1 3910603252,
   unpack 31 1 382010071,
   unpack 67 1 35563260061159653902,
   unpack 61 1 1892128835928732945,
   unpack 57 1 17290426646398613,
   unpack 54 1 15037093701633170,
   unpack 51 1 452176449099135,
   unpack 49 1 441130050335373,
   unpack 46 1 14306583633415,
   unpack 43 1 8384535336486,
   unpack 40 1 74309927895,
   unpack 38 1 245819794587,
   unpack 36 1 10454623055,
   unpack 35 1 31152066185,
   unpack 33 1 684967546,
   unpack 32 1 3905653761,
   unpack 29 1 123028587,
   unpack 30 1 858826390,
   unpack 66 1 11576338785486591634,
   unpack 61 1 1895695082465100942,
   unpack 57 1 27103439641365231,
   unpack 53 1 8012691969957351,
   unpack 51 1 466409071790621,
   unpack 48 1 250363968392173,
   unpack 46 1 16847190193414,
   unpack 43 1 6765883521683,
   unpack 40 1 95579167012,
   unpack 36 1 56338874462,
   unpack 36 1 9069087365,
   unpack 33 1 8373511081,
   unpack 33 1 588942513,
   unpack 30 1 1006263768,
   unpack 31 1 433720521,
   unpack 26 1 60879865,
   unpack 30 1 248124322,
   unpack 65 1 8975746536853251548,
   unpack 61 1 1734213026592679313,
   unpack 56 1 2366398949126745,
   unpack 53 1 7340877107333661,
   unpack 50 1 62634892217328,
   unpack 48 1 228692001651764,
   unpack 45 1 4864812777412,
   unpack 42 1 4237122767890,
   unpack 40 1 264482954635,
   unpack 36 1 66038993799,
   unpack 35 1 6043597016,
   unpack 34 1 14093529214,
   unpack 32 1 1045980865,
   unpack 32 1 3439529965,
   unpack 27 1 125543355,
   unpack 30 1 1003265320,
   unpack 25 1 32675085,
   unpack 29 1 522497538,
   unpack 64 1 1182551083295647425,
   unpack 60 1 990714590167154241,
   unpack 56 1 14303729530358684,
   unpack 52 1 4322583318230301,
   unpack 50 1 226794471186741,
   unpack 47 1 129128579079879,
   unpack 44 1 418669533919,
   unpack 42 1 3534400668695,
   unpack 39 1 79195923534,
   unpack 36 1 55752605136,
   unpack 35 1 4964796854,
   unpack 33 1 6984287119,
   unpack 32 1 121674081,
   unpack 30 1 1003512609,
   unpack 30 1 87555336,
   unpack 29 1 408393160,
   unpack 29 1 33615491,
   unpack 27 1 118544597,
   unpack 29 1 118500298,
   unpack 64 1 2476588922556226013,
   unpack 60 1 928108718612431267,
   unpack 55 1 1398681888192361,
   unpack 52 1 3789160722198495,
   unpack 49 1 58992573305648,
   unpack 46 1 69992649828808,
   unpack 44 1 3791070724101,
   unpack 41 1 1846300854413,
   unpack 38 1 54667984463,
   unpack 36 1 54739008390,
   unpack 34 1 2768382286,
   unpack 34 1 13733564582,
   unpack 32 1 1033312457,
   unpack 31 1 2142927467,
   unpack 29 1 117700197,
   unpack 30 1 885737882,
   unpack 29 1 127596170,
   unpack 29 1 499573949,
   unpack 27 1 7601965,
   unpack 28 1 244125663,
   unpack 64 1 2927205263213844562,
   unpack 60 1 942582700971687503,
   unpack 55 1 196151398538294,
   unpack 52 1 3757421804117867,
   unpack 49 1 78187735722335,
   unpack 46 1 59780664988859,
   unpack 43 1 1002779307489,
   unpack 40 1 952302877341,
   unpack 36 1 570080322,
   unpack 33 1 7430338300,
   unpack 34 1 480605159,
   unpack 33 1 7985519687,
   unpack 33 1 2101786082,
   unpack 31 1 2018123735,
   unpack 30 1 195277740,
   unpack 29 1 534601521,
   unpack 29 1 109064833,
   unpack 28 1 252501390,
   unpack 28 1 12541552,
   unpack 28 1 202531447,
   unpack 28 1 37996036,
   unpack 64 1 2017092554694773059,
   unpack 60 1 1047393632166191064,
   unpack 56 1 11374090334849041,
   unpack 52 1 4281448990783790,
   unpack 49 1 60527985222545,
   unpack 46 1 56473543879404,
   unpack 43 1 698753495217,
   unpack 40 1 865245995549,
   unpack 35 1 2891643347,
   unpack 32 1 3247634569,
   unpack 33 1 192745083,
   unpack 34 1 13406631407,
   unpack 33 1 1895299986,
   unpack 32 1 3756213279,
   unpack 30 1 68480427,
   unpack 30 1 990715078,
   unpack 29 1 19079589,
   unpack 29 1 473941986,
   unpack 22 1 689813,
   unpack 27 1 122628727,
   unpack 23 1 153594,
   unpack 28 1 217704540,
   unpack 65 1 6427085134214906905,
   unpack 61 1 1901864866533361980,
   unpack 57 1 31363328075806920,
   unpack 53 1 7485616602731168,
   unpack 49 1 3445983977991,
   unpack 46 1 58482936995959,
   unpack 44 1 3435188264349,
   unpack 40 1 1060342015118,
   unpack 38 1 66228326737,
   unpack 35 1 7951061977,
   unpack 32 1 579531725,
   unpack 34 1 13101459625,
   unpack 33 1 160642319,
   unpack 33 1 7010100277,
   unpack 32 1 656963762,
   unpack 32 1 3221906331,
   unpack 31 1 152291309,
   unpack 31 1 1686698146,
   unpack 30 1 153163041,
   unpack 29 1 454129119,
   unpack 27 1 25158005,
   unpack 29 1 57961638,
   unpack 29 1 534548763,
   unpack 66 1 8312159016961578258,
   unpack 62 1 3772044443940366224,
   unpack 57 1 12332518807493922,
   unpack 53 1 8547991780334393,
   unpack 49 1 6132705271495,
   unpack 47 1 109855919670319,
   unpack 44 1 802137389410,
   unpack 42 1 3492196035807,
   unpack 39 1 133489946566,
   unpack 35 1 32426372716,
   unpack 34 1 14536506011,
   unpack 33 1 8289442754,
   unpack 34 1 3801227323,
   unpack 34 1 13788139081,
   unpack 33 1 1727356712,
   unpack 32 1 4262929907,
   unpack 32 1 497337239,
   unpack 32 1 3796100569,
   unpack 32 1 1022283295,
   unpack 31 1 1881304645,
   unpack 31 1 218082549,
   unpack 31 1 2058184451,
   unpack 31 1 460557329,
   unpack 31 1 229484390,
   unpack 68 1 34831887535487510478,
   unpack 63 1 7518449088651368906,
   unpack 58 1 47657070024574126,
   unpack 53 1 7940292571495636,
   unpack 50 1 37180029873845,
   unpack 47 1 116537340180194,
   unpack 46 1 10331299362954,
   unpack 41 1 2079705063034,
   unpack 41 1 350512133684,
   unpack 36 1 53297151406,
   unpack 35 1 2629146874,
   unpack 33 1 198700488,
   unpack 34 1 2785344316,
   unpack 34 1 15168388123,
   unpack 34 1 1797115344,
   unpack 33 1 8391326777,
   unpack 33 1 235481933,
   unpack 33 1 7631749533,
   unpack 33 1 488562512,
   unpack 33 1 6867283462,
   unpack 33 1 2016498255,
   unpack 33 1 6566829502,
   unpack 33 1 770337575,
   unpack 33 1 8374218691,
   unpack 33 1 1124541321,
   unpack 70 1 257535685346695184354,
   unpack 64 1 14834518884229200279,
   unpack 59 1 103667852889899626,
   unpack 54 1 15335435986501038,
   unpack 51 1 315112196176113,
   unpack 49 1 468570367644007,
   unpack 47 1 22477612029870,
   unpack 44 1 16312633522446,
   unpack 42 1 335063411340,
   unpack 40 1 1003841048511,
   unpack 38 1 65869559849,
   unpack 36 1 56310609437,
   unpack 33 1 7144993019,
   unpack 34 1 14719763435,
   unpack 35 1 4235726175,
   unpack 35 1 30706036692,
   unpack 35 1 4742032117,
   unpack 35 1 26673918785,
   unpack 35 1 6383825951,
   unpack 35 1 28587092730,
   unpack 35 1 7322268850,
   unpack 34 1 15495722125,
   unpack 34 1 3685074374,
   unpack 35 1 30204870117,
   unpack 36 1 13938404286,
   unpack 36 1 66037584356,
   unpack 71 1 429889605786873212939,
   unpack 65 1 31616379519553695623,
   unpack 60 1 60738413839042671,
   unpack 57 1 108906244947219331,
   unpack 53 1 1814437807361003,
   unpack 51 1 2055259647199399,
   unpack 49 1 117717710586049,
   unpack 47 1 121786331679886,
   unpack 45 1 6728201376730,
   unpack 43 1 7645592209243,
   unpack 42 1 1027608279733,
   unpack 40 1 865222225964,
   unpack 36 1 63169528997,
   unpack 38 1 47863359478,
   unpack 37 1 124136481405,
   unpack 33 1 7716557376,
   unpack 37 1 33704885388,
   unpack 36 1 54274469317,
   unpack 34 1 15563638924,
   unpack 36 1 1829667694,
   unpack 35 1 29006201979,
   unpack 37 1 116756695670,
   unpack 37 1 2144910521,
   unpack 37 1 114656899301,
   unpack 39 1 465666299623,
   unpack 40 1 124692650209,
   unpack 39 1 124144246527,
   unpack 73 1 1616384709930529880476,
   unpack 67 1 119984421271434486652,
   unpack 63 1 1893400632048387670,
   unpack 60 1 915095318979775312,
   unpack 57 1 31621157961662987,
   unpack 54 1 15580898360974968,
   unpack 52 1 957661061840367,
   unpack 50 1 850388662409949,
   unpack 47 1 857108784516,
   unpack 46 1 56340855916814,
   unpack 44 1 807935670979,
   unpack 44 1 13498784504888,
   unpack 43 1 470591255663,
   unpack 43 1 7783562019023,
   unpack 43 1 1038940724330,
   unpack 43 1 8182070266277,
   unpack 43 1 1014739437523,
   unpack 43 1 7978910109976,
   unpack 43 1 589456654690,
   unpack 43 1 7944643689384,
   unpack 43 1 1311155554122,
   unpack 43 1 7789880546091,
   unpack 44 1 4244656430662,
   unpack 44 1 15448459416842,
   unpack 44 1 3193423243159,
   unpack 43 1 7579692760099,
   unpack 44 1 3024598290039,
   unpack 48 1 248466964141485]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 42 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 42 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 42 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 42 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 42 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 42 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 42 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 42 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 42 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 42 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 42 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 42 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 42 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 42 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 42 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 42 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 42 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 42 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 42 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 42 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 42 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 42 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 42 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 42 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 42 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 42 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 42 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 42 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 42 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 42 := by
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
  · exact line28

end FermionOffset.Pt28s42

namespace FermionOffset.Pt28s43

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 104 1 20141204801825835211973625643008

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 99 1 108501554288352652038275451474,
   unpack 93 1 659363781049997141577528932,
   unpack 87 1 151064326728547150847003459,
   unpack 90 1 211058665415077875073331375,
   unpack 82 1 431149816763670848419493,
   unpack 80 1 215823189588340674933190,
   unpack 84 1 393655161585162573682988,
   unpack 80 1 1139096522359715863594977,
   unpack 76 1 15253963000196022514864,
   unpack 70 1 1152347982143193769507,
   unpack 84 1 3658764411289137311098889,
   unpack 77 1 121082075214533786174452,
   unpack 73 1 1049578221441030161644,
   unpack 67 1 36234759207307435552,
   unpack 64 1 2707663179495353837,
   unpack 80 1 100085176439862182202547,
   unpack 75 1 33656614334188358449894,
   unpack 69 1 108878137358841056696,
   unpack 65 1 33749313950008852100,
   unpack 62 1 4011654735959295326,
   unpack 60 1 1100575260925079552,
   unpack 78 1 49577876730105990823805,
   unpack 72 1 4036122657187104140720,
   unpack 67 1 29953100131935209294,
   unpack 62 1 920991734149753821,
   unpack 59 1 33083607233048893,
   unpack 57 1 119089266923907148,
   unpack 54 1 1364700789351321,
   unpack 75 1 944269731712350798078,
   unpack 70 1 936556712659821794509,
   unpack 64 1 14048786082844370318,
   unpack 61 1 1740845254801020087,
   unpack 56 1 60357726769702923,
   unpack 56 1 56387830317287651,
   unpack 50 1 1022734412248430,
   unpack 50 1 949341888159503,
   unpack 73 1 236025391266784226457,
   unpack 66 1 57105903371899194184,
   unpack 61 1 440460817665876425,
   unpack 57 1 7042746496866433,
   unpack 56 1 15089085631052139,
   unpack 51 1 1711088831669433,
   unpack 50 1 142377236515650,
   unpack 45 1 26814807431206,
   unpack 45 1 3760223971697,
   unpack 71 1 338079453157159234763,
   unpack 65 1 31520442408652211986,
   unpack 59 1 465659869979778965,
   unpack 55 1 27036679363343806,
   unpack 52 1 82912483470322,
   unpack 50 1 1040686207118272,
   unpack 47 1 30793428240155,
   unpack 46 1 56068557906082,
   unpack 40 1 1058004689869,
   unpack 42 1 3832152454542,
   unpack 70 1 159701914635142273684,
   unpack 60 1 919151338644125436,
   unpack 58 1 29226306412667639,
   unpack 54 1 3756950898441757,
   unpack 52 1 898254372826500,
   unpack 40 1 999847561450,
   unpack 47 1 27771045529948,
   unpack 42 1 3942148988769,
   unpack 42 1 455333223926,
   unpack 38 1 223448875718,
   unpack 39 1 99116504956,
   unpack 68 1 10450125459915266428,
   unpack 61 1 1784678772050559444,
   unpack 54 1 3276510019924007,
   unpack 53 1 7849866564287403,
   unpack 48 1 225140135504571,
   unpack 48 1 228403977124770,
   unpack 44 1 3404755899537,
   unpack 43 1 8465948970410,
   unpack 39 1 52407913255,
   unpack 39 1 487305646805,
   unpack 35 1 1822535176,
   unpack 36 1 54897426080,
   unpack 67 1 18728327894729556130,
   unpack 58 1 246133893492579559,
   unpack 56 1 3904805917175750,
   unpack 47 1 117953163491853,
   unpack 49 1 97327492486450,
   unpack 45 1 30107468793390,
   unpack 45 1 7250756870862,
   unpack 41 1 1885863574084,
   unpack 40 1 77295960037,
   unpack 36 1 53615642567,
   unpack 36 1 7215067269,
   unpack 32 1 3754282295,
   unpack 33 1 1385284212,
   unpack 66 1 17599993392390374580,
   unpack 58 1 241781146505825214,
   unpack 54 1 23175408065082,
   unpack 52 1 3409501464232947,
   unpack 47 1 34200808361629,
   unpack 46 1 62227471143107,
   unpack 43 1 1198498466693,
   unpack 41 1 2174962175370,
   unpack 38 1 19313186082,
   unpack 37 1 108931680469,
   unpack 33 1 158699814,
   unpack 33 1 7747952661,
   unpack 30 1 190245555,
   unpack 30 1 988808456,
   unpack 64 1 806523455651584958,
   unpack 58 1 227880400167396481,
   unpack 55 1 8072166740901992,
   unpack 50 1 973973570544984,
   unpack 48 1 53611461722690,
   unpack 45 1 31236604438451,
   unpack 43 1 1089074080986,
   unpack 40 1 956689716458,
   unpack 38 1 25179320174,
   unpack 34 1 14699196599,
   unpack 34 1 3230053677,
   unpack 31 1 1722217681,
   unpack 31 1 410828044,
   unpack 28 1 211077598,
   unpack 28 1 18396451,
   unpack 63 1 1958834312934488132,
   unpack 58 1 228526773760741392,
   unpack 54 1 4232934357687373,
   unpack 50 1 1072015184519410,
   unpack 47 1 16208081368255,
   unpack 45 1 30768240850649,
   unpack 42 1 336649638890,
   unpack 40 1 924476965807,
   unpack 37 1 30963222728,
   unpack 34 1 17162813174,
   unpack 32 1 958366696,
   unpack 31 1 1969597225,
   unpack 29 1 118306597,
   unpack 29 1 465808166,
   unpack 25 1 7959261,
   unpack 27 1 122496032,
   unpack 62 1 824703005843078334,
   unpack 57 1 135275309870032874,
   unpack 53 1 1047924355424001,
   unpack 50 1 850514320854563,
   unpack 47 1 17355655918795,
   unpack 45 1 26467115142897,
   unpack 42 1 652717956122,
   unpack 39 1 500722831248,
   unpack 36 1 178889853,
   unpack 32 1 3747604576,
   unpack 32 1 476898797,
   unpack 28 1 253642390,
   unpack 30 1 222758168,
   unpack 27 1 104940340,
   unpack 28 1 55690435,
   unpack 24 1 16755628,
   unpack 26 1 909583,
   unpack 61 1 405917243705300792,
   unpack 57 1 119862747493377225,
   unpack 53 1 1896032666320260,
   unpack 49 1 505710575676585,
   unpack 47 1 33059853597654,
   unpack 44 1 15503141157337,
   unpack 42 1 1094596015444,
   unpack 39 1 446054343168,
   unpack 36 1 13146617828,
   unpack 33 1 7172827316,
   unpack 30 1 141319399,
   unpack 30 1 957979262,
   unpack 26 1 3278120,
   unpack 29 1 407619051,
   unpack 23 1 1056320,
   unpack 27 1 113962773,
   unpack 21 1 337397,
   unpack 26 1 57445298,
   unpack 61 1 519230075114527379,
   unpack 57 1 111377873083201822,
   unpack 52 1 448551955891804,
   unpack 49 1 458533210868568,
   unpack 46 1 6005302202997,
   unpack 44 1 13354907841002,
   unpack 41 1 313247173510,
   unpack 38 1 248702147954,
   unpack 35 1 1607617329,
   unpack 32 1 3457861639,
   unpack 31 1 270834263,
   unpack 28 1 241589664,
   unpack 29 1 104253641,
   unpack 27 1 117948681,
   unpack 27 1 22139354,
   unpack 25 1 30602668,
   unpack 26 1 14606030,
   unpack 23 1 8228500,
   unpack 25 1 3541126,
   unpack 60 1 32511520950138071,
   unpack 56 1 71351950680089948,
   unpack 52 1 526257224357747,
   unpack 49 1 426275911399934,
   unpack 46 1 12672247835427,
   unpack 43 1 7520208102467,
   unpack 40 1 32010853153,
   unpack 37 1 129318223467,
   unpack 34 1 2784822553,
   unpack 32 1 3569175688,
   unpack 29 1 44446990,
   unpack 30 1 873589417,
   unpack 28 1 55133751,
   unpack 28 1 243933834,
   unpack 25 1 4284367,
   unpack 26 1 66000745,
   unpack 24 1 647565,
   unpack 26 1 52215735,
   unpack 21 1 230082,
   unpack 24 1 14429810,
   unpack 61 1 459933502257743895,
   unpack 56 1 69298067756197437,
   unpack 52 1 206097909134298,
   unpack 49 1 436296739723240,
   unpack 46 1 15208605842579,
   unpack 42 1 4361359597906,
   unpack 40 1 186016851269,
   unpack 36 1 60530216705,
   unpack 33 1 1588076663,
   unpack 29 1 410888644,
   unpack 30 1 59756925,
   unpack 29 1 485818754,
   unpack 29 1 100122682,
   unpack 28 1 212315245,
   unpack 27 1 27988892,
   unpack 26 1 52632707,
   unpack 26 1 14514676,
   unpack 24 1 15151903,
   unpack 25 1 4168725,
   unpack 23 1 7586298,
   unpack 24 1 1337078,
   unpack 61 1 375264855322672538,
   unpack 57 1 110774017910708760,
   unpack 53 1 2099334081675510,
   unpack 49 1 471981608910749,
   unpack 46 1 15732796556098,
   unpack 42 1 4355721547915,
   unpack 40 1 273711314000,
   unpack 36 1 59551343893,
   unpack 32 1 804262208,
   unpack 30 1 851461616,
   unpack 29 1 63424595,
   unpack 30 1 871884714,
   unpack 29 1 114300288,
   unpack 29 1 407417220,
   unpack 26 1 3680564,
   unpack 27 1 102815817,
   unpack 26 1 12397295,
   unpack 26 1 51377436,
   unpack 24 1 2914674,
   unpack 24 1 14070693,
   unpack 24 1 642082,
   unpack 25 1 27990714,
   unpack 62 1 451974128635872234,
   unpack 57 1 128216623423257118,
   unpack 53 1 1354373374506944,
   unpack 49 1 491541982430086,
   unpack 46 1 12776571692172,
   unpack 43 1 6601734965589,
   unpack 40 1 127280647921,
   unpack 36 1 60466348890,
   unpack 34 1 2251069628,
   unpack 30 1 122240736,
   unpack 30 1 139802611,
   unpack 29 1 477600514,
   unpack 30 1 242976603,
   unpack 29 1 466885387,
   unpack 28 1 23127224,
   unpack 27 1 126015609,
   unpack 27 1 8200252,
   unpack 26 1 60531800,
   unpack 26 1 9775241,
   unpack 20 1 153132,
   unpack 24 1 14724952,
   unpack 25 1 1229529,
   unpack 25 1 29405783,
   unpack 64 1 4421330232810300536,
   unpack 58 1 243984025739591731,
   unpack 53 1 717059339607697,
   unpack 49 1 556365667928399,
   unpack 46 1 15591314579220,
   unpack 43 1 8254920699979,
   unpack 40 1 56458479669,
   unpack 38 1 242698802287,
   unpack 34 1 1636463082,
   unpack 32 1 3644534018,
   unpack 28 1 239608448,
   unpack 30 1 938228433,
   unpack 30 1 219005752,
   unpack 30 1 926092677,
   unpack 29 1 90916629,
   unpack 29 1 414995674,
   unpack 28 1 22422684,
   unpack 28 1 226798207,
   unpack 27 1 4245157,
   unpack 27 1 105851555,
   unpack 27 1 18428695,
   unpack 27 1 113140413,
   unpack 26 1 16434865,
   unpack 27 1 32253254,
   unpack 65 1 6150208765663695990,
   unpack 59 1 478183841615950170,
   unpack 54 1 2667108311788968,
   unpack 50 1 929086391059305,
   unpack 46 1 2440998521326,
   unpack 44 1 14323029046270,
   unpack 41 1 6515950527,
   unpack 39 1 488132575532,
   unpack 36 1 2490175079,
   unpack 34 1 14199489187,
   unpack 30 1 62750442,
   unpack 29 1 502109106,
   unpack 29 1 38365055,
   unpack 30 1 997384169,
   unpack 30 1 118779136,
   unpack 29 1 530508933,
   unpack 29 1 40944749,
   unpack 29 1 415698191,
   unpack 29 1 92348601,
   unpack 28 1 244205283,
   unpack 27 1 2567685,
   unpack 27 1 118624726,
   unpack 28 1 65583862,
   unpack 29 1 501255765,
   unpack 29 1 35722578,
   unpack 66 1 9517122928619834444,
   unpack 60 1 954390896276073068,
   unpack 55 1 3388960093642953,
   unpack 51 1 2150090786798905,
   unpack 48 1 52656285542735,
   unpack 45 1 31314169062655,
   unpack 43 1 1418085052292,
   unpack 41 1 1830700215935,
   unpack 38 1 7479656812,
   unpack 36 1 66690364857,
   unpack 34 1 1908489654,
   unpack 31 1 1886959975,
   unpack 30 1 877786677,
   unpack 30 1 241403051,
   unpack 30 1 146722817,
   unpack 30 1 986810320,
   unpack 30 1 143132930,
   unpack 28 1 259585497,
   unpack 29 1 117954011,
   unpack 30 1 808655919,
   unpack 29 1 94912300,
   unpack 27 1 122401097,
   unpack 29 1 531594963,
   unpack 29 1 36287823,
   unpack 31 1 298555236,
   unpack 32 1 3316840528,
   unpack 67 1 28437789152999968115,
   unpack 61 1 2101353730461474197,
   unpack 57 1 26048803321069460,
   unpack 53 1 8740052301507475,
   unpack 50 1 87038678559348,
   unpack 47 1 131565908075914,
   unpack 45 1 5123197537094,
   unpack 43 1 8065856618239,
   unpack 41 1 210327288186,
   unpack 39 1 483962997970,
   unpack 37 1 4107174158,
   unpack 36 1 52158787974,
   unpack 31 1 464646125,
   unpack 34 1 3863662157,
   unpack 33 1 7330808336,
   unpack 30 1 903848169,
   unpack 32 1 56890212,
   unpack 32 1 3323880656,
   unpack 31 1 1975373100,
   unpack 32 1 432505717,
   unpack 31 1 441738783,
   unpack 34 1 13067211669,
   unpack 33 1 644085307,
   unpack 34 1 675194145,
   unpack 36 1 58646611871,
   unpack 37 1 31624391021,
   unpack 37 1 118976743713,
   unpack 69 1 61412286990131523417,
   unpack 63 1 8044710865534538865,
   unpack 59 1 87327844588887976,
   unpack 56 1 58358380526046251,
   unpack 53 1 1393741391398791,
   unpack 50 1 1005837027264105,
   unpack 47 1 2886544151294,
   unpack 46 1 53111820920618,
   unpack 44 1 3601887078905,
   unpack 42 1 3597560800340,
   unpack 40 1 41008925946,
   unpack 40 1 865208272175,
   unpack 39 1 8792443347,
   unpack 39 1 519216753556,
   unpack 39 1 49219299873,
   unpack 39 1 487410721381,
   unpack 39 1 62988466819,
   unpack 39 1 489595721985,
   unpack 39 1 59185767986,
   unpack 39 1 486622645380,
   unpack 39 1 70317559312,
   unpack 39 1 493656447585,
   unpack 39 1 9559612271,
   unpack 40 1 849841428747,
   unpack 39 1 19410717125,
   unpack 39 1 470962470981,
   unpack 39 1 84111664577,
   unpack 38 1 35442728355]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 43 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 43 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 43 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 43 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 43 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 43 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 43 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 43 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 43 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 43 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 43 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 43 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 43 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 43 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 43 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 43 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 43 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 43 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 43 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 43 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 43 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 43 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 43 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 43 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 43 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 43 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 43 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 43 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 43 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 43 := by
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
  · exact line28

end FermionOffset.Pt28s43

namespace FermionOffset.Pt28s44

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 111 1 2298074214633706907132624082305024

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 106 1 19492055311760497957036565710392,
   unpack 100 1 213628266837167033325934433032,
   unpack 94 1 17200653590276731732216045481,
   unpack 97 1 36570431936720032212373979529,
   unpack 88 1 9166928448546106172296241,
   unpack 86 1 193031501552173391467372,
   unpack 91 1 508480340570196608700609978,
   unpack 87 1 125301017091512487858638996,
   unpack 82 1 200169368637384944293811,
   unpack 77 1 119859904203961637494262,
   unpack 90 1 65176631356542450624330533,
   unpack 83 1 9355931112000874912475364,
   unpack 80 1 276177096545474874512240,
   unpack 72 1 370008934979809291913,
   unpack 71 1 550268661698389933209,
   unpack 87 1 25392348881318672605645186,
   unpack 82 1 3866062143582281223941274,
   unpack 75 1 2879204530167839796239,
   unpack 72 1 4235717068369537437046,
   unpack 69 1 491991453283451932495,
   unpack 67 1 125395834129395562681,
   unpack 84 1 541571396159263578679253,
   unpack 79 1 468361125209580696748201,
   unpack 73 1 334192919922575807612,
   unpack 68 1 41509729093752929808,
   unpack 66 1 15833983535861855088,
   unpack 64 1 14043942339369449349,
   unpack 61 1 448553497398907724,
   unpack 82 1 679783723631537704632290,
   unpack 76 1 71261075856550548912492,
   unpack 70 1 1094574392303315124787,
   unpack 67 1 130368513698526350354,
   unpack 62 1 4416488422502754131,
   unpack 62 1 4091066219850459649,
   unpack 56 1 67160090230409372,
   unpack 56 1 71241772869298907,
   unpack 80 1 91401325869489152088809,
   unpack 71 1 2184719470944030000682,
   unpack 67 1 1298491879935368877,
   unpack 64 1 2896990319035097847,
   unpack 62 1 289008727728029262,
   unpack 54 1 14394068045922425,
   unpack 57 1 28859789725567076,
   unpack 51 1 362478341679942,
   unpack 52 1 687897945270487,
   unpack 78 1 63366022598036096965282,
   unpack 71 1 2292061778274199297061,
   unpack 66 1 61492251375328780368,
   unpack 62 1 4218052927959178340,
   unpack 57 1 2931350247746347,
   unpack 57 1 122706667206695375,
   unpack 53 1 2163167012634889,
   unpack 52 1 4312336491080263,
   unpack 47 1 106563536859167,
   unpack 49 1 430147759853879,
   unpack 77 1 35610190355330429556383,
   unpack 66 1 714103880105232961,
   unpack 65 1 7116454125073028813,
   unpack 60 1 171732775135093352,
   unpack 58 1 30043185654717075,
   unpack 52 1 265135631839902,
   unpack 53 1 432781767188348,
   unpack 48 1 262817825736240,
   unpack 49 1 104003967957398,
   unpack 45 1 26450248936920,
   unpack 45 1 3490383489204,
   unpack 75 1 6335067006188164255908,
   unpack 67 1 124082477886064829478,
   unpack 62 1 1145037824062443336,
   unpack 60 1 920977341338939707,
   unpack 55 1 33244167189950097,
   unpack 54 1 16652242092276874,
   unpack 50 1 144531492897551,
   unpack 50 1 901766402379779,
   unpack 46 1 13294596212662,
   unpack 45 1 34506395783295,
   unpack 42 1 1093144991897,
   unpack 42 1 3583608159845,
   unpack 74 1 4326120675870325286727,
   unpack 65 1 28117599145821600689,
   unpack 63 1 1658377247566107918,
   unpack 56 1 56136657099459528,
   unpack 55 1 1909211309335651,
   unpack 51 1 2090263533287427,
   unpack 51 1 200482755659435,
   unpack 47 1 135450935975348,
   unpack 47 1 30956177532333,
   unpack 42 1 3300021370176,
   unpack 42 1 291133717955,
   unpack 37 1 131631384641,
   unpack 39 1 87700222009,
   unpack 72 1 963822382304716907124,
   unpack 65 1 32212377953423607309,
   unpack 61 1 374433907375039240,
   unpack 58 1 255145316767258298,
   unpack 53 1 1397751232463871,
   unpack 53 1 6862866391458789,
   unpack 49 1 2214948403396,
   unpack 48 1 234993941213513,
   unpack 45 1 7266752547023,
   unpack 43 1 7195314272229,
   unpack 40 1 274534887691,
   unpack 39 1 493730440294,
   unpack 36 1 16436081883,
   unpack 36 1 67109608820,
   unpack 71 1 375865653278526648133,
   unpack 65 1 28366882205429762951,
   unpack 61 1 345040172634287282,
   unpack 57 1 112699251315240014,
   unpack 54 1 1135162454096861,
   unpack 51 1 2235263182651279,
   unpack 49 1 3318352819746,
   unpack 47 1 107587326003992,
   unpack 44 1 626486307221,
   unpack 41 1 1655435461295,
   unpack 40 1 198801601329,
   unpack 36 1 59604183309,
   unpack 37 1 21554167670,
   unpack 33 1 7338358744,
   unpack 35 1 6495021256,
   unpack 69 1 63775759579901537897,
   unpack 64 1 17873890991738365327,
   unpack 60 1 182069144965647292,
   unpack 57 1 117954029782922012,
   unpack 54 1 4328211522664062,
   unpack 51 1 2204979867551219,
   unpack 49 1 121644200384740,
   unpack 46 1 66671465333543,
   unpack 43 1 1531558947332,
   unpack 41 1 1729573410845,
   unpack 37 1 26073388471,
   unpack 37 1 136703902618,
   unpack 33 1 106691881,
   unpack 35 1 34190374930,
   unpack 31 1 421173312,
   unpack 34 1 13416245513,
   unpack 68 1 23654243030291437820,
   unpack 64 1 15956594580194287426,
   unpack 59 1 19568884609550493,
   unpack 56 1 63856697485184540,
   unpack 53 1 190822184346636,
   unpack 51 1 1841074771861715,
   unpack 48 1 8494603492518,
   unpack 46 1 53259528318866,
   unpack 43 1 1430191772307,
   unpack 36 1 57043631534,
   unpack 38 1 2721011534,
   unpack 34 1 2185244506,
   unpack 36 1 8446336566,
   unpack 32 1 3613732842,
   unpack 34 1 1705344325,
   unpack 30 1 1011520810,
   unpack 33 1 1619912976,
   unpack 68 1 69511218128907952678,
   unpack 63 1 8959167861232827119,
   unpack 59 1 70496299877826691,
   unpack 56 1 57582509371980061,
   unpack 53 1 1340069435324703,
   unpack 50 1 1090086764601531,
   unpack 48 1 49110378851527,
   unpack 45 1 31927161495496,
   unpack 42 1 739560365232,
   unpack 39 1 523544849730,
   unpack 35 1 1334109579,
   unpack 36 1 64778229836,
   unpack 33 1 1838664971,
   unpack 35 1 26884178915,
   unpack 30 1 119174561,
   unpack 33 1 7452332135,
   unpack 29 1 101748426,
   unpack 32 1 3724866686,
   unpack 67 1 24000570818558977493,
   unpack 63 1 7616856066882145392,
   unpack 59 1 112260777618740126,
   unpack 55 1 36006306941295597,
   unpack 53 1 2134032997054247,
   unpack 50 1 937864584702124,
   unpack 47 1 6540290492004,
   unpack 45 1 26613178923346,
   unpack 41 1 13017816367,
   unpack 38 1 233404338288,
   unpack 37 1 19099659734,
   unpack 35 1 27697832954,
   unpack 35 1 4941034276,
   unpack 33 1 8387616956,
   unpack 33 1 884752163,
   unpack 31 1 2001473328,
   unpack 32 1 784974962,
   unpack 30 1 833770807,
   unpack 31 1 285341751,
   unpack 67 1 26137562193903089391,
   unpack 63 1 7542378766490979302,
   unpack 59 1 124566553058442351,
   unpack 55 1 33176044996470797,
   unpack 52 1 423529529823787,
   unpack 49 1 530029681985593,
   unpack 47 1 28759724662581,
   unpack 44 1 13543827207780,
   unpack 40 1 170331032294,
   unpack 38 1 232909826577,
   unpack 35 1 1797770385,
   unpack 36 1 58221342633,
   unpack 34 1 302330994,
   unpack 34 1 16502516184,
   unpack 32 1 1005626813,
   unpack 33 1 6637698584,
   unpack 31 1 418129273,
   unpack 32 1 3429607171,
   unpack 29 1 41274495,
   unpack 30 1 956760558,
   unpack 67 1 10629824069434688555,
   unpack 63 1 7308307839131396539,
   unpack 59 1 103539133316556114,
   unpack 55 1 31493052156446375,
   unpack 52 1 702420145926252,
   unpack 49 1 440428429140879,
   unpack 46 1 6745005966962,
   unpack 42 1 3923352924521,
   unpack 39 1 80076932260,
   unpack 35 1 7309520923,
   unpack 37 1 28823127307,
   unpack 35 1 30484789225,
   unpack 35 1 2198461563,
   unpack 34 1 13609331073,
   unpack 33 1 1301724803,
   unpack 32 1 3842984445,
   unpack 32 1 499466537,
   unpack 31 1 1722034640,
   unpack 31 1 304535936,
   unpack 30 1 1022463585,
   unpack 31 1 307913979,
   unpack 68 1 70085894940667141671,
   unpack 63 1 7326262953666469397,
   unpack 59 1 94924371242243397,
   unpack 55 1 33403774558700894,
   unpack 52 1 989464072564720,
   unpack 49 1 435174190052136,
   unpack 46 1 14174859805106,
   unpack 42 1 4139866485753,
   unpack 38 1 38504645150,
   unpack 36 1 62610239347,
   unpack 35 1 5897045054,
   unpack 36 1 61199713755,
   unpack 35 1 4771970649,
   unpack 35 1 28160872648,
   unpack 33 1 1246372436,
   unpack 33 1 7778540013,
   unpack 32 1 386065973,
   unpack 32 1 3791776470,
   unpack 30 1 38258279,
   unpack 30 1 962168139,
   unpack 29 1 74994590,
   unpack 31 1 1733965457,
   unpack 69 1 33237271701385821059,
   unpack 63 1 8646199399686368141,
   unpack 59 1 50193932897842775,
   unpack 55 1 32431020861889973,
   unpack 52 1 739949438728455,
   unpack 48 1 267245388861232,
   unpack 46 1 1386577158431,
   unpack 42 1 3463645509541,
   unpack 41 1 324435394554,
   unpack 37 1 12890097718,
   unpack 37 1 33185326731,
   unpack 36 1 54242299465,
   unpack 36 1 9586599761,
   unpack 35 1 33015634236,
   unpack 35 1 7334242625,
   unpack 34 1 14316298411,
   unpack 34 1 3859285745,
   unpack 33 1 6636483640,
   unpack 32 1 680556787,
   unpack 28 1 209382495,
   unpack 31 1 1889808043,
   unpack 32 1 411376608,
   unpack 32 1 3714450959,
   unpack 70 1 41750371503399293733,
   unpack 64 1 16673863108022458155,
   unpack 60 1 276084519589866478,
   unpack 55 1 35293031749257735,
   unpack 52 1 747605183294386,
   unpack 50 1 854573394863305,
   unpack 46 1 1399877530234,
   unpack 44 1 17091810288474,
   unpack 40 1 124364161453,
   unpack 39 1 469481729283,
   unpack 35 1 30927381346,
   unpack 36 1 65541843583,
   unpack 36 1 8635715980,
   unpack 36 1 60150210581,
   unpack 35 1 2302955851,
   unpack 35 1 28026952102,
   unpack 34 1 425111992,
   unpack 34 1 15387949597,
   unpack 34 1 4238121734,
   unpack 33 1 7413251527,
   unpack 33 1 1343599485,
   unpack 33 1 6938470909,
   unpack 32 1 596092627,
   unpack 33 1 879946929,
   unpack 71 1 169418180026472758771,
   unpack 65 1 31804540989280009924,
   unpack 60 1 123131883468891778,
   unpack 56 1 61821059445277226,
   unpack 53 1 1951748331985515,
   unpack 51 1 1742367727925568,
   unpack 47 1 6166362458078,
   unpack 46 1 56150661127294,
   unpack 42 1 110679967141,
   unpack 40 1 1047061354317,
   unpack 37 1 4697694604,
   unpack 36 1 58214288025,
   unpack 36 1 3584826856,
   unpack 36 1 66493116375,
   unpack 36 1 1952974259,
   unpack 36 1 56328536865,
   unpack 35 1 1642686476,
   unpack 35 1 27968470101,
   unpack 35 1 8054901717,
   unpack 34 1 13449244744,
   unpack 31 1 149860203,
   unpack 33 1 174632418,
   unpack 29 1 74323464,
   unpack 34 1 16895812776,
   unpack 33 1 944494248,
   unpack 72 1 411572392052099245751,
   unpack 66 1 61720749945375895947,
   unpack 61 1 170139075840161666,
   unpack 57 1 143662522491832759,
   unpack 54 1 1432450315657893,
   unpack 52 1 3658817459316271,
   unpack 49 1 27573421956539,
   unpack 47 1 127391213635974,
   unpack 45 1 7340295011612,
   unpack 43 1 6974504310747,
   unpack 40 1 77486086783,
   unpack 38 1 235497306595,
   unpack 35 1 33646907608,
   unpack 37 1 28447191462,
   unpack 35 1 7052933682,
   unpack 36 1 64213637949,
   unpack 36 1 15415095048,
   unpack 33 1 7357013772,
   unpack 34 1 3732292504,
   unpack 34 1 17122675575,
   unpack 34 1 115005846,
   unpack 33 1 1065208472,
   unpack 35 1 32551608967,
   unpack 35 1 5411624185,
   unpack 35 1 3548216130,
   unpack 37 1 112771047972,
   unpack 73 1 2102287185004267316786,
   unpack 67 1 136518407670839254952,
   unpack 63 1 1607638085825930544,
   unpack 60 1 898588108763229429,
   unpack 57 1 33718988942348282,
   unpack 54 1 13911627192958350,
   unpack 51 1 12264961217594,
   unpack 49 1 558839203493513,
   unpack 47 1 14176509411841,
   unpack 45 1 33750745472829,
   unpack 44 1 4187608850447,
   unpack 41 1 2147580203618,
   unpack 39 1 97420601241,
   unpack 38 1 52042069658,
   unpack 37 1 127337626233,
   unpack 39 1 453309940238,
   unpack 39 1 928269804,
   unpack 39 1 469342308245,
   unpack 38 1 48438361990,
   unpack 37 1 134768789028,
   unpack 39 1 63906480607,
   unpack 40 1 924834547505,
   unpack 39 1 4718182998,
   unpack 40 1 273236528760,
   unpack 42 1 3341077112252,
   unpack 42 1 163653885545,
   unpack 43 1 7798768370036,
   unpack 75 1 1625391911067136380733,
   unpack 69 1 547377519710882548894,
   unpack 65 1 4734505751582935417,
   unpack 62 1 4139063497435680219,
   unpack 59 1 16893240176944107,
   unpack 56 1 66974560554333123,
   unpack 54 1 3848718519912461,
   unpack 52 1 3817885156327267,
   unpack 50 1 170634836429586,
   unpack 48 1 219553506187864,
   unpack 46 1 1586649886246,
   unpack 46 1 56179423967840,
   unpack 45 1 1090349441074,
   unpack 45 1 34013800220126,
   unpack 45 1 2319138452523,
   unpack 45 1 31249909300101,
   unpack 45 1 4359302641790,
   unpack 45 1 30669496293158,
   unpack 45 1 4660519419422,
   unpack 45 1 30195726732507,
   unpack 45 1 5706021786216,
   unpack 45 1 29200931446828,
   unpack 45 1 4657793850148,
   unpack 45 1 31878188711666,
   unpack 45 1 3148989780540,
   unpack 45 1 30533967791160,
   unpack 45 1 4875926023685,
   unpack 45 1 28266266191310]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 44 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 44 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 44 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 44 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 44 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 44 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 44 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 44 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 44 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 44 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 44 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 44 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 44 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 44 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 44 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 44 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 44 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 44 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 44 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 44 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 44 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 44 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 44 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 44 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 44 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 44 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 44 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 44 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 44 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 44 := by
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
  · exact line28

end FermionOffset.Pt28s44

namespace FermionOffset.Pt28s45

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 108 1 262259276829213363391578010288128

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 102 1 455320868745675014571224496207,
   unpack 97 1 36377649721797803619861203989,
   unpack 91 1 2026661091442235776754227266,
   unpack 93 1 504672676548159896269888858,
   unpack 85 1 2886799285403070356948580,
   unpack 83 1 1216712830501011721335635,
   unpack 87 1 7010121050447865182122049,
   unpack 83 1 9374343303268414437090393,
   unpack 79 1 84441348606332397095243,
   unpack 74 1 15007260993653718979463,
   unpack 87 1 20892169797570666342891660,
   unpack 80 1 1026750598166615899912891,
   unpack 76 1 3277735892342607472630,
   unpack 69 1 47971731188446854403,
   unpack 67 1 12277789186831832139,
   unpack 84 1 4248151349858840502420962,
   unpack 78 1 291461383599054498558115,
   unpack 71 1 141484507372414547508,
   unpack 69 1 521237174705068738841,
   unpack 66 1 60199432990580736736,
   unpack 64 1 14164401057732142904,
   unpack 81 1 403734269722202905692888,
   unpack 75 1 33615542006558799499673,
   unpack 70 1 139818810178212090086,
   unpack 65 1 6418574454603979233,
   unpack 62 1 297748036338428115,
   unpack 60 1 976312268979595916,
   unpack 57 1 2858410112557941,
   unpack 79 1 150730378761339516199567,
   unpack 73 1 7886012230151735362278,
   unpack 67 1 124131074260821783207,
   unpack 64 1 14302937695096649441,
   unpack 58 1 230240216384404302,
   unpack 59 1 443958657675851781,
   unpack 51 1 1770245416291343,
   unpack 53 1 7749348033988357,
   unpack 77 1 34002392252049514638011,
   unpack 67 1 118310346784936493900,
   unpack 63 1 472554369282718705,
   unpack 59 1 32081133466655678,
   unpack 59 1 119233786658840150,
   unpack 51 1 1702629109170895,
   unpack 53 1 128930584928132,
   unpack 48 1 48647812720455,
   unpack 49 1 124225012110729,
   unpack 74 1 1879543107308827289507,
   unpack 68 1 223532262902175499502,
   unpack 62 1 3944561264327052712,
   unpack 59 1 448695276392872032,
   unpack 54 1 4032638222718901,
   unpack 53 1 8795771627910113,
   unpack 49 1 78580858304229,
   unpack 49 1 460737070165152,
   unpack 42 1 669642408667,
   unpack 45 1 29098607225293,
   unpack 73 1 1012948175488788180260,
   unpack 65 1 7608732530987002821,
   unpack 62 1 1023511650084365292,
   unpack 56 1 3743533772640283,
   unpack 55 1 8993667831808016,
   unpack 49 1 132462720881198,
   unpack 50 1 193612201899954,
   unpack 44 1 16351337537500,
   unpack 45 1 1982195307672,
   unpack 40 1 1015804518973,
   unpack 41 1 127723506965,
   unpack 72 1 1013058923683735982909,
   unpack 63 1 7909265764685681930,
   unpack 58 1 14590622414801977,
   unpack 57 1 111541751082816981,
   unpack 53 1 7098494680020523,
   unpack 51 1 1984874003618081,
   unpack 46 1 10756778152736,
   unpack 46 1 67783449593168,
   unpack 42 1 171449252872,
   unpack 42 1 3407638991462,
   unpack 38 1 61151619608,
   unpack 38 1 223744069332,
   unpack 70 1 45633000934762609842,
   unpack 62 1 3545352262434155855,
   unpack 60 1 243827336938836714,
   unpack 51 1 360777226001170,
   unpack 52 1 804974522733499,
   unpack 48 1 216958303874924,
   unpack 48 1 56678064384688,
   unpack 43 1 8737997577037,
   unpack 43 1 907755176177,
   unpack 35 1 5582277036,
   unpack 39 1 127722536325,
   unpack 33 1 1674598861,
   unpack 35 1 484973706,
   unpack 68 1 13406034324069307679,
   unpack 62 1 4118002321892440450,
   unpack 58 1 70301438029529863,
   unpack 55 1 28859574481987655,
   unpack 49 1 133062312322948,
   unpack 49 1 500424679785275,
   unpack 46 1 12598617656475,
   unpack 44 1 16637677150556,
   unpack 41 1 418044455582,
   unpack 39 1 460166062488,
   unpack 34 1 744598325,
   unpack 36 1 52601076640,
   unpack 32 1 817127859,
   unpack 33 1 7950151467,
   unpack 67 1 20385838693532311829,
   unpack 62 1 3608641736123347092,
   unpack 58 1 59700136712871948,
   unpack 53 1 7595763085913490,
   unpack 51 1 464158300534930,
   unpack 48 1 250756537913945,
   unpack 46 1 13152993541963,
   unpack 43 1 7552982497387,
   unpack 41 1 468744744157,
   unpack 34 1 15397909210,
   unpack 36 1 5979416982,
   unpack 29 1 75158827,
   unpack 34 1 4245928845,
   unpack 31 1 1669014069,
   unpack 32 1 1017401454,
   unpack 65 1 1331751429357016264,
   unpack 61 1 1947628100310634802,
   unpack 57 1 30782350233049703,
   unpack 53 1 8296368264374817,
   unpack 50 1 151034722688349,
   unpack 48 1 232754049019582,
   unpack 45 1 4035844616747,
   unpack 43 1 6798157851214,
   unpack 39 1 52887953143,
   unpack 37 1 103926782888,
   unpack 33 1 1786105765,
   unpack 34 1 13570556295,
   unpack 31 1 283420596,
   unpack 32 1 3892922091,
   unpack 24 1 15786140,
   unpack 30 1 1040218046,
   unpack 64 1 1369612720251576509,
   unpack 60 1 1075433196012142304,
   unpack 56 1 11722845230649305,
   unpack 53 1 6774237878563238,
   unpack 50 1 190337815436060,
   unpack 47 1 133010809304330,
   unpack 45 1 7059729867824,
   unpack 42 1 3693356087093,
   unpack 39 1 80097661083,
   unpack 34 1 13291097731,
   unpack 34 1 640826082,
   unpack 29 1 452397047,
   unpack 32 1 104936394,
   unpack 30 1 910082806,
   unpack 31 1 475247190,
   unpack 26 1 63843283,
   unpack 29 1 22181844,
   unpack 64 1 3020001092175105092,
   unpack 60 1 964824207578828350,
   unpack 56 1 16666475357902889,
   unpack 52 1 3930538891097540,
   unpack 50 1 278320949726361,
   unpack 47 1 115329967774666,
   unpack 44 1 1170838507190,
   unpack 42 1 3319332684945,
   unpack 38 1 31813859477,
   unpack 35 1 33249693587,
   unpack 29 1 491254042,
   unpack 33 1 7302013224,
   unpack 29 1 18545059,
   unpack 31 1 2076645924,
   unpack 27 1 105659512,
   unpack 30 1 817466170,
   unpack 18 1 233322,
   unpack 29 1 426238712,
   unpack 64 1 4110306025652818091,
   unpack 60 1 871618799457310811,
   unpack 55 1 3125669750806566,
   unpack 52 1 3795172528131868,
   unpack 49 1 64054270351092,
   unpack 46 1 65710333635613,
   unpack 44 1 3445614333448,
   unpack 41 1 1726909365347,
   unpack 38 1 57213150205,
   unpack 31 1 1673142343,
   unpack 34 1 3745114298,
   unpack 30 1 947830843,
   unpack 32 1 981120253,
   unpack 30 1 989967573,
   unpack 30 1 243980527,
   unpack 27 1 122504422,
   unpack 29 1 116053654,
   unpack 23 1 6356440,
   unpack 28 1 61917365,
   unpack 63 1 1407367639513550281,
   unpack 59 1 529601235568371755,
   unpack 55 1 3396545337653698,
   unpack 52 1 3472522431021075,
   unpack 49 1 119867308583421,
   unpack 46 1 56084710642148,
   unpack 43 1 1133219060735,
   unpack 40 1 863979604703,
   unpack 35 1 5150435759,
   unpack 34 1 14083025107,
   unpack 30 1 932933685,
   unpack 33 1 6532558092,
   unpack 31 1 409000387,
   unpack 31 1 1878157010,
   unpack 28 1 59268549,
   unpack 29 1 480145217,
   unpack 28 1 63702337,
   unpack 28 1 252875606,
   unpack 27 1 29296039,
   unpack 27 1 108652522,
   unpack 64 1 3565018203979129215,
   unpack 59 1 530518553209632381,
   unpack 55 1 2884143788931872,
   unpack 51 1 2247939551058526,
   unpack 48 1 19308893313464,
   unpack 45 1 30233728467367,
   unpack 43 1 2121361298161,
   unpack 38 1 232301207094,
   unpack 35 1 4601811229,
   unpack 33 1 1801658598,
   unpack 33 1 1167560427,
   unpack 31 1 2104640093,
   unpack 32 1 902414370,
   unpack 30 1 1008499334,
   unpack 29 1 21426545,
   unpack 29 1 428239483,
   unpack 29 1 70600232,
   unpack 27 1 121239409,
   unpack 28 1 43113679,
   unpack 27 1 109075753,
   unpack 28 1 32244193,
   unpack 64 1 978970087483997667,
   unpack 60 1 871259043830196479,
   unpack 55 1 5588483942787089,
   unpack 52 1 3425772142426301,
   unpack 48 1 48737975145860,
   unpack 45 1 30503789104948,
   unpack 42 1 792451479253,
   unpack 39 1 469951530495,
   unpack 34 1 13369646689,
   unpack 34 1 14312877133,
   unpack 30 1 853990963,
   unpack 33 1 6782226135,
   unpack 31 1 206110727,
   unpack 31 1 2005451276,
   unpack 29 1 1299370,
   unpack 29 1 527513289,
   unpack 28 1 1746194,
   unpack 28 1 264479903,
   unpack 26 1 11625431,
   unpack 26 1 63328971,
   unpack 24 1 13118951,
   unpack 27 1 125047512,
   unpack 66 1 8791171545333995453,
   unpack 60 1 932401979407281666,
   unpack 55 1 2290975902173507,
   unpack 51 1 1914676363523218,
   unpack 48 1 31140015380880,
   unpack 45 1 29014251049376,
   unpack 42 1 93187097458,
   unpack 38 1 273352666996,
   unpack 37 1 19402534557,
   unpack 33 1 1396297697,
   unpack 33 1 591034529,
   unpack 32 1 3698270976,
   unpack 32 1 4313328,
   unpack 32 1 3301812833,
   unpack 31 1 217424442,
   unpack 30 1 948408253,
   unpack 30 1 160236478,
   unpack 28 1 237061083,
   unpack 28 1 36459573,
   unpack 27 1 25415241,
   unpack 27 1 130171051,
   unpack 28 1 2792501,
   unpack 28 1 250915644,
   unpack 67 1 22486720358506770093,
   unpack 60 1 1095169516715673874,
   unpack 56 1 14776660423231422,
   unpack 52 1 3381878443630985,
   unpack 48 1 45179541182272,
   unpack 46 1 58055945547948,
   unpack 42 1 41697721754,
   unpack 40 1 1079364048151,
   unpack 37 1 3005509027,
   unpack 35 1 27907466696,
   unpack 30 1 182687968,
   unpack 33 1 6865445503,
   unpack 33 1 2103525838,
   unpack 32 1 4236733442,
   unpack 32 1 842679561,
   unpack 31 1 1994697661,
   unpack 31 1 307013570,
   unpack 30 1 1052750371,
   unpack 30 1 127829245,
   unpack 29 1 519648060,
   unpack 29 1 22406216,
   unpack 29 1 518820728,
   unpack 28 1 62374977,
   unpack 26 1 14924599,
   unpack 68 1 62779547957619944150,
   unpack 61 1 2113227174266648445,
   unpack 56 1 3513953363455899,
   unpack 53 1 6963813018029358,
   unpack 49 1 75393007072403,
   unpack 47 1 109299566414274,
   unpack 44 1 3149537040464,
   unpack 42 1 3585525562775,
   unpack 39 1 100011428942,
   unpack 37 1 110340172412,
   unpack 33 1 1536884278,
   unpack 31 1 1825873215,
   unpack 32 1 892183619,
   unpack 32 1 3697529433,
   unpack 32 1 722250942,
   unpack 31 1 2122929695,
   unpack 31 1 309015366,
   unpack 30 1 883018425,
   unpack 30 1 192328891,
   unpack 29 1 430443358,
   unpack 27 1 114522004,
   unpack 30 1 246254357,
   unpack 27 1 123701190,
   unpack 28 1 212252674,
   unpack 30 1 115509397,
   unpack 69 1 138296208012744606554,
   unpack 62 1 4205040894264440562,
   unpack 58 1 55140517860259716,
   unpack 54 1 16772140033169170,
   unpack 51 1 311672854224346,
   unpack 48 1 234278180608998,
   unpack 46 1 15451179182029,
   unpack 44 1 13615542413831,
   unpack 41 1 282499638683,
   unpack 39 1 482968053356,
   unpack 37 1 22598771915,
   unpack 34 1 15824304669,
   unpack 33 1 7118431607,
   unpack 33 1 1745801483,
   unpack 30 1 113422428,
   unpack 32 1 3969011533,
   unpack 32 1 306489285,
   unpack 31 1 1612623868,
   unpack 29 1 10152812,
   unpack 31 1 1904898792,
   unpack 30 1 61787928,
   unpack 31 1 2002122871,
   unpack 26 1 4290646,
   unpack 32 1 444225107,
   unpack 30 1 50706913,
   unpack 32 1 3435985306,
   unpack 69 1 137212647540836371284,
   unpack 64 1 14071041561003618057,
   unpack 59 1 7088552292447920,
   unpack 56 1 67840045971084266,
   unpack 53 1 530228162994111,
   unpack 50 1 1015932178687759,
   unpack 48 1 69075753012177,
   unpack 46 1 56304019359269,
   unpack 44 1 3430666885016,
   unpack 42 1 3317520849171,
   unpack 40 1 242391049820,
   unpack 38 1 237902968446,
   unpack 35 1 2129543584,
   unpack 31 1 2138414870,
   unpack 36 1 16579519913,
   unpack 36 1 62988556221,
   unpack 36 1 1765542924,
   unpack 36 1 60415809607,
   unpack 36 1 14785670628,
   unpack 36 1 55965781688,
   unpack 36 1 3293126385,
   unpack 37 1 105117232656,
   unpack 36 1 5078456414,
   unpack 31 1 377021257,
   unpack 37 1 111478863851,
   unpack 38 1 43015490038,
   unpack 39 1 462273755440,
   unpack 71 1 274246820924656537563,
   unpack 66 1 56267213435158941311,
   unpack 62 1 1119947274591901483,
   unpack 58 1 280843360440344118,
   unpack 56 1 14956558091875106,
   unpack 53 1 7317337413294763,
   unpack 50 1 148463504797597,
   unpack 48 1 231869241093857,
   unpack 46 1 5635029182546,
   unpack 44 1 16584656982549,
   unpack 43 1 2173963128524,
   unpack 42 1 3554001187491,
   unpack 42 1 885787220529,
   unpack 42 1 3339834772029,
   unpack 41 1 112521679357,
   unpack 41 1 1977431781793,
   unpack 41 1 277650151601,
   unpack 41 1 1902071607908,
   unpack 41 1 304334503910,
   unpack 41 1 1862424675942,
   unpack 41 1 400117366626,
   unpack 41 1 1761516419310,
   unpack 41 1 363756606905,
   unpack 41 1 1906410762255,
   unpack 41 1 230637319398,
   unpack 41 1 2077569471995,
   unpack 42 1 991966003844,
   unpack 38 1 20785018265]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 45 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 45 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 45 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 45 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 45 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 45 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 45 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 45 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 45 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 45 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 45 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 45 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 45 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 45 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 45 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 45 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 45 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 45 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 45 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 45 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 45 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 45 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 45 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 45 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 45 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 45 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 45 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 45 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 45 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 45 := by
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
  · exact line28

end FermionOffset.Pt28s45

namespace FermionOffset.Pt28s46

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 114 1 20384593717069655257060992658440192

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 109 1 123501776857983264853536015758412,
   unpack 103 1 759436075511953484028630404937,
   unpack 98 1 239719428247651635838222751092,
   unpack 100 1 126294705091586418840818902636,
   unpack 92 1 77032214185690927948080983,
   unpack 90 1 247044008264478908379976972,
   unpack 94 1 54697903707830931072838107,
   unpack 90 1 1148096827020620879005751133,
   unpack 85 1 1176866837890720624832830,
   unpack 80 1 1159192766745440671188631,
   unpack 94 1 4837069468063051445905589471,
   unpack 86 1 73088937733054779966958507,
   unpack 83 1 1371139826474573648503057,
   unpack 70 1 269593698986378587,
   unpack 74 1 4709334440490708433999,
   unpack 90 1 86647436750954405596283882,
   unpack 85 1 32504371046622283096377741,
   unpack 78 1 37837846365318085510261,
   unpack 76 1 64082435388593913324975,
   unpack 73 1 7665107174973905104027,
   unpack 70 1 1043555368704594943193,
   unpack 87 1 6386991132410960523737910,
   unpack 82 1 3695588737291615127928186,
   unpack 77 1 27865953698038128645783,
   unpack 72 1 1090568881114409797089,
   unpack 68 1 7434888689717261051,
   unpack 66 1 68964532726920854357,
   unpack 64 1 3420381615018847345,
   unpack 85 1 5155255728769568184116864,
   unpack 79 1 566590487829945078786620,
   unpack 74 1 15213348380450913780315,
   unpack 70 1 1109909898874952571667,
   unpack 66 1 59622555767929481400,
   unpack 65 1 30437997689487005283,
   unpack 58 1 254181100031446240,
   unpack 60 1 868221167819231866,
   unpack 83 1 595422222150130291082650,
   unpack 73 1 7351696007101504774053,
   unpack 70 1 233354825289906151401,
   unpack 66 1 6524346871482948019,
   unpack 65 1 5425731988895936617,
   unpack 60 1 155519338441869429,
   unpack 60 1 201423053031389309,
   unpack 55 1 572077511651914,
   unpack 55 1 2245179306332828,
   unpack 81 1 433919587062090314094834,
   unpack 74 1 15989865799549371019676,
   unpack 69 1 475589033669993508936,
   unpack 65 1 36157881894738661856,
   unpack 61 1 1861952235270003165,
   unpack 60 1 951601567758568156,
   unpack 52 1 146116814611666,
   unpack 55 1 33106388943427403,
   unpack 49 1 67054875866779,
   unpack 51 1 2063077968804910,
   unpack 79 1 1606964677456364541763,
   unpack 71 1 507550069201546386333,
   unpack 68 1 48586951952794726210,
   unpack 62 1 49955674024346091,
   unpack 61 1 557067354961640075,
   unpack 56 1 17840208372678868,
   unpack 56 1 8567416496932603,
   unpack 51 1 1775347737769369,
   unpack 52 1 1023985425022707,
   unpack 47 1 131410478281999,
   unpack 47 1 96097412593,
   unpack 78 1 57735084807027062169953,
   unpack 70 1 959571100293381230123,
   unpack 65 1 3359687853089319283,
   unpack 63 1 7601445744784716469,
   unpack 59 1 490339292360859951,
   unpack 57 1 129699307705448356,
   unpack 53 1 2157729370438227,
   unpack 53 1 6817320021266762,
   unpack 49 1 103933396897926,
   unpack 48 1 219654118631409,
   unpack 44 1 903690058161,
   unpack 44 1 13919957583673,
   unpack 77 1 35250876662740607370223,
   unpack 68 1 243956283154634595014,
   unpack 66 1 8994728493487525480,
   unpack 57 1 120696237735701118,
   unpack 58 1 54592350584640409,
   unpack 54 1 16979522377184450,
   unpack 54 1 3118935474680629,
   unpack 50 1 1103987822182207,
   unpack 49 1 68290021314708,
   unpack 44 1 13690256113464,
   unpack 45 1 8665522865639,
   unpack 39 1 105340949342,
   unpack 42 1 993801528399,
   unpack 75 1 9034802211977686428208,
   unpack 68 1 290225765395787509863,
   unpack 64 1 2875484646704584588,
   unpack 61 1 1884191830720805556,
   unpack 56 1 4988802262925777,
   unpack 55 1 34322177165198298,
   unpack 52 1 230646123946607,
   unpack 51 1 1731999488105957,
   unpack 47 1 14516285550762,
   unpack 45 1 30137335968053,
   unpack 41 1 224201783872,
   unpack 42 1 3448020598986,
   unpack 36 1 10915383961,
   unpack 39 1 527295506789,
   unpack 74 1 3804698054610822552118,
   unpack 68 1 238258293179320755956,
   unpack 64 1 3083916419409536818,
   unpack 60 1 886209947827219643,
   unpack 57 1 10709098957168341,
   unpack 54 1 17574517401326698,
   unpack 52 1 361926236641701,
   unpack 49 1 543084761199699,
   unpack 47 1 32624636892264,
   unpack 42 1 3351341258146,
   unpack 42 1 80838125335,
   unpack 36 1 2465445875,
   unpack 40 1 214137321160,
   unpack 36 1 13481294410,
   unpack 38 1 37370372022,
   unpack 72 1 525312887484039810149,
   unpack 67 1 144135177350440088168,
   unpack 63 1 1669755669540072500,
   unpack 60 1 901993739603218094,
   unpack 57 1 33336292581334125,
   unpack 54 1 16507713820236343,
   unpack 52 1 1085298668273630,
   unpack 49 1 483788401426591,
   unpack 45 1 7996674487043,
   unpack 43 1 7566347072278,
   unpack 39 1 120755150212,
   unpack 40 1 915486334471,
   unpack 35 1 7772261159,
   unpack 38 1 255618043264,
   unpack 32 1 4022625329,
   unpack 37 1 110535882023,
   unpack 71 1 162686687118668763155,
   unpack 67 1 123147498055192768459,
   unpack 62 1 438310069042386489,
   unpack 59 1 485726319204334831,
   unpack 56 1 1506237712951529,
   unpack 54 1 14083759513860886,
   unpack 51 1 165624036711759,
   unpack 48 1 257429826064768,
   unpack 45 1 2886700914308,
   unpack 38 1 258089967979,
   unpack 41 1 352690511563,
   unpack 37 1 34046700432,
   unpack 39 1 125238192791,
   unpack 35 1 27181604226,
   unpack 37 1 27105838975,
   unpack 34 1 14120794738,
   unpack 35 1 2885642645,
   unpack 70 1 3076229499796569937,
   unpack 66 1 67827061177909272926,
   unpack 62 1 797691244751898883,
   unpack 59 1 451637092433638409,
   unpack 56 1 11739821835588214,
   unpack 53 1 8439986739499617,
   unpack 51 1 460774199494634,
   unpack 48 1 236045255915804,
   unpack 44 1 1991466790581,
   unpack 42 1 4087432158286,
   unpack 38 1 208348674225,
   unpack 39 1 519258741336,
   unpack 32 1 3852261058,
   unpack 38 1 209862995607,
   unpack 31 1 369110207,
   unpack 36 1 55735494450,
   unpack 31 1 493041420,
   unpack 34 1 16939438913,
   unpack 70 1 90866343530753907948,
   unpack 66 1 60673263320340246141,
   unpack 62 1 1068064751071920578,
   unpack 58 1 286237539061313018,
   unpack 56 1 17320888899512918,
   unpack 53 1 7024392120378521,
   unpack 50 1 75846119845548,
   unpack 47 1 116894577951616,
   unpack 44 1 1976023306138,
   unpack 38 1 237850415610,
   unpack 40 1 166334813013,
   unpack 36 1 55274986598,
   unpack 38 1 49408215736,
   unpack 36 1 60508202982,
   unpack 36 1 14480543061,
   unpack 34 1 14557859364,
   unpack 34 1 57059693,
   unpack 31 1 2127811670,
   unpack 33 1 1037567052,
   unpack 70 1 125504824733854855559,
   unpack 66 1 61306548906257566003,
   unpack 62 1 1092392899254286281,
   unpack 58 1 265951823363645713,
   unpack 55 1 4956547711970226,
   unpack 52 1 4083026551795198,
   unpack 49 1 2369833053353,
   unpack 46 1 58634383881656,
   unpack 40 1 100123511936,
   unpack 40 1 957794262221,
   unpack 34 1 3135136660,
   unpack 39 1 412597920066,
   unpack 37 1 27105057705,
   unpack 37 1 122080820245,
   unpack 32 1 31622177,
   unpack 35 1 30152235449,
   unpack 32 1 383368964,
   unpack 34 1 13952449789,
   unpack 32 1 1004971574,
   unpack 33 1 6547163921,
   unpack 71 1 411504908917405201782,
   unpack 66 1 60116914829370617720,
   unpack 62 1 944802892496833883,
   unpack 58 1 239847605178197968,
   unpack 55 1 7763121390914671,
   unpack 51 1 2251217293369463,
   unpack 49 1 67165572140734,
   unpack 44 1 13463246458744,
   unpack 40 1 39348642325,
   unpack 39 1 16544219341,
   unpack 39 1 44961024271,
   unpack 37 1 136402966748,
   unpack 38 1 41187876844,
   unpack 36 1 65549960634,
   unpack 35 1 516426043,
   unpack 35 1 27374211985,
   unpack 35 1 6046629100,
   unpack 33 1 6871315232,
   unpack 33 1 1174748136,
   unpack 31 1 1964923133,
   unpack 34 1 3498214743,
   unpack 71 1 19782819464418692314,
   unpack 66 1 62526790624050958888,
   unpack 62 1 996840054634684776,
   unpack 58 1 230105433297853069,
   unpack 54 1 3784929852308940,
   unpack 51 1 2160089365488546,
   unpack 48 1 12844468257672,
   unpack 45 1 28910943676194,
   unpack 36 1 5299603393,
   unpack 40 1 857224762577,
   unpack 36 1 14215894767,
   unpack 39 1 458373205547,
   unpack 38 1 56618101233,
   unpack 38 1 212060068548,
   unpack 36 1 8943236284,
   unpack 36 1 58398790250,
   unpack 35 1 6216170153,
   unpack 34 1 17162140695,
   unpack 32 1 512926288,
   unpack 28 1 3063401,
   unpack 33 1 7117549908,
   unpack 31 1 1702472586,
   unpack 73 1 1975748215195994828170,
   unpack 67 1 111111304144769474834,
   unpack 62 1 730198620861680721,
   unpack 57 1 134795146598020094,
   unpack 53 1 711852017321694,
   unpack 51 1 2087493892468986,
   unpack 48 1 11096845082966,
   unpack 45 1 32889614605097,
   unpack 43 1 1738655102039,
   unpack 38 1 33750742333,
   unpack 39 1 27518314357,
   unpack 38 1 244359453238,
   unpack 39 1 129579467276,
   unpack 38 1 223289135662,
   unpack 37 1 15162884535,
   unpack 36 1 67165729832,
   unpack 36 1 10441016842,
   unpack 35 1 26396776593,
   unpack 34 1 2766992771,
   unpack 32 1 583853948,
   unpack 33 1 7550356895,
   unpack 34 1 478615736,
   unpack 35 1 26181076292,
   unpack 73 1 408497262345251389674,
   unpack 67 1 137434482146068571083,
   unpack 62 1 232120143978805947,
   unpack 58 1 217320914103298810,
   unpack 54 1 3819761800345378,
   unpack 52 1 3941638886435150,
   unpack 48 1 26129795811328,
   unpack 47 1 120881482508804,
   unpack 43 1 1543361910234,
   unpack 42 1 3331821944825,
   unpack 37 1 107141846256,
   unpack 37 1 136010522927,
   unpack 38 1 16027636362,
   unpack 38 1 240988633293,
   unpack 37 1 9826669908,
   unpack 37 1 106490376797,
   unpack 36 1 9176205481,
   unpack 36 1 54466246451,
   unpack 35 1 5221868730,
   unpack 34 1 16508771603,
   unpack 34 1 1236054270,
   unpack 35 1 31486396679,
   unpack 35 1 8023867925,
   unpack 34 1 13759519227,
   unpack 74 1 3192570495895145209244,
   unpack 68 1 263009672593430328591,
   unpack 63 1 1141101753785440271,
   unpack 59 1 438000722327002643,
   unpack 55 1 951068613665194,
   unpack 53 1 7608561551973002,
   unpack 50 1 236903632507828,
   unpack 48 1 256869024382573,
   unpack 45 1 4641146620960,
   unpack 43 1 7735891432025,
   unpack 38 1 227593298143,
   unpack 37 1 16380900193,
   unpack 36 1 9519869077,
   unpack 36 1 67203716447,
   unpack 37 1 821245640,
   unpack 37 1 108482286317,
   unpack 36 1 15839598646,
   unpack 34 1 13076429124,
   unpack 35 1 5400008128,
   unpack 35 1 26020108695,
   unpack 31 1 2094344332,
   unpack 36 1 11899430867,
   unpack 34 1 1352520539,
   unpack 36 1 62680327004,
   unpack 37 1 32995508219,
   unpack 75 1 8010030075249690352908,
   unpack 69 1 513562416458435980685,
   unpack 64 1 55502833855170033,
   unpack 61 1 1734445370687002453,
   unpack 57 1 3999269935636206,
   unpack 54 1 17180202229093256,
   unpack 52 1 938868330521014,
   unpack 50 1 891722084037138,
   unpack 47 1 9020343299312,
   unpack 45 1 31391104611834,
   unpack 42 1 58923898046,
   unpack 41 1 1965615707175,
   unpack 37 1 120529184414,
   unpack 39 1 34214071154,
   unpack 37 1 6793104790,
   unpack 39 1 505213116664,
   unpack 39 1 104920117111,
   unpack 38 1 230055125124,
   unpack 38 1 64007231629,
   unpack 38 1 247302751081,
   unpack 38 1 7224201051,
   unpack 38 1 262023258172,
   unpack 38 1 63544063079,
   unpack 36 1 56805424272,
   unpack 33 1 1803306527,
   unpack 39 1 114694166338,
   unpack 75 1 9263629174887106664316,
   unpack 70 1 1069810390265194990974,
   unpack 66 1 8875579484844847504,
   unpack 63 1 7402184094765805246,
   unpack 60 1 238502068519001324,
   unpack 56 1 70158614649083003,
   unpack 54 1 3959068258438481,
   unpack 52 1 3711686194195966,
   unpack 50 1 229711867867207,
   unpack 47 1 138622584919515,
   unpack 46 1 16630627075624,
   unpack 44 1 14564441916710,
   unpack 42 1 577744430927,
   unpack 41 1 1818311328799,
   unpack 42 1 520252758723,
   unpack 43 1 7151209554330,
   unpack 43 1 1477771364679,
   unpack 43 1 6820457069228,
   unpack 42 1 266810182821,
   unpack 42 1 4215289359413,
   unpack 43 1 1602214526596,
   unpack 43 1 7545410853351,
   unpack 43 1 2033794027906,
   unpack 41 1 1988602146417,
   unpack 40 1 905990084227,
   unpack 42 1 994464301003,
   unpack 39 1 84418281054,
   unpack 77 1 3356629259111808266156,
   unpack 72 1 4054080692587057308532,
   unpack 68 1 38795322757464931689,
   unpack 65 1 30911704919653657321,
   unpack 62 1 448083320109330237,
   unpack 59 1 501002969643470109,
   unpack 56 1 9901665455505787,
   unpack 54 1 15787422212599884,
   unpack 52 1 246947667411363,
   unpack 50 1 942994094208818,
   unpack 48 1 41061072086129,
   unpack 47 1 133522770463581,
   unpack 47 1 1834981658544,
   unpack 47 1 138939461545006,
   unpack 47 1 8229743984530,
   unpack 47 1 125179905950065,
   unpack 47 1 19049920058481,
   unpack 47 1 121320929677419,
   unpack 47 1 19506002041634,
   unpack 47 1 118104044365303,
   unpack 47 1 27063046683631,
   unpack 47 1 112452600426287,
   unpack 47 1 29053753557498,
   unpack 47 1 112422512781878,
   unpack 47 1 19840799773314,
   unpack 47 1 129532252970258,
   unpack 47 1 24880629210776,
   unpack 47 1 3759209711734]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 46 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 46 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 46 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 46 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 46 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 46 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 46 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 46 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 46 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 46 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 46 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 46 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 46 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 46 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 46 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 46 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 46 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 46 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 46 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 46 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 46 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 46 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 46 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 46 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 46 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 46 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 46 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 46 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 46 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 46 := by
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
  · exact line28

end FermionOffset.Pt28s46

namespace FermionOffset.Pt28s47

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 111 1 2298074214633706907132624082305024

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 105 1 529329744139270187533660896291,
   unpack 100 1 192185716088933467259637407017,
   unpack 94 1 18629686965994064198881870516,
   unpack 97 1 23850884497338462042428175223,
   unpack 89 1 54642485432030683626602423,
   unpack 86 1 3290731558602828932130597,
   unpack 91 1 476016486954030181244305508,
   unpack 87 1 122743035026291288992644904,
   unpack 82 1 517481937537215561580645,
   unpack 77 1 136819859918205666369856,
   unpack 90 1 158542329848819510720502185,
   unpack 83 1 8964019357094569324638438,
   unpack 80 1 282892476663003430903941,
   unpack 73 1 7189741177930118589865,
   unpack 71 1 580171782881814372822,
   unpack 87 1 24524260143113847679740025,
   unpack 82 1 3667237984132912974548601,
   unpack 75 1 9074180648272605993173,
   unpack 73 1 7821709777178868922868,
   unpack 70 1 894012796956373900511,
   unpack 67 1 117762436457447406501,
   unpack 84 1 2500614762074213800696904,
   unpack 78 1 245047459737355726507337,
   unpack 74 1 4029924795347660614978,
   unpack 68 1 19603475830164585488,
   unpack 65 1 4479178500126186925,
   unpack 63 1 7623289469768020749,
   unpack 60 1 71041126194512898,
   unpack 82 1 988743665161872679431354,
   unpack 76 1 62621922195017352243239,
   unpack 70 1 1174689876715268346096,
   unpack 67 1 131368335864842852154,
   unpack 63 1 7701365727558316044,
   unpack 61 1 2229264857754422519,
   unpack 55 1 33841004994258587,
   unpack 56 1 62140548918564948,
   unpack 80 1 142946660136657583041745,
   unpack 70 1 113358646464037265430,
   unpack 67 1 3009734792864710315,
   unpack 63 1 1164026652684383838,
   unpack 61 1 62035491281425746,
   unpack 57 1 7494827987801883,
   unpack 57 1 34477885913756027,
   unpack 53 1 1520856761409452,
   unpack 52 1 674646827872420,
   unpack 77 1 6116972772049832626699,
   unpack 71 1 1789938128111835620343,
   unpack 66 1 64365263066227734249,
   unpack 63 1 7347743970325673339,
   unpack 59 1 491528417446460019,
   unpack 57 1 117235372887053212,
   unpack 52 1 3598935195495236,
   unpack 52 1 3621633403992097,
   unpack 46 1 8271292091626,
   unpack 47 1 139760501440714,
   unpack 76 1 16972401897020269988863,
   unpack 67 1 1631029750747254333,
   unpack 64 1 665549550025237061,
   unpack 59 1 88420278446878972,
   unpack 57 1 26061169633977090,
   unpack 48 1 36564023100749,
   unpack 52 1 49907208575434,
   unpack 48 1 233492884408624,
   unpack 48 1 48359375300836,
   unpack 44 1 13755888303371,
   unpack 43 1 315667703788,
   unpack 74 1 3618413067794470876998,
   unpack 66 1 71001741633320471059,
   unpack 62 1 1134463225509684573,
   unpack 59 1 530761648335286923,
   unpack 55 1 35283855384351020,
   unpack 54 1 14264878078114866,
   unpack 49 1 39994230944316,
   unpack 49 1 458057414817978,
   unpack 46 1 15347568198881,
   unpack 43 1 7984799962504,
   unpack 41 1 343100151673,
   unpack 39 1 524845331821,
   unpack 73 1 2084084430246173620532,
   unpack 65 1 27887080345741569157,
   unpack 63 1 2280863241446884403,
   unpack 54 1 2426222692568479,
   unpack 54 1 1651235242159984,
   unpack 51 1 1955223214528307,
   unpack 50 1 146453005910229,
   unpack 47 1 121536447891794,
   unpack 45 1 3885435108388,
   unpack 40 1 1037276019865,
   unpack 41 1 501646568560,
   unpack 36 1 9464265376,
   unpack 38 1 47236035443,
   unpack 70 1 56957133858783829222,
   unpack 65 1 32848418159149259479,
   unpack 60 1 225673791156534245,
   unpack 57 1 135693817288534038,
   unpack 53 1 1363483365589871,
   unpack 52 1 3593553811997979,
   unpack 49 1 108969724325878,
   unpack 47 1 115969594936716,
   unpack 43 1 458684441372,
   unpack 41 1 2128752766723,
   unpack 37 1 27911361973,
   unpack 38 1 233789371503,
   unpack 30 1 1010391681,
   unpack 36 1 52518325910,
   unpack 70 1 224191313777421405034,
   unpack 64 1 17638549527206816019,
   unpack 60 1 54836313497573941,
   unpack 56 1 61439443394275361,
   unpack 54 1 3566921696773585,
   unpack 51 1 1932541386071075,
   unpack 49 1 115445547563983,
   unpack 46 1 57669103024037,
   unpack 43 1 1070271171845,
   unpack 38 1 254723253857,
   unpack 39 1 89621476328,
   unpack 35 1 4890645074,
   unpack 36 1 6375701783,
   unpack 33 1 354001581,
   unpack 34 1 1186464245,
   unpack 69 1 140742155866615111802,
   unpack 64 1 15184988401154604542,
   unpack 59 1 45786467390602265,
   unpack 56 1 62378623298345990,
   unpack 53 1 1153376816371116,
   unpack 51 1 1745752981844303,
   unpack 48 1 41030037841587,
   unpack 45 1 34226006732329,
   unpack 41 1 423066001699,
   unpack 40 1 920750598848,
   unpack 34 1 1932999948,
   unpack 36 1 65693965997,
   unpack 31 1 2134101925,
   unpack 35 1 25865767997,
   unpack 31 1 1682507796,
   unpack 33 1 7272006891,
   unpack 68 1 58902632132605053602,
   unpack 63 1 8667282747046326461,
   unpack 59 1 128112176616343805,
   unpack 55 1 34656458621993005,
   unpack 53 1 1671030595182006,
   unpack 50 1 968271471575232,
   unpack 48 1 61414667982482,
   unpack 45 1 26790455424479,
   unpack 42 1 1037473056531,
   unpack 38 1 216540568779,
   unpack 37 1 7411723304,
   unpack 33 1 734487572,
   unpack 35 1 4560954597,
   unpack 30 1 89896877,
   unpack 33 1 995655313,
   unpack 30 1 970328926,
   unpack 31 1 67441714,
   unpack 67 1 15067835619422511493,
   unpack 63 1 7624625135430399182,
   unpack 58 1 2198190746683543,
   unpack 55 1 33260619731342342,
   unpack 52 1 124231914849988,
   unpack 50 1 898251548455913,
   unpack 47 1 13361205810897,
   unpack 44 1 16619997214507,
   unpack 41 1 548555067937,
   unpack 39 1 478493510714,
   unpack 35 1 28316395904,
   unpack 36 1 55930631231,
   unpack 33 1 6627800422,
   unpack 34 1 14552186449,
   unpack 30 1 936467776,
   unpack 32 1 3990985342,
   unpack 25 1 31708904,
   unpack 31 1 1840510137,
   unpack 67 1 21851115079464672617,
   unpack 63 1 7191190745112184748,
   unpack 58 1 21598329510620777,
   unpack 55 1 32221391790768257,
   unpack 52 1 633597243176686,
   unpack 49 1 510929734197805,
   unpack 47 1 24253496674905,
   unpack 43 1 7701816819020,
   unpack 41 1 351285712241,
   unpack 33 1 187921376,
   unpack 37 1 28230176676,
   unpack 34 1 4138308673,
   unpack 34 1 958055992,
   unpack 31 1 1817681264,
   unpack 32 1 353344607,
   unpack 30 1 852246673,
   unpack 31 1 348538976,
   unpack 28 1 226328223,
   unpack 30 1 117351681,
   unpack 67 1 29540443719780724194,
   unpack 62 1 4552671319863783140,
   unpack 58 1 24891952383358875,
   unpack 55 1 28642272657531998,
   unpack 51 1 126489187879967,
   unpack 49 1 440439311175901,
   unpack 46 1 15012116018330,
   unpack 42 1 4099807611110,
   unpack 38 1 250339665829,
   unpack 38 1 234194272957,
   unpack 35 1 31723599296,
   unpack 35 1 31409522456,
   unpack 26 1 2983336,
   unpack 34 1 13477024469,
   unpack 29 1 443256860,
   unpack 32 1 3328646711,
   unpack 28 1 43898213,
   unpack 31 1 1622753048,
   unpack 28 1 8526471,
   unpack 30 1 817775326,
   unpack 68 1 61574248674627469461,
   unpack 62 1 4270095132095832252,
   unpack 58 1 33505201585875911,
   unpack 54 1 15930934521923702,
   unpack 51 1 375424237000081,
   unpack 48 1 235650513421613,
   unpack 45 1 825914627475,
   unpack 39 1 103451989761,
   unpack 39 1 82569101035,
   unpack 37 1 27722769057,
   unpack 36 1 8129347166,
   unpack 29 1 415897370,
   unpack 34 1 180326961,
   unpack 32 1 4084502198,
   unpack 32 1 447378311,
   unpack 31 1 1812526680,
   unpack 31 1 84438754,
   unpack 30 1 820055761,
   unpack 30 1 111169985,
   unpack 28 1 219108961,
   unpack 30 1 70235119,
   unpack 68 1 11745585196267711293,
   unpack 62 1 4598086592198407073,
   unpack 58 1 55880527313419606,
   unpack 54 1 14858388324148594,
   unpack 50 1 227234647722284,
   unpack 48 1 231148178652311,
   unpack 44 1 788919252104,
   unpack 41 1 2045688158291,
   unpack 33 1 769530051,
   unpack 37 1 116927226206,
   unpack 34 1 15568435159,
   unpack 35 1 31976116519,
   unpack 33 1 426055860,
   unpack 34 1 14769543620,
   unpack 32 1 786558438,
   unpack 32 1 3996586711,
   unpack 31 1 398184693,
   unpack 31 1 1845478297,
   unpack 29 1 38797053,
   unpack 28 1 252648344,
   unpack 27 1 105145082,
   unpack 29 1 432719268,
   unpack 69 1 11891836598959978690,
   unpack 63 1 7580365485382753813,
   unpack 58 1 26521569099893548,
   unpack 53 1 8031354253237204,
   unpack 50 1 279076360086311,
   unpack 48 1 215369723592414,
   unpack 44 1 1495801785131,
   unpack 42 1 3595034243250,
   unpack 39 1 5378587571,
   unpack 36 1 13201457558,
   unpack 36 1 10182085793,
   unpack 32 1 3735775712,
   unpack 35 1 7537962826,
   unpack 34 1 13615587056,
   unpack 33 1 644011170,
   unpack 32 1 4111176252,
   unpack 32 1 633657042,
   unpack 31 1 1643988396,
   unpack 30 1 40689774,
   unpack 29 1 103588990,
   unpack 29 1 485823208,
   unpack 31 1 497218437,
   unpack 31 1 1759101882,
   unpack 70 1 200819691355171931331,
   unpack 63 1 8759910320715639735,
   unpack 59 1 131941834780300009,
   unpack 54 1 13795344454810946,
   unpack 51 1 556122810784517,
   unpack 48 1 244840018979180,
   unpack 44 1 1694586153628,
   unpack 44 1 13298992682713,
   unpack 38 1 20846542693,
   unpack 39 1 430681758265,
   unpack 36 1 55670822860,
   unpack 34 1 13021625096,
   unpack 32 1 37833967,
   unpack 34 1 15297780516,
   unpack 33 1 1777338316,
   unpack 32 1 4288212126,
   unpack 32 1 1028225795,
   unpack 32 1 3328463826,
   unpack 31 1 236240468,
   unpack 31 1 1632417533,
   unpack 30 1 80486941,
   unpack 31 1 1874885857,
   unpack 31 1 372300093,
   unpack 29 1 100516694,
   unpack 70 1 116664686538817599647,
   unpack 64 1 16400344477276853665,
   unpack 59 1 83036337510970751,
   unpack 55 1 30695004949554693,
   unpack 52 1 510256597857258,
   unpack 49 1 464634860800064,
   unpack 46 1 696862677378,
   unpack 45 1 26768973525226,
   unpack 42 1 928574663270,
   unpack 40 1 828604605322,
   unpack 34 1 871049366,
   unpack 35 1 3164992594,
   unpack 31 1 1892349925,
   unpack 29 1 421874229,
   unpack 34 1 4291196297,
   unpack 33 1 6869838364,
   unpack 31 1 8291209,
   unpack 29 1 470099113,
   unpack 32 1 813214268,
   unpack 32 1 3462661630,
   unpack 31 1 370512241,
   unpack 30 1 18462705,
   unpack 31 1 241113777,
   unpack 33 1 8106235790,
   unpack 33 1 550470883,
   unpack 71 1 432410776915319025454,
   unpack 65 1 32457724599960112752,
   unpack 60 1 50525194260354730,
   unpack 57 1 115406030310698285,
   unpack 54 1 2929107383273221,
   unpack 51 1 1692334678896948,
   unpack 48 1 35261095457195,
   unpack 46 1 62714470721200,
   unpack 44 1 4185020989958,
   unpack 41 1 1891002244107,
   unpack 39 1 120046002722,
   unpack 37 1 127541990885,
   unpack 34 1 3486217951,
   unpack 34 1 2538586501,
   unpack 35 1 306936132,
   unpack 36 1 58849696574,
   unpack 36 1 13243835657,
   unpack 35 1 32610801608,
   unpack 35 1 1825926156,
   unpack 36 1 51827895478,
   unpack 36 1 13651698611,
   unpack 35 1 34096513251,
   unpack 35 1 4736249130,
   unpack 35 1 29277998723,
   unpack 36 1 11058212421,
   unpack 33 1 8090632492,
   unpack 71 1 573289670148598974646,
   unpack 66 1 70564376801048988703,
   unpack 62 1 259174751058394408,
   unpack 59 1 496344761191870479,
   unpack 56 1 10210139164674192,
   unpack 53 1 7057699458645760,
   unpack 50 1 192248567503757,
   unpack 48 1 251846498595244,
   unpack 46 1 13272139337282,
   unpack 43 1 7748709906130,
   unpack 41 1 177942649885,
   unpack 40 1 912615260294,
   unpack 38 1 11300690746,
   unpack 38 1 217369396563,
   unpack 39 1 112267107229,
   unpack 39 1 490850593789,
   unpack 39 1 68683193612,
   unpack 39 1 446124673520,
   unpack 39 1 113513203661,
   unpack 39 1 450399611071,
   unpack 39 1 61866371652,
   unpack 39 1 484487426767,
   unpack 39 1 119760055685,
   unpack 38 1 221835780418,
   unpack 38 1 9033025035,
   unpack 40 1 926496150517,
   unpack 42 1 553891391604,
   unpack 74 1 3224744506742465177177,
   unpack 68 1 294225139949760300662,
   unpack 65 1 8222122273152586050,
   unpack 61 1 2223472573941848300,
   unpack 59 1 140205729493029680,
   unpack 55 1 34489096536941040,
   unpack 53 1 2053655607942114,
   unpack 51 1 1692754613422689,
   unpack 48 1 3366550839352,
   unpack 46 1 64230251799983,
   unpack 44 1 504256960609,
   unpack 44 1 14490826170909,
   unpack 44 1 3768258911387,
   unpack 43 1 8719738214603,
   unpack 43 1 488096345292,
   unpack 43 1 8123313933805,
   unpack 43 1 1152760818210,
   unpack 43 1 7500436037668,
   unpack 43 1 1149845929489,
   unpack 43 1 7586236158702,
   unpack 43 1 1881319644856,
   unpack 43 1 6722823059193,
   unpack 43 1 2167979077084,
   unpack 43 1 6704171174003,
   unpack 43 1 1144894486359,
   unpack 44 1 13441214999642,
   unpack 41 1 508861880098,
   unpack 44 1 1748583557925]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 47 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 47 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 47 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 47 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 47 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 47 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 47 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 47 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 47 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 47 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 47 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 47 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 47 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 47 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 47 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 47 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 47 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 47 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 47 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 47 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 47 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 47 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 47 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 47 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 47 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 47 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 47 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 47 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 47 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 47 := by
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
  · exact line28

end FermionOffset.Pt28s47

namespace FermionOffset.Pt28s48

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 114 1 20384593717069655257060992658440192

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 109 1 124038859345326860771617863691777,
   unpack 103 1 823989849385361958143342208566,
   unpack 98 1 249289931997940729986074946242,
   unpack 100 1 50271834043499176954075124232,
   unpack 93 1 2376362187788932077858585473,
   unpack 89 1 21255339256270640816841865,
   unpack 94 1 3158098904615531706172006069,
   unpack 90 1 1015604596903605449995331014,
   unpack 85 1 1780139468398061981802286,
   unpack 81 1 1991245231693154341373442,
   unpack 93 1 1590403715502781470510181726,
   unpack 87 1 130915541184485770568450260,
   unpack 83 1 1930383988505869031751065,
   unpack 77 1 137288964957024170434076,
   unpack 74 1 3722270362797008140671,
   unpack 90 1 94589376979649247464284602,
   unpack 85 1 31058995837438542141240021,
   unpack 78 1 59676443259108979228165,
   unpack 76 1 74140953291919977066922,
   unpack 73 1 7755307870671828973932,
   unpack 70 1 968661601903037187348,
   unpack 88 1 62399093407445417364425106,
   unpack 80 1 1142394823546331077298144,
   unpack 77 1 14767551950301155162824,
   unpack 72 1 1142459745656595153059,
   unpack 68 1 29730897484436326583,
   unpack 65 1 33204561533215694830,
   unpack 64 1 4222292913736576562,
   unpack 85 1 4087653592958053981848682,
   unpack 79 1 559442431072068780918051,
   unpack 74 1 15114002832990674178618,
   unpack 71 1 1847811239028473329807,
   unpack 67 1 123768828279412643387,
   unpack 64 1 18401246989279543528,
   unpack 59 1 462313799708815296,
   unpack 59 1 548604304070728331,
   unpack 83 1 408717617833059768917789,
   unpack 73 1 7721690301553960079015,
   unpack 71 1 403948995058212408282,
   unpack 66 1 5131733933369529386,
   unpack 64 1 1436592503405414188,
   unpack 61 1 296776443968417852,
   unpack 60 1 171267628169958707,
   unpack 56 1 2934801935856366,
   unpack 55 1 833739865542882,
   unpack 81 1 460939717406885338488756,
   unpack 74 1 14893658245255995009698,
   unpack 70 1 977831424864145895433,
   unpack 67 1 114110506572543714954,
   unpack 63 1 8243877015774522684,
   unpack 60 1 1150135715020546624,
   unpack 56 1 61657361881477302,
   unpack 55 1 31530759275453539,
   unpack 51 1 530542474100017,
   unpack 50 1 1023812314460141,
   unpack 79 1 105347096334395550214834,
   unpack 72 1 827075209598176137225,
   unpack 68 1 49772352650936231022,
   unpack 63 1 1915789278697008240,
   unpack 60 1 199328815419570984,
   unpack 55 1 28063764364896371,
   unpack 55 1 782512963832233,
   unpack 52 1 3401957299471782,
   unpack 51 1 490473936957052,
   unpack 47 1 105586080082742,
   unpack 45 1 3258656778365,
   unpack 77 1 35065435936770016490532,
   unpack 70 1 998390955554667475591,
   unpack 64 1 1391321981019480607,
   unpack 62 1 4081549050267129836,
   unpack 59 1 451242051467063606,
   unpack 57 1 120400034604848604,
   unpack 52 1 330734227935955,
   unpack 52 1 3534739119615377,
   unpack 49 1 106793174057409,
   unpack 45 1 29837200755590,
   unpack 43 1 462864549621,
   unpack 42 1 3673412918604,
   unpack 76 1 18734362520204801400933,
   unpack 68 1 258318917854245306694,
   unpack 65 1 89824631531705006,
   unpack 59 1 52465106768191428,
   unpack 57 1 4942103542487818,
   unpack 55 1 28227205681935976,
   unpack 53 1 1805539184849294,
   unpack 50 1 1062105252875520,
   unpack 48 1 48881938611401,
   unpack 43 1 7765627208016,
   unpack 44 1 3762182554810,
   unpack 41 1 476818684565,
   unpack 41 1 379651017249,
   unpack 73 1 860014546576818363914,
   unpack 68 1 265997235944125890803,
   unpack 62 1 80568864139810566,
   unpack 60 1 943131633378497359,
   unpack 56 1 3944336220472815,
   unpack 55 1 28067848300339993,
   unpack 52 1 859627736495509,
   unpack 50 1 881759855411360,
   unpack 46 1 6039671576621,
   unpack 45 1 27862640102829,
   unpack 39 1 24354818871,
   unpack 41 1 1828192050911,
   unpack 34 1 1689133538,
   unpack 39 1 427426796921,
   unpack 72 1 1012159852852286161652,
   unpack 68 1 231194067080868984348,
   unpack 63 1 1713457899455268708,
   unpack 59 1 449558946022634511,
   unpack 57 1 35598216127214395,
   unpack 54 1 15378649899554292,
   unpack 52 1 1119954120420883,
   unpack 49 1 450960119229163,
   unpack 46 1 12538842382683,
   unpack 43 1 7789323129414,
   unpack 42 1 888233219507,
   unpack 38 1 42607031670,
   unpack 39 1 9078951957,
   unpack 37 1 23854787527,
   unpack 37 1 6748470358,
   unpack 71 1 41280174364413518175,
   unpack 67 1 123553205893092715807,
   unpack 62 1 615796001742330200,
   unpack 59 1 444506941778909294,
   unpack 56 1 7261095111907153,
   unpack 54 1 13752539328091092,
   unpack 51 1 270626221547104,
   unpack 48 1 269707870054464,
   unpack 45 1 8174515672226,
   unpack 43 1 8620187180817,
   unpack 38 1 217633527557,
   unpack 40 1 871169290666,
   unpack 36 1 61017806356,
   unpack 38 1 210295918167,
   unpack 35 1 29885741305,
   unpack 36 1 60001105742,
   unpack 72 1 1134060472415775206430,
   unpack 66 1 70866171028348186251,
   unpack 62 1 1123170206447915980,
   unpack 58 1 275498518702305384,
   unpack 56 1 11981402639780416,
   unpack 53 1 7986330222191698,
   unpack 51 1 403299190724809,
   unpack 48 1 215133916204512,
   unpack 45 1 4047471997327,
   unpack 41 1 1962298283607,
   unpack 41 1 355054839133,
   unpack 38 1 4603782155,
   unpack 39 1 126811383538,
   unpack 36 1 7207784395,
   unpack 36 1 3458665423,
   unpack 28 1 243784859,
   unpack 35 1 7505793253,
   unpack 71 1 443518806200424855027,
   unpack 66 1 68640477186723921538,
   unpack 61 1 56834501987416063,
   unpack 58 1 273329496175230392,
   unpack 55 1 595708587008472,
   unpack 53 1 7355314992623495,
   unpack 50 1 75987463502084,
   unpack 47 1 139430701789854,
   unpack 44 1 4009884370876,
   unpack 43 1 7024653419279,
   unpack 40 1 849627544230,
   unpack 39 1 530032132686,
   unpack 37 1 116631915799,
   unpack 37 1 120904700210,
   unpack 34 1 13198164041,
   unpack 35 1 33047074440,
   unpack 31 1 270098803,
   unpack 34 1 15853097881,
   unpack 71 1 182404651338835000541,
   unpack 66 1 66427343444922840116,
   unpack 61 1 16463296368623949,
   unpack 58 1 260307727877326078,
   unpack 55 1 5284607749830066,
   unpack 52 1 4073822304789330,
   unpack 50 1 137344137126278,
   unpack 46 1 56986906714990,
   unpack 45 1 8602506508450,
   unpack 39 1 114172128131,
   unpack 40 1 21508742101,
   unpack 38 1 16848901680,
   unpack 38 1 45753009171,
   unpack 35 1 3777497383,
   unpack 36 1 11088095828,
   unpack 32 1 3702908652,
   unpack 34 1 400855320,
   unpack 32 1 3226029997,
   unpack 34 1 3154851872,
   unpack 71 1 445025237899065797038,
   unpack 66 1 64338770875885973736,
   unpack 61 1 188886695601126354,
   unpack 58 1 237034793391315818,
   unpack 54 1 2311051752335175,
   unpack 52 1 4044316773287592,
   unpack 49 1 95706152684652,
   unpack 46 1 61960336018704,
   unpack 38 1 237378895769,
   unpack 42 1 3824321723637,
   unpack 40 1 898661724000,
   unpack 39 1 470017374973,
   unpack 37 1 107944568056,
   unpack 37 1 114657861561,
   unpack 33 1 8396231886,
   unpack 35 1 29022659659,
   unpack 30 1 138909012,
   unpack 34 1 14571940121,
   unpack 31 1 314820958,
   unpack 33 1 7875607444,
   unpack 72 1 1117993696578398377586,
   unpack 66 1 60670300126835413345,
   unpack 61 1 379908525201345793,
   unpack 57 1 113909087398617428,
   unpack 54 1 2442341833619446,
   unpack 51 1 2167929748940779,
   unpack 48 1 2792829747585,
   unpack 42 1 3394054949993,
   unpack 43 1 440474237732,
   unpack 41 1 379315934377,
   unpack 40 1 109665140260,
   unpack 38 1 44679894684,
   unpack 38 1 45738305104,
   unpack 31 1 275168203,
   unpack 36 1 15612939424,
   unpack 33 1 6552902339,
   unpack 34 1 1512760029,
   unpack 32 1 4094597488,
   unpack 34 1 4280464740,
   unpack 31 1 2081425644,
   unpack 33 1 709906864,
   unpack 72 1 804868455239579022624,
   unpack 66 1 56766183213888864041,
   unpack 60 1 12619124708323123,
   unpack 56 1 59151187495414142,
   unpack 54 1 4038245952420794,
   unpack 51 1 1905289416475914,
   unpack 47 1 20493388860563,
   unpack 45 1 31698684981103,
   unpack 41 1 2195806390104,
   unpack 41 1 2090210866672,
   unpack 39 1 541918066263,
   unpack 39 1 448995777591,
   unpack 35 1 32480186899,
   unpack 37 1 116054830581,
   unpack 32 1 1036264513,
   unpack 35 1 29770911911,
   unpack 32 1 266877154,
   unpack 34 1 14364937574,
   unpack 31 1 195679935,
   unpack 33 1 6900428798,
   unpack 30 1 993894387,
   unpack 33 1 6451703152,
   unpack 72 1 179173185034134409217,
   unpack 65 1 35076972774930558917,
   unpack 61 1 530857727488206197,
   unpack 56 1 55774136653900337,
   unpack 53 1 741628516184662,
   unpack 51 1 1704737650114534,
   unpack 48 1 67905329868400,
   unpack 44 1 16053509030610,
   unpack 43 1 523537604203,
   unpack 40 1 48358856454,
   unpack 40 1 240569883446,
   unpack 38 1 46565396706,
   unpack 38 1 62083729832,
   unpack 35 1 31329970427,
   unpack 36 1 11781947784,
   unpack 34 1 15603716998,
   unpack 34 1 860384072,
   unpack 33 1 6758943649,
   unpack 33 1 1727375948,
   unpack 31 1 296091301,
   unpack 32 1 3698398641,
   unpack 34 1 4075972162,
   unpack 33 1 7838504997,
   unpack 72 1 127310211669176093981,
   unpack 66 1 56024193398003267513,
   unpack 61 1 321444933004804180,
   unpack 56 1 71853474406285019,
   unpack 53 1 761594703325015,
   unpack 51 1 2086331136184171,
   unpack 47 1 33936639929639,
   unpack 47 1 110026207425514,
   unpack 39 1 116806936946,
   unpack 42 1 3837230495058,
   unpack 40 1 922645050147,
   unpack 37 1 137141033858,
   unpack 36 1 63065903938,
   unpack 37 1 113546822176,
   unpack 34 1 4240364588,
   unpack 35 1 27425301146,
   unpack 33 1 2027438997,
   unpack 34 1 15621359959,
   unpack 33 1 948102038,
   unpack 33 1 7897655599,
   unpack 33 1 1767154899,
   unpack 34 1 14169037729,
   unpack 34 1 4043401651,
   unpack 33 1 139436235,
   unpack 73 1 1633784494298304694993,
   unpack 66 1 72188093296958422644,
   unpack 62 1 1044448719563846840,
   unpack 58 1 227205758750740729,
   unpack 55 1 5509440380737662,
   unpack 51 1 2189332452603430,
   unpack 50 1 274085089397246,
   unpack 47 1 123549903023982,
   unpack 45 1 6138483257385,
   unpack 41 1 2023625064605,
   unpack 40 1 139067973804,
   unpack 38 1 8917368015,
   unpack 36 1 53184269147,
   unpack 35 1 5965216274,
   unpack 37 1 30878143205,
   unpack 36 1 54364423480,
   unpack 35 1 7462207201,
   unpack 34 1 13551649129,
   unpack 35 1 5756868768,
   unpack 35 1 32766691384,
   unpack 35 1 4654138761,
   unpack 27 1 103136039,
   unpack 34 1 2795916930,
   unpack 36 1 65060746236,
   unpack 37 1 26588402579,
   unpack 73 1 479259999261084540652,
   unpack 68 1 225392168726015653638,
   unpack 63 1 1572479455618277988,
   unpack 59 1 564838637587398485,
   unpack 57 1 31310961403985075,
   unpack 53 1 8649817904279335,
   unpack 51 1 455795569600947,
   unpack 49 1 440070300068417,
   unpack 46 1 13491051651577,
   unpack 43 1 7049878830324,
   unpack 42 1 1065526964449,
   unpack 41 1 1720372235254,
   unpack 36 1 62804635282,
   unpack 36 1 59984202843,
   unpack 39 1 110189723320,
   unpack 39 1 470814569301,
   unpack 39 1 115012228377,
   unpack 39 1 421063763820,
   unpack 39 1 136377950731,
   unpack 39 1 429795055360,
   unpack 39 1 111818178706,
   unpack 39 1 428956162423,
   unpack 38 1 11321657628,
   unpack 38 1 255518760948,
   unpack 39 1 96731797003,
   unpack 38 1 207145936651,
   unpack 73 1 261651157573266939163,
   unpack 69 1 522202382833285553956,
   unpack 65 1 5007872436651750535,
   unpack 62 1 3775467024717452609,
   unpack 59 1 93242592602636504,
   unpack 56 1 56705432334153461,
   unpack 53 1 2057264024267639,
   unpack 50 1 1088869777725670,
   unpack 48 1 58078412920042,
   unpack 44 1 17098089995305,
   unpack 43 1 1442952711132,
   unpack 42 1 4190561347389,
   unpack 42 1 879972822385,
   unpack 41 1 1998977717518,
   unpack 41 1 55925437327,
   unpack 42 1 3344110954469,
   unpack 42 1 1041619060855,
   unpack 42 1 3301265425960,
   unpack 41 1 47619029597,
   unpack 41 1 2177260079927,
   unpack 42 1 996741058379,
   unpack 42 1 3420227394520,
   unpack 41 1 81222063717,
   unpack 41 1 1757000134871,
   unpack 41 1 288052917879,
   unpack 43 1 7419912249263,
   unpack 44 1 1194803802959,
   unpack 77 1 26911808396109649193487,
   unpack 71 1 2305493930847445960374,
   unpack 67 1 1884580320119730602,
   unpack 64 1 17880842441506058862,
   unpack 62 1 1110894315730459232,
   unpack 58 1 275898673512804146,
   unpack 55 1 1664084213403395,
   unpack 53 1 7678838763336092,
   unpack 51 1 305115158559435,
   unpack 49 1 495958801555345,
   unpack 47 1 13149099135364,
   unpack 47 1 108213564515324,
   unpack 46 1 1672775813104,
   unpack 46 1 62805748987413,
   unpack 46 1 11931576599947,
   unpack 46 1 55978330653321,
   unpack 46 1 14968993780979,
   unpack 46 1 55773578060179,
   unpack 46 1 14406212743970,
   unpack 46 1 55101379454212,
   unpack 46 1 17191221997324,
   unpack 45 1 33106741796495,
   unpack 45 1 3349398439667,
   unpack 45 1 33017935321540,
   unpack 46 1 14007137287779,
   unpack 46 1 65206974885739,
   unpack 46 1 6500996095020,
   unpack 48 1 20372847924239]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 48 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 48 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 48 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 48 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 48 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 48 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 48 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 48 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 48 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 48 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 48 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 48 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 48 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 48 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 48 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 48 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 48 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 48 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 48 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 48 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 48 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 48 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 48 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 48 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 48 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 48 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 48 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 48 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 48 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 48 := by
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
  · exact line28

end FermionOffset.Pt28s48

namespace FermionOffset.Pt28s49

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 108 1 262259276829213363391578010288128

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 102 1 458038157328088090089874439012,
   unpack 96 1 18336651252635525769177903,
   unpack 91 1 2131840285731629855322118971,
   unpack 94 1 4094836257981869528204490555,
   unpack 86 1 15184863353751566945586919,
   unpack 82 1 27159325164156738792256,
   unpack 87 1 11410898277372334316459509,
   unpack 83 1 8861613751984235861232136,
   unpack 79 1 128595346497927178028539,
   unpack 74 1 17567609263516750000033,
   unpack 86 1 14971093700357080256129831,
   unpack 80 1 1171183894530173993041692,
   unpack 76 1 15299217749063368536799,
   unpack 71 1 2104221358346234905912,
   unpack 66 1 12159127319378375464,
   unpack 84 1 4376214101418039892775314,
   unpack 78 1 264497994458221885530976,
   unpack 69 1 37335259385458411357,
   unpack 70 1 945920785398866105133,
   unpack 66 1 65196998769186157652,
   unpack 63 1 7458663400035296245,
   unpack 81 1 211390574922097835528418,
   unpack 73 1 8177293256186968905001,
   unpack 70 1 879783818264383843,
   unpack 64 1 921063944064344515,
   unpack 61 1 152456103669467249,
   unpack 56 1 5927887919545138,
   unpack 57 1 12378355640495230,
   unpack 79 1 147294339742207338300072,
   unpack 73 1 7681425649158876123287,
   unpack 66 1 65974303648950428982,
   unpack 64 1 16683635209543497617,
   unpack 61 1 1796980774066486930,
   unpack 58 1 216977888844052345,
   unpack 51 1 479227093090954,
   unpack 53 1 7208095974258780,
   unpack 77 1 25321587435607249637321,
   unpack 65 1 36030630282257829421,
   unpack 65 1 7821622138071512283,
   unpack 60 1 271755052370149735,
   unpack 57 1 5161455273024036,
   unpack 55 1 8598349673077509,
   unpack 54 1 4170278948508964,
   unpack 50 1 275046468096911,
   unpack 49 1 93965890434347,
   unpack 74 1 1005281425884104144112,
   unpack 67 1 115470589984581018174,
   unpack 62 1 3941030333400047554,
   unpack 60 1 923589411881325492,
   unpack 57 1 110011171184371138,
   unpack 54 1 14675696546491505,
   unpack 48 1 268475326803317,
   unpack 48 1 256202704011633,
   unpack 45 1 6119997666653,
   unpack 43 1 7025580606178,
   unpack 72 1 773561775508622937190,
   unpack 65 1 5298992562463231956,
   unpack 61 1 255938710321010315,
   unpack 56 1 11095206769048937,
   unpack 53 1 1759995478357541,
   unpack 49 1 467713584052169,
   unpack 48 1 8044030808615,
   unpack 45 1 31019890215633,
   unpack 43 1 66519666773,
   unpack 39 1 416801346482,
   unpack 36 1 5687074181,
   unpack 69 1 100558218303544739316,
   unpack 63 1 8457343768547030569,
   unpack 57 1 19523272022185787,
   unpack 55 1 28368982518660963,
   unpack 51 1 2135540238707047,
   unpack 50 1 906824910625546,
   unpack 45 1 1273834362711,
   unpack 44 1 16239078181325,
   unpack 42 1 1070829657176,
   unpack 34 1 16788615946,
   unpack 36 1 3824698045,
   unpack 35 1 32318295660,
   unpack 66 1 1137564578473111646,
   unpack 62 1 4039460604709465967,
   unpack 58 1 62701214209070150,
   unpack 49 1 435757344308181,
   unpack 50 1 107249334710580,
   unpack 48 1 237028787625942,
   unpack 45 1 4764706502504,
   unpack 43 1 8156002995357,
   unpack 40 1 188900547307,
   unpack 37 1 112013539626,
   unpack 37 1 27728354333,
   unpack 33 1 1283131076,
   unpack 34 1 4200989541,
   unpack 65 1 8522021388932884417,
   unpack 61 1 1889327865165296574,
   unpack 56 1 2324965859507868,
   unpack 52 1 4327771668538818,
   unpack 50 1 159410515758939,
   unpack 47 1 127933178469388,
   unpack 45 1 5678412318935,
   unpack 42 1 4239490612136,
   unpack 39 1 25411437440,
   unpack 38 1 220349450807,
   unpack 35 1 5847699119,
   unpack 33 1 8306222383,
   unpack 30 1 203230440,
   unpack 32 1 3505608382,
   unpack 66 1 1100041951335685593,
   unpack 60 1 1107703853511450049,
   unpack 57 1 22230034669494951,
   unpack 51 1 1705794568915811,
   unpack 50 1 263962330582922,
   unpack 47 1 121785730330231,
   unpack 44 1 129203453385,
   unpack 42 1 3510775551986,
   unpack 39 1 19323530128,
   unpack 37 1 112625654246,
   unpack 35 1 1012035728,
   unpack 31 1 368113289,
   unpack 32 1 196372477,
   unpack 30 1 243332767,
   unpack 30 1 135529174,
   unpack 64 1 1938895371335303752,
   unpack 60 1 1092591362120721981,
   unpack 56 1 15525085490150662,
   unpack 52 1 3460481231634432,
   unpack 49 1 15741713441620,
   unpack 46 1 69294503617432,
   unpack 44 1 1961847747989,
   unpack 41 1 2122509656838,
   unpack 38 1 7645954307,
   unpack 37 1 122260775258,
   unpack 32 1 650527312,
   unpack 33 1 7001517118,
   unpack 28 1 264745514,
   unpack 30 1 1053587578,
   unpack 29 1 462549057,
   unpack 29 1 486602294,
   unpack 64 1 826609096182152977,
   unpack 60 1 939056506710061928,
   unpack 54 1 2012016695536929,
   unpack 52 1 3759130740183740,
   unpack 49 1 75196688927863,
   unpack 46 1 60058398449292,
   unpack 44 1 2988456620930,
   unpack 40 1 1041959607163,
   unpack 39 1 89528370389,
   unpack 35 1 26034388291,
   unpack 34 1 514778820,
   unpack 31 1 434346631,
   unpack 31 1 215825305,
   unpack 29 1 4620646,
   unpack 29 1 81196410,
   unpack 25 1 7065047,
   unpack 28 1 46928769,
   unpack 63 1 788667574518448245,
   unpack 59 1 526746868358766339,
   unpack 55 1 5734462556682104,
   unpack 51 1 2107256609644693,
   unpack 49 1 137059307151073,
   unpack 46 1 58562140065789,
   unpack 43 1 823842429826,
   unpack 40 1 1091153837747,
   unpack 38 1 49934265589,
   unpack 36 1 54489309899,
   unpack 31 1 496193480,
   unpack 32 1 3551132605,
   unpack 29 1 527934959,
   unpack 29 1 528012112,
   unpack 27 1 127113297,
   unpack 28 1 256296679,
   unpack 26 1 696246,
   unpack 27 1 116982702,
   unpack 65 1 7309806437105598980,
   unpack 59 1 520581551437912002,
   unpack 55 1 5950431957375610,
   unpack 51 1 1805051206174212,
   unpack 48 1 32285000477171,
   unpack 45 1 33975284632795,
   unpack 43 1 1457087095395,
   unpack 40 1 850200577821,
   unpack 38 1 49122788214,
   unpack 34 1 13105695864,
   unpack 34 1 3692068316,
   unpack 31 1 457589062,
   unpack 30 1 15401356,
   unpack 28 1 40677551,
   unpack 29 1 104239098,
   unpack 27 1 105462412,
   unpack 28 1 50499266,
   unpack 25 1 28255162,
   unpack 27 1 13542222,
   unpack 64 1 484560666147623410,
   unpack 59 1 564337631359645308,
   unpack 54 1 2847894250269785,
   unpack 51 1 1829168632030524,
   unpack 47 1 6239915252858,
   unpack 45 1 31146140531534,
   unpack 42 1 268810883554,
   unpack 39 1 528581681757,
   unpack 36 1 6280126533,
   unpack 36 1 51584376397,
   unpack 32 1 3650623287,
   unpack 32 1 3370120057,
   unpack 29 1 465501543,
   unpack 29 1 498046529,
   unpack 25 1 26562776,
   unpack 28 1 235222881,
   unpack 25 1 2226634,
   unpack 26 1 65927315,
   unpack 23 1 1645034,
   unpack 26 1 65205231,
   unpack 65 1 3774402170031446208,
   unpack 59 1 537467303065915204,
   unpack 53 1 195608119257145,
   unpack 50 1 975476626753455,
   unpack 47 1 15118105528001,
   unpack 45 1 27766991428225,
   unpack 42 1 853375133240,
   unpack 37 1 128813451606,
   unpack 37 1 5273420147,
   unpack 33 1 1193309437,
   unpack 33 1 966006254,
   unpack 29 1 7203071,
   unpack 30 1 94769060,
   unpack 26 1 51988103,
   unpack 28 1 22966930,
   unpack 24 1 16024314,
   unpack 27 1 29871056,
   unpack 24 1 4048661,
   unpack 26 1 11507884,
   unpack 24 1 3995842,
   unpack 26 1 14562193,
   unpack 65 1 7054235304172489770,
   unpack 59 1 460047144017349738,
   unpack 53 1 1083254307378020,
   unpack 49 1 460116035720983,
   unpack 47 1 18982679287961,
   unpack 44 1 16504216948501,
   unpack 41 1 536540165042,
   unpack 39 1 442511634138,
   unpack 35 1 4534878013,
   unpack 34 1 14047745116,
   unpack 31 1 1629688658,
   unpack 31 1 1803363412,
   unpack 29 1 417308745,
   unpack 29 1 463053511,
   unpack 24 1 1194178,
   unpack 28 1 237957656,
   unpack 25 1 803890,
   unpack 26 1 62267569,
   unpack 25 1 6372741,
   unpack 27 1 105085991,
   unpack 25 1 4033608,
   unpack 25 1 29161349,
   unpack 66 1 18020067771409715490,
   unpack 58 1 257803753210385938,
   unpack 52 1 132881956075165,
   unpack 49 1 427547162167734,
   unpack 47 1 26190733253006,
   unpack 43 1 7925710784214,
   unpack 41 1 387834421778,
   unpack 38 1 219381533261,
   unpack 36 1 5388666110,
   unpack 33 1 700849283,
   unpack 32 1 104007260,
   unpack 31 1 379057388,
   unpack 30 1 225838607,
   unpack 26 1 13166408,
   unpack 28 1 20098169,
   unpack 25 1 32228789,
   unpack 26 1 1144978,
   unpack 25 1 27997584,
   unpack 26 1 2732612,
   unpack 25 1 26374606,
   unpack 25 1 3009332,
   unpack 24 1 16634235,
   unpack 26 1 9027857,
   unpack 65 1 1926768857597485902,
   unpack 58 1 275271665977885478,
   unpack 53 1 1920376529082924,
   unpack 49 1 511114691796319,
   unpack 47 1 33570655706135,
   unpack 43 1 8665449383786,
   unpack 41 1 416416479106,
   unpack 39 1 447608555821,
   unpack 35 1 7025484558,
   unpack 35 1 27338416404,
   unpack 32 1 4092155570,
   unpack 31 1 1682522969,
   unpack 29 1 516004739,
   unpack 29 1 414085095,
   unpack 28 1 64242814,
   unpack 28 1 221983895,
   unpack 27 1 27664448,
   unpack 27 1 101601837,
   unpack 27 1 25422309,
   unpack 27 1 124068925,
   unpack 27 1 32665255,
   unpack 27 1 110602445,
   unpack 25 1 4787019,
   unpack 28 1 205314585,
   unpack 65 1 8207769759133954879,
   unpack 59 1 523364443985810666,
   unpack 54 1 2565750524780968,
   unpack 50 1 955489154660554,
   unpack 48 1 61289736336993,
   unpack 44 1 15080834903197,
   unpack 42 1 477826954906,
   unpack 39 1 544815721827,
   unpack 37 1 13034478689,
   unpack 34 1 15310186486,
   unpack 33 1 1582717555,
   unpack 29 1 455172016,
   unpack 27 1 117608751,
   unpack 29 1 442920067,
   unpack 30 1 92447998,
   unpack 30 1 908393995,
   unpack 30 1 246713080,
   unpack 30 1 816343025,
   unpack 30 1 216442035,
   unpack 30 1 837870188,
   unpack 30 1 242070400,
   unpack 30 1 834627935,
   unpack 30 1 265233207,
   unpack 30 1 844464267,
   unpack 30 1 157769642,
   unpack 65 1 7841619169706090920,
   unpack 60 1 1022884573139808780,
   unpack 56 1 17462830056651375,
   unpack 52 1 3801479853680736,
   unpack 49 1 73823244486399,
   unpack 46 1 55022581705622,
   unpack 43 1 336780798156,
   unpack 41 1 1866376626919,
   unpack 37 1 1662432574,
   unpack 36 1 60916765134,
   unpack 34 1 225811181,
   unpack 33 1 6586285709,
   unpack 31 1 535602916,
   unpack 32 1 3639352566,
   unpack 32 1 357270475,
   unpack 32 1 3950163618,
   unpack 32 1 456466308,
   unpack 32 1 3678949212,
   unpack 32 1 655156453,
   unpack 32 1 3688163407,
   unpack 32 1 606901761,
   unpack 32 1 3684691764,
   unpack 32 1 919757688,
   unpack 31 1 2049320717,
   unpack 32 1 609395390,
   unpack 33 1 7061759019,
   unpack 66 1 709834827999956871,
   unpack 62 1 3759683643540082024,
   unpack 58 1 64303859094362307,
   unpack 54 1 17186818081110676,
   unpack 52 1 941900677471756,
   unpack 49 1 425600983135940,
   unpack 45 1 5889704091035,
   unpack 42 1 4078173320194,
   unpack 40 1 122532676171,
   unpack 37 1 129545238692,
   unpack 36 1 15725812928,
   unpack 34 1 15855620671,
   unpack 34 1 822841386,
   unpack 34 1 15136834464,
   unpack 34 1 2822643165,
   unpack 34 1 13354393596,
   unpack 34 1 3685447151,
   unpack 34 1 13999851721,
   unpack 34 1 2999164731,
   unpack 34 1 13799546166,
   unpack 34 1 3261854779,
   unpack 34 1 14410028817,
   unpack 34 1 3333873057,
   unpack 33 1 8169189349,
   unpack 33 1 1123239098,
   unpack 35 1 25812821025,
   unpack 36 1 2400815957,
   unpack 70 1 212414925723749275617,
   unpack 65 1 27799596912857461989,
   unpack 60 1 193614841482013173,
   unpack 57 1 128752144661556749,
   unpack 55 1 8430695579604103,
   unpack 51 1 2136137510454635,
   unpack 48 1 58047502570828,
   unpack 45 1 28933568517880,
   unpack 43 1 573063564818,
   unpack 41 1 1845380082109,
   unpack 40 1 224708132982,
   unpack 39 1 513672452491,
   unpack 39 1 96062837631,
   unpack 39 1 416683678251,
   unpack 38 1 239237451,
   unpack 38 1 272160027673,
   unpack 38 1 6556745571,
   unpack 38 1 266827220567,
   unpack 38 1 8266033652,
   unpack 38 1 263725725316,
   unpack 38 1 16098552082,
   unpack 38 1 252176311128,
   unpack 38 1 26616820947,
   unpack 38 1 238668466719,
   unpack 38 1 22067383731,
   unpack 39 1 455152877603,
   unpack 40 1 258663547630,
   unpack 39 1 535669397128]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 49 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 49 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 49 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 49 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 49 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 49 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 49 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 49 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 49 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 49 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 49 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 49 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 49 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 49 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 49 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 49 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 49 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 49 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 49 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 49 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 49 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 49 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 49 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 49 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 49 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 49 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 49 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 49 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 49 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 49 := by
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
  · exact line28

end FermionOffset.Pt28s49

namespace FermionOffset.Pt28s50

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 114 1 20384593717069655257060992658440192

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 109 1 105784297373685535025234153272680,
   unpack 103 1 1527484396883537184570790427032,
   unpack 98 1 248077072165082960266709946522,
   unpack 100 1 98472259144986936332917874554,
   unpack 92 1 1166581626630578130268258938,
   unpack 89 1 120908602583309472520942982,
   unpack 94 1 928189245103534778887654048,
   unpack 90 1 977979115341140796829807989,
   unpack 84 1 2029573661988429918986278,
   unpack 81 1 1951370151354945134995783,
   unpack 92 1 604253631041250557938383675,
   unpack 87 1 126457098115757059496349282,
   unpack 82 1 1064239258406480697006797,
   unpack 78 1 260013259926605311646293,
   unpack 72 1 664269553826957511186,
   unpack 90 1 113990978705629265299935400,
   unpack 85 1 30903440221007325120033417,
   unpack 76 1 14852838388731221485048,
   unpack 76 1 71272603625018335620487,
   unpack 72 1 4503453647479783788315,
   unpack 69 1 454374121600171226360,
   unpack 88 1 41729591560947527267739123,
   unpack 80 1 1044729828443933412121241,
   unpack 77 1 6824473788448077726568,
   unpack 69 1 564843265876261257410,
   unpack 68 1 61348268215014031450,
   unpack 66 1 17267133332422224122,
   unpack 64 1 1743548160686275907,
   unpack 85 1 4330056447819398159787497,
   unpack 79 1 595027291966923518938360,
   unpack 72 1 14241311168448683389,
   unpack 71 1 1869106272859608145648,
   unpack 67 1 135887558426861721084,
   unpack 64 1 15004095832899039633,
   unpack 60 1 131611994703978403,
   unpack 59 1 537010411861565609,
   unpack 83 1 541282363159536070374812,
   unpack 74 1 14566149695724810804689,
   unpack 71 1 14759566883326824588,
   unpack 65 1 3913050822367058872,
   unpack 64 1 3680022934627867114,
   unpack 60 1 7676955098792340,
   unpack 60 1 89998902971947905,
   unpack 55 1 3449994559665625,
   unpack 55 1 2151742294394403,
   unpack 81 1 523225794795247431049803,
   unpack 74 1 14375180392029323983608,
   unpack 69 1 120104197216887072070,
   unpack 66 1 59824838208889797089,
   unpack 63 1 7661792067703208731,
   unpack 60 1 1072886425994329114,
   unpack 56 1 15505362658381619,
   unpack 55 1 27214374895604893,
   unpack 52 1 793348716620766,
   unpack 48 1 230379138393402,
   unpack 79 1 130922145440447052444725,
   unpack 72 1 606355008698894150498,
   unpack 68 1 53811979811272520770,
   unpack 63 1 1143011313722661709,
   unpack 60 1 223095554835787904,
   unpack 56 1 65492762094200062,
   unpack 55 1 7148198040595412,
   unpack 52 1 3867182777648280,
   unpack 49 1 47016786652997,
   unpack 44 1 1643436245931,
   unpack 43 1 330371636176,
   unpack 76 1 8444714546577163655245,
   unpack 70 1 937698835832173700119,
   unpack 64 1 14551603869984744049,
   unpack 62 1 3919552903842888158,
   unpack 59 1 433964788381844541,
   unpack 56 1 71451178521585158,
   unpack 51 1 415021826224618,
   unpack 51 1 1810459143048281,
   unpack 47 1 27692763991487,
   unpack 42 1 1054937951527,
   unpack 42 1 974692474125,
   unpack 42 1 3939676978867,
   unpack 75 1 8051438032417888666050,
   unpack 64 1 2856180413144128864,
   unpack 64 1 1193002627146340960,
   unpack 58 1 9857755890744013,
   unpack 57 1 29521075716913297,
   unpack 53 1 8500491335341657,
   unpack 51 1 143620833109283,
   unpack 49 1 455408620803422,
   unpack 46 1 6771829523914,
   unpack 43 1 7645790951254,
   unpack 43 1 1300220416953,
   unpack 38 1 255008331022,
   unpack 40 1 258530967671,
   unpack 72 1 299517635898824689158,
   unpack 67 1 123028619443495264746,
   unpack 62 1 171680663179805500,
   unpack 59 1 494054907084019533,
   unpack 56 1 12488837648216707,
   unpack 53 1 7280320020717876,
   unpack 51 1 556015102538260,
   unpack 49 1 448940825699631,
   unpack 46 1 14856429682605,
   unpack 44 1 16699516836629,
   unpack 42 1 639182662431,
   unpack 40 1 985747784031,
   unpack 35 1 30467620721,
   unpack 38 1 250732881870,
   unpack 73 1 2283016593082318112597,
   unpack 67 1 132858075707618503260,
   unpack 62 1 36680010648832052,
   unpack 59 1 449131639432836463,
   unpack 56 1 14012282646469483,
   unpack 52 1 4198232921810458,
   unpack 51 1 313627345936132,
   unpack 48 1 239840931622161,
   unpack 46 1 3568823441162,
   unpack 43 1 8538831309953,
   unpack 42 1 169257411913,
   unpack 38 1 52846275954,
   unpack 39 1 109939353130,
   unpack 34 1 689903788,
   unpack 36 1 13694139668,
   unpack 70 1 82432941803430439829,
   unpack 66 1 68136289086696188589,
   unpack 62 1 849809500922454167,
   unpack 58 1 260597295592446030,
   unpack 55 1 674095427161007,
   unpack 52 1 4496554675097413,
   unpack 50 1 111408829533757,
   unpack 48 1 250207977443775,
   unpack 46 1 17432899975576,
   unpack 43 1 8789075338268,
   unpack 41 1 383234006689,
   unpack 39 1 481746185458,
   unpack 33 1 1010194955,
   unpack 37 1 110077934696,
   unpack 35 1 29084070010,
   unpack 35 1 29150942576,
   unpack 72 1 366045537034428701742,
   unpack 66 1 55967778392707564284,
   unpack 61 1 232524494262703340,
   unpack 58 1 236328729150350497,
   unpack 55 1 3407566396806675,
   unpack 51 1 2090644902942359,
   unpack 50 1 21752900479642,
   unpack 47 1 107218314867585,
   unpack 46 1 13650396560731,
   unpack 41 1 2020703727361,
   unpack 41 1 156628089395,
   unpack 38 1 66543885232,
   unpack 37 1 4527810620,
   unpack 36 1 16656530491,
   unpack 35 1 5230926027,
   unpack 33 1 1746801284,
   unpack 34 1 2073184329,
   unpack 71 1 356184659116184220667,
   unpack 66 1 59473268711256023465,
   unpack 61 1 346590784922579658,
   unpack 58 1 243760971553998828,
   unpack 54 1 4352342245875265,
   unpack 52 1 4250481268806643,
   unpack 49 1 68659500675413,
   unpack 47 1 136918230660402,
   unpack 45 1 8499967339233,
   unpack 42 1 4227900756825,
   unpack 39 1 67320325561,
   unpack 38 1 256606077702,
   unpack 36 1 65366061794,
   unpack 36 1 55901872694,
   unpack 35 1 27367147362,
   unpack 34 1 16745222347,
   unpack 31 1 2059853155,
   unpack 33 1 8017601384,
   unpack 72 1 1001115536911465534390,
   unpack 66 1 59022956444050113001,
   unpack 61 1 218139541330901977,
   unpack 57 1 125778825822009366,
   unpack 54 1 2471268815291159,
   unpack 51 1 2190514963649519,
   unpack 50 1 279618711189629,
   unpack 47 1 106684739972002,
   unpack 45 1 7132605449106,
   unpack 40 1 1029882758201,
   unpack 41 1 541306690224,
   unpack 37 1 3115160882,
   unpack 37 1 26488470453,
   unpack 34 1 143178545,
   unpack 35 1 6363202538,
   unpack 33 1 6944160106,
   unpack 33 1 511312419,
   unpack 30 1 987139653,
   unpack 32 1 292029030,
   unpack 71 1 462586557122036381605,
   unpack 65 1 36028913956439854055,
   unpack 61 1 431963139276886882,
   unpack 56 1 69780026355359693,
   unpack 53 1 142305947079764,
   unpack 51 1 2221611115208515,
   unpack 49 1 121728405606072,
   unpack 47 1 112210660527793,
   unpack 43 1 468080201337,
   unpack 42 1 3607655459878,
   unpack 38 1 53921594749,
   unpack 38 1 225763589220,
   unpack 35 1 27027402697,
   unpack 36 1 53214159202,
   unpack 28 1 21305488,
   unpack 34 1 17068516407,
   unpack 31 1 373708471,
   unpack 33 1 7049868197,
   unpack 30 1 258406658,
   unpack 31 1 1781925452,
   unpack 72 1 922538983870011820841,
   unpack 65 1 30948147362887183496,
   unpack 60 1 99806622015135843,
   unpack 56 1 61329167422765556,
   unpack 53 1 354021860342442,
   unpack 51 1 1698702744191921,
   unpack 49 1 83320377081794,
   unpack 45 1 30753018748715,
   unpack 44 1 1276269778805,
   unpack 39 1 112649356902,
   unpack 40 1 159143792786,
   unpack 37 1 24438919007,
   unpack 36 1 492980607,
   unpack 33 1 213384845,
   unpack 35 1 8139750354,
   unpack 31 1 1717813032,
   unpack 32 1 897547506,
   unpack 27 1 12542260,
   unpack 31 1 138989575,
   unpack 31 1 1664481250,
   unpack 29 1 88596285,
   unpack 71 1 437022421398074752494,
   unpack 65 1 28155213485495050591,
   unpack 59 1 40710525785935797,
   unpack 56 1 60872799420751665,
   unpack 52 1 663632025176157,
   unpack 51 1 1939532040271739,
   unpack 47 1 3285742032414,
   unpack 46 1 60724108686711,
   unpack 42 1 620555903088,
   unpack 41 1 1751737021036,
   unpack 38 1 209542740616,
   unpack 37 1 115734400158,
   unpack 36 1 55207976257,
   unpack 35 1 31191053891,
   unpack 30 1 123199954,
   unpack 34 1 16335881969,
   unpack 31 1 280965303,
   unpack 33 1 6804617124,
   unpack 32 1 901340021,
   unpack 33 1 7540948590,
   unpack 33 1 1607932474,
   unpack 33 1 6543793650,
   unpack 71 1 62860863854089137051,
   unpack 64 1 17230260311593519420,
   unpack 59 1 112491814642039177,
   unpack 55 1 28190746267854817,
   unpack 53 1 1954977004973860,
   unpack 50 1 876346956293160,
   unpack 48 1 62030497628138,
   unpack 45 1 27547138310596,
   unpack 43 1 1766387450295,
   unpack 40 1 208356905225,
   unpack 39 1 135690879012,
   unpack 37 1 30329655920,
   unpack 36 1 13079674092,
   unpack 34 1 3524021522,
   unpack 35 1 5178470353,
   unpack 33 1 7352089059,
   unpack 33 1 211380192,
   unpack 33 1 6830866720,
   unpack 34 1 3610274615,
   unpack 33 1 7133919349,
   unpack 33 1 1318612517,
   unpack 33 1 7649239102,
   unpack 34 1 4233606446,
   unpack 71 1 436980053093629445779,
   unpack 65 1 28100624629657682008,
   unpack 59 1 50962982438630414,
   unpack 54 1 16365986923049010,
   unpack 53 1 1615107992375231,
   unpack 50 1 935938132726936,
   unpack 47 1 14754470642360,
   unpack 45 1 33686860334391,
   unpack 40 1 201833970689,
   unpack 41 1 1723841839160,
   unpack 37 1 106468644528,
   unpack 37 1 121663448472,
   unpack 36 1 56832433340,
   unpack 34 1 16836468094,
   unpack 34 1 386490352,
   unpack 35 1 27785235580,
   unpack 34 1 3303310305,
   unpack 34 1 13278482061,
   unpack 34 1 3867448404,
   unpack 34 1 15447195838,
   unpack 34 1 3090999499,
   unpack 33 1 8303660918,
   unpack 32 1 433038799,
   unpack 35 1 27796944070,
   unpack 70 1 138594841713151024931,
   unpack 65 1 36590688822847186738,
   unpack 60 1 83234462970217318,
   unpack 56 1 56239152705016969,
   unpack 54 1 4018216383763591,
   unpack 51 1 1905907667978893,
   unpack 48 1 45927958205895,
   unpack 46 1 54198360090433,
   unpack 44 1 4351508658000,
   unpack 39 1 504524953093,
   unpack 40 1 132149180516,
   unpack 37 1 15321964982,
   unpack 32 1 4051927533,
   unpack 36 1 53707067733,
   unpack 37 1 27382887952,
   unpack 36 1 61441549867,
   unpack 36 1 15487963582,
   unpack 36 1 56927335107,
   unpack 36 1 9472533528,
   unpack 36 1 55439703633,
   unpack 35 1 208847463,
   unpack 36 1 53853366373,
   unpack 36 1 10636754809,
   unpack 35 1 32342681900,
   unpack 36 1 15704657449,
   unpack 71 1 372516707625412255957,
   unpack 66 1 73116053831345893226,
   unpack 62 1 863500421380748785,
   unpack 57 1 140304541024358645,
   unpack 55 1 2427546381567308,
   unpack 52 1 4347593462009093,
   unpack 49 1 129971139011070,
   unpack 47 1 115484350620741,
   unpack 45 1 8606516025745,
   unpack 43 1 6735506901432,
   unpack 40 1 27511360436,
   unpack 36 1 66866862367,
   unpack 37 1 3804579023,
   unpack 38 1 243382058145,
   unpack 38 1 31406419309,
   unpack 38 1 235439172506,
   unpack 38 1 51670232179,
   unpack 37 1 133704124775,
   unpack 37 1 6652926215,
   unpack 37 1 126416423033,
   unpack 37 1 16890644902,
   unpack 37 1 109727911589,
   unpack 35 1 4813444059,
   unpack 30 1 1053314712,
   unpack 36 1 851490227,
   unpack 37 1 131904520241,
   unpack 73 1 2103293382287768200300,
   unpack 68 1 273436021889356663732,
   unpack 64 1 3071869472477714082,
   unpack 60 1 1056336203271761417,
   unpack 58 1 60318882744763804,
   unpack 55 1 28453118374537961,
   unpack 51 1 510141863167556,
   unpack 47 1 116066037197085,
   unpack 47 1 24957604289972,
   unpack 45 1 30828368077725,
   unpack 43 1 2171338133046,
   unpack 42 1 3442795453684,
   unpack 41 1 342268238957,
   unpack 39 1 487389607018,
   unpack 37 1 129435812132,
   unpack 38 1 65413304488,
   unpack 37 1 113489959011,
   unpack 35 1 29266029059,
   unpack 37 1 25894735234,
   unpack 36 1 60373987217,
   unpack 32 1 494930629,
   unpack 36 1 7725371536,
   unpack 33 1 7868541001,
   unpack 36 1 62803739085,
   unpack 35 1 1495539159,
   unpack 39 1 543191398795,
   unpack 41 1 309146883479,
   unpack 76 1 922971451177052973581,
   unpack 71 1 1981930804405347584320,
   unpack 66 1 10938993252203196473,
   unpack 63 1 8140157227292410489,
   unpack 60 1 30237798312619525,
   unpack 57 1 142054642304941113,
   unpack 54 1 3278062172305227,
   unpack 51 1 1874181510313072,
   unpack 50 1 239464125462847,
   unpack 48 1 274033774080571,
   unpack 47 1 34416323056295,
   unpack 46 1 53391256215676,
   unpack 45 1 7761324230606,
   unpack 44 1 15476793448939,
   unpack 44 1 1513800442553,
   unpack 44 1 17504868053111,
   unpack 44 1 321856213155,
   unpack 44 1 16768394837493,
   unpack 44 1 823724794718,
   unpack 44 1 17157373361064,
   unpack 44 1 459410644906,
   unpack 44 1 17139293155204,
   unpack 44 1 836882445182,
   unpack 44 1 15237029668458,
   unpack 44 1 1716393915268,
   unpack 45 1 29380528417310,
   unpack 46 1 10963470689291,
   unpack 47 1 137525261767910]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 50 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 50 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 50 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 50 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 50 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 50 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 50 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 50 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 50 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 50 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 50 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 50 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 50 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 50 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 50 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 50 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 50 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 50 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 50 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 50 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 50 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 50 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 50 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 50 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 50 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 50 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 50 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 50 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 50 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 50 := by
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
  · exact line28

end FermionOffset.Pt28s50

namespace FermionOffset.Pt28s51

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 111 1 2298074214633706907132624082305024

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 106 1 18664476128171472356688366887420,
   unpack 100 1 251915878763398571444661700447,
   unpack 95 1 29897089092753664976457604812,
   unpack 97 1 27298384641036537860533228558,
   unpack 88 1 73383685122536253889066967,
   unpack 85 1 1618783451928990624015999,
   unpack 91 1 588048921609093783375569138,
   unpack 86 1 64158527861880829853397148,
   unpack 81 1 512690309557035607809577,
   unpack 77 1 143240081702764769435912,
   unpack 89 1 120345833122902257843680862,
   unpack 83 1 8978423910387104636039579,
   unpack 78 1 18319084596371934067380,
   unpack 75 1 30522994485740696263007,
   unpack 69 1 97478852316695381554,
   unpack 87 1 30722147428203524056257146,
   unpack 81 1 2320724036079690317516277,
   unpack 71 1 148305716852814687251,
   unpack 73 1 7754123389052884748871,
   unpack 68 1 286158613349330299383,
   unpack 65 1 30539266376839135060,
   unpack 85 1 7577385176348525416683982,
   unpack 77 1 129204222260599394246717,
   unpack 74 1 2183618429856146163016,
   unpack 68 1 260399894075376183915,
   unpack 65 1 8176096469777598169,
   unpack 63 1 2286687956156207415,
   unpack 61 1 359871981750639512,
   unpack 82 1 913087644195607905110112,
   unpack 76 1 60615621373558808951034,
   unpack 70 1 189371054173253046701,
   unpack 67 1 131975708484993822888,
   unpack 63 1 9210479838491669236,
   unpack 60 1 1078269063858893958,
   unpack 57 1 14894311223926877,
   unpack 56 1 58326823675201838,
   unpack 80 1 166172968723331895622322,
   unpack 69 1 91172046463128391005,
   unpack 69 1 123916561686938115454,
   unpack 62 1 720678658770999231,
   unpack 60 1 109652366695068673,
   unpack 57 1 32393697900865190,
   unpack 57 1 28434714369058927,
   unpack 51 1 450817169866120,
   unpack 52 1 1030622673548101,
   unpack 77 1 15210289976807846512338,
   unpack 70 1 897680494204366291798,
   unpack 66 1 15260497809504671277,
   unpack 62 1 3882250190701308365,
   unpack 59 1 494449509541973513,
   unpack 57 1 111932830055557322,
   unpack 53 1 1772917656636023,
   unpack 51 1 1853349181661515,
   unpack 48 1 30078502289308,
   unpack 40 1 194499727194,
   unpack 75 1 4274357874518284590803,
   unpack 68 1 21758510305826767965,
   unpack 64 1 1352230192832947672,
   unpack 59 1 17665103663590376,
   unpack 56 1 2398227520697825,
   unpack 53 1 7742646543630853,
   unpack 51 1 98536979984839,
   unpack 49 1 430080240771067,
   unpack 45 1 749659837938,
   unpack 42 1 642678498295,
   unpack 41 1 220119198792,
   unpack 72 1 447530812457396354351,
   unpack 66 1 64527153860383047687,
   unpack 60 1 990653885125560251,
   unpack 58 1 268223655983302884,
   unpack 54 1 16613256629196697,
   unpack 53 1 6960209693319114,
   unpack 48 1 9662599592352,
   unpack 47 1 128223335991479,
   unpack 43 1 1174129546809,
   unpack 40 1 982213497754,
   unpack 37 1 5382566247,
   unpack 39 1 423528976509,
   unpack 70 1 188898661545976306045,
   unpack 65 1 27715080021257742302,
   unpack 61 1 482066787675911315,
   unpack 55 1 27037741971813598,
   unpack 53 1 1997653770740722,
   unpack 50 1 992687254117933,
   unpack 48 1 63626804496159,
   unpack 45 1 33378832969212,
   unpack 43 1 2009500591834,
   unpack 40 1 926562991112,
   unpack 39 1 26144443753,
   unpack 36 1 55817376112,
   unpack 36 1 13497799594,
   unpack 69 1 139939758774525180657,
   unpack 64 1 18101910731466867388,
   unpack 60 1 252590138866036861,
   unpack 56 1 54178050442577973,
   unpack 53 1 2174591162945388,
   unpack 49 1 442209620503827,
   unpack 47 1 25734323628904,
   unpack 45 1 31896655529687,
   unpack 42 1 550238570530,
   unpack 41 1 1894093613102,
   unpack 38 1 33320721961,
   unpack 37 1 114266879416,
   unpack 34 1 16055863718,
   unpack 35 1 27309941556,
   unpack 69 1 69936309372128345167,
   unpack 64 1 17061165847185742997,
   unpack 59 1 40249321871054032,
   unpack 56 1 54170468012307649,
   unpack 52 1 436474556772817,
   unpack 48 1 212490243015741,
   unpack 47 1 8527602862741,
   unpack 44 1 16340699271298,
   unpack 43 1 1456669795162,
   unpack 40 1 854897313630,
   unpack 39 1 93133520597,
   unpack 35 1 3739770556,
   unpack 35 1 4303549216,
   unpack 31 1 78259412,
   unpack 33 1 1411960732,
   unpack 68 1 32368603378691908677,
   unpack 63 1 8753490520890059036,
   unpack 59 1 138296339439725447,
   unpack 55 1 33670844267022572,
   unpack 51 1 368052715036208,
   unpack 49 1 492173741582392,
   unpack 46 1 5988846280274,
   unpack 45 1 27882789423031,
   unpack 42 1 722239966086,
   unpack 40 1 944757058436,
   unpack 37 1 13827930384,
   unpack 35 1 32476304900,
   unpack 32 1 3997495749,
   unpack 33 1 8285004297,
   unpack 31 1 1975717871,
   unpack 32 1 3707271757,
   unpack 68 1 26097527579889308793,
   unpack 63 1 7059191464205588046,
   unpack 58 1 28325039094640304,
   unpack 54 1 17070191351357466,
   unpack 51 1 85725188501960,
   unpack 48 1 229581939363850,
   unpack 47 1 30522352402088,
   unpack 44 1 13627589462340,
   unpack 42 1 644310429457,
   unpack 38 1 271317916311,
   unpack 37 1 2730391514,
   unpack 34 1 2259616798,
   unpack 34 1 3912287979,
   unpack 32 1 513142863,
   unpack 32 1 673686818,
   unpack 28 1 62561899,
   unpack 31 1 341124831,
   unpack 68 1 69059907950681900297,
   unpack 63 1 6978755417157139777,
   unpack 58 1 56834913672495189,
   unpack 54 1 16569418246725862,
   unpack 50 1 207809475566195,
   unpack 49 1 424987563336188,
   unpack 46 1 15660354520418,
   unpack 44 1 14528681949969,
   unpack 41 1 317207355714,
   unpack 39 1 470333439275,
   unpack 35 1 7186516846,
   unpack 35 1 27346848439,
   unpack 33 1 7533461583,
   unpack 33 1 6546409792,
   unpack 31 1 1767862317,
   unpack 31 1 2068259202,
   unpack 27 1 109376059,
   unpack 30 1 910368025,
   unpack 68 1 29727408847453379016,
   unpack 62 1 4081304633925583962,
   unpack 58 1 63755715389834091,
   unpack 53 1 8580620589372802,
   unpack 50 1 77527854020965,
   unpack 48 1 231263096665196,
   unpack 46 1 13103687510846,
   unpack 43 1 8009645852952,
   unpack 41 1 224653971534,
   unpack 37 1 115619122339,
   unpack 37 1 28271874182,
   unpack 34 1 3290423070,
   unpack 33 1 1100482929,
   unpack 31 1 344900420,
   unpack 32 1 959438520,
   unpack 29 1 427233793,
   unpack 30 1 102210452,
   unpack 24 1 2226805,
   unpack 29 1 66276679,
   unpack 68 1 69005243266995336877,
   unpack 61 1 2292550164724305631,
   unpack 57 1 20982777341788281,
   unpack 53 1 7493696106774875,
   unpack 49 1 6581817316640,
   unpack 48 1 240691551139639,
   unpack 45 1 5770825709980,
   unpack 43 1 8474365852284,
   unpack 40 1 199961755232,
   unpack 38 1 250920738273,
   unpack 35 1 8071783409,
   unpack 34 1 15166767660,
   unpack 31 1 1980415048,
   unpack 32 1 4031024122,
   unpack 25 1 29410205,
   unpack 31 1 1837085886,
   unpack 26 1 65734078,
   unpack 29 1 490713262,
   unpack 26 1 56692742,
   unpack 28 1 211107919,
   unpack 68 1 52879266887899483459,
   unpack 61 1 1950817364696274893,
   unpack 56 1 7130092660118093,
   unpack 52 1 4200511702588040,
   unpack 50 1 214842963128830,
   unpack 47 1 128348673008673,
   unpack 45 1 2077220736594,
   unpack 42 1 4281344522516,
   unpack 40 1 66477131552,
   unpack 35 1 29493690039,
   unpack 36 1 8775874917,
   unpack 33 1 670332411,
   unpack 33 1 1670893623,
   unpack 30 1 220548462,
   unpack 31 1 24908241,
   unpack 28 1 215150299,
   unpack 29 1 32541127,
   unpack 23 1 1293491,
   unpack 29 1 108488770,
   unpack 28 1 208188104,
   unpack 28 1 41263389,
   unpack 67 1 1797915016708425491,
   unpack 61 1 1759458009411410972,
   unpack 56 1 17703863910117437,
   unpack 52 1 3994798439897109,
   unpack 49 1 138065447212709,
   unpack 47 1 133269858810912,
   unpack 44 1 1960288336991,
   unpack 42 1 4336896332756,
   unpack 38 1 32856451120,
   unpack 37 1 124853031755,
   unpack 34 1 16369240669,
   unpack 33 1 8105502868,
   unpack 32 1 3985248084,
   unpack 32 1 3587633715,
   unpack 29 1 98335298,
   unpack 31 1 1695146036,
   unpack 28 1 30698299,
   unpack 30 1 869274524,
   unpack 29 1 106381941,
   unpack 30 1 823941463,
   unpack 29 1 44722077,
   unpack 30 1 854385474,
   unpack 68 1 62865161988288558032,
   unpack 60 1 1050270894623716465,
   unpack 56 1 17160561318445465,
   unpack 51 1 1774568844412455,
   unpack 49 1 89271354659984,
   unpack 46 1 68055633436060,
   unpack 44 1 1824141861010,
   unpack 42 1 3322237785840,
   unpack 39 1 59545594404,
   unpack 34 1 866145292,
   unpack 34 1 1676578571,
   unpack 33 1 1561475770,
   unpack 32 1 831903205,
   unpack 30 1 243905469,
   unpack 31 1 39873174,
   unpack 29 1 472594569,
   unpack 30 1 255599747,
   unpack 29 1 403199548,
   unpack 30 1 159002476,
   unpack 29 1 462746150,
   unpack 29 1 81187179,
   unpack 28 1 257466740,
   unpack 30 1 196019796,
   unpack 67 1 11077441396337037458,
   unpack 61 1 1921008388962074077,
   unpack 56 1 14141095941916040,
   unpack 51 1 1827201103977201,
   unpack 49 1 33844445200628,
   unpack 47 1 108043453520340,
   unpack 44 1 3204478815751,
   unpack 42 1 3837879635149,
   unpack 38 1 41728286226,
   unpack 37 1 124286180835,
   unpack 30 1 845613708,
   unpack 33 1 7896018986,
   unpack 32 1 3372661473,
   unpack 32 1 3324924979,
   unpack 32 1 1028563363,
   unpack 32 1 3322490093,
   unpack 31 1 406094573,
   unpack 31 1 1688245199,
   unpack 30 1 23962186,
   unpack 31 1 1676426931,
   unpack 30 1 67950355,
   unpack 30 1 848883412,
   unpack 28 1 63123068,
   unpack 31 1 1632227217,
   unpack 67 1 31231780217551184267,
   unpack 62 1 3713527187750023988,
   unpack 57 1 28013361918177346,
   unpack 52 1 4418248320986204,
   unpack 50 1 160216278392696,
   unpack 47 1 132453987244173,
   unpack 45 1 6894613562513,
   unpack 43 1 6610132920837,
   unpack 40 1 100639794766,
   unpack 37 1 105713411935,
   unpack 36 1 8297681092,
   unpack 33 1 715250968,
   unpack 31 1 173995762,
   unpack 33 1 6995283615,
   unpack 34 1 4287923443,
   unpack 33 1 6899919147,
   unpack 32 1 299621415,
   unpack 32 1 4022800754,
   unpack 32 1 152438587,
   unpack 32 1 3700613856,
   unpack 31 1 68808372,
   unpack 31 1 2004767543,
   unpack 32 1 998760915,
   unpack 31 1 1872321774,
   unpack 31 1 484600947,
   unpack 67 1 21577634946544018798,
   unpack 63 1 6986964481528664922,
   unpack 58 1 24444579496638482,
   unpack 54 1 16605459434364124,
   unpack 52 1 1036641111983072,
   unpack 49 1 447910472246165,
   unpack 45 1 236208226979,
   unpack 44 1 13688274982381,
   unpack 41 1 154361568428,
   unpack 38 1 229661715233,
   unpack 37 1 30321981724,
   unpack 33 1 7903238310,
   unpack 33 1 766106390,
   unpack 34 1 15936563133,
   unpack 34 1 3136114617,
   unpack 33 1 8327102883,
   unpack 33 1 878422925,
   unpack 33 1 6749303788,
   unpack 32 1 31306273,
   unpack 32 1 3727822441,
   unpack 32 1 610889279,
   unpack 28 1 54609163,
   unpack 32 1 3630384200,
   unpack 32 1 209507636,
   unpack 30 1 178204497,
   unpack 34 1 4216311984,
   unpack 70 1 215292364843198565979,
   unpack 65 1 29245004989492814734,
   unpack 60 1 94898598789716715,
   unpack 56 1 70593326496296556,
   unpack 54 1 2135947223346423,
   unpack 51 1 1992678437014621,
   unpack 48 1 57250741774173,
   unpack 45 1 32529328140244,
   unpack 44 1 3863028765131,
   unpack 41 1 2033426557263,
   unpack 40 1 237876990862,
   unpack 39 1 420185873193,
   unpack 37 1 445415028,
   unpack 36 1 53899211152,
   unpack 33 1 8402316357,
   unpack 35 1 8277481242,
   unpack 34 1 12941120700,
   unpack 33 1 6746833776,
   unpack 32 1 438193714,
   unpack 32 1 4154745177,
   unpack 32 1 3642604218,
   unpack 26 1 54365100,
   unpack 32 1 299946459,
   unpack 33 1 1614925931,
   unpack 33 1 8065120328,
   unpack 34 1 13456690992,
   unpack 37 1 109928524951,
   unpack 73 1 1248983616898292727587,
   unpack 67 1 141559712279564201365,
   unpack 63 1 2068235240053816750,
   unpack 59 1 515049358000242018,
   unpack 57 1 31011103356235893,
   unpack 54 1 14409921082863078,
   unpack 51 1 512318010150477,
   unpack 48 1 219842190740849,
   unpack 46 1 3237706301610,
   unpack 45 1 26991779151721,
   unpack 43 1 1359827367415,
   unpack 42 1 3606437386533,
   unpack 41 1 391410405852,
   unpack 40 1 1004832225734,
   unpack 40 1 72222637914,
   unpack 40 1 1086068555928,
   unpack 40 1 4502338065,
   unpack 40 1 1070132006179,
   unpack 40 1 37709911584,
   unpack 40 1 1086358339862,
   unpack 40 1 9635976460,
   unpack 41 1 1661487936333,
   unpack 40 1 59024160563,
   unpack 40 1 975921393112,
   unpack 40 1 87267064298,
   unpack 41 1 1777283512414,
   unpack 42 1 917199292100,
   unpack 43 1 7950061002150]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 51 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 51 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 51 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 51 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 51 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 51 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 51 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 51 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 51 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 51 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 51 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 51 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 51 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 51 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 51 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 51 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 51 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 51 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 51 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 51 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 51 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 51 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 51 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 51 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 51 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 51 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 51 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 51 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 51 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 51 := by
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
  · exact line28

end FermionOffset.Pt28s51

namespace FermionOffset.Pt28s52

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 118 1 266153499473114484112975882535043072

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 112 1 409536610958370527467682954825388,
   unpack 107 1 38429449644436113743528697127404,
   unpack 101 1 2460556413870182033758944424385,
   unpack 103 1 369379175695833282715144088928,
   unpack 91 1 92657830621206244313788576,
   unpack 92 1 1034528322092846600600781846,
   unpack 97 1 26979298633752582408626798444,
   unpack 92 1 4281453285404361003802273259,
   unpack 87 1 13328066163450212614528669,
   unpack 84 1 16917684082979902814004051,
   unpack 96 1 15693361084325499632993838850,
   unpack 89 1 473852205930785318587396866,
   unpack 85 1 1391377665484661421082656,
   unpack 81 1 2150959528770584369691596,
   unpack 76 1 2274050514930460727357,
   unpack 93 1 600815598350439410043380917,
   unpack 88 1 259199163910228703407234822,
   unpack 77 1 12280264460554468810195,
   unpack 79 1 603447742853410102895736,
   unpack 75 1 28733301554992513302354,
   unpack 71 1 2053197435266821335004,
   unpack 91 1 68311469680613744386760109,
   unpack 83 1 9255488043132383809191779,
   unpack 81 1 455645478464400132575980,
   unpack 75 1 32060409002304458852966,
   unpack 72 1 1081832377521980275663,
   unpack 69 1 35164115991118430700,
   unpack 68 1 68917918150834348662,
   unpack 88 1 31784517562093299595021101,
   unpack 82 1 4544200948903028042171481,
   unpack 77 1 14748031988384651934787,
   unpack 74 1 14374250995420030412953,
   unpack 70 1 914216580733021354651,
   unpack 67 1 114393473272231097530,
   unpack 64 1 2358061897829446702,
   unpack 62 1 4282752535515245167,
   unpack 87 1 35073510806749842445279557,
   unpack 76 1 18102279164559772928350,
   unpack 75 1 644329175617335514235,
   unpack 68 1 47118891742155118861,
   unpack 67 1 25271958043335497385,
   unpack 63 1 1199536481508579482,
   unpack 63 1 801655755693181106,
   unpack 57 1 20198994118067840,
   unpack 58 1 47964106850076960,
   unpack 84 1 4465408874907090811896105,
   unpack 75 1 34828502341830807150936,
   unpack 72 1 640312619801020274720,
   unpack 68 1 277678277685034406087,
   unpack 65 1 31725630816684966526,
   unpack 63 1 7902661773282546446,
   unpack 59 1 6342202845634828,
   unpack 57 1 137073888599440654,
   unpack 55 1 8629529465310600,
   unpack 46 1 4193719078349,
   unpack 82 1 776726020442654096851234,
   unpack 75 1 5645273135658558284380,
   unpack 71 1 167185716133061484181,
   unpack 66 1 8902817716014809495,
   unpack 63 1 1844860105393768451,
   unpack 59 1 553587547516575581,
   unpack 58 1 62122117926413613,
   unpack 55 1 30047449448260012,
   unpack 52 1 811923669820270,
   unpack 47 1 12786480653737,
   unpack 48 1 59043643866292,
   unpack 79 1 73076631797031985304445,
   unpack 73 1 9015628475529214235032,
   unpack 67 1 115857138430939032592,
   unpack 65 1 30968039550213415249,
   unpack 61 1 1870004817921542871,
   unpack 59 1 465035268270926163,
   unpack 52 1 343583224134302,
   unpack 54 1 14077727021876493,
   unpack 47 1 4478296831851,
   unpack 49 1 440244974423489,
   unpack 39 1 134487806338,
   unpack 46 1 54204786378688,
   unpack 76 1 2793081254363196106679,
   unpack 72 1 4417571806403434425857,
   unpack 67 1 14813571079855223510,
   unpack 62 1 3795030382383744411,
   unpack 59 1 71937157430542013,
   unpack 55 1 32829556634100079,
   unpack 54 1 3900371070055942,
   unpack 51 1 2122722701436999,
   unpack 50 1 204921435903495,
   unpack 45 1 31646812281465,
   unpack 46 1 10254804571242,
   unpack 40 1 150487930691,
   unpack 43 1 763766235971,
   unpack 76 1 14580179606619544351987,
   unpack 71 1 2355083445479012275313,
   unpack 67 1 33707925600422977667,
   unpack 62 1 4496718460454913012,
   unpack 59 1 110556120554539097,
   unpack 55 1 28245637688341207,
   unpack 52 1 55646282521085,
   unpack 52 1 3497901706942214,
   unpack 48 1 12501611647635,
   unpack 47 1 140180586458925,
   unpack 43 1 1163815393236,
   unpack 44 1 13675183339964,
   unpack 41 1 1742138780867,
   unpack 41 1 2193838540634,
   unpack 75 1 3711904011939064999744,
   unpack 71 1 1976132941284340704736,
   unpack 66 1 13431366769804083435,
   unpack 62 1 4156048556928794904,
   unpack 58 1 23584945644870923,
   unpack 48 1 40277490860529,
   unpack 53 1 423406665920888,
   unpack 50 1 1024748768476082,
   unpack 49 1 29143457953705,
   unpack 46 1 58481218929708,
   unpack 45 1 4865327113460,
   unpack 39 1 40475795170,
   unpack 42 1 1080837955989,
   unpack 36 1 10076580416,
   unpack 40 1 253538157635,
   unpack 74 1 2060059932739538502792,
   unpack 70 1 963307446861673678380,
   unpack 65 1 438488693643039885,
   unpack 62 1 3512097274924009192,
   unpack 58 1 69406104824813157,
   unpack 55 1 33210106736252642,
   unpack 53 1 1509347074070420,
   unpack 51 1 2059890515705861,
   unpack 49 1 112524679010467,
   unpack 47 1 106103187690520,
   unpack 44 1 4358132333957,
   unpack 42 1 3538867193959,
   unpack 37 1 108160200026,
   unpack 40 1 914144537329,
   unpack 36 1 67766784508,
   unpack 38 1 267244503420,
   unpack 74 1 2156141439635081034997,
   unpack 69 1 510807548619608175492,
   unpack 65 1 6274318621325320150,
   unpack 61 1 1861060498691425959,
   unpack 58 1 66516092851760228,
   unpack 55 1 28698195142617614,
   unpack 53 1 1326050310393159,
   unpack 51 1 1710765981373058,
   unpack 48 1 10125114206042,
   unpack 45 1 31475084258345,
   unpack 43 1 394852694378,
   unpack 39 1 98094269771,
   unpack 40 1 187960406895,
   unpack 37 1 15613514055,
   unpack 38 1 10142776526,
   unpack 32 1 3262544088,
   unpack 37 1 11853380866,
   unpack 74 1 3082624501875403557270,
   unpack 69 1 486385799820694475006,
   unpack 64 1 3098111651196261467,
   unpack 61 1 1759276129801051190,
   unpack 56 1 13852679225866477,
   unpack 55 1 28047038647967620,
   unpack 52 1 628830595267810,
   unpack 50 1 1040675228409963,
   unpack 47 1 11164447641043,
   unpack 45 1 33871571221004,
   unpack 38 1 273503482062,
   unpack 41 1 1905883990253,
   unpack 39 1 438651863480,
   unpack 39 1 464307733520,
   unpack 36 1 51580165810,
   unpack 38 1 211982960493,
   unpack 33 1 628964672,
   unpack 36 1 63276232535,
   unpack 74 1 1503448081162729579308,
   unpack 68 1 265272641461599534828,
   unpack 64 1 3917923228625714877,
   unpack 59 1 537109532231165265,
   unpack 56 1 6795839145706308,
   unpack 54 1 14327267359296534,
   unpack 52 1 647182506607089,
   unpack 49 1 516822100378661,
   unpack 47 1 1353527558834,
   unpack 43 1 7311916649186,
   unpack 43 1 1632486697016,
   unpack 39 1 87292473590,
   unpack 40 1 256253774326,
   unpack 37 1 27044877557,
   unpack 38 1 40642664831,
   unpack 34 1 12992221355,
   unpack 37 1 32778040594,
   unpack 33 1 1865847722,
   unpack 36 1 16188528416,
   unpack 74 1 2735355635464980120819,
   unpack 67 1 137970640424971192500,
   unpack 63 1 932678766737039221,
   unpack 59 1 450799430739472579,
   unpack 56 1 7725219673770625,
   unpack 54 1 17465322019489990,
   unpack 52 1 941131644306935,
   unpack 50 1 922713258445743,
   unpack 47 1 26997945061521,
   unpack 45 1 27970985414380,
   unpack 41 1 507524493995,
   unpack 41 1 1775555499406,
   unpack 38 1 222773575082,
   unpack 39 1 436411115386,
   unpack 31 1 2128707859,
   unpack 37 1 123775162814,
   unpack 33 1 6587022051,
   unpack 36 1 53496260137,
   unpack 31 1 1714993558,
   unpack 35 1 25873630183,
   unpack 74 1 2608087131862549384527,
   unpack 67 1 123834822657538911060,
   unpack 62 1 369843560812251039,
   unpack 58 1 259728847472425101,
   unpack 56 1 6296968861748843,
   unpack 54 1 15949152976701105,
   unpack 52 1 848974703214111,
   unpack 49 1 534992008912500,
   unpack 47 1 26868372877480,
   unpack 42 1 3547783305525,
   unpack 42 1 351018502643,
   unpack 40 1 159943342573,
   unpack 39 1 9579396292,
   unpack 37 1 31812010003,
   unpack 38 1 44787654791,
   unpack 33 1 6680593863,
   unpack 36 1 7451622717,
   unpack 32 1 3890757159,
   unpack 35 1 231338766,
   unpack 34 1 15056630529,
   unpack 35 1 7172074666,
   unpack 74 1 3981415551453796319895,
   unpack 67 1 121362698043984238411,
   unpack 61 1 347580028567488968,
   unpack 58 1 252176899398550675,
   unpack 55 1 7913465101984355,
   unpack 54 1 13653304552960109,
   unpack 50 1 160941644822550,
   unpack 49 1 449949005934426,
   unpack 41 1 389008921264,
   unpack 44 1 14328379916432,
   unpack 41 1 2191605829945,
   unpack 41 1 1672806533030,
   unpack 39 1 436236442209,
   unpack 39 1 435840236223,
   unpack 35 1 3563969304,
   unpack 37 1 124882974161,
   unpack 35 1 5804473129,
   unpack 36 1 66475995788,
   unpack 35 1 3113927816,
   unpack 36 1 53312985856,
   unpack 35 1 5817149729,
   unpack 36 1 52105495366,
   unpack 74 1 3629532710262478174789,
   unpack 67 1 122695127007858940295,
   unpack 61 1 260080896667320893,
   unpack 57 1 141437351979365987,
   unpack 56 1 16406773090493822,
   unpack 53 1 7681511631111819,
   unpack 51 1 514114498692112,
   unpack 48 1 239269852007504,
   unpack 45 1 2470778824320,
   unpack 38 1 61651960235,
   unpack 41 1 376049085336,
   unpack 40 1 270729918509,
   unpack 39 1 71884926411,
   unpack 35 1 32411542871,
   unpack 38 1 23842508633,
   unpack 36 1 61877216188,
   unpack 37 1 29746127456,
   unpack 36 1 53070600797,
   unpack 36 1 5955317802,
   unpack 35 1 33482194629,
   unpack 35 1 7838868311,
   unpack 31 1 57628196,
   unpack 35 1 8334644537,
   unpack 74 1 3686899891060278760588,
   unpack 68 1 231021721599163431196,
   unpack 62 1 1109596997541017754,
   unpack 58 1 271353294061930980,
   unpack 56 1 13010228882650773,
   unpack 53 1 8406643746670549,
   unpack 51 1 492671214889547,
   unpack 48 1 277756093727754,
   unpack 45 1 5058222228538,
   unpack 44 1 13393078824055,
   unpack 38 1 222844264510,
   unpack 40 1 868722091396,
   unpack 36 1 15839915838,
   unpack 39 1 483972405519,
   unpack 39 1 135774640506,
   unpack 38 1 263214158603,
   unpack 38 1 50972670426,
   unpack 38 1 215909352803,
   unpack 37 1 10085557291,
   unpack 37 1 116644150604,
   unpack 36 1 442124751,
   unpack 36 1 57615989702,
   unpack 33 1 1469778019,
   unpack 32 1 537878405,
   unpack 74 1 4439009342733841127222,
   unpack 68 1 289804309309675257706,
   unpack 63 1 303926993547058322,
   unpack 60 1 888279134211464221,
   unpack 57 1 35483120864043990,
   unpack 54 1 14733382809577051,
   unpack 52 1 1037580697454572,
   unpack 49 1 533294536725446,
   unpack 47 1 21592120525328,
   unpack 43 1 7839929344301,
   unpack 42 1 565806619336,
   unpack 39 1 33287318056,
   unpack 39 1 93967728742,
   unpack 39 1 438744760164,
   unpack 40 1 274696766418,
   unpack 39 1 433109408185,
   unpack 38 1 33503055950,
   unpack 38 1 220314090735,
   unpack 38 1 53096125030,
   unpack 37 1 117216360966,
   unpack 35 1 354774769,
   unpack 35 1 4146357533,
   unpack 32 1 3742309532,
   unpack 33 1 6993883279,
   unpack 37 1 118758544655,
   unpack 73 1 125197626384433530169,
   unpack 69 1 567406668547159125346,
   unpack 65 1 1728372868195062701,
   unpack 61 1 2200435416360934858,
   unpack 58 1 29141551961069677,
   unpack 55 1 33679147093877455,
   unpack 52 1 459371682646319,
   unpack 50 1 970023364522216,
   unpack 48 1 37702459537291,
   unpack 45 1 33443177006169,
   unpack 43 1 818212238746,
   unpack 42 1 3346567898897,
   unpack 39 1 120072240924,
   unpack 39 1 444091676798,
   unpack 39 1 2489771123,
   unpack 39 1 459718213248,
   unpack 38 1 62403605323,
   unpack 37 1 127038594760,
   unpack 33 1 597096691,
   unpack 37 1 107882707602,
   unpack 34 1 324734499,
   unpack 39 1 74314382658,
   unpack 38 1 267542747928,
   unpack 39 1 59859719969,
   unpack 37 1 103425933838,
   unpack 40 1 69368522694,
   unpack 77 1 24275206428850690997946,
   unpack 72 1 3552885717138048389930,
   unpack 67 1 13910048338052663517,
   unpack 63 1 8934848540959838324,
   unpack 61 1 519596134280075257,
   unpack 58 1 227375749936872118,
   unpack 54 1 153671548246621,
   unpack 52 1 3999348404036654,
   unpack 50 1 10702438046592,
   unpack 49 1 435378766462972,
   unpack 47 1 28249569739403,
   unpack 45 1 33631298161845,
   unpack 43 1 1020168954176,
   unpack 41 1 1978331255445,
   unpack 38 1 270521540086,
   unpack 41 1 150212503942,
   unpack 40 1 994496329065,
   unpack 40 1 1073932918675,
   unpack 39 1 46978111513,
   unpack 37 1 1532509649,
   unpack 40 1 865835606952,
   unpack 38 1 257276150330,
   unpack 39 1 52270040064,
   unpack 39 1 507896100849,
   unpack 35 1 29023254394,
   unpack 38 1 18895860282,
   unpack 43 1 7114419015469,
   unpack 80 1 167684912329096675769365,
   unpack 74 1 15452081725023719536210,
   unpack 69 1 76915733348293747087,
   unpack 65 1 35389469382811560200,
   unpack 63 1 1719901000079717961,
   unpack 60 1 963242988591812819,
   unpack 57 1 24338939738792857,
   unpack 55 1 27236060267847963,
   unpack 53 1 1080884121792082,
   unpack 51 1 2060200323051704,
   unpack 49 1 24521325564594,
   unpack 48 1 238472833565730,
   unpack 47 1 30227990810693,
   unpack 46 1 60936381839086,
   unpack 46 1 6571167072310,
   unpack 46 1 64992466405793,
   unpack 47 1 29966919684053,
   unpack 47 1 108245111417053,
   unpack 46 1 4124754505549,
   unpack 46 1 63408500343894,
   unpack 47 1 31005555710647,
   unpack 47 1 113354684939395,
   unpack 46 1 10518935492526,
   unpack 46 1 63097885350092,
   unpack 46 1 4146432247362,
   unpack 47 1 113263451762653,
   unpack 48 1 65896899068616,
   unpack 49 1 516811771522271]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 52 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 52 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 52 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 52 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 52 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 52 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 52 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 52 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 52 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 52 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 52 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 52 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 52 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 52 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 52 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 52 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 52 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 52 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 52 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 52 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 52 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 52 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 52 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 52 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 52 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 52 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 52 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 52 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 52 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 52 := by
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
  · exact line28

end FermionOffset.Pt28s52

namespace FermionOffset.Pt28s53

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 118 1 266153499473114484112975882535043072

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 112 1 412122993964716172249084190941816,
   unpack 106 1 400446531395665925832955249054,
   unpack 101 1 2402010935834869998175155299371,
   unpack 104 1 5035883987442542118272320382752,
   unpack 91 1 1950987328011449055515111340,
   unpack 92 1 1048961237757255844129976722,
   unpack 97 1 24907137692165807550330444212,
   unpack 92 1 3930461388972860486856879456,
   unpack 87 1 24249898153168838165623105,
   unpack 84 1 18327045562825255848360777,
   unpack 96 1 17346627570596967943810554080,
   unpack 89 1 543622736827605388555471014,
   unpack 85 1 8542160477527377291209915,
   unpack 81 1 2296643131779410759740169,
   unpack 77 1 27227432343998826020005,
   unpack 93 1 684025601569612352393097363,
   unpack 88 1 256651131113154370947238201,
   unpack 77 1 121582543422592906442239,
   unpack 80 1 909082986365062682663123,
   unpack 74 1 15897004766209841425138,
   unpack 71 1 2300956479928677180511,
   unpack 91 1 109251414988082644374678633,
   unpack 83 1 9380940117741052131859727,
   unpack 81 1 517500957163136740099520,
   unpack 75 1 33313692638205055931623,
   unpack 72 1 872756494564941857168,
   unpack 69 1 59890968580245468767,
   unpack 68 1 68615683163099638574,
   unpack 88 1 57174342467024357578224651,
   unpack 82 1 4215425846149701705800205,
   unpack 77 1 1961234455466826860172,
   unpack 74 1 14547223251641258914702,
   unpack 69 1 513179052493049866899,
   unpack 66 1 73049021351025236493,
   unpack 64 1 3069509038111309104,
   unpack 62 1 3790361335839178090,
   unpack 87 1 32330271310872914863518360,
   unpack 79 1 120199781163497639210932,
   unpack 76 1 10219803778234225018048,
   unpack 68 1 8634302471641580008,
   unpack 67 1 32675048516278060357,
   unpack 59 1 73409022095855420,
   unpack 63 1 1693664451984949938,
   unpack 57 1 112036668428391419,
   unpack 57 1 25757499144757867,
   unpack 83 1 979843547874663742349199,
   unpack 77 1 121477746712025521350733,
   unpack 72 1 710618024676632047247,
   unpack 69 1 460178367654460668890,
   unpack 65 1 30965970915337438261,
   unpack 63 1 7696012238741089996,
   unpack 59 1 22405525292660258,
   unpack 57 1 125867790077650443,
   unpack 54 1 4054474413178727,
   unpack 49 1 502456324075462,
   unpack 81 1 86592895436753328096068,
   unpack 74 1 3850026901334017407428,
   unpack 71 1 377884785900146537410,
   unpack 65 1 5155312148612204682,
   unpack 63 1 2228480184128355453,
   unpack 60 1 878108107245916031,
   unpack 57 1 280768444667867,
   unpack 55 1 29804925407723753,
   unpack 52 1 1102665054592159,
   unpack 46 1 4936649384292,
   unpack 48 1 37871790918249,
   unpack 78 1 73511184117587163957583,
   unpack 73 1 7864716422451977565043,
   unpack 68 1 66787057825868588221,
   unpack 64 1 14588512532710078625,
   unpack 59 1 12660720252483478,
   unpack 58 1 217888333786738517,
   unpack 55 1 5374677654603465,
   unpack 53 1 8644930173285495,
   unpack 49 1 29632187021351,
   unpack 48 1 277504685177596,
   unpack 45 1 8621645115721,
   unpack 45 1 32319647925879,
   unpack 77 1 32577694267198305368654,
   unpack 72 1 4639819199362301599860,
   unpack 67 1 15811598012745262164,
   unpack 63 1 7769583228074509400,
   unpack 59 1 87455263630665376,
   unpack 54 1 3792351572310651,
   unpack 54 1 49724371013117,
   unpack 50 1 1017587057827507,
   unpack 50 1 67885572053313,
   unpack 46 1 57297651223096,
   unpack 46 1 11400995285289,
   unpack 42 1 3322267498780,
   unpack 43 1 1831206533195,
   unpack 76 1 13723818751053994012998,
   unpack 72 1 3630036702784788993558,
   unpack 67 1 27123048999217064310,
   unpack 62 1 4113606596167934557,
   unpack 58 1 64073509441535507,
   unpack 54 1 15974343624507316,
   unpack 52 1 592384794456772,
   unpack 51 1 2248922869481999,
   unpack 49 1 139769376830557,
   unpack 47 1 136425179812082,
   unpack 44 1 4224822906797,
   unpack 44 1 13264760435822,
   unpack 41 1 1737743672691,
   unpack 41 1 2035852698653,
   unpack 75 1 4466210642642531243974,
   unpack 71 1 2047319506044570918283,
   unpack 66 1 5664746473336311482,
   unpack 62 1 3730631318447494942,
   unpack 57 1 3582508839589545,
   unpack 51 1 38962205911109,
   unpack 53 1 1427868976641378,
   unpack 50 1 1108962846662190,
   unpack 49 1 79727081084027,
   unpack 46 1 58793518516071,
   unpack 45 1 5244384149048,
   unpack 41 1 496456866646,
   unpack 41 1 77513577501,
   unpack 38 1 21435582851,
   unpack 40 1 194501261140,
   unpack 75 1 7948764989136511814433,
   unpack 70 1 1066417692569891882954,
   unpack 66 1 17319041857783338171,
   unpack 62 1 3548547097460358294,
   unpack 56 1 7933663546523411,
   unpack 55 1 27768563894104843,
   unpack 52 1 554502459341695,
   unpack 51 1 1828472197441311,
   unpack 48 1 36947032444856,
   unpack 46 1 65777456451853,
   unpack 43 1 1256741227445,
   unpack 42 1 3622423663821,
   unpack 39 1 517142392587,
   unpack 40 1 934575104576,
   unpack 36 1 63641494256,
   unpack 39 1 429977896702,
   unpack 74 1 313807892886503902640,
   unpack 69 1 540313912597988279526,
   unpack 65 1 5049242577774340235,
   unpack 61 1 1808605281084769344,
   unpack 57 1 9781286197248319,
   unpack 54 1 14767234542521468,
   unpack 53 1 2031678686040860,
   unpack 50 1 998921256075861,
   unpack 48 1 34677093417801,
   unpack 45 1 29579768580686,
   unpack 44 1 4151332292982,
   unpack 40 1 222496032391,
   unpack 40 1 157136688895,
   unpack 37 1 15508197203,
   unpack 39 1 123164865154,
   unpack 34 1 1834594690,
   unpack 37 1 6977915200,
   unpack 74 1 2938078397115701418980,
   unpack 69 1 470922150810571059980,
   unpack 64 1 2272993313506900336,
   unpack 60 1 1070921541877826823,
   unpack 56 1 3465246771752412,
   unpack 54 1 17888591249995356,
   unpack 52 1 658069564305801,
   unpack 50 1 998380985913001,
   unpack 47 1 13852939190586,
   unpack 45 1 33502814437171,
   unpack 40 1 129536199123,
   unpack 41 1 1899769405413,
   unpack 39 1 439498876367,
   unpack 39 1 460544953289,
   unpack 32 1 3731147310,
   unpack 38 1 212628125042,
   unpack 30 1 949044202,
   unpack 36 1 61519282578,
   unpack 74 1 2294914526944909414743,
   unpack 68 1 245875421961833618652,
   unpack 63 1 326076368046926455,
   unpack 59 1 536440797770972986,
   unpack 56 1 5252818755795968,
   unpack 54 1 14858308083418448,
   unpack 52 1 723934565178817,
   unpack 49 1 560256920373374,
   unpack 47 1 7201502053160,
   unpack 44 1 15273825359212,
   unpack 43 1 1628191242675,
   unpack 39 1 47884097543,
   unpack 39 1 10299312341,
   unpack 36 1 3550062620,
   unpack 38 1 43423144468,
   unpack 34 1 16400651562,
   unpack 36 1 2425320339,
   unpack 33 1 7234678200,
   unpack 35 1 4036248027,
   unpack 74 1 3295635116623818299356,
   unpack 66 1 73785336928726045895,
   unpack 63 1 2283941431765060379,
   unpack 59 1 435859141592696607,
   unpack 56 1 17679964290062294,
   unpack 54 1 15391232536560096,
   unpack 51 1 196453413246184,
   unpack 49 1 543869890838703,
   unpack 46 1 804353536726,
   unpack 45 1 27119119543634,
   unpack 40 1 206493943277,
   unpack 41 1 1712903929325,
   unpack 37 1 137086969706,
   unpack 38 1 272562052778,
   unpack 35 1 8366045773,
   unpack 37 1 117446465634,
   unpack 33 1 616871644,
   unpack 36 1 52844560588,
   unpack 32 1 652663343,
   unpack 34 1 16794397757,
   unpack 74 1 2600869848626120158850,
   unpack 65 1 34409403612540878414,
   unpack 62 1 956776102491747768,
   unpack 58 1 227908043132764677,
   unpack 56 1 15093032373859718,
   unpack 53 1 8566350436573620,
   unpack 51 1 215103173441931,
   unpack 49 1 434767903064687,
   unpack 46 1 1796304910041,
   unpack 43 1 6640057906979,
   unpack 42 1 477370902839,
   unpack 39 1 70287031216,
   unpack 39 1 36192626333,
   unpack 34 1 14151925782,
   unpack 38 1 49578381958,
   unpack 35 1 33956147936,
   unpack 36 1 7350811585,
   unpack 34 1 15893397424,
   unpack 35 1 2591727683,
   unpack 34 1 15775279435,
   unpack 34 1 1558305674,
   unpack 74 1 3012061438117200625562,
   unpack 66 1 61338772809566590166,
   unpack 60 1 118678411564227454,
   unpack 58 1 259126483892957048,
   unpack 55 1 3217866464302452,
   unpack 53 1 8495593617658542,
   unpack 51 1 488539636489346,
   unpack 48 1 272303521583631,
   unpack 45 1 4317337443377,
   unpack 44 1 13440144704492,
   unpack 40 1 947596339895,
   unpack 40 1 965331054448,
   unpack 38 1 208038562959,
   unpack 38 1 268629705371,
   unpack 36 1 11493695816,
   unpack 37 1 118932569314,
   unpack 36 1 16463227964,
   unpack 36 1 58847672631,
   unpack 35 1 4943135957,
   unpack 35 1 30907060156,
   unpack 34 1 1909116453,
   unpack 35 1 25940210112,
   unpack 74 1 4027079900802144047042,
   unpack 67 1 114612593540930463295,
   unpack 60 1 2389592234491084,
   unpack 58 1 240115923019181169,
   unpack 56 1 14815413135231329,
   unpack 53 1 7537679344385937,
   unpack 51 1 400855867262116,
   unpack 48 1 221278870709412,
   unpack 46 1 15962649576994,
   unpack 41 1 1925090692003,
   unpack 41 1 141815025664,
   unpack 39 1 42667486836,
   unpack 39 1 122203411991,
   unpack 37 1 104589747860,
   unpack 38 1 54071474755,
   unpack 36 1 63739671119,
   unpack 36 1 4915420500,
   unpack 35 1 33401403943,
   unpack 35 1 721269384,
   unpack 35 1 26572028522,
   unpack 33 1 288081376,
   unpack 34 1 2166499511,
   unpack 31 1 1873701720,
   unpack 73 1 868462206150489185923,
   unpack 67 1 140571754591828903637,
   unpack 62 1 808922049438294393,
   unpack 58 1 278340033274009412,
   unpack 56 1 8410893246476310,
   unpack 53 1 8827609914083718,
   unpack 51 1 431908084215832,
   unpack 48 1 254599447663481,
   unpack 45 1 2061609716446,
   unpack 43 1 8440342473333,
   unpack 37 1 123232742573,
   unpack 40 1 855346237150,
   unpack 37 1 13838878609,
   unpack 39 1 451049484434,
   unpack 38 1 34054949588,
   unpack 38 1 235028301429,
   unpack 37 1 8656772,
   unpack 37 1 127267298751,
   unpack 37 1 24990882870,
   unpack 36 1 66501383130,
   unpack 36 1 13680045313,
   unpack 35 1 32375953910,
   unpack 32 1 38692338,
   unpack 36 1 16816201632,
   unpack 72 1 306848742988435032191,
   unpack 68 1 234062884654467881481,
   unpack 63 1 417742848720613222,
   unpack 60 1 897844906818095475,
   unpack 57 1 27920339677983394,
   unpack 54 1 15748561883378555,
   unpack 51 1 99670281111188,
   unpack 49 1 459858923399567,
   unpack 47 1 33891393903711,
   unpack 44 1 14594194150311,
   unpack 41 1 73907479148,
   unpack 39 1 508587693495,
   unpack 39 1 56733697969,
   unpack 39 1 463318599583,
   unpack 39 1 83127885542,
   unpack 38 1 272484814347,
   unpack 38 1 30791465169,
   unpack 38 1 219848200075,
   unpack 38 1 68404010918,
   unpack 37 1 118361564777,
   unpack 36 1 10881646442,
   unpack 27 1 26471349,
   unpack 32 1 863524686,
   unpack 35 1 33604090992,
   unpack 37 1 107141576313,
   unpack 72 1 393219137311132843999,
   unpack 69 1 446558209974356010994,
   unpack 65 1 6177250507973960579,
   unpack 61 1 2118802650247356143,
   unpack 58 1 30286916952556470,
   unpack 56 1 54257398501799182,
   unpack 53 1 1952766467609256,
   unpack 50 1 1048986310318783,
   unpack 48 1 11588011059121,
   unpack 46 1 62724426496524,
   unpack 44 1 2542546444864,
   unpack 42 1 4111366434961,
   unpack 40 1 222537216238,
   unpack 35 1 31028019485,
   unpack 36 1 63066301776,
   unpack 36 1 6936993130,
   unpack 35 1 708088315,
   unpack 37 1 110287117118,
   unpack 36 1 7005574639,
   unpack 35 1 29361151229,
   unpack 35 1 356247961,
   unpack 35 1 1585169769,
   unpack 37 1 104013653033,
   unpack 37 1 30524985174,
   unpack 38 1 49434223892,
   unpack 38 1 227991872071,
   unpack 77 1 27826308280907235325105,
   unpack 71 1 2155280627455627354466,
   unpack 67 1 23226712199565931535,
   unpack 63 1 8160338627414656533,
   unpack 60 1 85875987936142777,
   unpack 58 1 219370091278593610,
   unpack 55 1 6104987686823819,
   unpack 52 1 4376548234301340,
   unpack 51 1 529668575471327,
   unpack 49 1 444466457714200,
   unpack 47 1 23487986517864,
   unpack 45 1 31992221417694,
   unpack 43 1 961191937639,
   unpack 40 1 980150362830,
   unpack 40 1 1065594061931,
   unpack 41 1 391881230265,
   unpack 39 1 525554934331,
   unpack 39 1 516911642339,
   unpack 40 1 211003308267,
   unpack 36 1 17152259623,
   unpack 39 1 479622587826,
   unpack 38 1 23578444900,
   unpack 38 1 5233654564,
   unpack 39 1 525624756636,
   unpack 40 1 137515485690,
   unpack 39 1 502542182773,
   unpack 42 1 3533328472993,
   unpack 80 1 144133666352904056890856,
   unpack 74 1 15208801980871755967260,
   unpack 69 1 71406009775882282436,
   unpack 65 1 33650601954079115775,
   unpack 62 1 212664403726861670,
   unpack 60 1 907969504786414880,
   unpack 57 1 20411659708213630,
   unpack 55 1 27121278401709165,
   unpack 53 1 2117602390430639,
   unpack 51 1 1832411582754426,
   unpack 49 1 54147259627504,
   unpack 48 1 219751982364616,
   unpack 47 1 34985503725651,
   unpack 46 1 58352547477780,
   unpack 46 1 14971243678558,
   unpack 46 1 55654047601467,
   unpack 46 1 13328244698077,
   unpack 46 1 58011816362406,
   unpack 46 1 12058965312173,
   unpack 46 1 58226873969126,
   unpack 46 1 12561977427755,
   unpack 46 1 56501339175559,
   unpack 46 1 14735318690796,
   unpack 46 1 57413917595880,
   unpack 46 1 7452946595861,
   unpack 47 1 107890986551246,
   unpack 48 1 69714592771622,
   unpack 49 1 424949477286021]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 53 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 53 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 53 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 53 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 53 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 53 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 53 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 53 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 53 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 53 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 53 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 53 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 53 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 53 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 53 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 53 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 53 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 53 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 53 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 53 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 53 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 53 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 53 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 53 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 53 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 53 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 53 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 53 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 53 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 53 := by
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
  · exact line28

end FermionOffset.Pt28s53

namespace FermionOffset.Pt28s54

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 118 1 266153499473114484112975882535043072

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 112 1 406145261131052467524087499022587,
   unpack 107 1 39079425053023581879961673520974,
   unpack 101 1 2491333264682840473043484386875,
   unpack 103 1 261963298041170182815016010517,
   unpack 94 1 16576614288324634848432482996,
   unpack 91 1 9745450589953018352881267,
   unpack 97 1 12660421517678176136923420506,
   unpack 92 1 3922424802490289775373460067,
   unpack 86 1 9426140446833511953178559,
   unpack 84 1 18986355218157590289546937,
   unpack 96 1 16712875222392248699194149406,
   unpack 84 1 17773536332352520322437204,
   unpack 85 1 4695232624305999889487101,
   unpack 81 1 2137795714514747124804070,
   unpack 77 1 25042846073589369398869,
   unpack 93 1 1069563637055865045298684320,
   unpack 88 1 247431362566720577013467151,
   unpack 79 1 137499227124640386846109,
   unpack 80 1 907878573024778679387028,
   unpack 74 1 14742543226215554242518,
   unpack 71 1 2104122717065269378811,
   unpack 91 1 137657079145226446879481955,
   unpack 83 1 8634645250928154094702233,
   unpack 81 1 541995663024251957295766,
   unpack 75 1 32651286623965207740353,
   unpack 72 1 739671482727626980466,
   unpack 69 1 73584541013531476274,
   unpack 67 1 2405618239947130241,
   unpack 88 1 56432043571614996388500330,
   unpack 82 1 4080270794890368439341450,
   unpack 77 1 808085699818214152555,
   unpack 74 1 14778283617439308655500,
   unpack 69 1 498955228551027737914,
   unpack 66 1 66048712641077374829,
   unpack 64 1 4061574149256966951,
   unpack 62 1 3655359631419941634,
   unpack 87 1 37525140390971771559459245,
   unpack 78 1 55860899513970626045539,
   unpack 76 1 13298740984129620672750,
   unpack 68 1 32848415609639080663,
   unpack 67 1 35402338595051321846,
   unpack 62 1 719919365459044705,
   unpack 62 1 133979200988490706,
   unpack 57 1 128272877846675614,
   unpack 57 1 33691906799572687,
   unpack 83 1 1592533950216098678136665,
   unpack 77 1 128420908284567046917741,
   unpack 73 1 2233543259313752377632,
   unpack 68 1 236332785307002329370,
   unpack 64 1 15846920495869317948,
   unpack 62 1 3834221886276418668,
   unpack 59 1 86686536407697877,
   unpack 57 1 114046131608372518,
   unpack 53 1 2237181184734669,
   unpack 52 1 3888368331400466,
   unpack 81 1 100987953561720748541562,
   unpack 72 1 607610821356094555370,
   unpack 71 1 267547461507531608218,
   unpack 64 1 2713739673025535402,
   unpack 62 1 1145520469080546763,
   unpack 58 1 227309672057633025,
   unpack 57 1 19184493793618276,
   unpack 54 1 16228989915592794,
   unpack 52 1 806309124249547,
   unpack 49 1 452121344336617,
   unpack 48 1 10844643836728,
   unpack 77 1 2703183228139340642792,
   unpack 73 1 8575768340871503147858,
   unpack 68 1 1722357166536403343,
   unpack 64 1 15057796040593048905,
   unpack 58 1 25374396182293761,
   unpack 55 1 35807539235939641,
   unpack 54 1 298175612034174,
   unpack 53 1 7984907877928706,
   unpack 49 1 67731757635809,
   unpack 49 1 453138855926313,
   unpack 45 1 1257719491455,
   unpack 45 1 31128073510987,
   unpack 77 1 34326267320826447018945,
   unpack 72 1 4592938999280337908353,
   unpack 68 1 58783408555744336553,
   unpack 63 1 8854271781827365733,
   unpack 58 1 32516969044814934,
   unpack 55 1 3320630759452368,
   unpack 54 1 989806665354889,
   unpack 51 1 1858516836400191,
   unpack 50 1 131250295215890,
   unpack 47 1 106508614068846,
   unpack 46 1 14272248684296,
   unpack 42 1 3849352278690,
   unpack 43 1 1957379532624,
   unpack 76 1 16516199938464187677969,
   unpack 71 1 2275494427065259022849,
   unpack 67 1 25339549643003996780,
   unpack 63 1 7259735006983352995,
   unpack 57 1 29321549226382466,
   unpack 53 1 7976187125025406,
   unpack 52 1 642999614984775,
   unpack 52 1 3414627202394969,
   unpack 49 1 125902692069147,
   unpack 47 1 123227048438877,
   unpack 44 1 2703035018422,
   unpack 43 1 7915932713408,
   unpack 39 1 473231920794,
   unpack 41 1 1879000030711,
   unpack 75 1 8105600731196397044724,
   unpack 71 1 1845341025220694581990,
   unpack 66 1 11077921405552304038,
   unpack 62 1 3602175677589523505,
   unpack 58 1 71687383433388639,
   unpack 52 1 520254405135211,
   unpack 52 1 343479873742319,
   unpack 50 1 1059082309222104,
   unpack 49 1 123081770278961,
   unpack 45 1 32880021372058,
   unpack 45 1 7492111256247,
   unpack 36 1 65150115966,
   unpack 41 1 258779257121,
   unpack 32 1 112685555,
   unpack 39 1 31004037168,
   unpack 74 1 528972429906486305291,
   unpack 70 1 971227768231654375754,
   unpack 65 1 3608340010045087113,
   unpack 61 1 2177899790203886003,
   unpack 56 1 14531803413865824,
   unpack 54 1 17842141100828379,
   unpack 52 1 768143354442079,
   unpack 51 1 1732797502525856,
   unpack 48 1 52929480376394,
   unpack 46 1 59761185072798,
   unpack 43 1 1181971043402,
   unpack 42 1 3506869104360,
   unpack 38 1 220202149743,
   unpack 40 1 858008449386,
   unpack 35 1 34237176965,
   unpack 38 1 246582862345,
   unpack 75 1 8881152300963938405907,
   unpack 69 1 470241298747994021537,
   unpack 65 1 7092426430061408620,
   unpack 60 1 1049503966652203892,
   unpack 57 1 27244614368305900,
   unpack 53 1 8698606368065297,
   unpack 52 1 24121830463747,
   unpack 50 1 891617803628143,
   unpack 48 1 49241170972214,
   unpack 45 1 27565056159598,
   unpack 43 1 275026596085,
   unpack 39 1 426022518951,
   unpack 40 1 194687240754,
   unpack 36 1 5969198942,
   unpack 38 1 30417458281,
   unpack 34 1 4169165776,
   unpack 37 1 23021364946,
   unpack 74 1 3648124117894365630922,
   unpack 68 1 253258346637259052210,
   unpack 64 1 3688712627276131687,
   unpack 60 1 914624096483279124,
   unpack 56 1 12941639861230437,
   unpack 54 1 16564350902105834,
   unpack 52 1 761659425187073,
   unpack 50 1 945129525702839,
   unpack 47 1 14842215024783,
   unpack 45 1 30815906338888,
   unpack 41 1 114769841273,
   unpack 41 1 1762591417812,
   unpack 36 1 63437352550,
   unpack 39 1 427653076105,
   unpack 36 1 16747758247,
   unpack 37 1 120378805299,
   unpack 34 1 3513855649,
   unpack 36 1 53991133414,
   unpack 74 1 3800422530326835962969,
   unpack 67 1 131381109000887320832,
   unpack 63 1 1956499226722104557,
   unpack 59 1 449490174638000119,
   unpack 56 1 11644782251120835,
   unpack 53 1 8160276504033149,
   unpack 52 1 1043986070375681,
   unpack 49 1 459232105405944,
   unpack 47 1 23849117577713,
   unpack 44 1 13293233320013,
   unpack 43 1 2071716534305,
   unpack 37 1 137348412063,
   unpack 39 1 40749958045,
   unpack 31 1 456893459,
   unpack 38 1 68607686288,
   unpack 35 1 31232846853,
   unpack 36 1 7007350431,
   unpack 34 1 13946779466,
   unpack 35 1 6514406634,
   unpack 73 1 40272236465338127325,
   unpack 66 1 57931819025480765273,
   unpack 62 1 1017312861466427768,
   unpack 58 1 277245441689415598,
   unpack 55 1 1906151415032397,
   unpack 54 1 14830772314626687,
   unpack 51 1 206870207989550,
   unpack 49 1 535614176560016,
   unpack 47 1 33723585576840,
   unpack 44 1 17330957596213,
   unpack 40 1 76702043855,
   unpack 40 1 1018008304783,
   unpack 34 1 15761177062,
   unpack 38 1 248716105079,
   unpack 36 1 15671120106,
   unpack 36 1 66496058017,
   unpack 34 1 2966985548,
   unpack 35 1 30617823762,
   unpack 33 1 45802540,
   unpack 34 1 13925183823,
   unpack 74 1 3858046420326458179836,
   unpack 62 1 4157499091931319869,
   unpack 62 1 944245435205763382,
   unpack 58 1 219291075370953248,
   unpack 56 1 17197973531741331,
   unpack 53 1 7233669294171775,
   unpack 51 1 364538163172224,
   unpack 48 1 229031512264776,
   unpack 46 1 11237835528143,
   unpack 42 1 4269768542360,
   unpack 42 1 626729980929,
   unpack 37 1 117834692133,
   unpack 39 1 79150638500,
   unpack 34 1 16143373893,
   unpack 37 1 2920781561,
   unpack 36 1 52556066558,
   unpack 36 1 9699886236,
   unpack 34 1 15673520415,
   unpack 35 1 6733281729,
   unpack 33 1 7729152470,
   unpack 33 1 642169809,
   unpack 73 1 574468522258110312111,
   unpack 65 1 32999395759352735583,
   unpack 61 1 135981729676429422,
   unpack 58 1 238187213306836818,
   unpack 55 1 3507230780523382,
   unpack 53 1 8757736462114779,
   unpack 51 1 443928073581330,
   unpack 49 1 435609030312616,
   unpack 45 1 546476599035,
   unpack 43 1 8502049248785,
   unpack 39 1 524469766775,
   unpack 40 1 869082635599,
   unpack 35 1 31492134840,
   unpack 38 1 259570243624,
   unpack 36 1 4768345970,
   unpack 37 1 108428267304,
   unpack 35 1 4397668385,
   unpack 36 1 54619647737,
   unpack 35 1 8479394400,
   unpack 34 1 17038485796,
   unpack 32 1 589083440,
   unpack 34 1 14559883823,
   unpack 73 1 1150890360639300929652,
   unpack 67 1 124612983031097510598,
   unpack 61 1 319248355757676153,
   unpack 58 1 234531114972721812,
   unpack 55 1 1072731446964891,
   unpack 52 1 4419171991741588,
   unpack 50 1 14106058742753,
   unpack 47 1 119981551148128,
   unpack 45 1 3580243721112,
   unpack 39 1 434020484274,
   unpack 41 1 208329197412,
   unpack 36 1 9290882842,
   unpack 39 1 115044726877,
   unpack 37 1 108630498382,
   unpack 38 1 63494368367,
   unpack 36 1 64689217592,
   unpack 36 1 8724347726,
   unpack 35 1 28826930534,
   unpack 35 1 6909036859,
   unpack 33 1 7859809714,
   unpack 29 1 134179279,
   unpack 33 1 175026662,
   unpack 31 1 1783938545,
   unpack 73 1 1707509966738830294558,
   unpack 68 1 238468015629399963025,
   unpack 62 1 556091856556499132,
   unpack 58 1 285526578026890335,
   unpack 56 1 15806735216231222,
   unpack 53 1 7902822021160073,
   unpack 50 1 87868392918988,
   unpack 48 1 256245501835816,
   unpack 45 1 4059735729866,
   unpack 43 1 7290678570831,
   unpack 37 1 33471039084,
   unpack 40 1 853846341376,
   unpack 38 1 64709909455,
   unpack 38 1 274685388885,
   unpack 38 1 63144814761,
   unpack 37 1 134774903139,
   unpack 37 1 28558078851,
   unpack 36 1 62136809842,
   unpack 36 1 10100421289,
   unpack 34 1 15730532954,
   unpack 35 1 2409615611,
   unpack 32 1 743931245,
   unpack 35 1 7256868945,
   unpack 34 1 2071185941,
   unpack 73 1 2196195220766279271142,
   unpack 68 1 270016927873749822275,
   unpack 64 1 3456989764687611468,
   unpack 60 1 915015248854362899,
   unpack 56 1 1054434411507511,
   unpack 54 1 13798682172275227,
   unpack 51 1 330138565713225,
   unpack 48 1 255090177293710,
   unpack 46 1 2266325391051,
   unpack 44 1 13505249142663,
   unpack 42 1 1051025940720,
   unpack 39 1 485057448845,
   unpack 39 1 134495458438,
   unpack 38 1 213651085896,
   unpack 38 1 52057341566,
   unpack 37 1 135010262697,
   unpack 37 1 22802302067,
   unpack 36 1 64266615269,
   unpack 35 1 6727242083,
   unpack 34 1 14599264455,
   unpack 35 1 27103643760,
   unpack 35 1 1692769426,
   unpack 36 1 51722564295,
   unpack 36 1 12693123227,
   unpack 36 1 58103289720,
   unpack 73 1 1075752988075630779849,
   unpack 69 1 555477810271433021512,
   unpack 65 1 2003470070628493220,
   unpack 61 1 2157801725775892960,
   unpack 58 1 40397514379312867,
   unpack 55 1 34454602076217344,
   unpack 53 1 2086972674184994,
   unpack 50 1 1031055767836886,
   unpack 48 1 31366029792381,
   unpack 46 1 56790426607165,
   unpack 43 1 375150097391,
   unpack 41 1 1903943939141,
   unpack 38 1 30402302836,
   unpack 33 1 1219336036,
   unpack 37 1 121224704215,
   unpack 34 1 13763800241,
   unpack 36 1 11137861834,
   unpack 37 1 112444831778,
   unpack 35 1 29681554573,
   unpack 36 1 60811099198,
   unpack 37 1 106668307618,
   unpack 38 1 212502803584,
   unpack 38 1 221468117468,
   unpack 36 1 61960633211,
   unpack 36 1 63402977660,
   unpack 37 1 109331199996,
   unpack 77 1 33897071612862573517247,
   unpack 71 1 2277369798487297476729,
   unpack 67 1 25609751444239247815,
   unpack 63 1 8019176992277185289,
   unpack 60 1 171780383013331214,
   unpack 57 1 132405611289387735,
   unpack 55 1 7407693298163664,
   unpack 52 1 4077659102004957,
   unpack 50 1 98758687686271,
   unpack 48 1 248484004151941,
   unpack 46 1 8987173896669,
   unpack 44 1 14103446346829,
   unpack 41 1 5207041968,
   unpack 39 1 544707620166,
   unpack 39 1 485504345939,
   unpack 40 1 218841587400,
   unpack 37 1 132299147700,
   unpack 38 1 238586599033,
   unpack 39 1 99148275722,
   unpack 35 1 1841568689,
   unpack 39 1 434957791238,
   unpack 35 1 8334957901,
   unpack 38 1 1172083709,
   unpack 39 1 546447612171,
   unpack 35 1 1227994595,
   unpack 40 1 212103616775,
   unpack 43 1 6792417656748,
   unpack 80 1 231718223040132124542460,
   unpack 73 1 9249766315060624803659,
   unpack 69 1 145252540486025150630,
   unpack 65 1 29287854096784291962,
   unpack 62 1 831723317838624688,
   unpack 59 1 509455835908730022,
   unpack 57 1 33437327521685418,
   unpack 54 1 16332083093378600,
   unpack 52 1 693715090748739,
   unpack 50 1 1021194749688234,
   unpack 48 1 2784258560662,
   unpack 47 1 113328037906178,
   unpack 46 1 15780476679148,
   unpack 45 1 34112759755801,
   unpack 45 1 2281027495922,
   unpack 45 1 30027734774080,
   unpack 45 1 2684466380719,
   unpack 45 1 32541812728173,
   unpack 45 1 1398346458750,
   unpack 45 1 30419979685680,
   unpack 45 1 581257259555,
   unpack 45 1 29612806458072,
   unpack 45 1 288769848252,
   unpack 45 1 29471484034541,
   unpack 45 1 1886341340328,
   unpack 46 1 56186182514102,
   unpack 47 1 18312474884391,
   unpack 46 1 59922657011984]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 54 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 54 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 54 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 54 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 54 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 54 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 54 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 54 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 54 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 54 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 54 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 54 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 54 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 54 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 54 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 54 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 54 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 54 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 54 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 54 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 54 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 54 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 54 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 54 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 54 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 54 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 54 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 54 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 54 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 54 := by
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
  · exact line28

end FermionOffset.Pt28s54

namespace FermionOffset.Pt28s55

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 118 1 266153499473114484112975882535043072

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 112 1 397490758424329371432233173174792,
   unpack 107 1 40001774214530946705438385083693,
   unpack 101 1 2488621857793816963348696260288,
   unpack 103 1 228686164794286823508099641289,
   unpack 94 1 17207954561489729575734910337,
   unpack 91 1 154883934345544921862522955,
   unpack 98 1 74674217801559830528828907486,
   unpack 92 1 4062164541961516976392565105,
   unpack 85 1 9349365140183171523302569,
   unpack 85 1 30358315542600944731971808,
   unpack 96 1 17978478247476696310127463760,
   unpack 85 1 33904342191096159793349367,
   unpack 85 1 6353545783131418871773326,
   unpack 81 1 2082237559429502517547361,
   unpack 77 1 23384605346105602487088,
   unpack 93 1 1569746131745037171735969078,
   unpack 88 1 235718598531814079036056278,
   unpack 80 1 297555638391232305345344,
   unpack 79 1 584671746501263604416870,
   unpack 73 1 9300064335516106048679,
   unpack 71 1 2017982199955311152175,
   unpack 91 1 143818344285374398485589429,
   unpack 82 1 4493124130755152176305214,
   unpack 81 1 567602679612719152210164,
   unpack 75 1 31411455130148051624384,
   unpack 72 1 479037384381597972850,
   unpack 69 1 108202450122514725594,
   unpack 67 1 15733864349140673811,
   unpack 88 1 60352274598759359087737488,
   unpack 82 1 3924925034441440010755524,
   unpack 78 1 68641101703113160173193,
   unpack 74 1 15260996465399711814794,
   unpack 69 1 475873400268279831999,
   unpack 66 1 63244167805916287415,
   unpack 63 1 392330909096378227,
   unpack 61 1 2213466446087319721,
   unpack 87 1 37614108383084209648069624,
   unpack 78 1 22658674362517692119358,
   unpack 76 1 10457247938815142298714,
   unpack 69 1 144475715554925675861,
   unpack 66 1 4278699325512378537,
   unpack 58 1 45760905123051447,
   unpack 62 1 876349011299523597,
   unpack 58 1 233221132976588307,
   unpack 56 1 15769577447407562,
   unpack 83 1 2188818015951332145759906,
   unpack 77 1 146665528657122184262271,
   unpack 72 1 155659392433144511402,
   unpack 68 1 223789618859042634818,
   unpack 63 1 8704546024199884371,
   unpack 61 1 2093115407887645204,
   unpack 58 1 21864966477507423,
   unpack 57 1 111972301342411714,
   unpack 52 1 3546698078872071,
   unpack 53 1 6877053042867680,
   unpack 80 1 162804776517231421682232,
   unpack 75 1 32764769313440834394978,
   unpack 70 1 16876893550932618196,
   unpack 63 1 8437687916445999161,
   unpack 60 1 170697090622629447,
   unpack 57 1 111055683433310379,
   unpack 57 1 23426087896616389,
   unpack 53 1 8040921734597873,
   unpack 52 1 279476577633875,
   unpack 49 1 452693655055362,
   unpack 49 1 115447336268534,
   unpack 77 1 8225463004800873384799,
   unpack 73 1 8884531958362667204077,
   unpack 69 1 117044059489401999178,
   unpack 64 1 14517306626164134075,
   unpack 58 1 61033658893939388,
   unpack 55 1 29349085649993141,
   unpack 54 1 112185037372250,
   unpack 53 1 7940123033085039,
   unpack 50 1 227689240488904,
   unpack 49 1 470458429818428,
   unpack 46 1 12040997829321,
   unpack 45 1 32550059387438,
   unpack 76 1 5355262816026912203292,
   unpack 72 1 4463567047287711820423,
   unpack 68 1 57521918713196029296,
   unpack 63 1 8383940772505216757,
   unpack 58 1 66790628231520881,
   unpack 54 1 2643492780176694,
   unpack 54 1 2683260592367436,
   unpack 51 1 1986166961699404,
   unpack 50 1 136003281374248,
   unpack 47 1 115405739941932,
   unpack 46 1 15386626110385,
   unpack 43 1 7655691956620,
   unpack 43 1 2061190916549,
   unpack 76 1 11607520339802760930019,
   unpack 71 1 2304169672097330245789,
   unpack 67 1 35480167709708118193,
   unpack 62 1 4510767063475136273,
   unpack 55 1 29095315048855171,
   unpack 54 1 16719696661808998,
   unpack 51 1 95819184688459,
   unpack 51 1 2168086606594668,
   unpack 48 1 13863453002994,
   unpack 47 1 121893247688601,
   unpack 44 1 3679812430838,
   unpack 43 1 8173543655963,
   unpack 38 1 261265315982,
   unpack 41 1 1884515037887,
   unpack 75 1 6000791503884421201320,
   unpack 71 1 1918222024474572690127,
   unpack 66 1 14208496051631142079,
   unpack 61 1 2125953483088012902,
   unpack 57 1 11380255361375023,
   unpack 52 1 292769843806897,
   unpack 52 1 90727551239552,
   unpack 50 1 914201889665259,
   unpack 49 1 115743064982533,
   unpack 45 1 29923014153671,
   unpack 45 1 7854651543514,
   unpack 39 1 547094719181,
   unpack 41 1 170659136584,
   unpack 37 1 29456460890,
   unpack 39 1 17844486983,
   unpack 75 1 7216548298044525006376,
   unpack 70 1 1049091965008951066895,
   unpack 65 1 3958465911024145310,
   unpack 61 1 2005728773247702628,
   unpack 54 1 1389437480437820,
   unpack 54 1 16393791478313081,
   unpack 51 1 103827764006430,
   unpack 50 1 1072450875209100,
   unpack 47 1 16619959123106,
   unpack 46 1 59042356730251,
   unpack 42 1 341216818211,
   unpack 42 1 3729874695692,
   unpack 38 1 264424516017,
   unpack 40 1 873499307084,
   unpack 37 1 107025203866,
   unpack 38 1 253836950618,
   unpack 75 1 6643584811712136193341,
   unpack 69 1 478221258821738188283,
   unpack 65 1 7013222173165440692,
   unpack 59 1 538465480485846918,
   unpack 57 1 28663691157727474,
   unpack 53 1 7364267507632832,
   unpack 52 1 271985257596835,
   unpack 49 1 495877558174857,
   unpack 48 1 52592022033040,
   unpack 44 1 15750827448867,
   unpack 43 1 406387916032,
   unpack 38 1 233244744648,
   unpack 40 1 187226534679,
   unpack 36 1 2495990695,
   unpack 38 1 34485806792,
   unpack 35 1 4481269186,
   unpack 37 1 18410229541,
   unpack 74 1 3868240984234858877175,
   unpack 68 1 222456692173097621692,
   unpack 63 1 272691689973961220,
   unpack 59 1 477529223652662457,
   unpack 56 1 13288970126833245,
   unpack 54 1 15056865574892730,
   unpack 51 1 45760526912275,
   unpack 49 1 559779125813026,
   unpack 47 1 25805085587903,
   unpack 45 1 29222378706261,
   unpack 41 1 137057904719,
   unpack 41 1 1745595358197,
   unpack 36 1 6575564681,
   unpack 38 1 262105486863,
   unpack 36 1 13697618966,
   unpack 37 1 116644305436,
   unpack 34 1 2032825010,
   unpack 36 1 55433574413,
   unpack 73 1 699114003832018845590,
   unpack 67 1 115597145507715990426,
   unpack 62 1 853887172423143149,
   unpack 58 1 275305571758564310,
   unpack 56 1 9920980550095729,
   unpack 53 1 7752123217580409,
   unpack 52 1 1074516457499484,
   unpack 49 1 445512302790095,
   unpack 47 1 20272696077528,
   unpack 44 1 13934999005559,
   unpack 42 1 267221940376,
   unpack 38 1 220070156105,
   unpack 39 1 87308678846,
   unpack 36 1 56548272480,
   unpack 37 1 19020281537,
   unpack 35 1 33528239828,
   unpack 36 1 6825818841,
   unpack 35 1 28810931282,
   unpack 35 1 7102778474,
   unpack 73 1 1227356291710478572841,
   unpack 66 1 59254663775887577498,
   unpack 61 1 568843275091115038,
   unpack 59 1 446612511762740623,
   unpack 55 1 3159007708840149,
   unpack 54 1 13521616256922919,
   unpack 51 1 524515057252292,
   unpack 49 1 470149048164320,
   unpack 46 1 9197511051505,
   unpack 44 1 15737875860922,
   unpack 40 1 65305073994,
   unpack 40 1 947129582835,
   unpack 35 1 723889772,
   unpack 38 1 212431853341,
   unpack 35 1 2978573552,
   unpack 36 1 58130407173,
   unpack 33 1 583564397,
   unpack 35 1 28413482489,
   unpack 33 1 694589802,
   unpack 33 1 8185576903,
   unpack 74 1 4200060176368529552810,
   unpack 64 1 17266538999536050105,
   unpack 62 1 1136635950058957090,
   unpack 58 1 233850096015340742,
   unpack 55 1 1490534361526440,
   unpack 53 1 7191505525466750,
   unpack 51 1 405343869057200,
   unpack 48 1 238886763645470,
   unpack 46 1 5372364781021,
   unpack 43 1 6684184581128,
   unpack 42 1 938947640302,
   unpack 35 1 27681973599,
   unpack 39 1 104993833423,
   unpack 36 1 60744940122,
   unpack 37 1 19497904211,
   unpack 35 1 33172701981,
   unpack 36 1 12022874140,
   unpack 34 1 16393353325,
   unpack 34 1 2324577613,
   unpack 32 1 568003657,
   unpack 32 1 591576973,
   unpack 73 1 1764183591172837116128,
   unpack 66 1 57247373828875345044,
   unpack 61 1 16221362869875097,
   unpack 58 1 234728474523847995,
   unpack 55 1 3687949819555210,
   unpack 53 1 7379237356636524,
   unpack 50 1 163038898691255,
   unpack 48 1 254265388868335,
   unpack 45 1 7642212161748,
   unpack 43 1 7963947404165,
   unpack 38 1 223937400835,
   unpack 40 1 850638401789,
   unpack 33 1 790445279,
   unpack 38 1 238037699325,
   unpack 36 1 12199436192,
   unpack 37 1 107020381096,
   unpack 35 1 8542314405,
   unpack 36 1 52587510692,
   unpack 34 1 2910236394,
   unpack 34 1 14771327087,
   unpack 30 1 190182080,
   unpack 33 1 6620370254,
   unpack 73 1 1496544654054629145346,
   unpack 67 1 120687991860041916063,
   unpack 62 1 1136535551453797296,
   unpack 58 1 266560923918956249,
   unpack 55 1 2536432553796024,
   unpack 52 1 4279919374495334,
   unpack 50 1 85039485364139,
   unpack 47 1 124519225543315,
   unpack 45 1 984808171832,
   unpack 39 1 466909076429,
   unpack 41 1 436741505224,
   unpack 36 1 8978743936,
   unpack 39 1 130933574092,
   unpack 36 1 68215069308,
   unpack 37 1 19155486371,
   unpack 36 1 52999132170,
   unpack 36 1 14356153100,
   unpack 35 1 25998581077,
   unpack 34 1 2433647893,
   unpack 30 1 940870043,
   unpack 32 1 108382295,
   unpack 31 1 4354101,
   unpack 31 1 1796431670,
   unpack 72 1 1092055487263533667016,
   unpack 67 1 131920926533414934068,
   unpack 62 1 4265011510071749,
   unpack 59 1 474761635813037780,
   unpack 56 1 15939337610542188,
   unpack 53 1 6812699812092872,
   unpack 50 1 152508215767175,
   unpack 48 1 219907210048189,
   unpack 45 1 2572638081555,
   unpack 42 1 4042110590952,
   unpack 40 1 126676079905,
   unpack 39 1 523856463917,
   unpack 37 1 32120619890,
   unpack 38 1 242986764273,
   unpack 37 1 24518212381,
   unpack 37 1 117767524678,
   unpack 36 1 13782645031,
   unpack 36 1 56272635293,
   unpack 35 1 4916098051,
   unpack 34 1 15951779662,
   unpack 34 1 1929487115,
   unpack 34 1 14480967308,
   unpack 33 1 203124046,
   unpack 33 1 8568274482,
   unpack 71 1 242485214839901170000,
   unpack 67 1 140339742016111105980,
   unpack 64 1 4527201681009843172,
   unpack 60 1 868685760357322723,
   unpack 56 1 4953314281341560,
   unpack 54 1 13624648255299144,
   unpack 51 1 413810761054960,
   unpack 49 1 423204198294864,
   unpack 46 1 4989909427006,
   unpack 44 1 14156597597876,
   unpack 41 1 38687539323,
   unpack 39 1 473666163434,
   unpack 38 1 64370140730,
   unpack 36 1 58658303133,
   unpack 37 1 28799040881,
   unpack 37 1 104177939872,
   unpack 36 1 2578544983,
   unpack 36 1 53722106244,
   unpack 35 1 8077570847,
   unpack 32 1 3976105564,
   unpack 33 1 1848570661,
   unpack 34 1 2721102820,
   unpack 34 1 15287807618,
   unpack 35 1 1658459873,
   unpack 34 1 16332436770,
   unpack 73 1 1022784146252327062689,
   unpack 69 1 512754918571573973891,
   unpack 65 1 6464744453796847008,
   unpack 61 1 1915359301025018672,
   unpack 58 1 57703922779664355,
   unpack 55 1 31793934883872431,
   unpack 52 1 85145342010138,
   unpack 50 1 970063685067234,
   unpack 48 1 45544257429808,
   unpack 46 1 55309779990293,
   unpack 43 1 1687207503328,
   unpack 40 1 1040807101340,
   unpack 39 1 125472478489,
   unpack 36 1 60811589124,
   unpack 37 1 122798880521,
   unpack 34 1 13906484184,
   unpack 35 1 1270979894,
   unpack 37 1 105617921937,
   unpack 35 1 3945408750,
   unpack 30 1 86843848,
   unpack 35 1 5987951874,
   unpack 35 1 31448627906,
   unpack 34 1 14255040189,
   unpack 34 1 15570645072,
   unpack 35 1 7692584578,
   unpack 27 1 26821801,
   unpack 77 1 20768068729396784893156,
   unpack 71 1 2138678187653772265250,
   unpack 67 1 36129214568230687971,
   unpack 63 1 7638617716109919765,
   unpack 60 1 255356528565894524,
   unpack 57 1 119846148625838967,
   unpack 54 1 1113182441493656,
   unpack 52 1 3770529563690883,
   unpack 50 1 257129150818360,
   unpack 48 1 215142984812959,
   unpack 45 1 4725448886388,
   unpack 43 1 6806537400762,
   unpack 41 1 246091265606,
   unpack 40 1 882656191077,
   unpack 37 1 120480613152,
   unpack 39 1 27852761167,
   unpack 36 1 55961499653,
   unpack 38 1 206422527895,
   unpack 38 1 59493839568,
   unpack 36 1 16450993607,
   unpack 36 1 65797153529,
   unpack 37 1 16780140483,
   unpack 38 1 13488925276,
   unpack 39 1 413047330837,
   unpack 36 1 57309522787,
   unpack 40 1 19326464489,
   unpack 42 1 3849548871614,
   unpack 79 1 12897562251342812770030,
   unpack 73 1 8074864740529158159591,
   unpack 68 1 17367095952291573716,
   unpack 65 1 29262267191974780495,
   unpack 62 1 1109819273194585952,
   unpack 59 1 439819685612496502,
   unpack 56 1 7815520128153815,
   unpack 54 1 14031938932823572,
   unpack 52 1 1028783147027614,
   unpack 49 1 558426450822282,
   unpack 48 1 60792272422049,
   unpack 46 1 61705003402232,
   unpack 45 1 3138245040748,
   unpack 45 1 29603341489540,
   unpack 45 1 7332305796024,
   unpack 45 1 26936878663959,
   unpack 45 1 8286589658299,
   unpack 45 1 27476554747745,
   unpack 45 1 7664869326005,
   unpack 45 1 27565796702585,
   unpack 45 1 7689140920549,
   unpack 45 1 27317709750335,
   unpack 45 1 8495978597910,
   unpack 45 1 26619951103523,
   unpack 45 1 7277841142278,
   unpack 45 1 33303349079099,
   unpack 46 1 8010067827929,
   unpack 46 1 61831785145443]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 55 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 55 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 55 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 55 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 55 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 55 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 55 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 55 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 55 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 55 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 55 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 55 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 55 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 55 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 55 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 55 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 55 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 55 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 55 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 55 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 55 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 55 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 55 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 55 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 55 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 55 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 55 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 55 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 55 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 55 := by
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
  · exact line28

end FermionOffset.Pt28s55

namespace FermionOffset.Pt28s56

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 124 1 20633823966279326983230456482242756608

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 119 1 111422694624133112544630793758354078,
   unpack 113 1 1024458116656201700158290070458947,
   unpack 108 1 288506792657464520433143401079730,
   unpack 110 1 183123803940175494346170258199719,
   unpack 101 1 2246513548792148424153852391096,
   unpack 98 1 62938350267509717095085704632,
   unpack 104 1 97463645980297215798966293993,
   unpack 99 1 480896956681142796874808693934,
   unpack 92 1 4665030145745360873168366168,
   unpack 91 1 2395211602305176231007554488,
   unpack 102 1 465729269438695268299516644300,
   unpack 94 1 2415026339520284114072499465,
   unpack 92 1 735261733586555112949259984,
   unpack 88 1 233885089379510190095529689,
   unpack 84 1 4427602477300578992410954,
   unpack 99 1 14649347308208519842464220581,
   unpack 94 1 16760917033643204460620261299,
   unpack 84 1 1014635219935435727162317,
   unpack 86 1 65181924587665769429020379,
   unpack 79 1 509404384917001263576149,
   unpack 78 1 256061622166246125126889,
   unpack 98 1 45596252346107882727806333027,
   unpack 88 1 272377666500733837389830561,
   unpack 87 1 10669010100730648953358637,
   unpack 82 1 3692968452121358462119524,
   unpack 79 1 113351528265968573613794,
   unpack 75 1 2115349535681505759022,
   unpack 74 1 4236702979848220197046,
   unpack 94 1 633078789614400798093589876,
   unpack 88 1 299151217349850611600752094,
   unpack 84 1 2164957202907360637645829,
   unpack 80 1 1160667843520228921991539,
   unpack 75 1 33330154105587703230845,
   unpack 72 1 4095148896026683161541,
   unpack 69 1 122040034026975046943,
   unpack 68 1 234743802266174785948,
   unpack 93 1 1475120523533522168478647422,
   unpack 84 1 4421150298427063780441643,
   unpack 83 1 2219829948949001189142382,
   unpack 75 1 5046017712237206520742,
   unpack 72 1 470036976413788829487,
   unpack 67 1 1741296189356174040,
   unpack 68 1 66893630043447208505,
   unpack 64 1 16532672006354445885,
   unpack 62 1 801475913688165861,
   unpack 89 1 133734557439297667320273493,
   unpack 84 1 18264867196062685200101072,
   unpack 79 1 7910925839902008554367,
   unpack 73 1 9373531409879042243354,
   unpack 66 1 67148787488740766372,
   unpack 66 1 64765679433146328768,
   unpack 64 1 575681665536517449,
   unpack 63 1 8612151054184130011,
   unpack 59 1 445135916121182548,
   unpack 59 1 548951004682508843,
   unpack 87 1 19798505445372421218973083,
   unpack 82 1 4058626511849974075151479,
   unpack 77 1 12241075936494513998478,
   unpack 71 1 1828550609456543815881,
   unpack 67 1 12632083827187805503,
   unpack 64 1 4212418389610470748,
   unpack 64 1 3214532390968758494,
   unpack 59 1 558832354535647870,
   unpack 59 1 52105508585330200,
   unpack 56 1 55687439124051917,
   unpack 56 1 16064372521074012,
   unpack 84 1 1632610846256694050526025,
   unpack 80 1 1033226134210478604249884,
   unpack 75 1 1567061205534293198758,
   unpack 71 1 1803070696418872727237,
   unpack 64 1 18389328634768478956,
   unpack 63 1 7185976422394067397,
   unpack 61 1 305981417226261105,
   unpack 60 1 926375480266926658,
   unpack 57 1 26392825229120192,
   unpack 56 1 56391575336366279,
   unpack 53 1 1544783988193373,
   unpack 52 1 3781360738785874,
   unpack 83 1 1339359084943681642433183,
   unpack 79 1 506564834094402864702671,
   unpack 74 1 2110560508087762971599,
   unpack 70 1 967125400914063735483,
   unpack 64 1 1549993619973710634,
   unpack 62 1 569911013712126626,
   unpack 61 1 347545419747588569,
   unpack 57 1 131989650928984842,
   unpack 57 1 28341432000511728,
   unpack 54 1 14307470033684726,
   unpack 52 1 154376621795868,
   unpack 50 1 902764981028867,
   unpack 49 1 83549587725167,
   unpack 82 1 546109242102103234686562,
   unpack 78 1 246556495870344317616305,
   unpack 73 1 245842852426524496739,
   unpack 69 1 521352686854190371947,
   unpack 63 1 8025465740527624553,
   unpack 60 1 1030875872961819508,
   unpack 58 1 12446199557469045,
   unpack 58 1 227744528351603479,
   unpack 55 1 3912232720402606,
   unpack 53 1 8738770285240015,
   unpack 51 1 290413599135418,
   unpack 50 1 907053322822840,
   unpack 45 1 5123968308098,
   unpack 47 1 132408732323549,
   unpack 80 1 85719317796923975890819,
   unpack 77 1 126973625413935940962267,
   unpack 73 1 1578038817757439589960,
   unpack 67 1 139175837241896553711,
   unpack 62 1 596048775300923856,
   unpack 60 1 1150793165620258859,
   unpack 56 1 15971805813707835,
   unpack 57 1 126448881620084750,
   unpack 54 1 265928102991758,
   unpack 52 1 3985320810517368,
   unpack 51 1 337774155534399,
   unpack 47 1 115712912010236,
   unpack 48 1 54747696125877,
   unpack 42 1 864127826778,
   unpack 46 1 12997605777845,
   unpack 81 1 85148625752707187707840,
   unpack 77 1 117694792292562932383899,
   unpack 71 1 176544881943877486119,
   unpack 67 1 137803820009223124205,
   unpack 59 1 438156258516112105,
   unpack 61 1 1980884978409666097,
   unpack 57 1 16942624369050860,
   unpack 57 1 111893608178114521,
   unpack 53 1 70325852315141,
   unpack 52 1 4163050580768448,
   unpack 49 1 127453222106667,
   unpack 49 1 435446316243450,
   unpack 45 1 32972117759318,
   unpack 46 1 62750452561813,
   unpack 43 1 8039402532466,
   unpack 45 1 27686393850533,
   unpack 82 1 928526438827172340754532,
   unpack 75 1 37444341294243096477997,
   unpack 70 1 125561036578185773526,
   unpack 66 1 62026421514499095550,
   unpack 63 1 1956986782136058727,
   unpack 60 1 1004911443725620165,
   unpack 59 1 138581403700334032,
   unpack 56 1 55150557775260331,
   unpack 54 1 1736474629282004,
   unpack 51 1 1711486193829876,
   unpack 50 1 171889180936687,
   unpack 43 1 7698988646432,
   unpack 47 1 33264662735467,
   unpack 44 1 4034027446007,
   unpack 45 1 8150789156102,
   unpack 41 1 488325508396,
   unpack 43 1 661255803702,
   unpack 80 1 64001044224888599487971,
   unpack 74 1 14481651753086065670281,
   unpack 69 1 30233298783577770824,
   unpack 65 1 31562114941402205091,
   unpack 62 1 426109770181306980,
   unpack 60 1 1119772203759323559,
   unpack 58 1 58597723271624334,
   unpack 56 1 60193788865327228,
   unpack 53 1 572771263168279,
   unpack 51 1 2146530226237691,
   unpack 48 1 19717304442965,
   unpack 47 1 138140425423894,
   unpack 43 1 2094953647337,
   unpack 45 1 27910133673909,
   unpack 43 1 1636984320603,
   unpack 43 1 8748204114667,
   unpack 41 1 381437970773,
   unpack 42 1 3587302721825,
   unpack 80 1 288528942925139956339403,
   unpack 72 1 3743026646435633559219,
   unpack 69 1 68454205910870739654,
   unpack 64 1 15539489247539452194,
   unpack 62 1 95917957925507395,
   unpack 60 1 890371901193599547,
   unpack 58 1 64261100693486881,
   unpack 55 1 34222859146181512,
   unpack 53 1 925612756061806,
   unpack 50 1 1103583963460130,
   unpack 49 1 121669389256587,
   unpack 45 1 35031456469771,
   unpack 45 1 2838129579774,
   unpack 41 1 1918112247368,
   unpack 43 1 386666672183,
   unpack 42 1 3529205601624,
   unpack 42 1 500707747202,
   unpack 40 1 962075866440,
   unpack 40 1 39851310384,
   unpack 79 1 57845294930049523254082,
   unpack 72 1 3820135720977111826526,
   unpack 68 1 52882046868502949508,
   unpack 65 1 29449771001056383684,
   unpack 62 1 770694313901020579,
   unpack 60 1 919927059473843586,
   unpack 57 1 21850645607558297,
   unpack 55 1 32645314371696124,
   unpack 53 1 2170036122902682,
   unpack 50 1 1060320534252824,
   unpack 47 1 3256190597308,
   unpack 46 1 68835057887569,
   unpack 40 1 9172433791,
   unpack 44 1 13408002189455,
   unpack 42 1 841457061823,
   unpack 42 1 4278676216113,
   unpack 39 1 100239201335,
   unpack 41 1 1690059188984,
   unpack 37 1 34133097914,
   unpack 37 1 125453926841,
   unpack 80 1 150051279814878929553065,
   unpack 72 1 4291478868349620565300,
   unpack 67 1 27285038180298001367,
   unpack 65 1 29491865815177158582,
   unpack 62 1 838439350475814209,
   unpack 59 1 509710430509152804,
   unpack 57 1 9709479815264427,
   unpack 54 1 17530909379102472,
   unpack 53 1 1895980285405082,
   unpack 49 1 460386414084795,
   unpack 48 1 20981001067082,
   unpack 43 1 7768037043107,
   unpack 45 1 4227141469081,
   unpack 39 1 417421293296,
   unpack 43 1 181544606099,
   unpack 42 1 3413033562233,
   unpack 42 1 561511780435,
   unpack 40 1 936524145245,
   unpack 41 1 484353889450,
   unpack 39 1 428563860591,
   unpack 39 1 124156831313,
   unpack 78 1 48744398868179178366676,
   unpack 73 1 7741216689314200674784,
   unpack 67 1 8563617870324896671,
   unpack 65 1 31200068325185192334,
   unpack 61 1 72502026322519629,
   unpack 59 1 540206921633798629,
   unpack 56 1 1963107212339298,
   unpack 55 1 28176045758304686,
   unpack 52 1 1104659432694421,
   unpack 50 1 866232150246005,
   unpack 46 1 7539839470354,
   unpack 46 1 59085914080343,
   unpack 42 1 202279729022,
   unpack 44 1 14537502324593,
   unpack 42 1 628701735187,
   unpack 43 1 7073826664853,
   unpack 40 1 96680502046,
   unpack 41 1 1876976681791,
   unpack 34 1 3747519473,
   unpack 39 1 542020958509,
   unpack 39 1 119707195901,
   unpack 40 1 840647669796,
   unpack 79 1 103999998714268166532135,
   unpack 73 1 8674635479757321689825,
   unpack 69 1 117858015404794919023,
   unpack 65 1 29229002260301150048,
   unpack 62 1 1069891913397681365,
   unpack 59 1 440970065864734576,
   unpack 57 1 35515065175597109,
   unpack 54 1 13955581763171594,
   unpack 52 1 906005635441584,
   unpack 48 1 225875748554408,
   unpack 47 1 24505310048090,
   unpack 45 1 26564012690773,
   unpack 44 1 1527753776341,
   unpack 43 1 6761214245104,
   unpack 43 1 1163932086029,
   unpack 42 1 3467837020129,
   unpack 41 1 80617471825,
   unpack 39 1 444757850711,
   unpack 40 1 243478271794,
   unpack 35 1 7893904674,
   unpack 35 1 34140741649,
   unpack 39 1 122430626506,
   unpack 39 1 67710904135,
   unpack 77 1 966470561124114723449,
   unpack 74 1 14441418814381595457363,
   unpack 69 1 1814700484555190763,
   unpack 65 1 34802175184144126261,
   unpack 62 1 884873238569232825,
   unpack 59 1 479021792370527512,
   unpack 56 1 4829013422815325,
   unpack 54 1 15840465109537075,
   unpack 52 1 1104848336955847,
   unpack 49 1 431938971018860,
   unpack 47 1 12633158953585,
   unpack 45 1 29086736263869,
   unpack 43 1 818063830145,
   unpack 43 1 8692498571423,
   unpack 43 1 2013744870436,
   unpack 43 1 7333460178986,
   unpack 42 1 997615634081,
   unpack 41 1 1826818227581,
   unpack 39 1 71811363523,
   unpack 39 1 516095456539,
   unpack 39 1 29775450475,
   unpack 38 1 251021171313,
   unpack 39 1 481237191157,
   unpack 40 1 1047462537231,
   unpack 79 1 75075546796494668221319,
   unpack 74 1 18510717435152442860566,
   unpack 70 1 47598315545182280764,
   unpack 66 1 65749293282924766604,
   unpack 63 1 1846182653218413874,
   unpack 60 1 1014032642179161496,
   unpack 58 1 69340813254969143,
   unpack 55 1 30241225884882474,
   unpack 53 1 2068649422485771,
   unpack 50 1 896470999239390,
   unpack 48 1 36655071523790,
   unpack 45 1 32224891268926,
   unpack 43 1 1121197748965,
   unpack 42 1 663271373904,
   unpack 43 1 1754703913671,
   unpack 42 1 4184058809414,
   unpack 43 1 2196506603597,
   unpack 41 1 2078190347632,
   unpack 41 1 419455421352,
   unpack 38 1 259212043165,
   unpack 40 1 118148381484,
   unpack 39 1 72715733945,
   unpack 37 1 3403869273,
   unpack 42 1 1052901534015,
   unpack 40 1 179962206615,
   unpack 80 1 182919758292014712162504,
   unpack 76 1 62640968788401165714042,
   unpack 72 1 939510101953252421795,
   unpack 68 1 224856011235246431283,
   unpack 64 1 1707992664300537161,
   unpack 62 1 3724404043313544398,
   unpack 59 1 69889594517791028,
   unpack 56 1 69622722226422221,
   unpack 54 1 3056098139078249,
   unpack 51 1 2187209326809332,
   unpack 48 1 37195010805119,
   unpack 47 1 134959663279949,
   unpack 45 1 5376932332522,
   unpack 41 1 1889171499058,
   unpack 43 1 8454084749646,
   unpack 42 1 3379661590897,
   unpack 42 1 467966815431,
   unpack 43 1 6998193510122,
   unpack 41 1 92106271483,
   unpack 41 1 1956503704636,
   unpack 41 1 22703352215,
   unpack 42 1 3423981676729,
   unpack 40 1 150796060051,
   unpack 42 1 3725794650925,
   unpack 41 1 350974505369,
   unpack 43 1 1691502031194,
   unpack 84 1 4745405161184207487456548,
   unpack 78 1 227102653096639242620923,
   unpack 73 1 376327656638063587169,
   unpack 69 1 552256407726815479674,
   unpack 66 1 11063027751440796776,
   unpack 63 1 8791905400135470373,
   unpack 61 1 416269895072683720,
   unpack 58 1 234261684482614808,
   unpack 56 1 16368841059328421,
   unpack 53 1 7176248797717217,
   unpack 51 1 483362020186901,
   unpack 49 1 498813146175025,
   unpack 48 1 60480262607011,
   unpack 46 1 68833980683848,
   unpack 44 1 16200384394847,
   unpack 45 1 1064128512547,
   unpack 39 1 476076500608,
   unpack 44 1 14121289112788,
   unpack 43 1 1848610998535,
   unpack 42 1 413062909702,
   unpack 41 1 472959440530,
   unpack 39 1 78037625789,
   unpack 43 1 994104609435,
   unpack 42 1 4300348624676,
   unpack 43 1 7399573143352,
   unpack 44 1 4384521718705,
   unpack 44 1 16443547570931,
   unpack 86 1 12595111471479020989455527,
   unpack 79 1 509002602483172030196575,
   unpack 75 1 6070082015413341262445,
   unpack 71 1 1990810961243792896178,
   unpack 68 1 63763438062352216055,
   unpack 65 1 30631377027241720202,
   unpack 62 1 75552563689996629,
   unpack 60 1 927055789176474193,
   unpack 57 1 4322261613674151,
   unpack 55 1 32024145190672679,
   unpack 54 1 3612058855540641,
   unpack 52 1 4241697021927092,
   unpack 52 1 1125331611848641,
   unpack 51 1 1968973648888959,
   unpack 51 1 397428372747636,
   unpack 51 1 1724297774224773,
   unpack 51 1 533730295474136,
   unpack 51 1 1798162291506331,
   unpack 51 1 439484818740814,
   unpack 51 1 1777054922763270,
   unpack 51 1 489469881252418,
   unpack 51 1 1788389216432618,
   unpack 51 1 483156290255969,
   unpack 51 1 1694891673771825,
   unpack 51 1 484723462261418,
   unpack 52 1 3439802562483427,
   unpack 52 1 465990123563129,
   unpack 50 1 1113548093915212]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 56 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 56 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 56 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 56 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 56 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 56 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 56 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 56 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 56 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 56 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 56 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 56 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 56 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 56 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 56 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 56 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 56 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 56 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 56 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 56 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 56 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 56 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 56 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 56 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 56 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 56 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 56 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 56 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 56 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 56 := by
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
  · exact line28

end FermionOffset.Pt28s56

namespace FermionOffset.Pt28s57

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 121 1 2329227995784915872903807060280344576

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 116 1 19201764495558934707078532899800433,
   unpack 110 1 225435001496218626734393112750559,
   unpack 105 1 33025638281197986077143272193890,
   unpack 107 1 37252144481426594776363193397832,
   unpack 98 1 282451248954586906620145993004,
   unpack 94 1 1487056914839800209624015147,
   unpack 101 1 243574908179966363421992469677,
   unpack 95 1 36309726011936298146930353984,
   unpack 89 1 567745323054714032335869818,
   unpack 88 1 273478394868706108692712878,
   unpack 99 1 102659031536081777929805393332,
   unpack 91 1 16355485938144199940302678,
   unpack 89 1 140251247233332793873470234,
   unpack 84 1 17009563586763097487276146,
   unpack 80 1 116105970371299019068560,
   unpack 96 1 14678244424042516740764415750,
   unpack 90 1 1217955608550208667968397635,
   unpack 83 1 558873146512127365304999,
   unpack 82 1 4780499922759964409915918,
   unpack 76 1 56965927470931583507258,
   unpack 74 1 18694952986149538031838,
   unpack 95 1 7505801683583188363808304030,
   unpack 85 1 8434555794920428576760858,
   unpack 84 1 3073964655722787061972241,
   unpack 78 1 232481270083143159153370,
   unpack 76 1 17191355666966272043254,
   unpack 72 1 613330152427572640588,
   unpack 70 1 203132871089897085704,
   unpack 91 1 590144909324798564259646185,
   unpack 86 1 59685492356832537086989546,
   unpack 80 1 45663131586273720503375,
   unpack 77 1 137543834691841577240549,
   unpack 72 1 4276566916820327425889,
   unpack 69 1 463320364601413742352,
   unpack 61 1 112745726870539438,
   unpack 64 1 18076093973526941161,
   unpack 90 1 282220360491346994140022979,
   unpack 79 1 10077458891586547813872,
   unpack 79 1 33325352782671642066821,
   unpack 72 1 1128028183145153018991,
   unpack 69 1 127256292902809212127,
   unpack 63 1 113914801521229925,
   unpack 64 1 4306594198912628728,
   unpack 61 1 2063219350769710379,
   unpack 59 1 117711604171794573,
   unpack 85 1 5067990611002372477290182,
   unpack 81 1 2045763485922331920223952,
   unpack 76 1 6824249400619694843916,
   unpack 70 1 913979382863583990830,
   unpack 65 1 256729577787552481,
   unpack 58 1 71343916443826802,
   unpack 61 1 544537139625827377,
   unpack 60 1 996740716297551728,
   unpack 52 1 4260145442397150,
   unpack 56 1 62104442155099650,
   unpack 84 1 3043241164990403453232216,
   unpack 78 1 301185033375467425866639,
   unpack 74 1 3046789623631071587754,
   unpack 67 1 130442447001788070782,
   unpack 64 1 3403600364236508118,
   unpack 61 1 126646614907053687,
   unpack 61 1 568644358713407344,
   unpack 56 1 57526853803226145,
   unpack 56 1 10469718815934844,
   unpack 53 1 7035335643683630,
   unpack 52 1 395862904091240,
   unpack 81 1 77999514510686921465700,
   unpack 77 1 122132984660798861621279,
   unpack 72 1 756960797139565197664,
   unpack 68 1 239448742344033786705,
   unpack 63 1 8513966979139345024,
   unpack 60 1 960422684995824699,
   unpack 58 1 67732585642256582,
   unpack 57 1 108810742145900124,
   unpack 54 1 4215244593320514,
   unpack 52 1 4400028346502165,
   unpack 50 1 252591807494885,
   unpack 48 1 270503996357059,
   unpack 80 1 295709668137667560213006,
   unpack 76 1 57190129799201448576258,
   unpack 71 1 369865311854644643149,
   unpack 67 1 112776551766572382731,
   unpack 61 1 529069156333734573,
   unpack 59 1 142743349373208032,
   unpack 58 1 70473440343414788,
   unpack 55 1 27024528550761944,
   unpack 53 1 275584670222219,
   unpack 51 1 1726703026983271,
   unpack 49 1 66620935508970,
   unpack 46 1 64971379331004,
   unpack 45 1 383798821803,
   unpack 78 1 68746433508918504193450,
   unpack 74 1 16996319016472950004152,
   unpack 70 1 130092290525922426440,
   unpack 65 1 32539190969172438213,
   unpack 57 1 18055325007596984,
   unpack 54 1 13844531769232478,
   unpack 56 1 17136294604274972,
   unpack 54 1 15258238011754178,
   unpack 52 1 881744886373997,
   unpack 50 1 956474648801782,
   unpack 48 1 67754164107910,
   unpack 46 1 65840916835513,
   unpack 43 1 1647651405610,
   unpack 44 1 13372760192244,
   unpack 76 1 1887871381717630435309,
   unpack 73 1 8371196672845378880863,
   unpack 69 1 61227218579254260537,
   unpack 64 1 14642608370590398947,
   unpack 57 1 24752135091007140,
   unpack 57 1 121276258447415576,
   unpack 54 1 2594551375071677,
   unpack 53 1 8603847727101027,
   unpack 51 1 338743803937885,
   unpack 49 1 463748943843373,
   unpack 47 1 9947397999857,
   unpack 44 1 14946527726894,
   unpack 44 1 1717993191101,
   unpack 40 1 968002570651,
   unpack 42 1 730723459781,
   unpack 78 1 57761730666716800148632,
   unpack 73 1 7544011335901405930827,
   unpack 67 1 4005169976319906063,
   unpack 63 1 9195910537953111896,
   unpack 58 1 225612153191336669,
   unpack 58 1 222064609723512324,
   unpack 54 1 3075480706854306,
   unpack 53 1 7372701270889061,
   unpack 50 1 118610028982426,
   unpack 49 1 444211998348153,
   unpack 45 1 2585615033344,
   unpack 45 1 29317346524109,
   unpack 38 1 35295362761,
   unpack 42 1 4199764909585,
   unpack 38 1 239575225840,
   unpack 41 1 1721546155634,
   unpack 78 1 10002394419024979515944,
   unpack 71 1 2258821276400653962582,
   unpack 67 1 30845524537303891619,
   unpack 61 1 2107708928660770099,
   unpack 59 1 16210553523367385,
   unpack 56 1 70677900138495251,
   unpack 55 1 5357855810199959,
   unpack 52 1 3668482734922771,
   unpack 51 1 480677316433318,
   unpack 47 1 130766526880755,
   unpack 46 1 2558636674334,
   unpack 42 1 3652210832992,
   unpack 43 1 1355983237180,
   unpack 37 1 23418600047,
   unpack 41 1 327873517110,
   unpack 37 1 12552811404,
   unpack 39 1 17521275993,
   unpack 77 1 30042447198659418448451,
   unpack 70 1 989824135647394059800,
   unpack 66 1 15788515089727033565,
   unpack 61 1 1841450748243140710,
   unpack 59 1 93010183571643681,
   unpack 57 1 113960646151976869,
   unpack 54 1 2555069869691446,
   unpack 52 1 4053806033568955,
   unpack 50 1 263132772811850,
   unpack 48 1 227927324013814,
   unpack 45 1 8205966720529,
   unpack 44 1 14566586961644,
   unpack 40 1 123407119687,
   unpack 41 1 2074594074046,
   unpack 39 1 70041263386,
   unpack 40 1 874070362500,
   unpack 37 1 1323179581,
   unpack 38 1 234156082937,
   unpack 76 1 8453382404095427640009,
   unpack 69 1 580000013040676189469,
   unpack 65 1 4855374488729457264,
   unpack 61 1 2102464933616031885,
   unpack 59 1 92921621004116324,
   unpack 56 1 63749068425408657,
   unpack 54 1 2370740891585025,
   unpack 52 1 3571069737304674,
   unpack 50 1 227142795550096,
   unpack 47 1 118130920683309,
   unpack 45 1 2846556791964,
   unpack 42 1 3379871067832,
   unpack 42 1 848194476529,
   unpack 39 1 445196967411,
   unpack 40 1 162503788275,
   unpack 38 1 222978098324,
   unpack 38 1 20253954514,
   unpack 36 1 68124133971,
   unpack 36 1 459807329,
   unpack 76 1 18528359353734595344004,
   unpack 69 1 531119410532590200024,
   unpack 64 1 893282659122601966,
   unpack 62 1 3767557028348910708,
   unpack 58 1 10171090184171484,
   unpack 56 1 66684899182397702,
   unpack 53 1 716571562370205,
   unpack 52 1 3455295801501094,
   unpack 49 1 95176499021372,
   unpack 47 1 113219964764739,
   unpack 44 1 3364723610365,
   unpack 43 1 7105093977454,
   unpack 39 1 128426711750,
   unpack 40 1 1033109143998,
   unpack 38 1 14330727640,
   unpack 39 1 448697053528,
   unpack 36 1 10135582697,
   unpack 37 1 109785465624,
   unpack 34 1 13272386708,
   unpack 35 1 27269709308,
   unpack 76 1 3774175819264345519992,
   unpack 69 1 473604979216069539081,
   unpack 65 1 8641615528119438555,
   unpack 61 1 2223309384828955905,
   unpack 59 1 143281426267204498,
   unpack 56 1 54985560681785754,
   unpack 54 1 3827953313817882,
   unpack 51 1 1875837359919905,
   unpack 49 1 51956241465390,
   unpack 46 1 54674039543733,
   unpack 45 1 7589984974020,
   unpack 40 1 1058559556756,
   unpack 41 1 162930350048,
   unpack 39 1 413641090760,
   unpack 40 1 237043578988,
   unpack 37 1 130901278980,
   unpack 38 1 44602274620,
   unpack 35 1 34061244931,
   unpack 37 1 33147104470,
   unpack 35 1 29256606961,
   unpack 36 1 13784469735,
   unpack 73 1 893865491672260756949,
   unpack 69 1 514528050692685569362,
   unpack 65 1 8062185622749522610,
   unpack 61 1 2065753449984805439,
   unpack 58 1 21427927518483586,
   unpack 55 1 33763423100557044,
   unpack 53 1 1440013834889168,
   unpack 51 1 1920280051418659,
   unpack 48 1 23737731824249,
   unpack 46 1 59837980967340,
   unpack 44 1 4335509039245,
   unpack 42 1 4003770887041,
   unpack 40 1 204731743222,
   unpack 40 1 1095342791004,
   unpack 39 1 120964835648,
   unpack 39 1 481291032717,
   unpack 37 1 30111676811,
   unpack 37 1 109550169237,
   unpack 35 1 25916466558,
   unpack 34 1 13882766229,
   unpack 32 1 330433284,
   unpack 35 1 32928196890,
   unpack 74 1 2473798370191003084063,
   unpack 69 1 567830056938954719498,
   unpack 65 1 4414971582015125946,
   unpack 61 1 2105346359201374818,
   unpack 58 1 58376002019376268,
   unpack 55 1 30152910954997754,
   unpack 53 1 1527301834717043,
   unpack 50 1 1035348786305903,
   unpack 48 1 37607470716121,
   unpack 45 1 32590565080468,
   unpack 43 1 762435747250,
   unpack 41 1 1969606054058,
   unpack 40 1 99032446898,
   unpack 39 1 536711055242,
   unpack 39 1 14162708921,
   unpack 38 1 244651815123,
   unpack 38 1 58844133596,
   unpack 36 1 56294287674,
   unpack 36 1 6167545354,
   unpack 35 1 29163388790,
   unpack 34 1 2408872361,
   unpack 35 1 3511267974,
   unpack 34 1 131825657,
   unpack 73 1 710672829502588651374,
   unpack 69 1 587788532370435857260,
   unpack 66 1 15693156223849792767,
   unpack 62 1 3606767451569706528,
   unpack 58 1 50720448272062551,
   unpack 55 1 32549573388939746,
   unpack 53 1 1694571550192744,
   unpack 50 1 1062724218879803,
   unpack 48 1 52351094701542,
   unpack 45 1 30774600943551,
   unpack 43 1 288153246961,
   unpack 41 1 1727272562692,
   unpack 38 1 4771078671,
   unpack 39 1 502964477618,
   unpack 38 1 3837640827,
   unpack 39 1 444579627802,
   unpack 38 1 57193801528,
   unpack 37 1 126214784380,
   unpack 36 1 7076125628,
   unpack 37 1 110689158272,
   unpack 37 1 31628201269,
   unpack 37 1 107234848764,
   unpack 35 1 7912446756,
   unpack 37 1 110793942554,
   unpack 75 1 6789418430404157535084,
   unpack 71 1 1804322863462507916024,
   unpack 67 1 34736583282868442367,
   unpack 62 1 4377250439281516956,
   unpack 59 1 101976056811887679,
   unpack 57 1 109736650948104983,
   unpack 54 1 2819480826042451,
   unpack 51 1 2009984309732281,
   unpack 49 1 137702806319608,
   unpack 46 1 60873385648815,
   unpack 44 1 3027541129249,
   unpack 41 1 2169497985544,
   unpack 39 1 116601078924,
   unpack 36 1 12466518439,
   unpack 39 1 116811435578,
   unpack 38 1 228050908679,
   unpack 38 1 21570969287,
   unpack 37 1 119234881367,
   unpack 36 1 2062639972,
   unpack 34 1 14937084043,
   unpack 36 1 12019670083,
   unpack 36 1 14786190760,
   unpack 35 1 26401636184,
   unpack 36 1 1149224724,
   unpack 36 1 4323765812,
   unpack 78 1 64019558199556621020262,
   unpack 72 1 4714259673720327084333,
   unpack 68 1 45638563112592368735,
   unpack 64 1 14881309302332855430,
   unpack 61 1 548645474418413567,
   unpack 58 1 251475362210856325,
   unpack 55 1 1154522096797092,
   unpack 53 1 7024278056517718,
   unpack 50 1 196996597513419,
   unpack 47 1 131795538557034,
   unpack 44 1 1349177117948,
   unpack 43 1 7043788977399,
   unpack 42 1 682197799371,
   unpack 40 1 896555371995,
   unpack 39 1 417498029082,
   unpack 38 1 261398132843,
   unpack 39 1 110709967806,
   unpack 39 1 488558277170,
   unpack 39 1 81484473678,
   unpack 38 1 219573775202,
   unpack 39 1 112232973428,
   unpack 39 1 417741317131,
   unpack 38 1 31335167389,
   unpack 38 1 271826156611,
   unpack 37 1 22778266580,
   unpack 35 1 31757355998,
   unpack 80 1 29500070072063633815466,
   unpack 74 1 17235342442272069183540,
   unpack 70 1 261765317799863516324,
   unpack 66 1 58294644356891804335,
   unpack 62 1 277970008344054173,
   unpack 60 1 885291811662864419,
   unpack 57 1 23249812943991402,
   unpack 54 1 15601982665945633,
   unpack 52 1 1083425658459931,
   unpack 49 1 464950461707783,
   unpack 47 1 34095449268423,
   unpack 45 1 30535348656349,
   unpack 44 1 3117664549332,
   unpack 43 1 7643680752228,
   unpack 38 1 35076984452,
   unpack 41 1 191594811207,
   unpack 34 1 2973963903,
   unpack 39 1 425289742183,
   unpack 39 1 124952373827,
   unpack 38 1 68582375268,
   unpack 40 1 178430127925,
   unpack 38 1 224379517406,
   unpack 38 1 230670361366,
   unpack 38 1 1912950549,
   unpack 36 1 66020354141,
   unpack 42 1 3876887678246,
   unpack 42 1 1026270547045,
   unpack 83 1 2091661149257499636895646,
   unpack 76 1 59154555328196172458653,
   unpack 71 1 126952433197552789443,
   unpack 67 1 147237248805672709644,
   unpack 64 1 2727835706880528378,
   unpack 61 1 1951165495498245383,
   unpack 59 1 132684696988206100,
   unpack 56 1 57781625052836743,
   unpack 54 1 4150817885623068,
   unpack 51 1 2185967114885101,
   unpack 50 1 195832982075632,
   unpack 48 1 275006146654553,
   unpack 48 1 67190547436147,
   unpack 47 1 134828787451355,
   unpack 47 1 21565095741537,
   unpack 47 1 113410562965119,
   unpack 47 1 29398559313459,
   unpack 47 1 116647392195984,
   unpack 47 1 27469194288541,
   unpack 47 1 115663730731358,
   unpack 47 1 28747724134949,
   unpack 47 1 116218592063866,
   unpack 47 1 28275761779733,
   unpack 47 1 108199869555353,
   unpack 47 1 31604126483459,
   unpack 48 1 211635738419935,
   unpack 48 1 48985705883909,
   unpack 47 1 116837263106606]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 57 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 57 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 57 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 57 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 57 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 57 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 57 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 57 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 57 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 57 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 57 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 57 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 57 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 57 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 57 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 57 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 57 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 57 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 57 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 57 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 57 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 57 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 57 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 57 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 57 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 57 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 57 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 57 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 57 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 57 := by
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
  · exact line28

end FermionOffset.Pt28s57

namespace FermionOffset.Pt28s58

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 128 1 270141183460469231731687303715884105728

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 122 1 348194417680794613573184819905352951,
   unpack 117 1 41247900389292720457386229902595748,
   unpack 111 1 2595032939961826339544842466341043,
   unpack 113 1 1417300452153199341430693310127028,
   unpack 105 1 34290449171381955196955536496809,
   unpack 100 1 157534147444409279291856987377,
   unpack 108 1 55334435277862890551611251589852,
   unpack 102 1 4318454655272329971825742894126,
   unpack 96 1 65732843098095470568173169931,
   unpack 95 1 32093516008433644035374503906,
   unpack 106 1 19128612122028414199669763249961,
   unpack 98 1 46697653380710284157964603821,
   unpack 95 1 4235779392243375744733440979,
   unpack 90 1 1216809366015766892545467356,
   unpack 87 1 28238360728751574476234151,
   unpack 102 1 46911363758819063250418463839,
   unpack 97 1 130071126660617647733150974505,
   unpack 91 1 591189228715070150919840408,
   unpack 89 1 519961144487882220349794857,
   unpack 83 1 7291882146804847562230963,
   unpack 81 1 1948713456518811373392434,
   unpack 101 1 128012844410647967324921692922,
   unpack 92 1 1183274823207871895346818887,
   unpack 91 1 601933362902483278507255620,
   unpack 84 1 17325898818688593651282147,
   unpack 82 1 490458677097172704707581,
   unpack 78 1 8904318916779688192081,
   unpack 76 1 10187416289401908354883,
   unpack 98 1 60303394529539201581765038510,
   unpack 92 1 3807870657138976054243380233,
   unpack 87 1 12233943320480035832848832,
   unpack 84 1 14681395963977134749625075,
   unpack 78 1 262985381300648475879043,
   unpack 75 1 34242485454256459153219,
   unpack 70 1 292420532490633896841,
   unpack 71 1 1823395523391612308725,
   unpack 96 1 10286157613767676818265142834,
   unpack 87 1 145357817365645850967647789,
   unpack 86 1 12271946655867232497183118,
   unpack 75 1 208065985333503646779,
   unpack 75 1 3921124424387923415028,
   unpack 69 1 551468220051285709174,
   unpack 70 1 256605794086880949050,
   unpack 68 1 237149570965907076350,
   unpack 65 1 1573809420370886802,
   unpack 92 1 365840835968350955734251181,
   unpack 88 1 257745769701100777650615363,
   unpack 83 1 2040948878767526187517638,
   unpack 77 1 130042330888659646840369,
   unpack 69 1 104479559551302707295,
   unpack 69 1 521043703588099078808,
   unpack 65 1 4321784421624952079,
   unpack 67 1 121906768160481362707,
   unpack 62 1 4276393292134059193,
   unpack 63 1 7534302552753769698,
   unpack 90 1 172622815697690984055569536,
   unpack 86 1 63441580428359348683242935,
   unpack 81 1 562187275659993359480464,
   unpack 74 1 17983421994717515565929,
   unpack 70 1 194850245507435958238,
   unpack 68 1 28655122121721603402,
   unpack 67 1 17179232476975608734,
   unpack 62 1 4285941231963698324,
   unpack 63 1 2012123408640168568,
   unpack 59 1 470120024441646988,
   unpack 59 1 48234849786560548,
   unpack 88 1 18860335185148695219890289,
   unpack 84 1 15866145731233952139498464,
   unpack 79 1 109908356014209620302262,
   unpack 74 1 15491475062766301146653,
   unpack 70 1 1009545573413215532327,
   unpack 67 1 117521502386784448126,
   unpack 64 1 2789269900663685942,
   unpack 63 1 8012355327534620530,
   unpack 60 1 214705610385721077,
   unpack 59 1 538282723579749276,
   unpack 56 1 7610925940556421,
   unpack 56 1 56146908525081693,
   unpack 86 1 10782651415345829565304783,
   unpack 82 1 4329681636220914827141173,
   unpack 78 1 70584248708376585315570,
   unpack 72 1 4264600720606468659313,
   unpack 66 1 60866321406007242610,
   unpack 61 1 1827504905704798794,
   unpack 64 1 4079728015436769751,
   unpack 61 1 1912558461471783312,
   unpack 60 1 249283468563860716,
   unpack 57 1 128914186331375864,
   unpack 56 1 12708142772924994,
   unpack 53 1 7519431611838360,
   unpack 53 1 2046303314338988,
   unpack 85 1 7901885678636225034200286,
   unpack 81 1 2111709649272338530309434,
   unpack 77 1 34357882095420407989659,
   unpack 70 1 1004282762334583026868,
   unpack 65 1 566713368223141773,
   unpack 62 1 4047523101715718345,
   unpack 62 1 636324133205494955,
   unpack 61 1 1739780575063622187,
   unpack 58 1 54216675970211356,
   unpack 57 1 117425774536595148,
   unpack 54 1 3428620890067054,
   unpack 53 1 8208227780368134,
   unpack 49 1 38418073755408,
   unpack 51 1 1691277496472738,
   unpack 85 1 7909224236440689067919394,
   unpack 81 1 1877914141827222175222535,
   unpack 75 1 716815606840740373550,
   unpack 69 1 547047658748085131181,
   unpack 66 1 9075731117753652631,
   unpack 62 1 3664348078528184616,
   unpack 62 1 666099236548977972,
   unpack 59 1 463958914082300997,
   unpack 58 1 33838480542035469,
   unpack 55 1 28122585789076783,
   unpack 54 1 1093264681846696,
   unpack 49 1 508880918456514,
   unpack 51 1 196265586221781,
   unpack 46 1 14009532767847,
   unpack 49 1 89113892461349,
   unpack 85 1 7972029156890017959908680,
   unpack 80 1 1011446684927475626253640,
   unpack 74 1 3597857852123689564549,
   unpack 70 1 939902444317317561089,
   unpack 58 1 3087747434396902,
   unpack 64 1 16655626658939081855,
   unpack 60 1 46297813376850384,
   unpack 60 1 908762169180949410,
   unpack 56 1 15740178373582015,
   unpack 56 1 56469654358603949,
   unpack 51 1 455355752702857,
   unpack 52 1 3817785902927159,
   unpack 47 1 112571873347018,
   unpack 49 1 517397803814838,
   unpack 46 1 53551634016087,
   unpack 48 1 214786587250164,
   unpack 84 1 575519705036792952143062,
   unpack 78 1 285500863347603664479801,
   unpack 73 1 597517538156147904264,
   unpack 67 1 112129027053065652062,
   unpack 66 1 8958727033218012544,
   unpack 63 1 7193428385565061510,
   unpack 61 1 149079396671663917,
   unpack 58 1 257924405575467633,
   unpack 57 1 20775436146182635,
   unpack 54 1 13725978690427712,
   unpack 53 1 1424726008922585,
   unpack 48 1 250442790136314,
   unpack 50 1 241042594738084,
   unpack 44 1 672342573419,
   unpack 48 1 68994812805714,
   unpack 43 1 8119889716028,
   unpack 46 1 10939794891711,
   unpack 83 1 498956295152359379690880,
   unpack 76 1 73963753213668668249094,
   unpack 72 1 616425592788909466751,
   unpack 66 1 65814547727818863550,
   unpack 66 1 17046380556221622495,
   unpack 63 1 7914348687108937199,
   unpack 60 1 47852933647714983,
   unpack 59 1 440559691997334151,
   unpack 56 1 13698696094727667,
   unpack 54 1 16809559859741792,
   unpack 51 1 281286050721613,
   unpack 51 1 1718020719608604,
   unpack 46 1 358377743895,
   unpack 48 1 220968762609379,
   unpack 45 1 1518022524132,
   unpack 46 1 62161118258611,
   unpack 44 1 1772263125350,
   unpack 44 1 16104581371990,
   unpack 82 1 381119570891918823994937,
   unpack 76 1 61499977872494067528895,
   unpack 71 1 418136355410013548357,
   unpack 67 1 138805076505113337942,
   unpack 65 1 87453124319665018,
   unpack 62 1 4331459995500691845,
   unpack 61 1 561432328845257701,
   unpack 58 1 242302252807206287,
   unpack 56 1 8187368228406070,
   unpack 53 1 8459389343145364,
   unpack 52 1 915694585631412,
   unpack 48 1 245021083249044,
   unpack 48 1 28071528378044,
   unpack 45 1 26785143233610,
   unpack 46 1 13368137627531,
   unpack 44 1 15616090018424,
   unpack 44 1 1916671496433,
   unpack 42 1 3541384135834,
   unpack 42 1 462371992199,
   unpack 82 1 1152820591454748826645243,
   unpack 76 1 62910945354378483755134,
   unpack 69 1 39575652764021645160,
   unpack 68 1 259922048995908015858,
   unpack 65 1 6640603603200342931,
   unpack 63 1 7181372044248365416,
   unpack 60 1 252723823576136946,
   unpack 58 1 245448136138610934,
   unpack 55 1 3174821768149126,
   unpack 53 1 8489073695131352,
   unpack 50 1 16965459139998,
   unpack 50 1 849202261782184,
   unpack 45 1 4279698856871,
   unpack 46 1 68685388325396,
   unpack 44 1 2784544041277,
   unpack 45 1 29499698562137,
   unpack 42 1 305122917795,
   unpack 43 1 6772971913745,
   unpack 38 1 211093473668,
   unpack 38 1 239868476641,
   unpack 82 1 1145611982513100369150030,
   unpack 76 1 57557751737354372962110,
   unpack 71 1 551423797023331200309,
   unpack 68 1 230719257071106987815,
   unpack 65 1 7284213921532652271,
   unpack 62 1 3849796946802755393,
   unpack 60 1 201903674450003842,
   unpack 57 1 139710358579162262,
   unpack 55 1 1264146347786642,
   unpack 53 1 6860383447161708,
   unpack 51 1 357715897967367,
   unpack 47 1 127843943789527,
   unpack 48 1 69515318579861,
   unpack 44 1 14521737851345,
   unpack 46 1 15154085382295,
   unpack 44 1 14438755848496,
   unpack 44 1 2114570745327,
   unpack 42 1 4095222221389,
   unpack 43 1 1921155966125,
   unpack 41 1 1905691893632,
   unpack 42 1 1094349649757,
   unpack 80 1 59001642103686628682934,
   unpack 75 1 37637587174535330732523,
   unpack 71 1 333344948957090061483,
   unpack 68 1 229387582631724730144,
   unpack 64 1 506203967344389189,
   unpack 61 1 2290507788138704954,
   unpack 59 1 96025909338318972,
   unpack 57 1 126972282846612292,
   unpack 54 1 2157584382388033,
   unpack 52 1 4173426765108886,
   unpack 50 1 190957972262943,
   unpack 49 1 449477759326388,
   unpack 45 1 716033216130,
   unpack 46 1 64609123788883,
   unpack 44 1 4213252408431,
   unpack 45 1 29664845345318,
   unpack 41 1 355768976263,
   unpack 43 1 7056687439363,
   unpack 40 1 1062408238928,
   unpack 40 1 954358472036,
   unpack 40 1 130240741047,
   unpack 42 1 3375857505959,
   unpack 81 1 533281429225858282113549,
   unpack 76 1 57700078709057897040145,
   unpack 71 1 31720387771490455511,
   unpack 68 1 238660350799426180007,
   unpack 64 1 1428247815318833573,
   unpack 61 1 2124367565187423867,
   unpack 59 1 72578292329625700,
   unpack 57 1 116315151129949416,
   unpack 54 1 920255652425628,
   unpack 52 1 3532674847129804,
   unpack 50 1 223976802763054,
   unpack 47 1 115677641555331,
   unpack 46 1 829395845981,
   unpack 44 1 15047157883174,
   unpack 45 1 4099416876775,
   unpack 43 1 8635055136520,
   unpack 43 1 686495852385,
   unpack 40 1 872931512502,
   unpack 42 1 1065663416978,
   unpack 39 1 486841341751,
   unpack 39 1 58017853276,
   unpack 41 1 388914195967,
   unpack 41 1 518668483703,
   unpack 80 1 198296152165679453158713,
   unpack 76 1 59883199694079515672400,
   unpack 72 1 761760204951625893573,
   unpack 68 1 286692110736067973419,
   unpack 65 1 7375723431810308575,
   unpack 61 1 2179357443820972196,
   unpack 59 1 20808985461023040,
   unpack 57 1 130034096343740939,
   unpack 54 1 2541827871733478,
   unpack 52 1 4448748197256577,
   unpack 49 1 58989681383992,
   unpack 48 1 215591699175184,
   unpack 44 1 14091665412676,
   unpack 45 1 31705884395715,
   unpack 43 1 997327016783,
   unpack 45 1 30360478378771,
   unpack 43 1 2038843392648,
   unpack 43 1 8787398799678,
   unpack 39 1 492863963125,
   unpack 43 1 7065184926847,
   unpack 41 1 307174470464,
   unpack 43 1 6894334011648,
   unpack 41 1 2081004135416,
   unpack 42 1 3724082105134,
   unpack 82 1 728086577634595373502889,
   unpack 77 1 134246309091129500082174,
   unpack 73 1 1986282048116395596130,
   unpack 69 1 517960938455028666936,
   unpack 66 1 13525507612607203899,
   unpack 63 1 7450207477581655069,
   unpack 60 1 131597744992751953,
   unpack 57 1 140593765995272258,
   unpack 55 1 1383125652469633,
   unpack 52 1 3691809794440109,
   unpack 51 1 400188946338625,
   unpack 46 1 66218241544657,
   unpack 47 1 33323206873503,
   unpack 45 1 8433163849997,
   unpack 45 1 7123403072034,
   unpack 43 1 7515733996972,
   unpack 45 1 5986732443073,
   unpack 43 1 7933158652231,
   unpack 43 1 576262361979,
   unpack 41 1 1772029049778,
   unpack 43 1 1097429921887,
   unpack 42 1 3597745102997,
   unpack 41 1 20267725996,
   unpack 41 1 174893251647,
   unpack 44 1 4379292815589,
   unpack 84 1 618063851550030485755184,
   unpack 79 1 514468014089617553556116,
   unpack 74 1 2451171621966648586410,
   unpack 71 1 1795513252522374756028,
   unpack 67 1 12031061392446480548,
   unpack 64 1 17000266986104746191,
   unpack 61 1 267733092367243384,
   unpack 59 1 455494111107036485,
   unpack 56 1 10632357988579361,
   unpack 54 1 14352735250607397,
   unpack 50 1 175347701558838,
   unpack 50 1 992252130767748,
   unpack 48 1 60222239217775,
   unpack 47 1 107665240650278,
   unpack 43 1 8121297777921,
   unpack 45 1 34967257163742,
   unpack 46 1 12726298229919,
   unpack 46 1 58617388988635,
   unpack 46 1 14242718551253,
   unpack 45 1 31981066686802,
   unpack 46 1 13076502217959,
   unpack 45 1 30581049051368,
   unpack 46 1 11257255221027,
   unpack 45 1 29487941836207,
   unpack 44 1 2363647017840,
   unpack 45 1 33413327236018,
   unpack 87 1 36917586852116077277165985,
   unpack 81 1 1834417265379156316763271,
   unpack 76 1 14181993593580030497232,
   unpack 72 1 4301716475267539180036,
   unpack 69 1 119447226494234377606,
   unpack 66 1 60323849727379218767,
   unpack 63 1 2218996833701152939,
   unpack 60 1 953900677634621833,
   unpack 57 1 166622477934196,
   unpack 55 1 30275488146820610,
   unpack 53 1 583838504346301,
   unpack 51 1 1844388506436772,
   unpack 50 1 143633291775599,
   unpack 48 1 280915375848338,
   unpack 44 1 1209681472221,
   unpack 47 1 24703113135268,
   unpack 44 1 1529256220072,
   unpack 43 1 7633666169302,
   unpack 40 1 1063979930153,
   unpack 42 1 405149579936,
   unpack 46 1 16415933442776,
   unpack 42 1 1034880408268,
   unpack 44 1 13988222535414,
   unpack 43 1 7015676636556,
   unpack 43 1 318653793062,
   unpack 47 1 124798277369621,
   unpack 48 1 62050871527489,
   unpack 88 1 9482916193213628225233355,
   unpack 82 1 3919859421779982056580583,
   unpack 78 1 73752342289409137777283,
   unpack 74 1 15160469911406879075472,
   unpack 70 1 82087477667328988677,
   unpack 67 1 138634279413602730203,
   unpack 64 1 173837753351741528,
   unpack 62 1 3800988338926014716,
   unpack 60 1 247884680990410707,
   unpack 58 1 247431324426100376,
   unpack 56 1 4458636874245993,
   unpack 55 1 28230523077388004,
   unpack 54 1 3367326132935379,
   unpack 53 1 8775357207323848,
   unpack 53 1 1069014240765204,
   unpack 53 1 7866826185000036,
   unpack 53 1 1239365772432606,
   unpack 53 1 7560083558881995,
   unpack 53 1 1596141282582968,
   unpack 53 1 7517848511812432,
   unpack 53 1 1641453805220949,
   unpack 53 1 7470732840321899,
   unpack 53 1 2213551723399477,
   unpack 53 1 7020630309616318,
   unpack 53 1 1285498043682394,
   unpack 53 1 8633240711930910,
   unpack 53 1 713795335675794,
   unpack 53 1 7803951120223937]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 58 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 58 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 58 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 58 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 58 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 58 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 58 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 58 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 58 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 58 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 58 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 58 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 58 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 58 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 58 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 58 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 58 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 58 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 58 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 58 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 58 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 58 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 58 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 58 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 58 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 58 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 58 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 58 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 58 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 58 := by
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
  · exact line28

end FermionOffset.Pt28s58

namespace FermionOffset.Pt28s59

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 121 1 2329227995784915872903807060280344576

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 116 1 18412340462122307665112843286111736,
   unpack 110 1 311224175132859762819216094364350,
   unpack 105 1 30926469405817716631667612353589,
   unpack 107 1 36798159147361206008917149856545,
   unpack 99 1 539898999132220888015562903230,
   unpack 94 1 3554446529881031505339917776,
   unpack 102 1 976596545323001214931342259052,
   unpack 96 1 64782083878484808037424654190,
   unpack 90 1 1145015132450746509626666264,
   unpack 89 1 474061556493887863103395386,
   unpack 99 1 50363474991916456325114070709,
   unpack 92 1 775961684923098753952601040,
   unpack 88 1 17120300886053648887557420,
   unpack 83 1 9652644975023959093439327,
   unpack 81 1 531426841406786102901204,
   unpack 96 1 17941381966824663618190891835,
   unpack 90 1 1125201916201458139620548261,
   unpack 84 1 3756449735474943953886222,
   unpack 82 1 4494439733656082129335192,
   unpack 76 1 57825687790786857628452,
   unpack 74 1 17223542251438637018373,
   unpack 94 1 1565335014175452398041999836,
   unpack 83 1 9330855656950757223043814,
   unpack 84 1 4776446305715687908914543,
   unpack 78 1 279828809271511714780266,
   unpack 76 1 16307967343683965178452,
   unpack 71 1 277450156961680008144,
   unpack 69 1 85421517880156932252,
   unpack 90 1 185521685668743220459992324,
   unpack 85 1 35542196436940009969566489,
   unpack 81 1 516326420069320908180024,
   unpack 77 1 125579807031825376340422,
   unpack 69 1 458330516457620389288,
   unpack 68 1 292063698507093914838,
   unpack 64 1 1993820331073919895,
   unpack 64 1 13958774077584752566,
   unpack 89 1 115295387671613747921596372,
   unpack 81 1 1837524553894776974044232,
   unpack 79 1 98573219316084055513293,
   unpack 73 1 7172959593177486847785,
   unpack 69 1 104286991498839558624,
   unpack 61 1 1785331719238291235,
   unpack 62 1 367610503366356026,
   unpack 61 1 2080820823120254557,
   unpack 58 1 38104239920583684,
   unpack 86 1 8296561215338390024348448,
   unpack 81 1 2209554243622599968327586,
   unpack 75 1 600013249999515155441,
   unpack 72 1 3671742884881136408092,
   unpack 67 1 135395926693562742159,
   unpack 64 1 15534528405588314785,
   unpack 60 1 901344694393567515,
   unpack 60 1 1007849268147510721,
   unpack 56 1 55770083895259355,
   unpack 56 1 58916122022244166,
   unpack 84 1 153485975889091307368449,
   unpack 79 1 461784236103818255192441,
   unpack 73 1 576493145039938425018,
   unpack 67 1 125282820029367621657,
   unpack 66 1 15474441143454240105,
   unpack 63 1 1196183519285985015,
   unpack 61 1 436309859786819043,
   unpack 55 1 5563280534401275,
   unpack 56 1 10418650003502765,
   unpack 49 1 541286687401015,
   unpack 52 1 300047499350716,
   unpack 82 1 370567978162343200009409,
   unpack 77 1 135430571905600610910166,
   unpack 71 1 382445627090117846646,
   unpack 68 1 257641293798666486055,
   unpack 64 1 18134554152616076754,
   unpack 61 1 2051044947766196319,
   unpack 54 1 1096143664506215,
   unpack 56 1 65362274595579934,
   unpack 53 1 1718803728412533,
   unpack 52 1 4037090675946026,
   unpack 49 1 122874984521262,
   unpack 49 1 431715340933582,
   unpack 80 1 78609828017354654933254,
   unpack 76 1 64669959319424520420510,
   unpack 70 1 142897565283924320546,
   unpack 65 1 29700178161023124024,
   unpack 62 1 752403049848806990,
   unpack 59 1 59701672169418346,
   unpack 58 1 71253872316233873,
   unpack 51 1 2195936817406358,
   unpack 53 1 896983957522744,
   unpack 48 1 255459468633907,
   unpack 49 1 45297452022570,
   unpack 44 1 2117430354135,
   unpack 46 1 10078402516676,
   unpack 79 1 24115716036508753043432,
   unpack 74 1 18756375530494790721430,
   unpack 69 1 68026841273696342158,
   unpack 65 1 35743706193844395629,
   unpack 62 1 3511916104603488172,
   unpack 58 1 278967972544453077,
   unpack 53 1 26182722206286,
   unpack 54 1 13973559330892374,
   unpack 51 1 388142172014367,
   unpack 50 1 871680722637412,
   unpack 46 1 941353320166,
   unpack 46 1 61134410993506,
   unpack 38 1 51098732878,
   unpack 44 1 14218040387724,
   unpack 80 1 296193968366798795536034,
   unpack 73 1 7291150180036405480272,
   unpack 69 1 104555689720744871945,
   unpack 62 1 1137581132683664772,
   unpack 61 1 552381200549344726,
   unpack 56 1 11231973067535117,
   unpack 55 1 1542495952348063,
   unpack 51 1 2165498658305410,
   unpack 51 1 240468371893934,
   unpack 47 1 133483137567143,
   unpack 47 1 7227149836248,
   unpack 42 1 324677570013,
   unpack 44 1 1690815869474,
   unpack 39 1 41541041451,
   unpack 42 1 834596415855,
   unpack 76 1 15198943587177198967688,
   unpack 72 1 3965859787018034927192,
   unpack 67 1 16070922394327984577,
   unpack 59 1 573895553591019020,
   unpack 59 1 68659221386182818,
   unpack 56 1 68974611610026117,
   unpack 54 1 2247011836271513,
   unpack 52 1 4040909000095986,
   unpack 50 1 273947243883162,
   unpack 48 1 258191720412951,
   unpack 45 1 2988735274366,
   unpack 44 1 17157510533278,
   unpack 41 1 497879805412,
   unpack 42 1 3623097093039,
   unpack 38 1 50793441096,
   unpack 40 1 891633318622,
   unpack 77 1 14199245424998911320735,
   unpack 71 1 1844985545639236378947,
   unpack 66 1 17888752112096538212,
   unpack 61 1 1809798055958632906,
   unpack 59 1 6141822152183888,
   unpack 55 1 31786230469937438,
   unpack 54 1 1142090755301919,
   unpack 51 1 1937245405890980,
   unpack 50 1 161269436827704,
   unpack 47 1 110565261844754,
   unpack 46 1 13356881547128,
   unpack 42 1 3686607617434,
   unpack 42 1 314273145762,
   unpack 39 1 455855638171,
   unpack 40 1 167785842523,
   unpack 37 1 106404585825,
   unpack 38 1 41857484824,
   unpack 76 1 2773271430104188256943,
   unpack 69 1 482131658132216293218,
   unpack 64 1 1211648261012402466,
   unpack 61 1 2136031358504132264,
   unpack 59 1 107198863352749467,
   unpack 56 1 67104555745734830,
   unpack 53 1 283943567169187,
   unpack 52 1 3561568377183822,
   unpack 49 1 81332381025256,
   unpack 47 1 134460487355021,
   unpack 44 1 1532554176763,
   unpack 43 1 8115245913531,
   unpack 40 1 253392713856,
   unpack 40 1 1046667219815,
   unpack 38 1 61261476041,
   unpack 38 1 233812946769,
   unpack 36 1 5814422509,
   unpack 36 1 59094344157,
   unpack 77 1 26818860253066156769312,
   unpack 67 1 143500033323747423773,
   unpack 64 1 482429316245779273,
   unpack 61 1 2013885190867104499,
   unpack 59 1 76166875426371371,
   unpack 55 1 31771296665600443,
   unpack 54 1 3524634928431282,
   unpack 51 1 1869620269851089,
   unpack 49 1 12835550046148,
   unpack 46 1 63144882568120,
   unpack 45 1 5285113295034,
   unpack 40 1 1062197841282,
   unpack 41 1 172544686004,
   unpack 37 1 108471934860,
   unpack 39 1 116034572096,
   unpack 36 1 56090460445,
   unpack 36 1 4394514479,
   unpack 34 1 16212778677,
   unpack 34 1 1220800762,
   unpack 75 1 2169607449580614085088,
   unpack 68 1 263931531444440012909,
   unpack 64 1 3823852734273238228,
   unpack 61 1 2190582545462129709,
   unpack 58 1 17489237587567624,
   unpack 56 1 55653797389380430,
   unpack 53 1 1916721449792009,
   unpack 51 1 2003283243195036,
   unpack 48 1 3262886379185,
   unpack 47 1 105780652939608,
   unpack 43 1 138439253155,
   unpack 42 1 4247874028202,
   unpack 38 1 36299491593,
   unpack 40 1 837714160221,
   unpack 36 1 4687388609,
   unpack 37 1 119254852162,
   unpack 35 1 4293144254,
   unpack 35 1 29389808190,
   unpack 32 1 904549874,
   unpack 34 1 14266888593,
   unpack 74 1 3313525065692677383640,
   unpack 68 1 278628427769913129009,
   unpack 64 1 2640489665603403003,
   unpack 61 1 2127618135230286117,
   unpack 58 1 38600012912910994,
   unpack 55 1 29482523590220053,
   unpack 53 1 1648362868449288,
   unpack 51 1 1698092201267985,
   unpack 48 1 3137788281697,
   unpack 46 1 55040252624833,
   unpack 44 1 3507785922633,
   unpack 41 1 1777421465334,
   unpack 40 1 171910051935,
   unpack 37 1 130966527565,
   unpack 38 1 40962120536,
   unpack 35 1 30393892012,
   unpack 36 1 14768762951,
   unpack 34 1 15138667427,
   unpack 34 1 2547089709,
   unpack 33 1 8501022052,
   unpack 34 1 3272024224,
   unpack 74 1 3361135220397706683637,
   unpack 69 1 457116784758162984885,
   unpack 65 1 8401626233143600752,
   unpack 62 1 3630746509782937214,
   unpack 58 1 55637827230847502,
   unpack 55 1 28172593872815542,
   unpack 52 1 549259521026092,
   unpack 51 1 1717711806645286,
   unpack 48 1 66239719302984,
   unpack 46 1 53871192278791,
   unpack 43 1 1067415934072,
   unpack 41 1 2064651942452,
   unpack 39 1 134383798111,
   unpack 39 1 480315138451,
   unpack 35 1 7445079169,
   unpack 37 1 121144850374,
   unpack 33 1 7219338688,
   unpack 35 1 32088236511,
   unpack 31 1 2124707368,
   unpack 34 1 13913515241,
   unpack 32 1 4113455919,
   unpack 33 1 8057309148,
   unpack 75 1 5957075522474273597516,
   unpack 69 1 505310048609522195279,
   unpack 65 1 3948189133784152674,
   unpack 62 1 3708160519252420167,
   unpack 58 1 43333704922029548,
   unpack 55 1 28586919852224688,
   unpack 52 1 480281957455166,
   unpack 50 1 990439143147482,
   unpack 48 1 55146059289191,
   unpack 45 1 27999058631001,
   unpack 43 1 1239525221315,
   unpack 40 1 880708803914,
   unpack 40 1 206226707674,
   unpack 36 1 56333852524,
   unpack 38 1 29318515669,
   unpack 35 1 31852000932,
   unpack 36 1 3485086936,
   unpack 35 1 27707810272,
   unpack 35 1 3967116590,
   unpack 34 1 16757920842,
   unpack 35 1 7532844981,
   unpack 34 1 12986882535,
   unpack 34 1 1226988307,
   unpack 74 1 2327633883360129257008,
   unpack 69 1 561059174070506030326,
   unpack 65 1 699263868727570601,
   unpack 62 1 4354918326318025778,
   unpack 59 1 133028990463830096,
   unpack 55 1 28735755384181722,
   unpack 53 1 2025474558292711,
   unpack 51 1 1774543863007716,
   unpack 47 1 6134677782012,
   unpack 46 1 57651054280297,
   unpack 41 1 94062794534,
   unpack 41 1 1728019572692,
   unpack 39 1 447738522734,
   unpack 39 1 428360401247,
   unpack 33 1 433139275,
   unpack 38 1 219626961834,
   unpack 34 1 1574301311,
   unpack 36 1 68653925426,
   unpack 34 1 212834194,
   unpack 36 1 54639603899,
   unpack 35 1 7349206017,
   unpack 36 1 52330416282,
   unpack 35 1 7794658505,
   unpack 35 1 29397857865,
   unpack 76 1 14150008438297765520357,
   unpack 70 1 1155963485749801463149,
   unpack 66 1 8465230655695374325,
   unpack 63 1 7943865457936909813,
   unpack 60 1 266535745736706565,
   unpack 56 1 70696138937357295,
   unpack 54 1 4465936336243846,
   unpack 51 1 1936704353753624,
   unpack 49 1 99744768029670,
   unpack 45 1 33644559687615,
   unpack 44 1 4313007400034,
   unpack 39 1 545022103495,
   unpack 39 1 51033575046,
   unpack 38 1 66566120782,
   unpack 36 1 6069461571,
   unpack 34 1 14407902325,
   unpack 37 1 7576522192,
   unpack 35 1 30059590423,
   unpack 35 1 1908572692,
   unpack 31 1 368877380,
   unpack 34 1 769115701,
   unpack 35 1 27638736944,
   unpack 34 1 2563311463,
   unpack 34 1 1797736043,
   unpack 36 1 14702412141,
   unpack 78 1 66320310384152588461002,
   unpack 72 1 4038335331566038284160,
   unpack 67 1 11797617300740655592,
   unpack 64 1 15511783334519850307,
   unpack 61 1 423968657689113249,
   unpack 57 1 140964610579543044,
   unpack 54 1 1176272577007871,
   unpack 52 1 3689748742462890,
   unpack 50 1 280330649402469,
   unpack 47 1 109145808242018,
   unpack 43 1 670259554938,
   unpack 43 1 6812256302466,
   unpack 41 1 407179351488,
   unpack 40 1 906174527281,
   unpack 35 1 29243206391,
   unpack 37 1 121815967942,
   unpack 38 1 7884850403,
   unpack 39 1 425313243397,
   unpack 39 1 136277693325,
   unpack 38 1 226848989108,
   unpack 38 1 32791842038,
   unpack 38 1 217785897189,
   unpack 38 1 3843777046,
   unpack 38 1 256266747019,
   unpack 37 1 103323253268,
   unpack 37 1 109111804098,
   unpack 80 1 291300307967205616485306,
   unpack 73 1 9424130387102488234219,
   unpack 69 1 129766860817368293556,
   unpack 65 1 34491380223482940051,
   unpack 62 1 539662618901592639,
   unpack 58 1 272924567812058344,
   unpack 55 1 4234669974550236,
   unpack 53 1 6833422038493819,
   unpack 51 1 532311032653792,
   unpack 48 1 242453905881154,
   unpack 46 1 9091193905832,
   unpack 44 1 13869079086819,
   unpack 43 1 1262294914428,
   unpack 41 1 1974961222624,
   unpack 39 1 41687461169,
   unpack 37 1 25424619872,
   unpack 36 1 6116055867,
   unpack 36 1 64347849983,
   unpack 39 1 75361143790,
   unpack 38 1 267628389014,
   unpack 38 1 13500014199,
   unpack 38 1 223818957100,
   unpack 37 1 18281768407,
   unpack 39 1 493277558815,
   unpack 39 1 86937203353,
   unpack 40 1 827034408334,
   unpack 41 1 371722673065,
   unpack 81 1 339302835725782225103379,
   unpack 75 1 31551429706253583986490,
   unpack 70 1 131307926230492916778,
   unpack 67 1 115050226700034664559,
   unpack 64 1 4196859671466005328,
   unpack 60 1 1120998270553546321,
   unpack 57 1 15350776409658741,
   unpack 55 1 27947503090292660,
   unpack 53 1 2187825067028138,
   unpack 51 1 1836334779856646,
   unpack 49 1 47378564573583,
   unpack 48 1 224927016678575,
   unpack 47 1 30401111744867,
   unpack 46 1 63809895919207,
   unpack 46 1 12195821047826,
   unpack 46 1 57130850209405,
   unpack 46 1 15491931920071,
   unpack 46 1 54407030760013,
   unpack 46 1 14905966898915,
   unpack 46 1 56214411627748,
   unpack 46 1 15501363754954,
   unpack 46 1 54406762300310,
   unpack 46 1 16864645719979,
   unpack 46 1 54352684113682,
   unpack 46 1 10125274855872,
   unpack 46 1 67544827202454,
   unpack 46 1 5325679958065,
   unpack 46 1 64252427185194]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 59 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 59 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 59 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 59 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 59 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 59 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 59 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 59 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 59 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 59 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 59 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 59 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 59 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 59 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 59 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 59 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 59 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 59 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 59 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 59 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 59 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 59 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 59 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 59 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 59 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 59 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 59 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 59 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 59 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 59 := by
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
  · exact line28

end FermionOffset.Pt28s59

namespace FermionOffset.Pt28s60

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 121 1 2329227995784915872903807060280344576

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 116 1 18141484155098298292403265728245879,
   unpack 110 1 312416836394007557710335758483825,
   unpack 105 1 30884380674126078034552053421699,
   unpack 107 1 39353859269698345264347899923649,
   unpack 99 1 571853436591941998935372843944,
   unpack 94 1 3395951626014057760476307187,
   unpack 102 1 940602656848097048826841892391,
   unpack 96 1 65819601410514303282336207196,
   unpack 90 1 1214996048015333042809385748,
   unpack 89 1 470822428057128277041350754,
   unpack 99 1 15583462782540068428727022075,
   unpack 92 1 236176050965751824637628419,
   unpack 88 1 7248063721847870476260815,
   unpack 83 1 8808857144591740177406205,
   unpack 81 1 566684439717889069260370,
   unpack 95 1 2230372329262488015010682464,
   unpack 90 1 1018713343422012031494548864,
   unpack 84 1 2804378125873506683045896,
   unpack 82 1 4269750210419659453646613,
   unpack 74 1 17077449116057865978404,
   unpack 74 1 16188960698861779813411,
   unpack 94 1 2595638271727168916068920462,
   unpack 83 1 8796759399797698085836585,
   unpack 83 1 387591478612161189099413,
   unpack 78 1 264945685300733738211231,
   unpack 76 1 18700334891060140626118,
   unpack 70 1 1699664395618202962,
   unpack 68 1 9304608907783382389,
   unpack 90 1 197768728972315560003747140,
   unpack 85 1 36392486898621953608173607,
   unpack 81 1 534480096633881093524324,
   unpack 77 1 122559806937020297409189,
   unpack 68 1 16895446780588754333,
   unpack 68 1 248274596753312750977,
   unpack 64 1 15028891629925414791,
   unpack 63 1 9086568837991303982,
   unpack 89 1 139608276759939628247219001,
   unpack 81 1 2402003984300703162382630,
   unpack 79 1 115133027832301487865909,
   unpack 73 1 7424044345584074931456,
   unpack 69 1 90358501616125599470,
   unpack 64 1 603135162359120179,
   unpack 62 1 830383646069256946,
   unpack 61 1 1776922245019575725,
   unpack 58 1 2860131907517761,
   unpack 86 1 7570672701163637828020084,
   unpack 81 1 2237165249689883850245698,
   unpack 75 1 2711221873888359989999,
   unpack 72 1 3971804284974114742395,
   unpack 67 1 146282133351961760742,
   unpack 64 1 16924909755484064634,
   unpack 61 1 1737094748685327007,
   unpack 60 1 985512116887156025,
   unpack 54 1 14918107045458348,
   unpack 56 1 55341308045200666,
   unpack 85 1 8157785884563049771037780,
   unpack 79 1 464545552476515800595136,
   unpack 74 1 4720786802613175799172,
   unpack 60 1 122194000415328701,
   unpack 66 1 13142531175457963821,
   unpack 63 1 1286644494382242264,
   unpack 61 1 457299091234915265,
   unpack 55 1 6834652736896936,
   unpack 56 1 8656221513617761,
   unpack 49 1 435162970471759,
   unpack 52 1 241218164833077,
   unpack 82 1 115652058195157818974931,
   unpack 77 1 140170983359658100083950,
   unpack 71 1 569694508491481201205,
   unpack 68 1 270797939634041564720,
   unpack 64 1 18113892873100773083,
   unpack 61 1 2023179959896410868,
   unpack 56 1 54568944153154699,
   unpack 56 1 67006099303726723,
   unpack 52 1 43734795137213,
   unpack 52 1 4132115788307930,
   unpack 49 1 92774665810216,
   unpack 49 1 442377021427744,
   unpack 80 1 73645210489997993711944,
   unpack 76 1 64759185429373283160606,
   unpack 70 1 183092170656973572740,
   unpack 64 1 15759762193801112184,
   unpack 62 1 815312423892335225,
   unpack 59 1 67430599814189143,
   unpack 57 1 4522843441973030,
   unpack 51 1 387083582996204,
   unpack 53 1 1097206957778009,
   unpack 48 1 241634078857670,
   unpack 49 1 45046673065981,
   unpack 41 1 1978738137949,
   unpack 46 1 11911751545785,
   unpack 80 1 286375000138314457796002,
   unpack 74 1 16698675141001738844706,
   unpack 69 1 71915119824288171160,
   unpack 65 1 33237889191477880664,
   unpack 61 1 2234312839614014724,
   unpack 58 1 264649603850055863,
   unpack 54 1 2932054271286682,
   unpack 53 1 8760871077189304,
   unpack 51 1 429311892937523,
   unpack 50 1 854311918001781,
   unpack 47 1 31899938092893,
   unpack 46 1 57129144532721,
   unpack 42 1 663957877657,
   unpack 44 1 13431394426748,
   unpack 79 1 14752686593769778072981,
   unpack 72 1 3670636791807561613102,
   unpack 69 1 130660146388227233366,
   unpack 62 1 332794697341346933,
   unpack 60 1 30037003398344218,
   unpack 51 1 495513987515764,
   unpack 55 1 6837544929654746,
   unpack 51 1 2168769264052662,
   unpack 51 1 366786791111636,
   unpack 47 1 125787780011456,
   unpack 47 1 19856760899124,
   unpack 41 1 2108992009971,
   unpack 44 1 3204351339073,
   unpack 39 1 464080423340,
   unpack 42 1 1074684312442,
   unpack 75 1 2856814958879247149622,
   unpack 71 1 2348491382118376793934,
   unpack 67 1 32760650203141837083,
   unpack 59 1 484139465457142213,
   unpack 59 1 62366045409392041,
   unpack 56 1 67321333576940495,
   unpack 54 1 3146548543047042,
   unpack 52 1 3797794976864073,
   unpack 50 1 267386765183055,
   unpack 48 1 254687647893541,
   unpack 45 1 2944745734734,
   unpack 44 1 16053720108090,
   unpack 41 1 214803236077,
   unpack 42 1 3365218453243,
   unpack 39 1 61476962002,
   unpack 39 1 537712745005,
   unpack 77 1 37575526165588598135262,
   unpack 70 1 1100686945957805089410,
   unpack 65 1 6332468867766664654,
   unpack 61 1 2064691817193650366,
   unpack 59 1 37308474369511665,
   unpack 55 1 33778557655719839,
   unpack 54 1 3085758408712289,
   unpack 51 1 1822361426590088,
   unpack 50 1 240499078338781,
   unpack 47 1 112387703464790,
   unpack 46 1 17557812877077,
   unpack 42 1 4209594489308,
   unpack 42 1 631786405544,
   unpack 40 1 852420605393,
   unpack 40 1 239147139893,
   unpack 37 1 117237710742,
   unpack 37 1 12954157391,
   unpack 76 1 10448410121362400037371,
   unpack 68 1 252087904457454727744,
   unpack 64 1 1610872256790508986,
   unpack 61 1 2162411638138739691,
   unpack 59 1 131558259153402442,
   unpack 56 1 59899133264946323,
   unpack 53 1 1497534121848157,
   unpack 51 1 1987635179294869,
   unpack 49 1 113283624239181,
   unpack 47 1 117007765358750,
   unpack 44 1 1939288189187,
   unpack 43 1 7197566001623,
   unpack 40 1 90645437698,
   unpack 40 1 952545683833,
   unpack 38 1 38091085330,
   unpack 38 1 207075558260,
   unpack 35 1 2730889792,
   unpack 35 1 27504194865,
   unpack 77 1 32607096998309503134022,
   unpack 67 1 133102806410109069105,
   unpack 64 1 1417511023455983351,
   unpack 61 1 1913629683486989277,
   unpack 59 1 109862895295102668,
   unpack 55 1 28213605654388995,
   unpack 53 1 144844242695574,
   unpack 50 1 1114272290740084,
   unpack 49 1 63686922961560,
   unpack 46 1 58703642125001,
   unpack 45 1 7299216864169,
   unpack 41 1 1744115211659,
   unpack 41 1 339493133515,
   unpack 38 1 232416084572,
   unpack 39 1 130731783982,
   unpack 36 1 54810194626,
   unpack 36 1 11669631011,
   unpack 33 1 8358761831,
   unpack 34 1 4061568542,
   unpack 74 1 1408325864079146789265,
   unpack 68 1 284652092439967909063,
   unpack 63 1 475064884104304910,
   unpack 61 1 2188498799511041652,
   unpack 58 1 41843725941749691,
   unpack 55 1 34024285851209947,
   unpack 53 1 2176568673478326,
   unpack 51 1 1875504895795451,
   unpack 48 1 14963922492077,
   unpack 46 1 66198927058196,
   unpack 44 1 3966798462731,
   unpack 42 1 3850206452123,
   unpack 39 1 112358911095,
   unpack 39 1 481714618646,
   unpack 37 1 27986083995,
   unpack 37 1 107334832858,
   unpack 35 1 6780682317,
   unpack 35 1 26958484175,
   unpack 34 1 4252032709,
   unpack 34 1 14103467213,
   unpack 73 1 599292893743024533943,
   unpack 68 1 260199265042024249240,
   unpack 64 1 3131635357534364164,
   unpack 61 1 2028812111332664148,
   unpack 58 1 52441871996993929,
   unpack 55 1 27913440699799990,
   unpack 53 1 2159548977124138,
   unpack 50 1 1098861490088549,
   unpack 48 1 11419052779067,
   unpack 46 1 55317170016071,
   unpack 44 1 3942588574056,
   unpack 41 1 1813247850701,
   unpack 40 1 231962710987,
   unpack 38 1 217221527484,
   unpack 38 1 67732774002,
   unpack 35 1 26340726500,
   unpack 35 1 5330634084,
   unpack 31 1 521338719,
   unpack 34 1 3423903249,
   unpack 33 1 7083796761,
   unpack 34 1 3403685608,
   unpack 72 1 152501096099422083123,
   unpack 68 1 260170249285007910437,
   unpack 65 1 8104709110865789178,
   unpack 61 1 2208069547449742398,
   unpack 58 1 59268353697232474,
   unpack 54 1 15708784068468949,
   unpack 52 1 878277074700709,
   unpack 50 1 963677012830297,
   unpack 47 1 6340759213052,
   unpack 45 1 31677625401882,
   unpack 43 1 1677399657453,
   unpack 41 1 1859980243356,
   unpack 39 1 64624804108,
   unpack 38 1 255664747987,
   unpack 36 1 7733477976,
   unpack 37 1 104956680134,
   unpack 34 1 13559924074,
   unpack 35 1 29877108057,
   unpack 31 1 1784362581,
   unpack 33 1 8253330436,
   unpack 32 1 4241765880,
   unpack 32 1 4105651161,
   unpack 75 1 5655946208278426226032,
   unpack 69 1 544316794990898891695,
   unpack 65 1 3638427380863130893,
   unpack 62 1 3679655436715572407,
   unpack 58 1 46998589498582393,
   unpack 55 1 27659759225155754,
   unpack 52 1 343892312627964,
   unpack 50 1 955441812052367,
   unpack 48 1 39592954346313,
   unpack 45 1 30493348936058,
   unpack 43 1 1391035953625,
   unpack 40 1 837757373153,
   unpack 39 1 13815419911,
   unpack 37 1 104853918776,
   unpack 38 1 59711032052,
   unpack 36 1 52088008532,
   unpack 36 1 2962991848,
   unpack 35 1 29073949131,
   unpack 35 1 1454731895,
   unpack 35 1 26000114296,
   unpack 35 1 8454457821,
   unpack 34 1 16164976310,
   unpack 34 1 2893039679,
   unpack 76 1 15381213408582974460479,
   unpack 70 1 1019536170426791702280,
   unpack 66 1 17878239746637723433,
   unpack 62 1 4246028937962265468,
   unpack 58 1 32181857512321240,
   unpack 55 1 32594375719196126,
   unpack 52 1 394214621640874,
   unpack 50 1 982342416026918,
   unpack 47 1 1138362920341,
   unpack 45 1 31490166191955,
   unpack 42 1 447686787446,
   unpack 40 1 852876436334,
   unpack 37 1 103422275346,
   unpack 38 1 239448288602,
   unpack 35 1 1284196152,
   unpack 37 1 115181228985,
   unpack 36 1 15649121870,
   unpack 36 1 59195285970,
   unpack 34 1 1452310263,
   unpack 36 1 54243826894,
   unpack 34 1 655758179,
   unpack 35 1 33377921751,
   unpack 34 1 1928880998,
   unpack 35 1 31028741216,
   unpack 75 1 7235201405128896018246,
   unpack 70 1 1167019831939564013959,
   unpack 66 1 6836224446443225780,
   unpack 63 1 7282315448661114579,
   unpack 59 1 24768550584205342,
   unpack 56 1 61414375157078633,
   unpack 53 1 996057460728863,
   unpack 50 1 1089664891153901,
   unpack 48 1 32987652264452,
   unpack 45 1 30824618319560,
   unpack 43 1 1970087111951,
   unpack 40 1 904617086516,
   unpack 39 1 130945500613,
   unpack 36 1 60285254800,
   unpack 36 1 8687680966,
   unpack 34 1 13652166401,
   unpack 36 1 1914720254,
   unpack 36 1 59303711307,
   unpack 35 1 7208745018,
   unpack 32 1 747336960,
   unpack 35 1 4209969159,
   unpack 34 1 13509285711,
   unpack 33 1 1013263926,
   unpack 34 1 14725798325,
   unpack 35 1 2852198223,
   unpack 78 1 47315641895063930973327,
   unpack 72 1 3544495085482038759443,
   unpack 67 1 19609947745464900682,
   unpack 64 1 14172664718181392696,
   unpack 60 1 79231674585793868,
   unpack 57 1 117198804153583961,
   unpack 54 1 2879938876794361,
   unpack 51 1 1911089603131081,
   unpack 49 1 113739066925781,
   unpack 46 1 56636016190827,
   unpack 44 1 4302789952362,
   unpack 42 1 4191697283180,
   unpack 41 1 494451722481,
   unpack 39 1 450214143485,
   unpack 36 1 16799129760,
   unpack 38 1 233468034256,
   unpack 38 1 45960946645,
   unpack 38 1 245325496792,
   unpack 38 1 37284038214,
   unpack 38 1 220372444078,
   unpack 38 1 56941983298,
   unpack 37 1 123001207296,
   unpack 38 1 23773432369,
   unpack 37 1 121033458938,
   unpack 35 1 6618534083,
   unpack 36 1 68568520709,
   unpack 79 1 110023122820281972328020,
   unpack 73 1 8379083690046967856682,
   unpack 68 1 24896951072987236840,
   unpack 65 1 30524602583543173967,
   unpack 61 1 64902178499310602,
   unpack 58 1 235537683010814826,
   unpack 55 1 7754930339808864,
   unpack 52 1 4004422992831318,
   unpack 50 1 236584418563807,
   unpack 47 1 131812017497286,
   unpack 46 1 8347126418177,
   unpack 44 1 16064362631055,
   unpack 42 1 258485526697,
   unpack 41 1 1795689340543,
   unpack 38 1 38441891234,
   unpack 36 1 4193142609,
   unpack 37 1 111232427033,
   unpack 37 1 117832122880,
   unpack 38 1 59200026676,
   unpack 38 1 208749024298,
   unpack 38 1 61150129243,
   unpack 32 1 4114095775,
   unpack 36 1 12553070665,
   unpack 38 1 244726217263,
   unpack 39 1 52495035754,
   unpack 39 1 491727713348,
   unpack 41 1 388903460108,
   unpack 81 1 511363013274823439808044,
   unpack 75 1 30131418067361244535087,
   unpack 70 1 250669307716024158411,
   unpack 66 1 73386893258855377527,
   unpack 63 1 865650405404611577,
   unpack 60 1 928146175043863887,
   unpack 57 1 26639698690355813,
   unpack 54 1 16365694285087105,
   unpack 52 1 646109097248343,
   unpack 50 1 982750232547374,
   unpack 49 1 138979455827726,
   unpack 47 1 122201337037236,
   unpack 46 1 10581045378315,
   unpack 45 1 34095493795977,
   unpack 46 1 16932930957848,
   unpack 45 1 33323916348783,
   unpack 45 1 2163001181200,
   unpack 45 1 30871080535235,
   unpack 45 1 5340866576822,
   unpack 45 1 31227668327355,
   unpack 45 1 3512213865678,
   unpack 45 1 31788022523049,
   unpack 45 1 6508952382275,
   unpack 45 1 33630181591740,
   unpack 45 1 1908986830925,
   unpack 46 1 54900089403991,
   unpack 46 1 10849287114909,
   unpack 44 1 16595363932614]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 60 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 60 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 60 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 60 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 60 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 60 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 60 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 60 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 60 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 60 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 60 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 60 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 60 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 60 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 60 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 60 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 60 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 60 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 60 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 60 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 60 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 60 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 60 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 60 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 60 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 60 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 60 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 60 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 60 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 60 := by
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
  · exact line28

end FermionOffset.Pt28s60

namespace FermionOffset.Pt28s61

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 131 1 2361129467683753853853498429727072845824

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 126 1 17876301656416608516410553198215058298,
   unpack 120 1 262124177515939557021762103091394285,
   unpack 115 1 31673388477647725636949519832460909,
   unpack 116 1 16018695215683345315858885546283899,
   unpack 110 1 987777958618105641126033926075654,
   unpack 102 1 962922091122310327306200503886,
   unpack 111 1 97206975076534718703382989819267,
   unpack 105 1 40362167407034609082910475460737,
   unpack 100 1 1072377809896717680415064943251,
   unpack 98 1 281675736789818413016502400093,
   unpack 109 1 89089571739719163143577252496553,
   unpack 102 1 805564933008370479988758649796,
   unpack 98 1 17974101065426250106631710309,
   unpack 93 1 9457980232688521317391009478,
   unpack 90 1 153741480672520994036026281,
   unpack 106 1 15732573466529560360268406281843,
   unpack 99 1 548928743572359381170352243033,
   unpack 95 1 9738658315821490181154436654,
   unpack 92 1 3968493826579054215148284998,
   unpack 84 1 17926449623640122598436375,
   unpack 84 1 14524749660706542469457831,
   unpack 104 1 599055652331480972611947057098,
   unpack 95 1 9421006334056137483762184195,
   unpack 94 1 4790726076694455104041655652,
   unpack 87 1 128401611680169141848446781,
   unpack 85 1 3283974163547655216750145,
   unpack 81 1 227729005786752111242319,
   unpack 78 1 27534627639529765493437,
   unpack 101 1 339416337220665264309828388795,
   unpack 95 1 39253599033490905387453998711,
   unpack 90 1 214147581859186549267509692,
   unpack 87 1 131485597711491652817399163,
   unpack 81 1 2159477301625160852568009,
   unpack 79 1 464993365969398813814025,
   unpack 76 1 60131170339053275784525,
   unpack 74 1 16013648701699582314575,
   unpack 99 1 30803786796161235860118130128,
   unpack 93 1 7740570720064015409126574239,
   unpack 89 1 81796776804081049770648608,
   unpack 79 1 126476915385290355859009,
   unpack 80 1 302079087905243251410307,
   unpack 76 1 14599474387140618091988,
   unpack 73 1 1475850150608099457624,
   unpack 70 1 949724463666919795038,
   unpack 69 1 51961909941334742785,
   unpack 96 1 8418485929924239741051049619,
   unpack 91 1 2341234168328967160588649093,
   unpack 85 1 665753612214707538272051,
   unpack 81 1 2389986291100088548611758,
   unpack 77 1 131210437189849211981232,
   unpack 74 1 16684516977463520165213,
   unpack 71 1 1855346496906596181118,
   unpack 70 1 1018426490134093122482,
   unpack 63 1 7817001933765894805,
   unpack 66 1 59925441766579411387,
   unpack 94 1 4389259788936642344309009863,
   unpack 89 1 555405000110214502728454813,
   unpack 84 1 4019113784036188496081402,
   unpack 77 1 143796936872229271365917,
   unpack 75 1 8893797363591687136006,
   unpack 72 1 385206489487887557457,
   unpack 70 1 7475098628656828104,
   unpack 65 1 32856416451316234958,
   unpack 66 1 8592359250610994967,
   unpack 62 1 3947295143947129486,
   unpack 62 1 151796100743412389,
   unpack 91 1 267879070624435964614201130,
   unpack 87 1 118555529231702327628706463,
   unpack 82 1 1163167141500884011342387,
   unpack 77 1 131033204562927138214333,
   unpack 73 1 7966520117221861843874,
   unpack 70 1 914216400336948616696,
   unpack 67 1 16877315885946268489,
   unpack 66 1 63568361521932432395,
   unpack 63 1 516763228023491714,
   unpack 62 1 4452609777793154265,
   unpack 60 1 218394400905163805,
   unpack 58 1 283770889273530047,
   unpack 87 1 19333585020279277121048400,
   unpack 84 1 15682606814541670922109291,
   unpack 80 1 141841708526322948863223,
   unpack 76 1 58025035218278920322803,
   unpack 69 1 490480715321118997630,
   unpack 65 1 29235771530069527297,
   unpack 66 1 5704125205628706493,
   unpack 64 1 16572787384353094841,
   unpack 62 1 269117279985450481,
   unpack 61 1 1771680028970924560,
   unpack 59 1 126315848501110004,
   unpack 56 1 70123820006148214,
   unpack 54 1 1649527624503804,
   unpack 87 1 31334703021654349248572447,
   unpack 83 1 8495743493544729087131896,
   unpack 79 1 66824213826711413944851,
   unpack 74 1 17222145587896312796544,
   unpack 70 1 932814337971654723905,
   unpack 67 1 117124773016269950619,
   unpack 65 1 1385951381080907603,
   unpack 63 1 7420083576977474501,
   unpack 61 1 245100832241452292,
   unpack 60 1 899559201096248870,
   unpack 57 1 4589415858783384,
   unpack 55 1 35538621168432576,
   unpack 53 1 1172004557669618,
   unpack 52 1 3466121190597736,
   unpack 87 1 32699946130910002984266387,
   unpack 83 1 7401369733173613894001657,
   unpack 77 1 19157858121633169950652,
   unpack 70 1 91479162074993112528,
   unpack 69 1 101348503757275998700,
   unpack 66 1 73601715565195480825,
   unpack 64 1 273360272674547368,
   unpack 62 1 3622685948047433135,
   unpack 61 1 439636967298349286,
   unpack 58 1 265093965598502408,
   unpack 57 1 24239928907089544,
   unpack 54 1 15036323065088615,
   unpack 53 1 377102771330316,
   unpack 45 1 29200560991982,
   unpack 51 1 275205903321885,
   unpack 85 1 2478315867314181207352415,
   unpack 81 1 2198056457427830586468086,
   unpack 73 1 525759635244554263810,
   unpack 72 1 867516872687334623327,
   unpack 70 1 243189010136008957274,
   unpack 66 1 55533874639472003745,
   unpack 63 1 518234501447951264,
   unpack 62 1 4078963878862684642,
   unpack 59 1 103725699269623025,
   unpack 58 1 273372186595507460,
   unpack 55 1 7226648297501492,
   unpack 54 1 17279037316205366,
   unpack 51 1 279949358915836,
   unpack 51 1 1775285069213392,
   unpack 49 1 105055116367003,
   unpack 49 1 434880568448330,
   unpack 85 1 581637226251343436561286,
   unpack 79 1 480958742344396792666929,
   unpack 75 1 7225524035930182381649,
   unpack 70 1 968994202720211371188,
   unpack 69 1 138634191857517114253,
   unpack 66 1 57271243592370624688,
   unpack 63 1 146074091307525179,
   unpack 61 1 1936478635786710887,
   unpack 59 1 37367916903697550,
   unpack 57 1 124605020059597075,
   unpack 55 1 4174775747330606,
   unpack 53 1 7628026978926549,
   unpack 51 1 237863818055945,
   unpack 49 1 538982811952725,
   unpack 49 1 82343883323739,
   unpack 43 1 7012348180375,
   unpack 39 1 415553952254,
   unpack 84 1 3536630470990786455204527,
   unpack 78 1 272525016957890196649341,
   unpack 73 1 654603767314513819846,
   unpack 71 1 2320407559090134054446,
   unpack 68 1 61725320316620727931,
   unpack 66 1 59694205415718955264,
   unpack 63 1 1380582043977208275,
   unpack 61 1 1890726949437046825,
   unpack 59 1 114924303670496142,
   unpack 57 1 112587213456445739,
   unpack 54 1 256432892584023,
   unpack 53 1 6779966763155890,
   unpack 51 1 517518284674967,
   unpack 49 1 487221974432562,
   unpack 48 1 57027577481946,
   unpack 47 1 119136009400066,
   unpack 45 1 32786023423036,
   unpack 40 1 956637464548,
   unpack 84 1 1719823852386728712809263,
   unpack 78 1 290425573709132652295219,
   unpack 73 1 1589060143781229590748,
   unpack 71 1 1812854347672074266629,
   unpack 68 1 27488706872089468003,
   unpack 65 1 31965685723440982602,
   unpack 63 1 1579560298699695555,
   unpack 60 1 1098458063923904193,
   unpack 59 1 119322542216818217,
   unpack 56 1 61466737285337010,
   unpack 54 1 1838646436404876,
   unpack 52 1 3644095443415827,
   unpack 50 1 91554584453144,
   unpack 48 1 256569004296755,
   unpack 48 1 33967435905175,
   unpack 44 1 17147930936051,
   unpack 44 1 3357487300243,
   unpack 44 1 14213067805948,
   unpack 42 1 496925113771,
   unpack 82 1 819227752669950555947989,
   unpack 78 1 266605423329204839568644,
   unpack 74 1 4032749886083358910452,
   unpack 70 1 1114432907849184481089,
   unpack 68 1 49629283709528663018,
   unpack 65 1 28374720445414463455,
   unpack 62 1 260539051679330591,
   unpack 60 1 1127954950591068056,
   unpack 58 1 39805342503305200,
   unpack 56 1 63105451844403177,
   unpack 53 1 614933666366734,
   unpack 52 1 3563545584738460,
   unpack 48 1 4642449431489,
   unpack 49 1 428598831919512,
   unpack 47 1 29490580560856,
   unpack 46 1 55904763527963,
   unpack 41 1 324571976524,
   unpack 44 1 14833656535461,
   unpack 43 1 2158270958562,
   unpack 44 1 14894962394616,
   unpack 83 1 2085275969270924062454257,
   unpack 77 1 145529951321966671465263,
   unpack 74 1 2130711943053248480274,
   unpack 71 1 1823467055222276518621,
   unpack 67 1 6466669862344575205,
   unpack 64 1 17884161109466379942,
   unpack 62 1 649938011946908530,
   unpack 60 1 935955155620837036,
   unpack 58 1 49689976590009143,
   unpack 55 1 35413217406035934,
   unpack 53 1 704339317019772,
   unpack 51 1 1868234857048326,
   unpack 49 1 56807978375839,
   unpack 48 1 220240277198409,
   unpack 46 1 4149606378542,
   unpack 43 1 7606575939697,
   unpack 42 1 341216620411,
   unpack 43 1 1429048451348,
   unpack 43 1 1684338493994,
   unpack 42 1 417536474820,
   unpack 43 1 448990704794,
   unpack 81 1 414484283236564429108829,
   unpack 77 1 138251735650477976117606,
   unpack 74 1 3008123911390690313401,
   unpack 71 1 1809628962220298578930,
   unpack 67 1 17309866903726886261,
   unpack 64 1 16406358054670533533,
   unpack 62 1 1068178218677303588,
   unpack 60 1 872058688191967289,
   unpack 57 1 4597739453125758,
   unpack 55 1 30287901666591071,
   unpack 53 1 2056792155375107,
   unpack 51 1 1831753341353705,
   unpack 48 1 23472097552497,
   unpack 48 1 217359145164681,
   unpack 46 1 6419856917040,
   unpack 44 1 14759763372723,
   unpack 44 1 13403872567552,
   unpack 43 1 7604728999013,
   unpack 37 1 27256590217,
   unpack 43 1 7639182398315,
   unpack 43 1 7778041722952,
   unpack 42 1 3981776819414,
   unpack 82 1 1089920760778314056288552,
   unpack 78 1 244472669641165746095710,
   unpack 74 1 2963530195918116813200,
   unpack 70 1 1107198110217968620154,
   unpack 67 1 22481342038365954644,
   unpack 64 1 15099940832101224604,
   unpack 62 1 1149329976986004333,
   unpack 59 1 562705686688976826,
   unpack 57 1 19287152235550176,
   unpack 54 1 17831693387317199,
   unpack 52 1 509336359002727,
   unpack 49 1 535556528070968,
   unpack 48 1 40558593309096,
   unpack 47 1 128881894819357,
   unpack 46 1 1726730593105,
   unpack 45 1 26997082454169,
   unpack 45 1 8012893272220,
   unpack 45 1 28314371526287,
   unpack 44 1 1444049601989,
   unpack 43 1 8562488490313,
   unpack 44 1 900828363279,
   unpack 44 1 15094138611207,
   unpack 44 1 2382484334375,
   unpack 83 1 832992937765663920350484,
   unpack 79 1 471950928509722304495367,
   unpack 74 1 903709212672585330483,
   unpack 71 1 1816276845976970327859,
   unpack 67 1 22504739227456260325,
   unpack 64 1 17986568689721630606,
   unpack 62 1 946244545032852220,
   unpack 59 1 540166321786914035,
   unpack 57 1 22945216225589130,
   unpack 55 1 27936161237135361,
   unpack 52 1 1081365913811387,
   unpack 48 1 221371324396330,
   unpack 47 1 8082341723219,
   unpack 46 1 66119750763745,
   unpack 46 1 4825842366791,
   unpack 46 1 66876890225346,
   unpack 45 1 2460864125666,
   unpack 45 1 29082333166335,
   unpack 45 1 6693817363060,
   unpack 44 1 14834346408397,
   unpack 44 1 1927203572565,
   unpack 44 1 15871380486569,
   unpack 44 1 3108974476336,
   unpack 44 1 16074066075969,
   unpack 84 1 280784554226085078836347,
   unpack 80 1 952896514081389313498151,
   unpack 75 1 7364175456252092212681,
   unpack 71 1 2311792822567493398909,
   unpack 68 1 40060177852876114486,
   unpack 65 1 32854554628937827123,
   unpack 62 1 425683726773643497,
   unpack 60 1 866442150345439888,
   unpack 57 1 10292286239268316,
   unpack 54 1 17570288592233967,
   unpack 52 1 767098915030931,
   unpack 49 1 540192501370191,
   unpack 48 1 22052672194915,
   unpack 47 1 137913373225117,
   unpack 45 1 1237966989135,
   unpack 43 1 6833660953338,
   unpack 46 1 10004545077373,
   unpack 46 1 60603560028415,
   unpack 45 1 3323751809098,
   unpack 42 1 4091760784033,
   unpack 44 1 1377356717501,
   unpack 45 1 32026362207992,
   unpack 44 1 2776913565458,
   unpack 43 1 2145636339041,
   unpack 46 1 16405025822503,
   unpack 87 1 18469488204635232156208684,
   unpack 81 1 2092374538561909407449101,
   unpack 76 1 11848489936204263045437,
   unpack 73 1 7633211812760187379296,
   unpack 69 1 37335122235894844857,
   unpack 66 1 65323771594312707989,
   unpack 63 1 879497041228075287,
   unpack 60 1 992074734410515133,
   unpack 58 1 59860540194072278,
   unpack 55 1 33637413394266022,
   unpack 54 1 4074302975530461,
   unpack 51 1 2206748127825007,
   unpack 48 1 10955397706945,
   unpack 49 1 501340246497498,
   unpack 48 1 60562572380144,
   unpack 46 1 61267160364047,
   unpack 47 1 31527185483746,
   unpack 47 1 126739271469871,
   unpack 47 1 1694694678694,
   unpack 47 1 121572194668209,
   unpack 46 1 4982797197404,
   unpack 47 1 114342505693061,
   unpack 47 1 7546402388710,
   unpack 45 1 33510932075547,
   unpack 43 1 1161898171068,
   unpack 47 1 138840551783737,
   unpack 89 1 95944058761936856060903684,
   unpack 83 1 7293045283425959262101952,
   unpack 78 1 38814951259791013423125,
   unpack 75 1 29282566019987613025844,
   unpack 71 1 491060339002577083237,
   unpack 68 1 247620612071579700156,
   unpack 65 1 6927910418332975463,
   unpack 62 1 3774823430362976779,
   unpack 59 1 82490940847297720,
   unpack 57 1 125905630591039758,
   unpack 56 1 16898729137967733,
   unpack 54 1 17051534201431983,
   unpack 52 1 293377133414120,
   unpack 50 1 993410664706563,
   unpack 49 1 89227127401539,
   unpack 48 1 57152692755197,
   unpack 48 1 239374936270211,
   unpack 46 1 14987090306768,
   unpack 47 1 13562315242189,
   unpack 47 1 118393139096922,
   unpack 46 1 12082004740899,
   unpack 46 1 1724700794853,
   unpack 46 1 58613291524378,
   unpack 47 1 131474560785697,
   unpack 49 1 130549780930605,
   unpack 48 1 278066820397607,
   unpack 47 1 32424179454281,
   unpack 91 1 566145365855199121102454706,
   unpack 84 1 16413097192439004503539250,
   unpack 80 1 180844131263603672299131,
   unpack 76 1 75233848341183444399513,
   unpack 73 1 2024572773374359955127,
   unpack 70 1 1003876342513120859317,
   unpack 67 1 25656220429444070231,
   unpack 64 1 17040146507403473428,
   unpack 62 1 909883043150774933,
   unpack 60 1 950158199942176143,
   unpack 58 1 30685608783230719,
   unpack 57 1 131156564393753987,
   unpack 56 1 7541755982603866,
   unpack 55 1 32909585433139470,
   unpack 55 1 4960627626166164,
   unpack 55 1 31289268161432787,
   unpack 55 1 6450480834391448,
   unpack 55 1 28108544917112620,
   unpack 55 1 8449943775758747,
   unpack 55 1 27385128773510321,
   unpack 55 1 8953947565199543,
   unpack 54 1 17487277172478784,
   unpack 54 1 1234353723784141,
   unpack 54 1 16465916033103292,
   unpack 54 1 1076062063088477,
   unpack 54 1 17084150703628999,
   unpack 54 1 1142461555177290,
   unpack 54 1 17727360397337297]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 61 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 61 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 61 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 61 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 61 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 61 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 61 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 61 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 61 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 61 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 61 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 61 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 61 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 61 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 61 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 61 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 61 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 61 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 61 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 61 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 61 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 61 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 61 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 61 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 61 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 61 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 61 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 61 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 61 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 61 := by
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
  · exact line28

end FermionOffset.Pt28s61

namespace FermionOffset.Pt28s62

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 124 1 20633823966279326983230456482242756608

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 119 1 98259744728275023627708225632138009,
   unpack 113 1 1751802889031379556717472577043541,
   unpack 108 1 269365361984759398444698534315607,
   unpack 110 1 235231922195187377092049316585878,
   unpack 102 1 4639128121189995094196501659952,
   unpack 97 1 312530599814741077486022213,
   unpack 105 1 3743800365186381251473083549713,
   unpack 99 1 610442657264952075951808790691,
   unpack 94 1 16411086589515405251776319810,
   unpack 92 1 3955562160718592748897362657,
   unpack 103 1 2021253278593835260632490635905,
   unpack 96 1 13719414315020631012483422077,
   unpack 92 1 926562072312234881171088407,
   unpack 87 1 117907259607469538137414850,
   unpack 84 1 4207643381149409646117896,
   unpack 98 1 37821564362424318906832191045,
   unpack 93 1 7991345322386577407486405666,
   unpack 88 1 60439997168207760268598143,
   unpack 85 1 32920384215344969408300290,
   unpack 79 1 112609456569026213169315,
   unpack 77 1 125202044212638182238333,
   unpack 97 1 13403502710550619924119724924,
   unpack 88 1 248281627864583088546505422,
   unpack 86 1 414783779631505676140997,
   unpack 81 1 2001202540160424865351603,
   unpack 79 1 141232074546565792593536,
   unpack 74 1 4233058265168813999643,
   unpack 71 1 320219440277700947725,
   unpack 93 1 929371524605753526403725376,
   unpack 89 1 474601070836601076077002580,
   unpack 84 1 3880700372272155143543133,
   unpack 80 1 1012213489482970471089717,
   unpack 73 1 2281466801535043011570,
   unpack 71 1 1784504777107646277841,
   unpack 68 1 265649493524766848484,
   unpack 67 1 120947718679751622166,
   unpack 92 1 1025960566520862603629597795,
   unpack 85 1 34572949036307667278380378,
   unpack 82 1 756172764607115281363862,
   unpack 76 1 69981029013416753506841,
   unpack 72 1 158831582366832729027,
   unpack 68 1 18882954429266903678,
   unpack 65 1 2061525912548760869,
   unpack 64 1 14620451385117265372,
   unpack 62 1 658138316208243945,
   unpack 89 1 49226299443118111518582213,
   unpack 84 1 18491672234071652432283225,
   unpack 79 1 146572349345166534285914,
   unpack 75 1 34103276378106064011961,
   unpack 70 1 1061324739948370646999,
   unpack 67 1 125903513258563535943,
   unpack 63 1 8440951010916249389,
   unpack 63 1 8399487313720218640,
   unpack 55 1 29479406614900727,
   unpack 59 1 450560766843130011,
   unpack 88 1 65387593199803623132367684,
   unpack 82 1 3898504735726906174932472,
   unpack 77 1 37218251643124242948944,
   unpack 68 1 237832675791909444352,
   unpack 69 1 91260395418810139440,
   unpack 66 1 10528353970714796153,
   unpack 64 1 3144764587217460279,
   unpack 51 1 1840267035829665,
   unpack 59 1 52916726286946139,
   unpack 53 1 8397997206406807,
   unpack 55 1 3561086163041176,
   unpack 85 1 1086814478345620477660306,
   unpack 80 1 1158328023049228858999590,
   unpack 74 1 3413410579226705615613,
   unpack 71 1 2014639135106075960495,
   unpack 67 1 134115012963871468735,
   unpack 64 1 16128485723208955855,
   unpack 54 1 3521701034277519,
   unpack 59 1 554572786429596801,
   unpack 56 1 15864907047799572,
   unpack 55 1 33188102447207562,
   unpack 51 1 250531974219208,
   unpack 52 1 3439913346842406,
   unpack 83 1 9741030347148725261487,
   unpack 79 1 547979110532612075077510,
   unpack 73 1 1495875716356682840636,
   unpack 65 1 991149256454734429,
   unpack 65 1 4159090975595453833,
   unpack 62 1 756115119030836536,
   unpack 60 1 26168965677701161,
   unpack 54 1 3323605990230398,
   unpack 56 1 7892112456306319,
   unpack 49 1 455626154749669,
   unpack 52 1 397271375217159,
   unpack 47 1 641074824548,
   unpack 49 1 88187296396833,
   unpack 83 1 1134888403275553039298223,
   unpack 77 1 129919103687487075440578,
   unpack 72 1 329562221092468441429,
   unpack 68 1 227140772989133952264,
   unpack 64 1 15708749746616346601,
   unpack 61 1 2073733409106575319,
   unpack 57 1 27381774909996657,
   unpack 56 1 68080950850358166,
   unpack 53 1 298685450623392,
   unpack 53 1 7074245846555801,
   unpack 49 1 112691974625454,
   unpack 49 1 470913889968079,
   unpack 43 1 952817683561,
   unpack 46 1 68227021374320,
   unpack 82 1 56384570893682309511440,
   unpack 73 1 7695223773928804771616,
   unpack 72 1 1060331601218261320359,
   unpack 65 1 357076064302299941,
   unpack 63 1 841563853906475776,
   unpack 59 1 459941162940371926,
   unpack 57 1 6366178154403508,
   unpack 54 1 17811898557915766,
   unpack 54 1 3969214221185072,
   unpack 51 1 1706289237919269,
   unpack 50 1 202743897486928,
   unpack 45 1 28773254818088,
   unpack 47 1 31080372734254,
   unpack 43 1 7598359265093,
   unpack 44 1 1974183477376,
   unpack 79 1 129550287809229615095636,
   unpack 74 1 16746824236233667036871,
   unpack 69 1 112333125369220953264,
   unpack 65 1 29961377598130670275,
   unpack 62 1 898546584474798210,
   unpack 60 1 892214607364460884,
   unpack 56 1 2579959202429429,
   unpack 55 1 28397070132436653,
   unpack 53 1 2189657140390086,
   unpack 51 1 1885800886708994,
   unpack 48 1 23047506960733,
   unpack 47 1 117896101046077,
   unpack 44 1 2119654005886,
   unpack 44 1 15761384258727,
   unpack 42 1 886502009660,
   unpack 42 1 3516127354747,
   unpack 79 1 63201116829956544405653,
   unpack 73 1 9001045906081248123674,
   unpack 67 1 20738091752208964627,
   unpack 64 1 17726596671158068801,
   unpack 62 1 81302242405217085,
   unpack 58 1 283996262321910997,
   unpack 57 1 26941996079822247,
   unpack 54 1 14108943888142091,
   unpack 53 1 1951484227782479,
   unpack 50 1 938442422627905,
   unpack 48 1 13067011610614,
   unpack 45 1 32179805525895,
   unpack 45 1 7013080248432,
   unpack 42 1 3994681033154,
   unpack 42 1 591489623689,
   unpack 40 1 849348854789,
   unpack 39 1 80090776675,
   unpack 79 1 61341258403192837453795,
   unpack 72 1 3764239649135113895050,
   unpack 67 1 22292841627722671249,
   unpack 65 1 29219667752535365189,
   unpack 62 1 1098311302769347078,
   unpack 59 1 500709607585808715,
   unpack 56 1 15283223639128220,
   unpack 54 1 15761933593861120,
   unpack 52 1 912300696734814,
   unpack 50 1 939176050717052,
   unpack 47 1 15052504614701,
   unpack 46 1 55429959753446,
   unpack 42 1 34961231097,
   unpack 43 1 7005852172466,
   unpack 40 1 48582619530,
   unpack 40 1 940455296355,
   unpack 37 1 11544064847,
   unpack 37 1 107976791287,
   unpack 79 1 6900302747937362346434,
   unpack 71 1 1863853844555055834361,
   unpack 68 1 65207698512112349597,
   unpack 64 1 17435960724219777014,
   unpack 62 1 939206040555402933,
   unpack 58 1 223403641455838060,
   unpack 56 1 7444115301722330,
   unpack 53 1 8424307948256003,
   unpack 52 1 833379359542393,
   unpack 49 1 469520908900680,
   unpack 47 1 454747649539,
   unpack 44 1 13380375711321,
   unpack 44 1 4270184615010,
   unpack 41 1 1667979918397,
   unpack 41 1 448388000372,
   unpack 38 1 235714751128,
   unpack 38 1 33397113032,
   unpack 34 1 17037750948,
   unpack 37 1 20816952584,
   unpack 76 1 12153815671274206396242,
   unpack 71 1 2156896577206984598285,
   unpack 67 1 4308906516955814322,
   unpack 64 1 17153183680424450383,
   unpack 61 1 354498558163086254,
   unpack 58 1 246361197941899781,
   unpack 55 1 2119353285925647,
   unpack 53 1 8824957513267126,
   unpack 51 1 233023084010574,
   unpack 49 1 476344654831217,
   unpack 47 1 32963704743085,
   unpack 44 1 17227668851718,
   unpack 42 1 999855577540,
   unpack 41 1 2179362940597,
   unpack 38 1 6667694272,
   unpack 39 1 490332340619,
   unpack 32 1 3733876116,
   unpack 38 1 208869200255,
   unpack 36 1 430681112,
   unpack 37 1 123565221093,
   unpack 75 1 1885796099883974757959,
   unpack 71 1 2128791987902449431377,
   unpack 68 1 73273885768870276994,
   unpack 64 1 16055946035167402358,
   unpack 61 1 568876764768200897,
   unpack 58 1 219624159071920460,
   unpack 55 1 2160422008661384,
   unpack 53 1 7622990638118542,
   unpack 51 1 371068581839523,
   unpack 49 1 432696712156691,
   unpack 46 1 7114934161145,
   unpack 44 1 14536658408651,
   unpack 42 1 313655092389,
   unpack 39 1 527053724514,
   unpack 40 1 154950336202,
   unpack 37 1 33156342377,
   unpack 38 1 45228076062,
   unpack 34 1 1243776216,
   unpack 37 1 29316196245,
   unpack 33 1 6819463600,
   unpack 36 1 6551624919,
   unpack 75 1 7397262470059220762836,
   unpack 71 1 2353488906553069151023,
   unpack 68 1 50470002569831811158,
   unpack 64 1 16786909361813265351,
   unpack 61 1 509075410245832968,
   unpack 57 1 127474341700485430,
   unpack 55 1 6886848834133659,
   unpack 53 1 7573666066250714,
   unpack 50 1 4384992207492,
   unpack 48 1 252781986037581,
   unpack 46 1 11844154221388,
   unpack 43 1 8078896891814,
   unpack 40 1 3116613023,
   unpack 41 1 2068094172053,
   unpack 37 1 131170650904,
   unpack 40 1 855779651765,
   unpack 37 1 122933393913,
   unpack 38 1 235307823287,
   unpack 34 1 14014696154,
   unpack 37 1 109880318250,
   unpack 34 1 13481540174,
   unpack 36 1 56361884445,
   unpack 78 1 4609995646333564216598,
   unpack 72 1 4422649399535261072695,
   unpack 68 1 17196813106999951907,
   unpack 64 1 17461614122148979867,
   unpack 61 1 506981811337084717,
   unpack 57 1 139640541120988894,
   unpack 55 1 4870883413680693,
   unpack 52 1 4093425384207716,
   unpack 51 1 559206518088664,
   unpack 48 1 218005439351777,
   unpack 45 1 1930967184626,
   unpack 42 1 3384717733118,
   unpack 42 1 671039529390,
   unpack 37 1 8228681604,
   unpack 40 1 39943846969,
   unpack 38 1 217193297024,
   unpack 39 1 56921418160,
   unpack 38 1 239077542477,
   unpack 38 1 22877585587,
   unpack 37 1 114487064441,
   unpack 37 1 7214107948,
   unpack 37 1 106013743679,
   unpack 37 1 25957144566,
   unpack 79 1 138135798598857919371960,
   unpack 73 1 8108384300865246861528,
   unpack 68 1 7230206151290452520,
   unpack 65 1 29564920481529400643,
   unpack 61 1 381591299147022475,
   unpack 58 1 257668884958141500,
   unpack 55 1 3979411135873007,
   unpack 53 1 7272539384541699,
   unpack 50 1 142400550985883,
   unpack 48 1 228931094389553,
   unpack 45 1 7516358254854,
   unpack 42 1 3682012522466,
   unpack 38 1 233162915132,
   unpack 40 1 1024823040229,
   unpack 37 1 3193232976,
   unpack 40 1 826712372100,
   unpack 38 1 34335765518,
   unpack 39 1 415838168353,
   unpack 37 1 16956933301,
   unpack 38 1 237099180509,
   unpack 37 1 10548973573,
   unpack 37 1 132062671374,
   unpack 37 1 1985436884,
   unpack 37 1 119110115031,
   unpack 79 1 89947115194120276365324,
   unpack 74 1 14445570710304373374664,
   unpack 69 1 124254920431814395490,
   unpack 65 1 34450697623356438760,
   unpack 62 1 603234475766014889,
   unpack 59 1 450661159089830591,
   unpack 56 1 12285300213276761,
   unpack 53 1 7253265515752987,
   unpack 50 1 45471337956377,
   unpack 47 1 130220316866466,
   unpack 46 1 17051255379002,
   unpack 43 1 7409895224438,
   unpack 41 1 7395057140,
   unpack 38 1 254560771547,
   unpack 38 1 42088866054,
   unpack 38 1 266730008454,
   unpack 39 1 94064162952,
   unpack 39 1 437029059232,
   unpack 38 1 27089757210,
   unpack 36 1 64785161434,
   unpack 38 1 47714965219,
   unpack 38 1 213662735684,
   unpack 37 1 8718851397,
   unpack 38 1 214514094971,
   unpack 38 1 34269228453,
   unpack 81 1 453999235599673542943974,
   unpack 74 1 18420035122504488435333,
   unpack 70 1 280102307114862086843,
   unpack 66 1 64161081139530838904,
   unpack 63 1 2283951946319931551,
   unpack 59 1 548079683842094529,
   unpack 56 1 1249520827079261,
   unpack 53 1 8274972153508543,
   unpack 51 1 516678139243675,
   unpack 49 1 479392500940010,
   unpack 46 1 2731420416544,
   unpack 45 1 28099837864691,
   unpack 43 1 1491467570282,
   unpack 42 1 3300964088147,
   unpack 40 1 253166758192,
   unpack 41 1 1725540560533,
   unpack 41 1 545767249322,
   unpack 40 1 1065780646468,
   unpack 40 1 51752761742,
   unpack 40 1 984375359861,
   unpack 40 1 201782102340,
   unpack 40 1 925896280846,
   unpack 40 1 264077002382,
   unpack 39 1 504984593713,
   unpack 36 1 65516286520,
   unpack 40 1 906606064744,
   unpack 82 1 825016473947111522702259,
   unpack 76 1 58752631857213958122522,
   unpack 71 1 413945248865091066912,
   unpack 67 1 133835697883756758894,
   unpack 64 1 3143958480313519230,
   unpack 60 1 1069596450572368376,
   unpack 57 1 7138978785778728,
   unpack 55 1 27123592331634143,
   unpack 52 1 150110852556256,
   unpack 50 1 1051108913823889,
   unpack 49 1 103299888565932,
   unpack 47 1 126038673602204,
   unpack 45 1 3866541154095,
   unpack 44 1 14096971847906,
   unpack 41 1 263592364007,
   unpack 40 1 1015597619511,
   unpack 40 1 69724726998,
   unpack 41 1 1913869348217,
   unpack 41 1 87702388006,
   unpack 41 1 1991743655537,
   unpack 41 1 332740743045,
   unpack 41 1 1686962512303,
   unpack 41 1 423370729451,
   unpack 42 1 3730185094546,
   unpack 43 1 2161013489110,
   unpack 40 1 886595459328,
   unpack 42 1 4023021020282,
   unpack 83 1 268985754810627102066463,
   unpack 77 1 129920557548153701928250,
   unpack 72 1 289064173306742365917,
   unpack 69 1 505792006677092243591,
   unpack 66 1 18397505963181316297,
   unpack 62 1 4482139670712306095,
   unpack 60 1 258962226924280544,
   unpack 57 1 125500275498074527,
   unpack 55 1 8203091815540359,
   unpack 53 1 7359289255968262,
   unpack 52 1 1016493978725137,
   unpack 50 1 1019493958672435,
   unpack 49 1 90058370629721,
   unpack 48 1 263205202015004,
   unpack 48 1 43704851753567,
   unpack 48 1 220898371197416,
   unpack 48 1 64660584470004,
   unpack 48 1 213590571597808,
   unpack 47 1 4250689622154,
   unpack 47 1 133937686319094,
   unpack 47 1 9745622716785,
   unpack 47 1 129691804774319,
   unpack 47 1 12784328181472,
   unpack 47 1 127826941114015,
   unpack 47 1 4081103772809,
   unpack 47 1 131773266907325,
   unpack 47 1 16311143115730,
   unpack 46 1 67562695834984]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 62 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 62 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 62 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 62 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 62 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 62 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 62 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 62 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 62 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 62 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 62 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 62 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 62 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 62 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 62 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 62 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 62 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 62 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 62 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 62 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 62 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 62 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 62 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 62 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 62 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 62 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 62 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 62 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 62 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 62 := by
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
  · exact line28

end FermionOffset.Pt28s62

namespace FermionOffset.Pt28s63

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 131 1 2361129467683753853853498429727072845824

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 126 1 18317030675212776399466619289633390683,
   unpack 120 1 202533792350678852884594941278953413,
   unpack 115 1 33108533622353129761600069995759899,
   unpack 116 1 18446507497135742578181188075419156,
   unpack 109 1 574240521997148713248805268258428,
   unpack 103 1 1009466017504689756634956858182,
   unpack 111 1 282437537576241139939311675106069,
   unpack 105 1 37394078434327325911277065604517,
   unpack 100 1 1063347713821880100275932820710,
   unpack 98 1 256019105097407731714582474802,
   unpack 109 1 60782857755504107621361360305440,
   unpack 102 1 445857539476520547672119050188,
   unpack 98 1 9079286936792316301021630393,
   unpack 93 1 8114215931681787723543125331,
   unpack 90 1 298069967586659508233452600,
   unpack 106 1 12408691607398440102461865130737,
   unpack 98 1 243223559777237363944354628828,
   unpack 95 1 5827367940253507866474276005,
   unpack 91 1 2131201822301573605565396891,
   unpack 84 1 1251018776330144154482577,
   unpack 83 1 8545992004288737647924732,
   unpack 104 1 1673939190887181838921837234752,
   unpack 94 1 226307629118272538772029104,
   unpack 93 1 116086513679250386084556750,
   unpack 86 1 59249541443527280540908367,
   unpack 85 1 8345854588089127190228505,
   unpack 80 1 72963885998291962885606,
   unpack 77 1 26645332744431606318885,
   unpack 101 1 577453113604423872018893018733,
   unpack 95 1 38561730131104459846387296323,
   unpack 90 1 93953337447946669539981347,
   unpack 87 1 116134518898343669749664958,
   unpack 81 1 1905131083151746498668497,
   unpack 78 1 231786983093646320446088,
   unpack 75 1 37513231264195572497084,
   unpack 74 1 14840394597472303591726,
   unpack 99 1 93623888502308900182180033677,
   unpack 93 1 7574748520122793434659553604,
   unpack 89 1 97274127191093903421924881,
   unpack 82 1 3866618608401667564172163,
   unpack 79 1 87467032589174343065686,
   unpack 76 1 13317710244264584506686,
   unpack 73 1 1507197399443212873157,
   unpack 70 1 904516464569457297195,
   unpack 69 1 70677513190379187214,
   unpack 96 1 10901987806664272324453094486,
   unpack 91 1 2249759239539517452598978306,
   unpack 85 1 2103379712681544088863502,
   unpack 81 1 2411127603223246593521077,
   unpack 77 1 125748047679980822659170,
   unpack 74 1 16408240492224642831155,
   unpack 70 1 1067644943275953972008,
   unpack 70 1 988919614639557836496,
   unpack 64 1 2989509161874452632,
   unpack 66 1 56941958249418440328,
   unpack 94 1 4395871321118243206881235666,
   unpack 89 1 528725866451309660730560606,
   unpack 83 1 529607478154934366268592,
   unpack 75 1 31048331205474627164547,
   unpack 75 1 5947594575128479115317,
   unpack 72 1 772791023599016385394,
   unpack 70 1 21165778148504101486,
   unpack 65 1 34916942289287898570,
   unpack 66 1 10180224163085451867,
   unpack 62 1 3589172809376725503,
   unpack 62 1 570387124073053068,
   unpack 91 1 194207354762311011813349457,
   unpack 87 1 121525475728656162469689536,
   unpack 82 1 1206340072933896398337152,
   unpack 77 1 120145179851786698096658,
   unpack 73 1 7728264369696320714073,
   unpack 70 1 1089783685595129400767,
   unpack 67 1 9851791777025823100,
   unpack 66 1 65181788726827720203,
   unpack 63 1 174084079841501518,
   unpack 62 1 4099634829367961414,
   unpack 59 1 78554343872003503,
   unpack 58 1 269481210182216630,
   unpack 89 1 124589255957345289161765553,
   unpack 85 1 31080746511381735372084428,
   unpack 80 1 190306633733264273528618,
   unpack 74 1 18686762078834683511397,
   unpack 69 1 89858636768104655714,
   unpack 65 1 33362610733755979371,
   unpack 67 1 32771719574090958277,
   unpack 64 1 15523762204866843590,
   unpack 63 1 2176450444104118963,
   unpack 60 1 1014992250134060178,
   unpack 59 1 125390694995488742,
   unpack 55 1 34894365126543307,
   unpack 55 1 6485239684557615,
   unpack 87 1 20278675208289504113239200,
   unpack 83 1 8696284707513331978485118,
   unpack 79 1 111958797113816766983559,
   unpack 73 1 9068523596910767402811,
   unpack 69 1 477749832468879226253,
   unpack 67 1 126975259163704641506,
   unpack 65 1 5717024623761410957,
   unpack 63 1 7344470113187636606,
   unpack 61 1 373693915269958073,
   unpack 59 1 566911307705307493,
   unpack 57 1 26666950404526162,
   unpack 55 1 33905007042002455,
   unpack 53 1 1888901713810017,
   unpack 52 1 4185210807174166,
   unpack 85 1 453089791250110992069146,
   unpack 82 1 4233299821826332962658349,
   unpack 78 1 57262157340517714222628,
   unpack 71 1 281652397748063372521,
   unpack 67 1 129482820238427463911,
   unpack 67 1 136937292845917631182,
   unpack 63 1 928578912737940511,
   unpack 62 1 3784256529729676118,
   unpack 60 1 82646202293864602,
   unpack 58 1 260180825358401631,
   unpack 56 1 2061730540799425,
   unpack 53 1 7912942547510365,
   unpack 53 1 1072788785803561,
   unpack 47 1 23844679081584,
   unpack 51 1 424599177668521,
   unpack 85 1 4219473419457631842601699,
   unpack 81 1 2292812562082168544804730,
   unpack 76 1 6677205941357986214094,
   unpack 71 1 470544404853851360297,
   unpack 69 1 117917498470727294840,
   unpack 66 1 61960613864280657748,
   unpack 63 1 1038634907473172711,
   unpack 62 1 3488986140047650993,
   unpack 59 1 61156776258359383,
   unpack 58 1 240878498889998195,
   unpack 55 1 7371644060319519,
   unpack 54 1 14837947323515529,
   unpack 50 1 147683181152708,
   unpack 51 1 1801883565236015,
   unpack 47 1 32275435404072,
   unpack 49 1 446612757363688,
   unpack 85 1 6148421647917658042452824,
   unpack 80 1 978646330335768627530874,
   unpack 74 1 68582166919605243616,
   unpack 71 1 1946188569574464332574,
   unpack 69 1 145364364632069672694,
   unpack 65 1 32148603651821135518,
   unpack 63 1 926719688400391751,
   unpack 60 1 1108706460005752724,
   unpack 59 1 54864537007710796,
   unpack 57 1 115815972067294889,
   unpack 55 1 6731672089643056,
   unpack 52 1 3948040986951461,
   unpack 51 1 293884430171759,
   unpack 49 1 460305739270060,
   unpack 49 1 118483362750374,
   unpack 46 1 55145626774722,
   unpack 46 1 8861413856248,
   unpack 84 1 2232495245589694121835915,
   unpack 79 1 453785489724973286329104,
   unpack 73 1 2289203341203087221062,
   unpack 71 1 2342490667855832030187,
   unpack 67 1 4805078217578427935,
   unpack 65 1 34693979575866081302,
   unpack 62 1 490581419385689292,
   unpack 60 1 1121389873461442784,
   unpack 58 1 13923098545689440,
   unpack 56 1 71937920991654505,
   unpack 54 1 3162720354696473,
   unpack 52 1 3630551206094565,
   unpack 50 1 188593685777625,
   unpack 48 1 274411216184573,
   unpack 46 1 5029240180381,
   unpack 46 1 60142659461917,
   unpack 42 1 378139480877,
   unpack 44 1 16936490752293,
   unpack 84 1 4219439813539311141298848,
   unpack 79 1 468677423680565743263499,
   unpack 74 1 4615275470501081815293,
   unpack 70 1 1150585045126505584084,
   unpack 68 1 69799719404329880012,
   unpack 64 1 16989860902299379381,
   unpack 62 1 645338544342531269,
   unpack 60 1 908301499253043414,
   unpack 58 1 26957750932675777,
   unpack 56 1 56010086571125356,
   unpack 54 1 4017862020599475,
   unpack 51 1 1848404286078237,
   unpack 50 1 208081685629487,
   unpack 47 1 127559868506064,
   unpack 47 1 14040148918279,
   unpack 44 1 2433425434058,
   unpack 44 1 3154137521513,
   unpack 42 1 295382547620,
   unpack 44 1 4397111773263,
   unpack 83 1 179290276209079767580069,
   unpack 79 1 481448674923841196721164,
   unpack 74 1 3683431960495908513026,
   unpack 70 1 1045696067649479633253,
   unpack 67 1 13740308699189865742,
   unpack 64 1 14501260492332952636,
   unpack 61 1 38748659891585698,
   unpack 60 1 910898389535450505,
   unpack 57 1 9102267570372813,
   unpack 56 1 55049735504834984,
   unpack 53 1 1821988995349096,
   unpack 51 1 2007368058126553,
   unpack 47 1 18079675053011,
   unpack 48 1 271822523366631,
   unpack 43 1 898733465121,
   unpack 46 1 54522061546083,
   unpack 40 1 105587757436,
   unpack 44 1 15633963433622,
   unpack 43 1 7211027544795,
   unpack 43 1 8657805923469,
   unpack 83 1 1820068327095895813413271,
   unpack 78 1 261924952819576362049298,
   unpack 74 1 3662610949021392599306,
   unpack 70 1 996802567874737176252,
   unpack 67 1 32099396592527987841,
   unpack 64 1 14057159835096712492,
   unpack 61 1 76932283824093477,
   unpack 59 1 510384599655054547,
   unpack 57 1 14322177551428148,
   unpack 55 1 28908644537981372,
   unpack 53 1 1442861629183399,
   unpack 49 1 526874918294060,
   unpack 49 1 84849752217777,
   unpack 46 1 61379407659840,
   unpack 47 1 33579748421353,
   unpack 44 1 3966044665563,
   unpack 44 1 1116526122628,
   unpack 43 1 493873822754,
   unpack 44 1 4082802107442,
   unpack 42 1 249831817107,
   unpack 43 1 769778941152,
   unpack 81 1 345164930932581770186071,
   unpack 77 1 140031887438038253804862,
   unpack 74 1 4465611743800780053833,
   unpack 70 1 913352734319769698338,
   unpack 66 1 11609751156361402036,
   unpack 64 1 14630875987434910641,
   unpack 61 1 205982594117429039,
   unpack 59 1 437033025120432201,
   unpack 57 1 25722628604383798,
   unpack 55 1 27539131715475099,
   unpack 51 1 50538504257539,
   unpack 50 1 938378325184183,
   unpack 48 1 66619125368218,
   unpack 46 1 65655738397932,
   unpack 45 1 1828671683606,
   unpack 44 1 16985480629503,
   unpack 42 1 3455875011916,
   unpack 44 1 16138862186049,
   unpack 42 1 3719559400320,
   unpack 44 1 13262164384782,
   unpack 41 1 1932498406088,
   unpack 42 1 3386359570321,
   unpack 81 1 27269562908227807930227,
   unpack 78 1 232942805781801849987813,
   unpack 74 1 3915734570703094393866,
   unpack 70 1 938185058865985320484,
   unpack 66 1 9127859724824729274,
   unpack 63 1 8271212675186655941,
   unpack 61 1 346650004219567561,
   unpack 59 1 451072789319331169,
   unpack 56 1 10480593664434748,
   unpack 54 1 14479533557078134,
   unpack 51 1 121619996398562,
   unpack 48 1 251870711986073,
   unpack 47 1 16306910511054,
   unpack 47 1 111116151058523,
   unpack 46 1 8859289488947,
   unpack 46 1 56217129673646,
   unpack 45 1 2111275915514,
   unpack 45 1 29694497568890,
   unpack 45 1 8036772692948,
   unpack 44 1 15558311076284,
   unpack 44 1 2720326279115,
   unpack 43 1 7328962736457,
   unpack 43 1 1465725095200,
   unpack 83 1 1201812904085386720203842,
   unpack 78 1 299496345458645433977184,
   unpack 74 1 2577355056215222438581,
   unpack 70 1 1092075014204141591355,
   unpack 67 1 36589614632031708903,
   unpack 64 1 14447230368271814223,
   unpack 61 1 369448701744422376,
   unpack 58 1 281730470915728148,
   unpack 55 1 1136737612002701,
   unpack 53 1 8964347584778532,
   unpack 51 1 245055555110668,
   unpack 48 1 238402539713595,
   unpack 47 1 34852998708618,
   unpack 46 1 65590203725519,
   unpack 45 1 6123587517027,
   unpack 45 1 32965251458851,
   unpack 45 1 4625929095565,
   unpack 45 1 27287969036258,
   unpack 43 1 215817297312,
   unpack 44 1 14055291025213,
   unpack 44 1 4204011757041,
   unpack 43 1 7667887766334,
   unpack 42 1 445920284396,
   unpack 42 1 3437138508846,
   unpack 85 1 6649332367418967801095252,
   unpack 79 1 584466141515486562925760,
   unpack 75 1 8974254312479769446447,
   unpack 71 1 1897359410172433353671,
   unpack 67 1 8825100402870072364,
   unpack 64 1 17593549998182623190,
   unpack 61 1 91129244576873678,
   unpack 58 1 249325967810639913,
   unpack 55 1 962223601289644,
   unpack 53 1 8659486815443950,
   unpack 52 1 709928459827154,
   unpack 49 1 445872451584102,
   unpack 48 1 29062272959568,
   unpack 46 1 59752637041318,
   unpack 46 1 13722857901357,
   unpack 45 1 31148589639147,
   unpack 45 1 2331340377876,
   unpack 45 1 31756508503354,
   unpack 45 1 7702813635845,
   unpack 44 1 13614090669087,
   unpack 43 1 512804616526,
   unpack 43 1 6965815663473,
   unpack 41 1 4211503787,
   unpack 42 1 932649120009,
   unpack 40 1 1076624237968,
   unpack 87 1 34056866017212005399753187,
   unpack 81 1 1877206743706457438925474,
   unpack 76 1 14730045781881192432626,
   unpack 72 1 3757949115502594310349,
   unpack 68 1 12412816197856398720,
   unpack 65 1 30576784744184645866,
   unpack 62 1 228544524046389653,
   unpack 57 1 132470823326044830,
   unpack 57 1 29404692327465183,
   unpack 54 1 17670853252429880,
   unpack 53 1 1170865336793581,
   unpack 51 1 2002144599614992,
   unpack 49 1 85260216774636,
   unpack 48 1 213419808482407,
   unpack 46 1 3047582898948,
   unpack 42 1 1079254814902,
   unpack 45 1 971705622847,
   unpack 46 1 52782759794185,
   unpack 45 1 2444000040426,
   unpack 45 1 31886816351921,
   unpack 45 1 6155159887952,
   unpack 45 1 30090922585558,
   unpack 44 1 1498822708354,
   unpack 42 1 805656738940,
   unpack 45 1 7308779642955,
   unpack 44 1 13542769999683,
   unpack 88 1 16372283456149549673455695,
   unpack 82 1 4171241720824404814305320,
   unpack 77 1 807480117180562624986,
   unpack 74 1 14805778827888583653170,
   unpack 70 1 185234408675800703162,
   unpack 67 1 111248501444755438537,
   unpack 63 1 199232270664894363,
   unpack 61 1 2005628793946181693,
   unpack 58 1 48727634167139436,
   unpack 57 1 116510579073224772,
   unpack 55 1 4554521838572370,
   unpack 54 1 15389194761968245,
   unpack 52 1 478989039048909,
   unpack 50 1 1027728984463906,
   unpack 45 1 31082844354943,
   unpack 47 1 11842186765353,
   unpack 46 1 65028337934405,
   unpack 47 1 105600974407266,
   unpack 46 1 2524294934351,
   unpack 43 1 6970950130770,
   unpack 45 1 31733765714555,
   unpack 45 1 6996675914618,
   unpack 46 1 12569879002294,
   unpack 48 1 220457219048428,
   unpack 48 1 61411858958764,
   unpack 47 1 32293778853154,
   unpack 49 1 535053937539583,
   unpack 90 1 227522533614157493087716155,
   unpack 83 1 9220012428531379237386101,
   unpack 79 1 70993190969724278744265,
   unpack 76 1 57304486291423209812211,
   unpack 72 1 754594836233972953992,
   unpack 69 1 492525300696307176950,
   unpack 66 1 14401362697127239741,
   unpack 63 1 8805762151151299796,
   unpack 61 1 267035966555594457,
   unpack 60 1 868371921571833166,
   unpack 58 1 41839241336086582,
   unpack 57 1 122154701854492055,
   unpack 56 1 8235636648792701,
   unpack 55 1 34984080724248910,
   unpack 55 1 6810672180886697,
   unpack 54 1 17850944384877420,
   unpack 54 1 1823491029800901,
   unpack 54 1 14872950603553827,
   unpack 54 1 4069597633563397,
   unpack 53 1 8778987808213885,
   unpack 53 1 700229848475328,
   unpack 53 1 8049450565073429,
   unpack 53 1 1227487141438455,
   unpack 53 1 7310344959086802,
   unpack 53 1 1942451493204314,
   unpack 52 1 4297351316554748,
   unpack 52 1 622302107181410,
   unpack 48 1 222213720642222]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 63 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 63 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 63 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 63 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 63 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 63 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 63 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 63 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 63 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 63 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 63 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 63 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 63 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 63 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 63 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 63 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 63 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 63 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 63 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 63 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 63 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 63 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 63 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 63 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 63 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 63 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 63 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 63 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 63 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 63 := by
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
  · exact line28

end FermionOffset.Pt28s63

namespace FermionOffset.Pt28s64

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 131 1 2361129467683753853853498429727072845824

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 126 1 18820570819288767131123506888449407440,
   unpack 120 1 303770530145537543229083190974423429,
   unpack 115 1 31854491379929267519432451452053754,
   unpack 116 1 4576852084254058661058052026063977,
   unpack 109 1 540481474254499020696063806575761,
   unpack 104 1 492709383451249089553987251780,
   unpack 112 1 1050040749893712899544142874862759,
   unpack 106 1 69595578906854904563605638725884,
   unpack 100 1 1249029897835781241326262085633,
   unpack 98 1 285502842402900221704837651532,
   unpack 110 1 301592603385944061194409250202076,
   unpack 103 1 1805024405890692585002227767923,
   unpack 99 1 157982187910935515882046404214,
   unpack 93 1 7618331724896975702007347549,
   unpack 90 1 164816252998035155464807601,
   unpack 104 1 1660128151401933667554178811980,
   unpack 99 1 498742944678132089788662421814,
   unpack 95 1 8949026601687732597643698503,
   unpack 91 1 2044832338790606470046055956,
   unpack 86 1 13987767535043405532026476,
   unpack 83 1 7872514368878676651402106,
   unpack 104 1 4080890979537243015987594462684,
   unpack 95 1 31090596698514734273132392751,
   unpack 93 1 1330043664101743602810646274,
   unpack 87 1 135884663163373976444007956,
   unpack 85 1 6202157994910397477916120,
   unpack 80 1 205814444015134201909416,
   unpack 77 1 36299921226696810805840,
   unpack 100 1 238499511818437523387599621966,
   unpack 95 1 35897211493520011424231049033,
   unpack 90 1 130795271151808413471176720,
   unpack 86 1 72683227418209918654065107,
   unpack 80 1 126777183688293359324435,
   unpack 77 1 132251608379539427572473,
   unpack 75 1 34456690344868507616047,
   unpack 74 1 14533297631716391341414,
   unpack 97 1 23342892814339757458532800592,
   unpack 93 1 7643907543214134324400516079,
   unpack 88 1 22924639166818694305841402,
   unpack 83 1 9499715331232280864361572,
   unpack 79 1 109038462085717662030814,
   unpack 75 1 4111474632514115814070,
   unpack 72 1 116764202130703627790,
   unpack 70 1 974365233299686280311,
   unpack 69 1 101476005931143485670,
   unpack 96 1 13983427018426092839155433642,
   unpack 91 1 2049002395752131064401946489,
   unpack 85 1 7319503598154468116692438,
   unpack 82 1 4043763628159668768599002,
   unpack 77 1 121831193192291139486810,
   unpack 74 1 14717988943887600537469,
   unpack 70 1 1060578208838065629271,
   unpack 70 1 916111976598353306619,
   unpack 63 1 1402349753123585434,
   unpack 65 1 30852943418199852233,
   unpack 95 1 6056240629729679331278970088,
   unpack 88 1 266937512042972167187606758,
   unpack 84 1 3484804194843937041767304,
   unpack 76 1 7984760836941002388723,
   unpack 76 1 14976124757242136600483,
   unpack 73 1 2003280781721259109983,
   unpack 71 1 581556893682518596971,
   unpack 63 1 1374779376632993522,
   unpack 66 1 14836324427582813238,
   unpack 53 1 8768681119325309,
   unpack 62 1 1092231234966521404,
   unpack 92 1 377192246534156256252452996,
   unpack 87 1 138270465462139611164058463,
   unpack 80 1 285980277814232708904724,
   unpack 78 1 232957577901434182478095,
   unpack 74 1 15520105181882997648340,
   unpack 71 1 1954328132996261174243,
   unpack 64 1 17566898216846222337,
   unpack 66 1 65050444355644545575,
   unpack 62 1 868956247195449386,
   unpack 62 1 3797938356984359453,
   unpack 57 1 31785642823492511,
   unpack 58 1 259851477886469605,
   unpack 90 1 293730332458107725706407983,
   unpack 85 1 37221255363806088157226916,
   unpack 80 1 260384841455886805934358,
   unpack 72 1 166392049599094530450,
   unpack 71 1 490512778549893991937,
   unpack 66 1 7632628001424564108,
   unpack 67 1 35380180889803445013,
   unpack 62 1 3647011601208631653,
   unpack 62 1 166146914633060347,
   unpack 58 1 245509160689353640,
   unpack 58 1 8550258175585579,
   unpack 52 1 4486124013869041,
   unpack 55 1 2233798887201000,
   unpack 87 1 13220683237265204598383946,
   unpack 83 1 8798649051774437313950668,
   unpack 79 1 142339223329048310735079,
   unpack 71 1 1806054684077297047428,
   unpack 67 1 16486508615329323734,
   unpack 67 1 112838680435601479672,
   unpack 64 1 2977976347983978575,
   unpack 62 1 4531307365309721836,
   unpack 60 1 180032720799615567,
   unpack 59 1 484949494862348203,
   unpack 56 1 13360912688000039,
   unpack 55 1 32452036907357220,
   unpack 52 1 807042341890110,
   unpack 52 1 4430198359031599,
   unpack 85 1 2421706955791197310867495,
   unpack 82 1 3677061586311357445091349,
   unpack 77 1 18494935281604633456906,
   unpack 72 1 3570733097463390608710,
   unpack 68 1 37765874092201530042,
   unpack 66 1 64762318266223727518,
   unpack 63 1 1064848043304419272,
   unpack 61 1 1918185024632986971,
   unpack 60 1 260899783464286183,
   unpack 57 1 137358491534101067,
   unpack 56 1 14849523690252772,
   unpack 53 1 8046288285556604,
   unpack 53 1 1886582805050828,
   unpack 50 1 919402175245518,
   unpack 50 1 149814070952800,
   unpack 87 1 17738794488207080418626901,
   unpack 79 1 577195060377240056484341,
   unpack 76 1 13584366105777444499458,
   unpack 72 1 3600372112452867760856,
   unpack 69 1 136601627223694760017,
   unpack 66 1 59372832179540497051,
   unpack 62 1 627726499864654904,
   unpack 61 1 2035456416278364134,
   unpack 59 1 117184572273721788,
   unpack 57 1 138522554339609858,
   unpack 55 1 8773814983608994,
   unpack 53 1 8681371933112086,
   unpack 51 1 510825599297152,
   unpack 50 1 1014843652542258,
   unpack 48 1 67332929452147,
   unpack 48 1 211282697960319,
   unpack 87 1 27454906822217614936715133,
   unpack 78 1 31263469759054790780840,
   unpack 76 1 16836528709914268507821,
   unpack 71 1 1839045854622171591812,
   unpack 69 1 85375697053882675849,
   unpack 64 1 16461960686926588737,
   unpack 63 1 1624393323514874656,
   unpack 60 1 965282907503654503,
   unpack 59 1 98168947430750278,
   unpack 56 1 66224318714135298,
   unpack 55 1 8436127171973652,
   unpack 52 1 3841365105839498,
   unpack 51 1 389098938979574,
   unpack 48 1 258863505695835,
   unpack 48 1 58743920020530,
   unpack 46 1 53741986299116,
   unpack 45 1 3466817320894,
   unpack 85 1 3588345449174603625801460,
   unpack 77 1 117271722990607827127078,
   unpack 74 1 3313518247000978858919,
   unpack 71 1 2210899552674698013022,
   unpack 68 1 58554996469459672692,
   unpack 65 1 33495389497844873163,
   unpack 62 1 952142974107403346,
   unpack 60 1 1003824146309185047,
   unpack 58 1 42595443784766987,
   unpack 56 1 60657557939855673,
   unpack 54 1 4370840780879460,
   unpack 52 1 3683550830185436,
   unpack 49 1 51889093735418,
   unpack 48 1 268695968262748,
   unpack 46 1 9149345551045,
   unpack 45 1 34385190093245,
   unpack 44 1 3676389712080,
   unpack 44 1 13715553250314,
   unpack 83 1 1784887269545219652820816,
   unpack 78 1 280626993314826323121143,
   unpack 74 1 2638139878847767473046,
   unpack 71 1 1949073590374340942404,
   unpack 68 1 61815277397990930298,
   unpack 64 1 17001543241748260568,
   unpack 62 1 757880980474002222,
   unpack 60 1 899022519538568209,
   unpack 58 1 54008658268808489,
   unpack 55 1 35231553492341232,
   unpack 53 1 92702770165004,
   unpack 51 1 1747529583736101,
   unpack 49 1 34888472616159,
   unpack 46 1 69328783314406,
   unpack 46 1 8500392262317,
   unpack 41 1 2106784500239,
   unpack 44 1 1406317874889,
   unpack 42 1 3842460030655,
   unpack 44 1 4215050930880,
   unpack 82 1 100950693528182637313733,
   unpack 78 1 261850344240327359532856,
   unpack 74 1 2513531156354463077510,
   unpack 71 1 1880533294414657324651,
   unpack 67 1 11949497122927672456,
   unpack 64 1 15243082128640437843,
   unpack 61 1 133946746584591237,
   unpack 60 1 892316192056421717,
   unpack 57 1 12000831972917991,
   unpack 55 1 33967039500752068,
   unpack 53 1 1650077570799833,
   unpack 51 1 1822706481209736,
   unpack 48 1 44186303842183,
   unpack 47 1 136242898468654,
   unpack 39 1 14898082597,
   unpack 45 1 33159671266943,
   unpack 41 1 1710498094345,
   unpack 44 1 15328568232723,
   unpack 41 1 158746771744,
   unpack 43 1 7810115686516,
   unpack 81 1 88917186109313771922334,
   unpack 77 1 145003112054479486599351,
   unpack 74 1 3286638564214685497457,
   unpack 70 1 1086987632155576689613,
   unpack 67 1 33577914632428206096,
   unpack 64 1 14171584684887075621,
   unpack 61 1 204142000367442679,
   unpack 59 1 488225007513363455,
   unpack 57 1 18636587644319828,
   unpack 55 1 29173970346173064,
   unpack 52 1 198314097717598,
   unpack 50 1 1086524511064217,
   unpack 48 1 4742971098883,
   unpack 45 1 26974529868085,
   unpack 46 1 12146931397316,
   unpack 43 1 1020425190209,
   unpack 45 1 7620287500646,
   unpack 41 1 2133648431439,
   unpack 43 1 155791330893,
   unpack 38 1 209742348462,
   unpack 42 1 735595421058,
   unpack 81 1 364281647799843541191645,
   unpack 78 1 232865088024109724104210,
   unpack 74 1 2904038257384787519883,
   unpack 70 1 1040512225090682465729,
   unpack 66 1 3521250681541665242,
   unpack 63 1 8407580353820857367,
   unpack 61 1 392980475440921670,
   unpack 59 1 490408728090162653,
   unpack 57 1 27776966628516089,
   unpack 54 1 17821475783945207,
   unpack 52 1 606449838599910,
   unpack 49 1 523202401395706,
   unpack 45 1 7768117498399,
   unpack 47 1 120834956227082,
   unpack 43 1 8543291984399,
   unpack 46 1 54705998346001,
   unpack 41 1 372010488579,
   unpack 45 1 26746323479032,
   unpack 40 1 224501738437,
   unpack 44 1 13432821665819,
   unpack 41 1 19673511630,
   unpack 43 1 7295237688763,
   unpack 85 1 9347707772829156155376669,
   unpack 79 1 458350698026858781588752,
   unpack 75 1 9355759849976617561717,
   unpack 70 1 1104320929768818358183,
   unpack 67 1 30182592957985977816,
   unpack 63 1 8041619212281878311,
   unpack 60 1 42715089967840487,
   unpack 58 1 228713712361215755,
   unpack 56 1 15177131213053449,
   unpack 52 1 4406356606800250,
   unpack 51 1 147750143491842,
   unpack 48 1 219865511619475,
   unpack 48 1 27412642847466,
   unpack 45 1 6027564744749,
   unpack 46 1 11867238013660,
   unpack 43 1 8425700814114,
   unpack 45 1 3828950988546,
   unpack 43 1 7567004813000,
   unpack 44 1 2306521679313,
   unpack 43 1 6612456370956,
   unpack 43 1 1368510558959,
   unpack 41 1 1906417668318,
   unpack 43 1 1267170850931,
   unpack 86 1 14909341583350839905556509,
   unpack 79 1 563664343359102389054007,
   unpack 75 1 6323663618416496766990,
   unpack 71 1 1943212376180187733088,
   unpack 67 1 12102938005220459415,
   unpack 64 1 16538714154521347400,
   unpack 61 1 267676017696758104,
   unpack 59 1 462949229213360360,
   unpack 56 1 9799439539250223,
   unpack 54 1 15737026498375493,
   unpack 50 1 201625386344963,
   unpack 49 1 479976119235845,
   unpack 45 1 33703618624522,
   unpack 45 1 33322087683578,
   unpack 44 1 1372194003072,
   unpack 45 1 30291632452558,
   unpack 44 1 676754373506,
   unpack 45 1 26425319577949,
   unpack 42 1 846436969733,
   unpack 44 1 14344699153199,
   unpack 43 1 562703025711,
   unpack 43 1 7967533812012,
   unpack 43 1 462806041996,
   unpack 42 1 4201142855798,
   unpack 86 1 3704534924197463265167037,
   unpack 80 1 974597861380151353228266,
   unpack 75 1 4325408265675348105198,
   unpack 71 1 2184183323402968328215,
   unpack 68 1 43376814179779046096,
   unpack 65 1 27683105787047747746,
   unpack 61 1 29152659092541257,
   unpack 59 1 435504461035213385,
   unpack 56 1 4497044003432338,
   unpack 54 1 14687854499144700,
   unpack 52 1 1073472453298991,
   unpack 49 1 557335999918692,
   unpack 46 1 14960777275744,
   unpack 47 1 110761000703950,
   unpack 45 1 8468216694512,
   unpack 45 1 35180448891199,
   unpack 45 1 935150551175,
   unpack 45 1 29837114677254,
   unpack 45 1 5407269158643,
   unpack 44 1 15712274595925,
   unpack 44 1 727209244341,
   unpack 44 1 14833307893461,
   unpack 43 1 260021111279,
   unpack 44 1 15627080469701,
   unpack 44 1 3520440744053,
   unpack 87 1 33731673629218435906449380,
   unpack 81 1 1816001409355983684598023,
   unpack 76 1 18276244148438487883754,
   unpack 71 1 2348505621108374278123,
   unpack 68 1 35339813411527822383,
   unpack 65 1 30421018122489272302,
   unpack 62 1 866817477235870274,
   unpack 59 1 445987139329364193,
   unpack 57 1 31395962954352165,
   unpack 55 1 30630559696147143,
   unpack 53 1 1658312752516990,
   unpack 50 1 1112345394004794,
   unpack 50 1 182481231487673,
   unpack 47 1 132449000614472,
   unpack 43 1 2110869342325,
   unpack 46 1 62645243875153,
   unpack 46 1 15274892641666,
   unpack 46 1 56488177000495,
   unpack 46 1 9132865054639,
   unpack 45 1 33836161597500,
   unpack 45 1 3225288430133,
   unpack 45 1 33867526177529,
   unpack 44 1 13656463624104,
   unpack 46 1 59198885796496,
   unpack 44 1 15265204351136,
   unpack 43 1 6982653546934,
   unpack 88 1 68397166435031426925112566,
   unpack 82 1 3844812688009026350166474,
   unpack 77 1 27515751115281944690698,
   unpack 73 1 7337750621223612214183,
   unpack 69 1 61661751173558030038,
   unpack 66 1 60120343798267481060,
   unpack 63 1 1952770005112914968,
   unpack 61 1 1819979742663679787,
   unpack 58 1 26623112260734919,
   unpack 57 1 118150443799781142,
   unpack 55 1 6407189643765194,
   unpack 54 1 13662137213898478,
   unpack 52 1 1087208317517798,
   unpack 50 1 1082373899659541,
   unpack 48 1 68219816513318,
   unpack 45 1 30424838476575,
   unpack 45 1 26511769039104,
   unpack 46 1 55051455158620,
   unpack 47 1 23585418937951,
   unpack 47 1 119955622234042,
   unpack 46 1 7479383529038,
   unpack 45 1 26954937397761,
   unpack 47 1 29953871128935,
   unpack 47 1 125719896491593,
   unpack 48 1 12406133810412,
   unpack 46 1 7754208593365,
   unpack 49 1 551063472885474,
   unpack 89 1 46292916514510805822026008,
   unpack 83 1 8928975595540874370396462,
   unpack 78 1 15289245904227695189878,
   unpack 75 1 30084786088792403885170,
   unpack 71 1 217790832538898576637,
   unpack 68 1 272226208484953468587,
   unpack 65 1 1669842185340929229,
   unpack 63 1 8282849662054001686,
   unpack 61 1 300987536552337887,
   unpack 59 1 514523494387875607,
   unpack 58 1 70212167646252725,
   unpack 56 1 70904249007977899,
   unpack 55 1 3502258373188353,
   unpack 54 1 17337661230576724,
   unpack 54 1 2570126968967758,
   unpack 53 1 8966865487227950,
   unpack 53 1 89057107945458,
   unpack 53 1 8388158084029678,
   unpack 53 1 1289076629459216,
   unpack 53 1 7608161858168492,
   unpack 53 1 1538893698475217,
   unpack 53 1 7225318980978011,
   unpack 53 1 1790299364631746,
   unpack 52 1 3723405654088531,
   unpack 53 1 1629549190202475,
   unpack 53 1 6965262616733431,
   unpack 52 1 227256380821027,
   unpack 52 1 3407033735711344]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 64 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 64 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 64 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 64 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 64 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 64 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 64 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 64 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 64 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 64 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 64 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 64 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 64 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 64 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 64 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 64 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 64 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 64 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 64 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 64 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 64 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 64 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 64 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 64 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 64 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 64 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 64 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 64 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 64 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 64 := by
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
  · exact line28

end FermionOffset.Pt28s64

namespace FermionOffset.Pt28s65

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 128 1 270141183460469231731687303715884105728

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 122 1 192291426085042548853627726254089982,
   unpack 117 1 37316163455471205015495130877086446,
   unpack 111 1 2519423345966222229895136842710712,
   unpack 112 1 572138959666912700118668784189886,
   unpack 106 1 64597354960408565473650250311690,
   unpack 100 1 17246317171137640253229524860,
   unpack 108 1 64549485957431112550954665819734,
   unpack 102 1 4442116077926435876624129255675,
   unpack 96 1 75680175788165323112456474677,
   unpack 94 1 17759565916293351274103347484,
   unpack 106 1 14051686425312654532359441928993,
   unpack 99 1 97911603225663782449550747648,
   unpack 95 1 6667239504099378032313216303,
   unpack 89 1 491012562205327407003876588,
   unpack 86 1 12899940963629018970158258,
   unpack 103 1 2043743865309614826076232530853,
   unpack 92 1 70687217578588598347938705,
   unpack 92 1 885570538425695503506588038,
   unpack 87 1 129843584713725353896926745,
   unpack 82 1 994749407507631157817030,
   unpack 79 1 508525106127349486984592,
   unpack 101 1 495641798877230408368841619963,
   unpack 90 1 239492044884948315154584338,
   unpack 90 1 188244520965791342141733264,
   unpack 81 1 2144447861525536173649345,
   unpack 81 1 239380027153638966094633,
   unpack 76 1 4492286730943189694437,
   unpack 73 1 1417287766258369781585,
   unpack 97 1 18769695230117915598562865234,
   unpack 92 1 4511435694566444864908904094,
   unpack 87 1 28710754892492822285954224,
   unpack 83 1 7900445442163223388520315,
   unpack 76 1 56867483224375651755531,
   unpack 75 1 28416926999623968699158,
   unpack 72 1 4421733139075786138052,
   unpack 71 1 1777183945006193628949,
   unpack 95 1 2472331252318172422344450853,
   unpack 89 1 588764207142410309962149088,
   unpack 85 1 2015708286370299640150629,
   unpack 79 1 585869633823431676200336,
   unpack 76 1 11899643457357993817736,
   unpack 73 1 2152625554689852647624,
   unpack 70 1 193266109015124449200,
   unpack 64 1 16715390469127918239,
   unpack 66 1 7232803131413486921,
   unpack 93 1 2182383609388065386491637065,
   unpack 88 1 250113653372024101645763804,
   unpack 82 1 913268295951557651996969,
   unpack 78 1 277393160084862911310547,
   unpack 73 1 9195149538536980538043,
   unpack 71 1 1834517529031778584326,
   unpack 67 1 116558236643993002757,
   unpack 67 1 110893679720383081477,
   unpack 62 1 1024401249786600410,
   unpack 62 1 4106010211844275136,
   unpack 90 1 115611759212173153291732550,
   unpack 86 1 58574527301742381696859300,
   unpack 80 1 199051798907773157397110,
   unpack 72 1 4423833063984601100217,
   unpack 72 1 1142265149755378358817,
   unpack 69 1 145457145385561514129,
   unpack 67 1 21807558591310337539,
   unpack 62 1 4210395540563044049,
   unpack 63 1 2168488698106822745,
   unpack 59 1 434421614303011802,
   unpack 58 1 7678519129279051,
   unpack 88 1 57297919803121402545364824,
   unpack 83 1 8313208037349733510090419,
   unpack 77 1 6884494959493777371334,
   unpack 73 1 8955318917559683281706,
   unpack 70 1 906163866081619623328,
   unpack 67 1 127573775887496027817,
   unpack 64 1 3946616053109890779,
   unpack 63 1 6953140754956550145,
   unpack 60 1 124800155532609180,
   unpack 59 1 434322659872831567,
   unpack 56 1 17297112820779923,
   unpack 55 1 27934028669804377,
   unpack 85 1 8161521380590708906953492,
   unpack 81 1 1984480716397258148450995,
   unpack 76 1 7545202244590768668077,
   unpack 70 1 913625952405035991741,
   unpack 65 1 8753665678060625701,
   unpack 65 1 28062988324653103609,
   unpack 63 1 1708547754978357847,
   unpack 61 1 1760613943818290527,
   unpack 59 1 82569311412472933,
   unpack 57 1 110997573857110863,
   unpack 55 1 5728374849292666,
   unpack 52 1 3465403240526840,
   unpack 51 1 250929796096391,
   unpack 83 1 1041504800493489780633487,
   unpack 80 1 911319057386091714054143,
   unpack 75 1 5511472826953244530038,
   unpack 68 1 230959813931653371584,
   unpack 66 1 17592544470312653743,
   unpack 63 1 9009121292383228820,
   unpack 61 1 212136074163321956,
   unpack 59 1 572605470743385902,
   unpack 57 1 11833862256597437,
   unpack 56 1 59718931369812791,
   unpack 53 1 1269404818069821,
   unpack 52 1 3524372124449189,
   unpack 48 1 1060676751286,
   unpack 48 1 274658946302494,
   unpack 83 1 2332563088648115408559834,
   unpack 79 1 464392452454268776768515,
   unpack 74 1 4189204085746291677451,
   unpack 66 1 68947779274289204508,
   unpack 65 1 6088324688038545235,
   unpack 63 1 7580215426126361198,
   unpack 60 1 88112307332698234,
   unpack 58 1 232879628713418928,
   unpack 57 1 28219866185021300,
   unpack 54 1 17381513426850916,
   unpack 53 1 1802397566609187,
   unpack 50 1 869787556280051,
   unpack 49 1 55948014841289,
   unpack 42 1 782902331736,
   unpack 47 1 33021042227984,
   unpack 81 1 254907676154128356254875,
   unpack 77 1 147951740829526639824553,
   unpack 73 1 2064046607451861163025,
   unpack 64 1 18268640095211874509,
   unpack 65 1 5443421209426947998,
   unpack 62 1 3988039584566251385,
   unpack 59 1 90878859500703405,
   unpack 58 1 221008103462563016,
   unpack 56 1 17839253206668475,
   unpack 54 1 15529733399654670,
   unpack 51 1 190599626303526,
   unpack 50 1 960519675344550,
   unpack 46 1 15266170806076,
   unpack 47 1 109759002319202,
   unpack 41 1 399440398043,
   unpack 44 1 16192440245722,
   unpack 81 1 259354507687918473806864,
   unpack 76 1 60608056443899915157034,
   unpack 72 1 900649478894870748836,
   unpack 68 1 240315448204417805766,
   unpack 65 1 9083693548589946311,
   unpack 61 1 1899477869279564240,
   unpack 59 1 64912915479228087,
   unpack 57 1 113861115385619062,
   unpack 55 1 2620498553286007,
   unpack 53 1 7853915026200580,
   unpack 51 1 425282387265795,
   unpack 49 1 434771802971033,
   unpack 47 1 28041066592786,
   unpack 44 1 14445365913293,
   unpack 44 1 1055036798716,
   unpack 39 1 544922513726,
   unpack 42 1 771651508586,
   unpack 81 1 265845759745270391863308,
   unpack 75 1 36510616970799089754666,
   unpack 70 1 264858592862486661891,
   unpack 68 1 263236313898996368691,
   unpack 64 1 4236671314506087254,
   unpack 61 1 2214323598182434985,
   unpack 58 1 28587087144828790,
   unpack 57 1 110000385963440508,
   unpack 55 1 8635485950567689,
   unpack 53 1 7046278574397828,
   unpack 50 1 99960349316594,
   unpack 48 1 227533955321472,
   unpack 45 1 4168545648771,
   unpack 44 1 15158988563239,
   unpack 40 1 10082565525,
   unpack 42 1 3884473879542,
   unpack 38 1 36401537947,
   unpack 41 1 1953386779342,
   unpack 81 1 525562124542281536291238,
   unpack 75 1 37412009264136342181373,
   unpack 70 1 152112444363209124835,
   unpack 67 1 126408542014967750075,
   unpack 64 1 3570036865986351569,
   unpack 60 1 1002647366948352434,
   unpack 58 1 8509362720449605,
   unpack 56 1 57748287106575162,
   unpack 54 1 767923704586437,
   unpack 52 1 3682717442247580,
   unpack 50 1 153515354951036,
   unpack 47 1 109650199649993,
   unpack 46 1 12403891189972,
   unpack 41 1 1681010172773,
   unpack 43 1 1601385682832,
   unpack 39 1 91004766316,
   unpack 41 1 449588202804,
   unpack 39 1 108832034936,
   unpack 40 1 186346109359,
   unpack 79 1 41668584851760139494894,
   unpack 75 1 32823376263557469695570,
   unpack 70 1 58232796345918499241,
   unpack 66 1 65938927240625627919,
   unpack 63 1 774686995693605541,
   unpack 60 1 965690552932614285,
   unpack 58 1 71043665244659767,
   unpack 56 1 57484939300161189,
   unpack 53 1 41291599500048,
   unpack 52 1 3672935774073641,
   unpack 49 1 100205380403785,
   unpack 47 1 133642981797054,
   unpack 42 1 756603220467,
   unpack 44 1 14898603014668,
   unpack 39 1 52018063826,
   unpack 42 1 3452701795544,
   unpack 36 1 2503799511,
   unpack 41 1 1893875855681,
   unpack 39 1 485210313657,
   unpack 40 1 948884267856,
   unpack 78 1 65927979840909575901720,
   unpack 74 1 15997474947206833209956,
   unpack 70 1 104206210410513816908,
   unpack 66 1 65677537947039257711,
   unpack 62 1 99765865092989990,
   unpack 60 1 904333834153295099,
   unpack 57 1 5696807169433031,
   unpack 55 1 34397268979707488,
   unpack 53 1 619127119807482,
   unpack 51 1 2094561571453890,
   unpack 49 1 107749480597277,
   unpack 46 1 62767323187668,
   unpack 44 1 329234859829,
   unpack 41 1 1826756670732,
   unpack 42 1 394066449457,
   unpack 37 1 26250023906,
   unpack 41 1 414599561548,
   unpack 38 1 16593335877,
   unpack 40 1 213521425919,
   unpack 36 1 62889101278,
   unpack 40 1 267142161209,
   unpack 77 1 30858565659311444405444,
   unpack 73 1 8511434429603660524806,
   unpack 70 1 257752993308046337488,
   unpack 66 1 61891550021527024282,
   unpack 62 1 376612640290117799,
   unpack 60 1 866387408788725257,
   unpack 57 1 16218788298876595,
   unpack 55 1 29676980406118148,
   unpack 53 1 1283792135376974,
   unpack 51 1 1781981658889745,
   unpack 48 1 29629386619962,
   unpack 45 1 34958812424639,
   unpack 43 1 1960529542930,
   unpack 42 1 3734262484425,
   unpack 41 1 343738090169,
   unpack 41 1 2049088930473,
   unpack 39 1 133249318631,
   unpack 41 1 1696137858099,
   unpack 37 1 129517507193,
   unpack 40 1 908087575515,
   unpack 36 1 15639428887,
   unpack 39 1 531463234027,
   unpack 78 1 58326460811555891062739,
   unpack 74 1 15371644375016945392704,
   unpack 70 1 252393127878626179742,
   unpack 66 1 57173966553076969341,
   unpack 62 1 230344483984733393,
   unpack 59 1 520631438321969223,
   unpack 57 1 35937977940312770,
   unpack 54 1 17678828120049666,
   unpack 52 1 176176215857698,
   unpack 50 1 953235144695377,
   unpack 47 1 13564646998513,
   unpack 44 1 14365967482624,
   unpack 43 1 1763191647451,
   unpack 42 1 3462876562354,
   unpack 42 1 36346314938,
   unpack 41 1 2198213181073,
   unpack 41 1 58651226312,
   unpack 40 1 1089211483615,
   unpack 40 1 4916301310,
   unpack 40 1 850362820902,
   unpack 40 1 221521544573,
   unpack 38 1 271849449949,
   unpack 39 1 41286801554,
   unpack 80 1 301567499653437365470561,
   unpack 75 1 29049604506032666369028,
   unpack 70 1 180065972262500756005,
   unpack 66 1 69908323312935087534,
   unpack 62 1 704275998777967009,
   unpack 59 1 534205358186522448,
   unpack 57 1 29024485631558560,
   unpack 54 1 15309940951339062,
   unpack 50 1 58074950800513,
   unpack 50 1 922145631600037,
   unpack 47 1 1871304785943,
   unpack 44 1 2582301868949,
   unpack 43 1 2053781475322,
   unpack 43 1 7285408257092,
   unpack 41 1 298124163282,
   unpack 42 1 3357099048723,
   unpack 41 1 120867214981,
   unpack 41 1 1676024005169,
   unpack 41 1 494487360196,
   unpack 40 1 1091240909048,
   unpack 40 1 143808830707,
   unpack 40 1 1082139566286,
   unpack 40 1 195221919726,
   unpack 40 1 1093901779788,
   unpack 81 1 160449611147124823437455,
   unpack 75 1 35786314968488003689603,
   unpack 70 1 97190194833184905613,
   unpack 67 1 131205066413707243952,
   unpack 63 1 2277338260504911681,
   unpack 60 1 974529455048956187,
   unpack 56 1 396771908492226,
   unpack 53 1 8400934359141467,
   unpack 52 1 867775232581302,
   unpack 50 1 844947130086878,
   unpack 48 1 67672469684468,
   unpack 45 1 27601466472904,
   unpack 44 1 2439044171367,
   unpack 38 1 252344744322,
   unpack 41 1 131504609562,
   unpack 41 1 1847537261130,
   unpack 40 1 848719730,
   unpack 39 1 532027263543,
   unpack 41 1 543210854549,
   unpack 39 1 533353048994,
   unpack 40 1 250639611287,
   unpack 39 1 424432364834,
   unpack 40 1 273838945691,
   unpack 37 1 27825962549,
   unpack 41 1 517944510848,
   unpack 83 1 1519857430757949925487048,
   unpack 77 1 113776165435339251651317,
   unpack 72 1 1026749720224391661640,
   unpack 68 1 229106362436800279074,
   unpack 64 1 1514017156331562716,
   unpack 60 1 871917554889785289,
   unpack 58 1 62388262340424742,
   unpack 55 1 28864139933422801,
   unpack 53 1 1747889785763850,
   unpack 51 1 1742620050718945,
   unpack 49 1 110306917179036,
   unpack 48 1 221363658982382,
   unpack 44 1 2230421168026,
   unpack 43 1 7957660348959,
   unpack 42 1 1008430564126,
   unpack 39 1 135676153411,
   unpack 37 1 31934812772,
   unpack 41 1 1802806237278,
   unpack 35 1 26717363561,
   unpack 40 1 1065001177107,
   unpack 39 1 90999854196,
   unpack 39 1 477143991918,
   unpack 39 1 492235650459,
   unpack 39 1 64721557444,
   unpack 34 1 14976503224,
   unpack 40 1 947306509835,
   unpack 84 1 1333613056028525074545510,
   unpack 78 1 254309617194034545624378,
   unpack 74 1 4438622596615008695374,
   unpack 69 1 551837636905554522151,
   unpack 66 1 10114376407150295712,
   unpack 62 1 4383707434090332842,
   unpack 59 1 91549791600766183,
   unpack 57 1 129779927317437997,
   unpack 55 1 7415766279372604,
   unpack 53 1 8128193296308435,
   unpack 51 1 96733896374459,
   unpack 50 1 1028302347768176,
   unpack 48 1 7295903199676,
   unpack 47 1 114363874744983,
   unpack 45 1 8247731131729,
   unpack 43 1 1220414501619,
   unpack 43 1 8180638924980,
   unpack 40 1 1093665716603,
   unpack 43 1 474631502620,
   unpack 42 1 3652225052063,
   unpack 40 1 210256325709,
   unpack 40 1 1078896918495,
   unpack 43 1 1859738260461,
   unpack 43 1 7980621581991,
   unpack 43 1 1591156154573,
   unpack 43 1 918581102620,
   unpack 45 1 31846922524884,
   unpack 85 1 639551658529725643960756,
   unpack 79 1 570714836756362827091663,
   unpack 75 1 2953010541249052885189,
   unpack 71 1 2353610713180631428847,
   unpack 68 1 62973976843917952230,
   unpack 65 1 32170458124464879560,
   unpack 62 1 706131881391408790,
   unpack 60 1 889402767434708927,
   unpack 58 1 64863219196624878,
   unpack 56 1 60831094621666607,
   unpack 54 1 836040775570255,
   unpack 53 1 8585976810956655,
   unpack 53 1 2160881690314326,
   unpack 52 1 3632076195385790,
   unpack 51 1 294793562630240,
   unpack 50 1 1109252749783441,
   unpack 50 1 184472117678360,
   unpack 50 1 857571115089788,
   unpack 49 1 35759131586884,
   unpack 49 1 495243498114958,
   unpack 49 1 98533621750160,
   unpack 49 1 453642015422537,
   unpack 49 1 128098988269134,
   unpack 48 1 256035132594879,
   unpack 48 1 56917185512824,
   unpack 47 1 138845207104989,
   unpack 48 1 45804267001804,
   unpack 47 1 121400815443339]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 65 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 65 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 65 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 65 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 65 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 65 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 65 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 65 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 65 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 65 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 65 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 65 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 65 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 65 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 65 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 65 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 65 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 65 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 65 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 65 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 65 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 65 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 65 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 65 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 65 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 65 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 65 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 65 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 65 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 65 := by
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
  · exact line28

end FermionOffset.Pt28s65

namespace FermionOffset.Pt28s66

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 128 1 270141183460469231731687303715884105728

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 122 1 181214458635025606200848015088629261,
   unpack 116 1 7398779088005522734367480866387314,
   unpack 111 1 2334827756991516219113337763303667,
   unpack 113 1 2045029650479955860513645674502387,
   unpack 106 1 63447386991195213671929755998861,
   unpack 101 1 204214424580752504075021879748,
   unpack 108 1 17739857834051751850489820987902,
   unpack 103 1 8154076966211507014943198939231,
   unpack 97 1 130544707108959877199569499315,
   unpack 94 1 19363731463134530143489343865,
   unpack 106 1 10310579614938636233339926454585,
   unpack 99 1 39046411965941721497682049564,
   unpack 95 1 6951986955149780898775613335,
   unpack 89 1 515729663218376412691092893,
   unpack 86 1 665014784460215314343838,
   unpack 102 1 1050195794943236360618337313868,
   unpack 95 1 38022087143974390309844989150,
   unpack 91 1 197717855217934774015441199,
   unpack 87 1 146885952251520164420329870,
   unpack 83 1 1772448909598806680459429,
   unpack 79 1 536799400204494135106768,
   unpack 100 1 86837757956990916283959883820,
   unpack 92 1 4483084691013182429058845926,
   unpack 89 1 8155099598917901828532459,
   unpack 83 1 7481810329660100072827513,
   unpack 82 1 1188948199248870613814666,
   unpack 76 1 8477553272793686859491,
   unpack 73 1 2298923070703404345462,
   unpack 97 1 37546737891739881853769912662,
   unpack 92 1 4236890263910947449415946404,
   unpack 87 1 28357171008786543640042078,
   unpack 83 1 7540937076794355996572394,
   unpack 77 1 15327961111997519038106,
   unpack 74 1 16392489218442412554346,
   unpack 72 1 4113797543854611414830,
   unpack 70 1 1160516375605955769276,
   unpack 95 1 7179722440246191432724465632,
   unpack 89 1 485129266265286296266009985,
   unpack 85 1 6149343847221815454016562,
   unpack 80 1 1023328058907542836872694,
   unpack 76 1 3997418776548371689014,
   unpack 72 1 210178164741216322808,
   unpack 69 1 17419817484448024304,
   unpack 67 1 112613035638931565777,
   unpack 66 1 13517717237229401624,
   unpack 93 1 2353080151208556200380373634,
   unpack 88 1 232806933052232025435922939,
   unpack 81 1 97268496853012674650085,
   unpack 79 1 456715073358438659011587,
   unpack 74 1 14541650803053700829361,
   unpack 71 1 1803749303312109002897,
   unpack 66 1 64190218956049504179,
   unpack 66 1 67770409627966634200,
   unpack 62 1 421159463535246409,
   unpack 62 1 3538595843386325074,
   unpack 91 1 156396462477439824298991859,
   unpack 85 1 30007330969461556042855192,
   unpack 80 1 239707148578981406025018,
   unpack 73 1 183055422231632812883,
   unpack 72 1 73554849263144920823,
   unpack 69 1 47986144709560896562,
   unpack 67 1 21501669936559861310,
   unpack 61 1 2188659072198866596,
   unpack 62 1 217401028757059133,
   unpack 56 1 67366183060989566,
   unpack 58 1 36371348229485566,
   unpack 89 1 108283645948430636440962890,
   unpack 83 1 9605765242942411293610794,
   unpack 76 1 72983203225799341007010,
   unpack 74 1 18643472913572221230816,
   unpack 71 1 1827436377749054540620,
   unpack 68 1 225715490429055537650,
   unpack 61 1 1830983630537076697,
   unpack 63 1 6950453762614090592,
   unpack 59 1 70354445706391723,
   unpack 58 1 258205418733129760,
   unpack 54 1 3219714861364129,
   unpack 54 1 16726030758375440,
   unpack 86 1 2153823789624035073704937,
   unpack 82 1 4117549324366719906320050,
   unpack 71 1 207779038127600177,
   unpack 71 1 88412055316038800996,
   unpack 69 1 109895870604257809198,
   unpack 65 1 8637853923664165321,
   unpack 63 1 865654619776248422,
   unpack 55 1 35169343593990035,
   unpack 59 1 74440900696648547,
   unpack 53 1 2202620764416482,
   unpack 55 1 5476043185152119,
   unpack 50 1 10361876679687,
   unpack 51 1 182979635359245,
   unpack 84 1 1370099919334668512143111,
   unpack 79 1 502774171207223903240163,
   unpack 70 1 105362262968617224737,
   unpack 71 1 1793407817313468805423,
   unpack 65 1 31679829592428314586,
   unpack 64 1 14811452894236438577,
   unpack 60 1 254908067281216537,
   unpack 59 1 453265781652728196,
   unpack 56 1 413259277690883,
   unpack 55 1 31361938909376541,
   unpack 52 1 42075465779300,
   unpack 51 1 1807124082422274,
   unpack 48 1 20505012811941,
   unpack 48 1 212159432990122,
   unpack 85 1 7350943243355053084337579,
   unpack 77 1 8409771632661420996663,
   unpack 73 1 29850265526991927936,
   unpack 68 1 248731892370198063132,
   unpack 66 1 13251116343134489893,
   unpack 62 1 4095556371473674101,
   unpack 59 1 14971261441750075,
   unpack 57 1 132256659147241526,
   unpack 56 1 8901505633643410,
   unpack 54 1 15426463624279652,
   unpack 52 1 700567707455502,
   unpack 50 1 844812811313758,
   unpack 48 1 34460064613533,
   unpack 45 1 33292211749228,
   unpack 45 1 5375902484994,
   unpack 78 1 42599833273242452561287,
   unpack 75 1 28988036311975496307401,
   unpack 71 1 356710478681435325822,
   unpack 68 1 238443729322690672060,
   unpack 65 1 5380082875703626122,
   unpack 62 1 3745353417804956969,
   unpack 59 1 111600832088071687,
   unpack 57 1 120749171215556613,
   unpack 55 1 2207211208765359,
   unpack 54 1 13529067815727836,
   unpack 51 1 187996724600140,
   unpack 49 1 493901217829215,
   unpack 47 1 29436606610078,
   unpack 45 1 28911418551818,
   unpack 43 1 1874333429579,
   unpack 42 1 3485734638847,
   unpack 83 1 2216535988661703006204874,
   unpack 76 1 58122341938983376006842,
   unpack 71 1 374607806885231738301,
   unpack 68 1 234560044303615515789,
   unpack 65 1 3689317062596979903,
   unpack 60 1 1041482246493426167,
   unpack 59 1 75890618977486791,
   unpack 56 1 62418407859772979,
   unpack 55 1 3119496198078669,
   unpack 52 1 4500830523276709,
   unpack 51 1 472344365611410,
   unpack 48 1 239348259841264,
   unpack 47 1 31882235355339,
   unpack 42 1 3647923047994,
   unpack 43 1 1566529924641,
   unpack 41 1 396232326531,
   unpack 39 1 71938944655,
   unpack 82 1 1059809576500580235786169,
   unpack 75 1 36134975410641709919907,
   unpack 68 1 71387173126399082203,
   unpack 68 1 258713804915417120872,
   unpack 63 1 686340395001324470,
   unpack 61 1 2279508391886877007,
   unpack 58 1 58545068710234254,
   unpack 56 1 70102003068172021,
   unpack 54 1 1997446096303174,
   unpack 52 1 4475165920006395,
   unpack 50 1 201594834157379,
   unpack 48 1 218918974573196,
   unpack 44 1 29482790011,
   unpack 44 1 13457558653412,
   unpack 39 1 514023977475,
   unpack 42 1 3534762067605,
   unpack 38 1 232792944800,
   unpack 40 1 985349853796,
   unpack 81 1 573469328725939805937916,
   unpack 75 1 30296225607827095791283,
   unpack 69 1 20108169855310218624,
   unpack 67 1 111292921680872049971,
   unpack 64 1 3610174242177258590,
   unpack 60 1 945671411457534332,
   unpack 58 1 3239210220727042,
   unpack 56 1 55266939316974070,
   unpack 54 1 2228354568668206,
   unpack 52 1 3555777158291525,
   unpack 50 1 249965341110744,
   unpack 47 1 110307850710275,
   unpack 45 1 5989859521899,
   unpack 39 1 490413119752,
   unpack 42 1 617984030568,
   unpack 38 1 45267893382,
   unpack 39 1 14150247553,
   unpack 38 1 219883236506,
   unpack 39 1 99120455620,
   unpack 78 1 47742288607307876883383,
   unpack 74 1 15364350471616821531823,
   unpack 70 1 206533018789976354858,
   unpack 66 1 72413779883717178372,
   unpack 63 1 703342740272931314,
   unpack 60 1 982164359296087087,
   unpack 58 1 64404877279372916,
   unpack 56 1 55818270559524041,
   unpack 54 1 4398447543298451,
   unpack 52 1 3427263175171801,
   unpack 49 1 93793868101367,
   unpack 47 1 107940202738176,
   unpack 44 1 1637608172852,
   unpack 43 1 6632779286234,
   unpack 38 1 55459633846,
   unpack 41 1 1763695246872,
   unpack 37 1 117549030507,
   unpack 40 1 907866606109,
   unpack 37 1 120675844520,
   unpack 38 1 255057792973,
   unpack 77 1 19399700825333498581759,
   unpack 73 1 8331014542206526847052,
   unpack 70 1 246980979500220950100,
   unpack 66 1 67301969634933253336,
   unpack 63 1 2097382765831385504,
   unpack 60 1 897316707995821995,
   unpack 57 1 9223299825261026,
   unpack 55 1 33452845318163984,
   unpack 53 1 713988209924042,
   unpack 51 1 1958545556626640,
   unpack 49 1 130761944089429,
   unpack 46 1 57874679159824,
   unpack 44 1 4298318174135,
   unpack 40 1 1062294360195,
   unpack 42 1 724953758487,
   unpack 37 1 117359326049,
   unpack 40 1 184799870051,
   unpack 38 1 272249870652,
   unpack 39 1 69541692943,
   unpack 34 1 4023349931,
   unpack 38 1 21953781191,
   unpack 79 1 128623189114550997954843,
   unpack 74 1 15961800688949643809422,
   unpack 69 1 49369826403083103510,
   unpack 65 1 35098538317807076746,
   unpack 62 1 906285098397807404,
   unpack 60 1 925751606897549932,
   unpack 57 1 12503628988314504,
   unpack 55 1 28350384928203780,
   unpack 53 1 2111143429564807,
   unpack 51 1 1755978198468166,
   unpack 48 1 65234913970926,
   unpack 45 1 30729133636208,
   unpack 42 1 813552641737,
   unpack 43 1 6668316168797,
   unpack 40 1 980277124571,
   unpack 42 1 3897226405924,
   unpack 38 1 25163108978,
   unpack 41 1 1687337354255,
   unpack 38 1 48656536682,
   unpack 39 1 461399761782,
   unpack 38 1 34747931038,
   unpack 39 1 465578431615,
   unpack 81 1 36177431576160280947675,
   unpack 75 1 29962064320435195601908,
   unpack 70 1 152298469168989385412,
   unpack 66 1 64037709221453171702,
   unpack 64 1 4509888308978883638,
   unpack 58 1 270336591882663133,
   unpack 57 1 23641236289920127,
   unpack 54 1 15469151259685475,
   unpack 52 1 350806207124855,
   unpack 50 1 928973298898301,
   unpack 47 1 27471961572461,
   unpack 43 1 1751778771901,
   unpack 44 1 3434535638513,
   unpack 42 1 376879492384,
   unpack 43 1 1631769777444,
   unpack 40 1 916425317681,
   unpack 41 1 202797933035,
   unpack 40 1 866016856840,
   unpack 40 1 103479815653,
   unpack 39 1 448264712877,
   unpack 39 1 22067752335,
   unpack 38 1 257561397662,
   unpack 39 1 129814239437,
   unpack 81 1 460933794457520089049674,
   unpack 75 1 33817873735573149532995,
   unpack 70 1 28604738649967797437,
   unpack 67 1 116360916194692233061,
   unpack 61 1 169427751259862052,
   unpack 60 1 968704269983721723,
   unpack 57 1 16441378006259333,
   unpack 54 1 17042913124973575,
   unpack 51 1 545877823317784,
   unpack 50 1 895630808042614,
   unpack 47 1 1942744599575,
   unpack 43 1 549263396637,
   unpack 38 1 62441804584,
   unpack 43 1 6895728698236,
   unpack 40 1 225451759293,
   unpack 42 1 3625287118393,
   unpack 41 1 466330978981,
   unpack 40 1 1020129403675,
   unpack 41 1 449229254509,
   unpack 40 1 1003549647757,
   unpack 40 1 223568958530,
   unpack 40 1 1017279268656,
   unpack 40 1 236911083268,
   unpack 40 1 1014847853824,
   unpack 81 1 208200224883130616459859,
   unpack 76 1 58051604741617501889430,
   unpack 70 1 131827690258842964917,
   unpack 67 1 134112726023016826338,
   unpack 63 1 1901308944463192258,
   unpack 60 1 1122895553588351483,
   unpack 57 1 28581447265808686,
   unpack 54 1 16189674159573165,
   unpack 52 1 318616945901390,
   unpack 50 1 942176980234166,
   unpack 48 1 70307217651993,
   unpack 46 1 56664912278469,
   unpack 42 1 3324487298730,
   unpack 43 1 7245084824336,
   unpack 41 1 456764037629,
   unpack 42 1 3341126688267,
   unpack 41 1 235837067734,
   unpack 41 1 1754238138125,
   unpack 41 1 432985653938,
   unpack 40 1 978477696254,
   unpack 40 1 62353410945,
   unpack 39 1 482808729514,
   unpack 40 1 199704856128,
   unpack 38 1 242694149172,
   unpack 41 1 520698900107,
   unpack 83 1 918917258480664790545125,
   unpack 77 1 119004058636917878923088,
   unpack 70 1 251467224544155161196,
   unpack 68 1 231794437620259220698,
   unpack 64 1 933263342262747263,
   unpack 60 1 956468462646030936,
   unpack 58 1 49138910064537195,
   unpack 55 1 31810299938002966,
   unpack 53 1 916936528897096,
   unpack 51 1 1978513551693912,
   unpack 48 1 12398205670667,
   unpack 48 1 216795770110291,
   unpack 45 1 3503401595214,
   unpack 41 1 1919849704454,
   unpack 42 1 481746457100,
   unpack 40 1 265984212097,
   unpack 39 1 471628806690,
   unpack 40 1 993787317836,
   unpack 40 1 174024206616,
   unpack 40 1 905459575802,
   unpack 40 1 262426482273,
   unpack 38 1 243254557690,
   unpack 38 1 50535195005,
   unpack 39 1 486110911188,
   unpack 40 1 272534105894,
   unpack 40 1 267416168340,
   unpack 83 1 480590257708017946399843,
   unpack 78 1 272737869022916364036689,
   unpack 72 1 971161738419172968007,
   unpack 69 1 456554408831575416357,
   unpack 65 1 2906361215591640799,
   unpack 62 1 3477980115159609742,
   unpack 59 1 35798340242117327,
   unpack 57 1 124100535834447751,
   unpack 55 1 5233749034339861,
   unpack 53 1 7702638665194357,
   unpack 51 1 203899203794169,
   unpack 50 1 912462093416085,
   unpack 48 1 32310482467094,
   unpack 46 1 69067540556691,
   unpack 45 1 8370831106019,
   unpack 43 1 7535824587000,
   unpack 41 1 83017217125,
   unpack 43 1 8400353173196,
   unpack 44 1 3608964586897,
   unpack 44 1 13828924404948,
   unpack 43 1 240739286253,
   unpack 43 1 8017604452628,
   unpack 44 1 3643605571901,
   unpack 44 1 14539243746071,
   unpack 44 1 2243409434010,
   unpack 40 1 925123409527,
   unpack 44 1 17144794812755,
   unpack 86 1 15854015441028631983882568,
   unpack 80 1 926852089597602821494059,
   unpack 74 1 1710746168165486817022,
   unpack 71 1 1963525629513068907553,
   unpack 67 1 5328022704723348380,
   unpack 65 1 28940824037662684792,
   unpack 62 1 909632666824196501,
   unpack 60 1 882006392588364665,
   unpack 58 1 69141241491400317,
   unpack 56 1 56127690470495037,
   unpack 54 1 2771015923943495,
   unpack 53 1 7089255503449728,
   unpack 52 1 1095440332027279,
   unpack 51 1 1702535894531181,
   unpack 50 1 202068070269273,
   unpack 50 1 853475263872956,
   unpack 49 1 38520631424539,
   unpack 49 1 484564301541901,
   unpack 49 1 110163783892919,
   unpack 49 1 436217681032537,
   unpack 49 1 137944963979996,
   unpack 48 1 272468733710089,
   unpack 48 1 30717943775278,
   unpack 48 1 228047202997565,
   unpack 48 1 56176344164523,
   unpack 48 1 236823710542901,
   unpack 48 1 12411367998576,
   unpack 49 1 446577998307499]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 66 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 66 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 66 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 66 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 66 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 66 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 66 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 66 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 66 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 66 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 66 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 66 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 66 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 66 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 66 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 66 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 66 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 66 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 66 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 66 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 66 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 66 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 66 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 66 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 66 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 66 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 66 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 66 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 66 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 66 := by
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
  · exact line28

end FermionOffset.Pt28s66

namespace FermionOffset.Pt28s67

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 131 1 2361129467683753853853498429727072845824

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 126 1 17260584730449200891238293241163073402,
   unpack 120 1 237691617666700064042671834591631015,
   unpack 115 1 32843984012802936531676642393249428,
   unpack 115 1 2012710108635081584821577796129178,
   unpack 108 1 314023930895048393465671342862850,
   unpack 104 1 2087431754386980290328787959682,
   unpack 111 1 214629738544013317722917199933736,
   unpack 106 1 70471105543128668765249669657518,
   unpack 97 1 148408774213306650257126386531,
   unpack 97 1 128935524789950521558855055140,
   unpack 109 1 71246320337299693420903808253179,
   unpack 102 1 308842453152622745360382129395,
   unpack 98 1 47146343034852435976266556214,
   unpack 92 1 3759674593190180923398207477,
   unpack 89 1 68193531893160289343113745,
   unpack 106 1 13991719186711743164902725147961,
   unpack 98 1 25381607598496882271964852524,
   unpack 95 1 6155950681664556032343309648,
   unpack 89 1 589307726406576285669285085,
   unpack 86 1 14110025416885402558894511,
   unpack 81 1 2379949454751112458807249,
   unpack 104 1 2696763330000932728290000705583,
   unpack 96 1 66847501510187512506077681484,
   unpack 93 1 1116352750783073720231560643,
   unpack 86 1 13561811092959044451344478,
   unpack 85 1 7216193557116927705863032,
   unpack 79 1 86273613215561135212574,
   unpack 76 1 12559547854303266634858,
   unpack 101 1 623493281160773098258912781802,
   unpack 96 1 59747135522349623809202079083,
   unpack 90 1 192635992212976619898883151,
   unpack 86 1 61308345348596629979736438,
   unpack 81 1 363001924193455062532952,
   unpack 78 1 243143113963229072114554,
   unpack 76 1 65234963756917475092895,
   unpack 74 1 17698137799361484690209,
   unpack 99 1 140176212372433471530205051297,
   unpack 92 1 4615063990866582158798932251,
   unpack 88 1 20060088915239940308485735,
   unpack 83 1 7849316531768681633568300,
   unpack 80 1 241218385521626253998546,
   unpack 76 1 13908036667059985597955,
   unpack 73 1 1395099626357547434442,
   unpack 70 1 1126518338316726043580,
   unpack 70 1 249143815092807217658,
   unpack 96 1 18699598161645529783894464226,
   unpack 91 1 2001582066515612642558393260,
   unpack 85 1 5075932774360536989707833,
   unpack 81 1 2277179034626646431077720,
   unpack 74 1 18552417094871296439693,
   unpack 73 1 9055748619220386027237,
   unpack 70 1 934395026533062021195,
   unpack 70 1 957007685286910141389,
   unpack 66 1 14518533286204485936,
   unpack 65 1 33951849253627806707,
   unpack 92 1 64517620985930086667257827,
   unpack 88 1 284802997038834018278005380,
   unpack 83 1 1725685643831533309253731,
   unpack 78 1 247403452822729311494332,
   unpack 75 1 7630650206675897659807,
   unpack 71 1 221220732402508642631,
   unpack 70 1 248846441581958640523,
   unpack 67 1 128733644170941407945,
   unpack 66 1 16512162634459140955,
   unpack 62 1 3799870983598959207,
   unpack 61 1 150570776850080274,
   unpack 91 1 481301293553450562317087113,
   unpack 86 1 67592907054611450565490558,
   unpack 81 1 587804824991175852375855,
   unpack 76 1 70433986542706701539271,
   unpack 72 1 3791095900016845971260,
   unpack 70 1 1006298316413372105686,
   unpack 67 1 24822851768519993793,
   unpack 66 1 59472247370244118466,
   unpack 63 1 894313861525399265,
   unpack 61 1 2193561514775080016,
   unpack 57 1 7477239442388509,
   unpack 57 1 130841061886033924,
   unpack 89 1 83295064585467171216620738,
   unpack 85 1 32066628405768629130464022,
   unpack 79 1 92491432027294311383413,
   unpack 74 1 228935470746804657101,
   unpack 71 1 125444126590948124724,
   unpack 68 1 231198261184098113264,
   unpack 65 1 8057939588989325331,
   unpack 63 1 8283021054964608345,
   unpack 62 1 524900209553686932,
   unpack 57 1 35506544322405636,
   unpack 58 1 22502944509142658,
   unpack 55 1 6957911897038477,
   unpack 54 1 1192802791147494,
   unpack 87 1 31232053882012902931412463,
   unpack 83 1 8134740118120056095125406,
   unpack 78 1 51239312942663546044464,
   unpack 70 1 110034227730434225909,
   unpack 71 1 557656280320001164425,
   unpack 66 1 59905123838968734676,
   unpack 61 1 422449140237776501,
   unpack 62 1 4595983580532852756,
   unpack 57 1 17981965283110817,
   unpack 59 1 455940355643768957,
   unpack 54 1 2705860543054753,
   unpack 54 1 16164597064303120,
   unpack 51 1 535888411447073,
   unpack 51 1 1855595931160563,
   unpack 87 1 31508915040993107918651160,
   unpack 80 1 959470167634448594941585,
   unpack 77 1 31438223752052952731527,
   unpack 72 1 3778623537624167780342,
   unpack 69 1 67279331586030094847,
   unpack 65 1 36556279990100315558,
   unpack 61 1 135734589152696581,
   unpack 60 1 1090171574665877021,
   unpack 59 1 19631142067656956,
   unpack 57 1 121365289745281309,
   unpack 55 1 3641436698284368,
   unpack 52 1 4278562862637954,
   unpack 51 1 62376883143101,
   unpack 45 1 32083797318321,
   unpack 49 1 126147929213257,
   unpack 83 1 1629228338613929256249589,
   unpack 79 1 523637440883767536792432,
   unpack 74 1 1985746405593675450486,
   unpack 70 1 1031080757288315308646,
   unpack 68 1 9491020118529965782,
   unpack 65 1 28846101468887652552,
   unpack 61 1 437409101499270982,
   unpack 60 1 1065852764016473827,
   unpack 58 1 9775384618972652,
   unpack 57 1 114530807170408910,
   unpack 54 1 1698769871857248,
   unpack 53 1 6804725046652381,
   unpack 49 1 45861954705953,
   unpack 48 1 256224787653802,
   unpack 46 1 12883815739081,
   unpack 44 1 14651843562424,
   unpack 84 1 2462738028280227332166326,
   unpack 79 1 485120914587262869799368,
   unpack 74 1 3375245443695299325806,
   unpack 70 1 1111107496728788154907,
   unpack 68 1 62051099273278712839,
   unpack 63 1 8608237145261239208,
   unpack 62 1 940777335794330914,
   unpack 59 1 567884200685809464,
   unpack 58 1 23631939858840656,
   unpack 56 1 58027567962707278,
   unpack 54 1 3375058836360654,
   unpack 51 1 2059470622972239,
   unpack 50 1 257246494060069,
   unpack 46 1 63826212417175,
   unpack 47 1 33023281413451,
   unpack 43 1 1341217773986,
   unpack 42 1 3882226693324,
   unpack 83 1 1845943348910100537347312,
   unpack 78 1 273992355461515637150215,
   unpack 74 1 3535322755770391227049,
   unpack 70 1 1171794749929612016102,
   unpack 66 1 655085288600589720,
   unpack 64 1 15058449746256642854,
   unpack 61 1 327967597150727817,
   unpack 59 1 558188208615352553,
   unpack 57 1 963550871418660,
   unpack 56 1 54615507370671970,
   unpack 53 1 1127655893112245,
   unpack 51 1 1893422598082988,
   unpack 48 1 63006473204180,
   unpack 47 1 114711772691261,
   unpack 41 1 442786110405,
   unpack 45 1 31756953606557,
   unpack 43 1 6899258991092,
   unpack 43 1 7203006248450,
   unpack 82 1 287172559731740913049541,
   unpack 78 1 245457631544637227671203,
   unpack 74 1 3682399106196482419248,
   unpack 69 1 579436303825543920271,
   unpack 66 1 7446674037874201471,
   unpack 63 1 8521035053800298766,
   unpack 61 1 371939158530636216,
   unpack 59 1 482899857848586446,
   unpack 57 1 16433675939397475,
   unpack 55 1 30529282638724475,
   unpack 53 1 1985814908477406,
   unpack 50 1 996820450527309,
   unpack 48 1 9414759866381,
   unpack 44 1 16316408072665,
   unpack 46 1 12910294628518,
   unpack 42 1 689258805988,
   unpack 43 1 336459839992,
   unpack 39 1 532896169377,
   unpack 43 1 1932252484405,
   unpack 82 1 1131088951053164866000588,
   unpack 78 1 235094595785640861427499,
   unpack 73 1 657594830272548387913,
   unpack 69 1 483878386710200003558,
   unpack 66 1 13956067144455144347,
   unpack 63 1 7519032383987737134,
   unpack 61 1 560546414464534597,
   unpack 59 1 467651828018071112,
   unpack 57 1 30276305567393542,
   unpack 55 1 28386245487975343,
   unpack 52 1 681459406952509,
   unpack 50 1 1007297691699879,
   unpack 46 1 4610179682167,
   unpack 47 1 108173453039662,
   unpack 43 1 7565092589467,
   unpack 45 1 29733568283656,
   unpack 40 1 837293459291,
   unpack 43 1 7645224977494,
   unpack 41 1 493558402760,
   unpack 42 1 3728563559378,
   unpack 81 1 305325128926030479296572,
   unpack 77 1 138082981930905991721924,
   unpack 73 1 1279210222321704208662,
   unpack 69 1 442798955524327641029,
   unpack 65 1 4166495079846812953,
   unpack 63 1 7194786246714087359,
   unpack 60 1 106508553987886624,
   unpack 58 1 273668569014241053,
   unpack 56 1 1845483123738796,
   unpack 54 1 15550552308789451,
   unpack 52 1 789482806418937,
   unpack 49 1 432992628694259,
   unpack 48 1 60201536506667,
   unpack 45 1 6911143205534,
   unpack 46 1 14369096354038,
   unpack 42 1 229664460277,
   unpack 43 1 1252744681847,
   unpack 40 1 837898811089,
   unpack 42 1 559041914242,
   unpack 36 1 57869556345,
   unpack 42 1 793025405024,
   unpack 81 1 476404868848024473152242,
   unpack 77 1 128141255608090091071727,
   unpack 73 1 2055038092787697186140,
   unpack 68 1 226517925030926559570,
   unpack 64 1 491338242806470841,
   unpack 62 1 4184915418031706831,
   unpack 60 1 261369450017073429,
   unpack 58 1 218179128871409904,
   unpack 56 1 16369574236299108,
   unpack 53 1 8535093070071116,
   unpack 51 1 482950400197307,
   unpack 49 1 454554920105876,
   unpack 46 1 55008009731891,
   unpack 46 1 67781259571328,
   unpack 40 1 265191942364,
   unpack 45 1 31994705502116,
   unpack 43 1 1864003976140,
   unpack 44 1 13666887577748,
   unpack 42 1 882052173408,
   unpack 42 1 4203395783317,
   unpack 40 1 37356569881,
   unpack 42 1 3414252558005,
   unpack 82 1 1169875485191081764139483,
   unpack 77 1 131275415374688581345107,
   unpack 72 1 107411891580224920221,
   unpack 67 1 119079483990658141074,
   unpack 65 1 7826915200738068838,
   unpack 62 1 3472114093567298362,
   unpack 58 1 5554367667907060,
   unpack 57 1 111593531720726652,
   unpack 54 1 10076380357117,
   unpack 52 1 4335360789592147,
   unpack 50 1 146378100189234,
   unpack 47 1 27676697410543,
   unpack 47 1 31395510047016,
   unpack 43 1 1480277234720,
   unpack 46 1 9345189705881,
   unpack 44 1 13602524776636,
   unpack 44 1 961168674922,
   unpack 43 1 8210041260987,
   unpack 43 1 717221807935,
   unpack 42 1 3831793155080,
   unpack 42 1 539073094061,
   unpack 42 1 3310702041664,
   unpack 40 1 43616363504,
   unpack 82 1 820952187963991576378942,
   unpack 77 1 132777295711796540287409,
   unpack 72 1 113528411347554620380,
   unpack 69 1 459960054923400980817,
   unpack 65 1 4748908163941322518,
   unpack 62 1 3643163022638727731,
   unpack 58 1 34329352031845882,
   unpack 56 1 68536968353829955,
   unpack 54 1 3451101351071142,
   unpack 53 1 6857718938464872,
   unpack 50 1 243632664584428,
   unpack 46 1 11900798772697,
   unpack 44 1 2252567310530,
   unpack 45 1 32467245681780,
   unpack 44 1 3543023225354,
   unpack 45 1 26853443242587,
   unpack 43 1 1261595528722,
   unpack 43 1 7248719684297,
   unpack 43 1 320942350846,
   unpack 43 1 7438145727661,
   unpack 42 1 144464644083,
   unpack 43 1 6766475943527,
   unpack 43 1 1800932465251,
   unpack 43 1 7368801272116,
   unpack 84 1 2838525785933738763494031,
   unpack 77 1 124102286321525920951587,
   unpack 73 1 63410097083848003825,
   unpack 70 1 927645116629087024555,
   unpack 66 1 15402691065908592215,
   unpack 62 1 3879829365333672047,
   unpack 59 1 140268127925104284,
   unpack 57 1 113946767739571262,
   unpack 55 1 4956876099659268,
   unpack 53 1 6797935563411275,
   unpack 50 1 270413036932080,
   unpack 48 1 269293364943972,
   unpack 46 1 12509964809120,
   unpack 43 1 7632097875387,
   unpack 45 1 1485652329842,
   unpack 40 1 11662031013,
   unpack 44 1 3123126941022,
   unpack 41 1 2181983641824,
   unpack 42 1 693157614399,
   unpack 39 1 533763719147,
   unpack 39 1 446970197104,
   unpack 41 1 514839625968,
   unpack 41 1 1716722062612,
   unpack 42 1 780593729209,
   unpack 42 1 30658707258,
   unpack 86 1 8854752800539568929382861,
   unpack 77 1 146637189409534929877042,
   unpack 75 1 6411598258628570187013,
   unpack 70 1 1114965375061959498489,
   unpack 67 1 24063692752246670629,
   unpack 63 1 7130006502975385077,
   unpack 60 1 158567071312236837,
   unpack 59 1 441586232233370099,
   unpack 56 1 15502359483561497,
   unpack 54 1 15615068621110026,
   unpack 51 1 243027231296050,
   unpack 50 1 1104073244800714,
   unpack 48 1 61672043940251,
   unpack 47 1 122251185804093,
   unpack 45 1 3227852856993,
   unpack 44 1 13931524356334,
   unpack 45 1 26671449214464,
   unpack 42 1 4065031862365,
   unpack 40 1 941608301526,
   unpack 43 1 7544411310875,
   unpack 40 1 171580148983,
   unpack 40 1 1039116495352,
   unpack 39 1 509895943617,
   unpack 40 1 840904378630,
   unpack 43 1 7217212834898,
   unpack 41 1 2071677383892,
   unpack 87 1 24821003045506781055018867,
   unpack 79 1 533056750075330414048445,
   unpack 76 1 5344492334917420565993,
   unpack 72 1 3711602845843076046979,
   unpack 69 1 127362996078127227831,
   unpack 65 1 30760699367920429374,
   unpack 63 1 2049536227513496851,
   unpack 60 1 1136323194266181772,
   unpack 58 1 26546744308922209,
   unpack 56 1 61811504447424753,
   unpack 54 1 1396760811839207,
   unpack 53 1 8106137595200263,
   unpack 52 1 856191189042157,
   unpack 50 1 975571431183980,
   unpack 47 1 5461336691504,
   unpack 45 1 1374753097949,
   unpack 45 1 29917373591843,
   unpack 45 1 26706852550341,
   unpack 46 1 12461438831168,
   unpack 46 1 53349202574401,
   unpack 46 1 14832848752928,
   unpack 46 1 55391201254280,
   unpack 46 1 14848750729342,
   unpack 45 1 33038916327850,
   unpack 45 1 5626305859519,
   unpack 43 1 7746907707477,
   unpack 42 1 315509770645,
   unpack 88 1 16665683127910823036977034,
   unpack 81 1 1931005674173587901167127,
   unpack 78 1 73959076876522748809511,
   unpack 74 1 14613151615336869396786,
   unpack 70 1 1940092328311800507,
   unpack 68 1 225108953634900139400,
   unpack 65 1 5181230803160117040,
   unpack 63 1 7487658917269041464,
   unpack 61 1 432462520666510438,
   unpack 59 1 492758702802773322,
   unpack 57 1 638359380821811,
   unpack 56 1 68670913457084427,
   unpack 55 1 3503877156911906,
   unpack 54 1 14976500425495576,
   unpack 53 1 1401533500168808,
   unpack 53 1 6851378843953451,
   unpack 52 1 366435381615980,
   unpack 52 1 3775373351244066,
   unpack 52 1 967994579979927,
   unpack 51 1 2249852342664712,
   unpack 51 1 74597790074131,
   unpack 51 1 2056346366663900,
   unpack 51 1 483122582202034,
   unpack 50 1 925798064865345,
   unpack 50 1 226649279070646,
   unpack 50 1 1050091388053757,
   unpack 51 1 4479038958371,
   unpack 53 1 8197761454505317]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 67 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 67 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 67 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 67 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 67 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 67 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 67 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 67 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 67 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 67 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 67 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 67 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 67 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 67 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 67 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 67 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 67 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 67 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 67 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 67 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 67 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 67 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 67 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 67 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 67 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 67 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 67 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 67 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 67 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 67 := by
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
  · exact line28

end FermionOffset.Pt28s67

namespace FermionOffset.Pt28s68

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 131 1 2361129467683753853853498429727072845824

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 126 1 18574128080002419893754470782437806877,
   unpack 120 1 316019968544135560912308115791691713,
   unpack 114 1 20271982347287558272989479174275913,
   unpack 116 1 3363002392607550199114085117680068,
   unpack 108 1 295029910551727047809546979324845,
   unpack 105 1 2838912940834020600315288112367,
   unpack 112 1 1056689013228019108996739184242553,
   unpack 106 1 79151443431101926047242189640209,
   unpack 100 1 1018780543641558003824513438126,
   unpack 97 1 149147437111009705404418504827,
   unpack 110 1 323744563574278252192857660771144,
   unpack 103 1 2099817914599147176018804069945,
   unpack 98 1 46170062041089267267351180117,
   unpack 90 1 1117602466688887971062061043,
   unpack 90 1 252560745352841223188993952,
   unpack 103 1 701761977690637697334937991193,
   unpack 98 1 282799993816931774056411238553,
   unpack 94 1 1549386507462932711988742151,
   unpack 90 1 1131414130782326234406098316,
   unpack 86 1 1042193533840690152882988,
   unpack 81 1 2140936349897748633976036,
   unpack 103 1 810546654821588613420582913594,
   unpack 97 1 124610472541402514961838314221,
   unpack 92 1 149962142200602499864069957,
   unpack 84 1 15194347242646796967029702,
   unpack 85 1 5490323516245284592516227,
   unpack 78 1 24257102478487977641087,
   unpack 74 1 1072633386960197312409,
   unpack 99 1 32856217974882373809181145212,
   unpack 95 1 33956767023901788491197891261,
   unpack 90 1 178590947795917506395810633,
   unpack 85 1 37065819877889191929567262,
   unpack 82 1 847981768277600083364278,
   unpack 78 1 230108241354713589049386,
   unpack 75 1 34788358037071903103176,
   unpack 74 1 15068180270857352026764,
   unpack 98 1 70006116958444112592677614793,
   unpack 92 1 3726543316129066072026240139,
   unpack 88 1 57272341207666828744937384,
   unpack 83 1 9474593580875719170911586,
   unpack 80 1 195200613375476183315923,
   unpack 75 1 6021785243059106123093,
   unpack 72 1 775712427270906179328,
   unpack 70 1 1011940830172177804847,
   unpack 69 1 88507369066415342012,
   unpack 96 1 18574008452539211379879241237,
   unpack 90 1 1188760434774471187192523190,
   unpack 84 1 1491739203167573345957918,
   unpack 82 1 4301860762865434548794038,
   unpack 76 1 70294634464749243498440,
   unpack 74 1 14203604750349432636198,
   unpack 69 1 490333003425371415012,
   unpack 69 1 509633582514964970763,
   unpack 66 1 11643270595595669652,
   unpack 64 1 15299983936030638652,
   unpack 95 1 9172062102927031495747576248,
   unpack 88 1 243819017391221655865835630,
   unpack 82 1 559777484002291065917140,
   unpack 78 1 244933830017221374368648,
   unpack 75 1 3433243941193592298935,
   unpack 72 1 923791771591699023723,
   unpack 70 1 283203328410077318572,
   unpack 65 1 34635706914116837155,
   unpack 65 1 4404723769032305591,
   unpack 58 1 217353385151126338,
   unpack 61 1 501319223848245045,
   unpack 92 1 569026197568027222325246505,
   unpack 87 1 119045097670234351830639310,
   unpack 81 1 1823638081452628917299828,
   unpack 78 1 248358738626716638167983,
   unpack 73 1 9295715980239457004165,
   unpack 70 1 1165095933768867861642,
   unpack 66 1 67904480951955656029,
   unpack 66 1 56644456435882380745,
   unpack 61 1 395186134606101780,
   unpack 61 1 1903881121789373153,
   unpack 55 1 3417724014960386,
   unpack 57 1 117110145339649026,
   unpack 89 1 1209714264288797345685947,
   unpack 85 1 33598413906281384670856884,
   unpack 73 1 2146926372630142569774,
   unpack 74 1 1831933834924532890629,
   unpack 72 1 534453317789593456484,
   unpack 68 1 36165458693354480096,
   unpack 66 1 12692925292842114713,
   unpack 61 1 399710634895229596,
   unpack 62 1 831130979261738759,
   unpack 58 1 56088069957694469,
   unpack 58 1 59188439376103591,
   unpack 54 1 1627762245521049,
   unpack 54 1 4207435168555982,
   unpack 87 1 1678906619297504600813936,
   unpack 82 1 3821260567653350185997050,
   unpack 74 1 223940422871976833712,
   unpack 73 1 7834167610674157381041,
   unpack 69 1 134808928768165056147,
   unpack 66 1 69864829199258898833,
   unpack 61 1 1838682040052887883,
   unpack 61 1 2300979230283760198,
   unpack 59 1 130669823160146624,
   unpack 58 1 222896094131823752,
   unpack 54 1 1221449822604626,
   unpack 54 1 13515814934862006,
   unpack 50 1 173376121705974,
   unpack 50 1 876684172703205,
   unpack 88 1 35188320945115037263623632,
   unpack 81 1 414185647301682426279648,
   unpack 77 1 29864313253329782014551,
   unpack 71 1 2194100361932430933834,
   unpack 70 1 256003239980725192827,
   unpack 64 1 14139070882186189783,
   unpack 62 1 1113147880605980050,
   unpack 59 1 476450652655746072,
   unpack 59 1 119380038835970493,
   unpack 56 1 64895711490080337,
   unpack 55 1 7963563875194808,
   unpack 52 1 4006735647493146,
   unpack 50 1 43077925679898,
   unpack 47 1 121484946230564,
   unpack 46 1 11239549162644,
   unpack 81 1 386044802195029816992096,
   unpack 77 1 138701214258027133607622,
   unpack 73 1 1140206534179553016545,
   unpack 70 1 1009266476270499828378,
   unpack 68 1 62304258439933135373,
   unpack 65 1 28229503118525374894,
   unpack 61 1 195263266752232489,
   unpack 59 1 545497820830442538,
   unpack 58 1 55128424060374502,
   unpack 56 1 64202425865784421,
   unpack 54 1 3189317108095210,
   unpack 52 1 3555860619397723,
   unpack 49 1 40722074591473,
   unpack 48 1 211913745471813,
   unpack 42 1 471463510776,
   unpack 41 1 419719359213,
   unpack 86 1 15027459893749423410170928,
   unpack 78 1 293574827767263556377366,
   unpack 75 1 8732265549406618601416,
   unpack 70 1 930405988832407265315,
   unpack 68 1 44065399704556622587,
   unpack 62 1 3662530804340606476,
   unpack 62 1 887885871932422046,
   unpack 59 1 443804783353171152,
   unpack 58 1 57047074290259197,
   unpack 55 1 31262976821928792,
   unpack 54 1 2921760397624159,
   unpack 51 1 1728960107502567,
   unpack 49 1 26836430964356,
   unpack 44 1 3332441245098,
   unpack 45 1 109583124991,
   unpack 44 1 3835589240855,
   unpack 37 1 115285183327,
   unpack 85 1 7582267547314228542590939,
   unpack 78 1 279114859628114895708177,
   unpack 74 1 4010231741640337006319,
   unpack 70 1 968507846409712230658,
   unpack 66 1 12551894781163112560,
   unpack 64 1 14813975307668487166,
   unpack 61 1 426183816690483006,
   unpack 59 1 524553825028374123,
   unpack 57 1 27802947685383509,
   unpack 55 1 34243359572185632,
   unpack 53 1 2156661051577665,
   unpack 51 1 1827017867625583,
   unpack 47 1 10038945852399,
   unpack 47 1 122987331167477,
   unpack 44 1 15232959786398,
   unpack 45 1 29599438429965,
   unpack 43 1 7506152141265,
   unpack 43 1 8173135279929,
   unpack 83 1 1721741116344572488087465,
   unpack 78 1 237401923993353928620235,
   unpack 73 1 1429328653749898531447,
   unpack 69 1 469790587524195402582,
   unpack 66 1 7840809992573294636,
   unpack 63 1 7794134086075786497,
   unpack 61 1 315343372395536640,
   unpack 59 1 460790965292949822,
   unpack 57 1 23504974281553005,
   unpack 55 1 27415182232061329,
   unpack 53 1 1619764295421757,
   unpack 49 1 560381463902414,
   unpack 48 1 29323227058175,
   unpack 42 1 640555986848,
   unpack 45 1 4026836862211,
   unpack 41 1 278823436557,
   unpack 43 1 1850516185063,
   unpack 41 1 2079593846111,
   unpack 42 1 48061247709,
   unpack 81 1 538884089250388195294395,
   unpack 77 1 121985306216493469961132,
   unpack 73 1 1898362029369574778210,
   unpack 69 1 451533803901865252222,
   unpack 65 1 797058428756735782,
   unpack 63 1 7747448831080239097,
   unpack 61 1 488606765343062650,
   unpack 58 1 286760393533657598,
   unpack 57 1 35654757950107282,
   unpack 55 1 27733200622609831,
   unpack 52 1 689635875905467,
   unpack 50 1 858692396641640,
   unpack 47 1 10856716208329,
   unpack 46 1 55343220569718,
   unpack 42 1 3656316887589,
   unpack 44 1 16133408587530,
   unpack 42 1 3343591308708,
   unpack 43 1 6753434583688,
   unpack 39 1 476476995143,
   unpack 41 1 1802077551023,
   unpack 81 1 482140705187283497822156,
   unpack 77 1 118373849605314124943461,
   unpack 73 1 2172565050324770550047,
   unpack 69 1 469390385542014013643,
   unpack 65 1 622188841509568925,
   unpack 62 1 4457322684504143713,
   unpack 60 1 140547916183098859,
   unpack 58 1 263782908005382270,
   unpack 56 1 6344208131383608,
   unpack 54 1 15704098601635361,
   unpack 52 1 905850241193070,
   unpack 49 1 480283972201754,
   unpack 47 1 13834387172065,
   unpack 43 1 8717291293025,
   unpack 45 1 6079781010447,
   unpack 41 1 1809775209528,
   unpack 42 1 61013982258,
   unpack 41 1 1965704457982,
   unpack 42 1 526240753902,
   unpack 39 1 93217209913,
   unpack 41 1 169870325119,
   unpack 83 1 1191961304886164489515269,
   unpack 77 1 145457828034026475446561,
   unpack 72 1 887988803712701459331,
   unpack 69 1 504953523725380382232,
   unpack 65 1 7579023074595244493,
   unpack 62 1 4426277017181058734,
   unpack 60 1 257814726076346242,
   unpack 58 1 228424104723072717,
   unpack 55 1 1475844739700530,
   unpack 54 1 14205158766966164,
   unpack 51 1 438477164171716,
   unpack 48 1 278728826311193,
   unpack 43 1 7438988109135,
   unpack 46 1 62777275623008,
   unpack 42 1 3680948463619,
   unpack 45 1 28720031350949,
   unpack 42 1 286830533718,
   unpack 43 1 8090101478431,
   unpack 41 1 268092239900,
   unpack 42 1 3566789123872,
   unpack 41 1 527520756947,
   unpack 42 1 3643862096605,
   unpack 85 1 5557744116795955755588789,
   unpack 78 1 237370828005430672570563,
   unpack 72 1 372969197463491002029,
   unpack 69 1 554523599682808920341,
   unpack 66 1 15497471708372245959,
   unpack 61 1 1818265245009647103,
   unpack 60 1 248724277162090256,
   unpack 57 1 110888185229531210,
   unpack 55 1 6493928977188856,
   unpack 52 1 4486031151665336,
   unpack 50 1 8193373114970,
   unpack 47 1 16007642042507,
   unpack 47 1 13377065726285,
   unpack 45 1 4676372547118,
   unpack 45 1 2150486110026,
   unpack 41 1 1853909410139,
   unpack 44 1 4127597613156,
   unpack 43 1 6837018769715,
   unpack 43 1 1418934696695,
   unpack 41 1 1727822025048,
   unpack 42 1 461170637034,
   unpack 41 1 1652629926162,
   unpack 42 1 318547113283,
   unpack 84 1 2372251773553340733895958,
   unpack 78 1 233579426451895784536399,
   unpack 72 1 734468275509366250400,
   unpack 70 1 984858586109369898761,
   unpack 66 1 9150186394937329576,
   unpack 62 1 3875136310577691909,
   unpack 59 1 100134220347790878,
   unpack 57 1 117562060156535228,
   unpack 55 1 5543655082064409,
   unpack 53 1 6885558123766171,
   unpack 49 1 8185030012314,
   unpack 48 1 231197313744945,
   unpack 46 1 54104996346261,
   unpack 46 1 54928920094618,
   unpack 42 1 3966199738998,
   unpack 45 1 29981962235562,
   unpack 42 1 449334579223,
   unpack 44 1 14087450472695,
   unpack 43 1 2069619037735,
   unpack 43 1 7527216399364,
   unpack 42 1 215089107693,
   unpack 43 1 6821022168970,
   unpack 42 1 137004152309,
   unpack 43 1 6933999119524,
   unpack 85 1 6639055162050351878648941,
   unpack 78 1 230909522923984090888518,
   unpack 73 1 2203121283299283197416,
   unpack 70 1 1036804273571018650677,
   unpack 65 1 7036548067399849305,
   unpack 63 1 6995654671422915586,
   unpack 59 1 6939427087979329,
   unpack 58 1 222084034553964774,
   unpack 56 1 16618666894870183,
   unpack 53 1 7747102471789121,
   unpack 51 1 372548731079886,
   unpack 49 1 507129485657788,
   unpack 46 1 10563353844613,
   unpack 43 1 8041619281983,
   unpack 45 1 7579799979889,
   unpack 44 1 15503767838318,
   unpack 44 1 2523793762258,
   unpack 44 1 14780013703638,
   unpack 43 1 1470761205033,
   unpack 42 1 3768254441066,
   unpack 42 1 843326125818,
   unpack 37 1 14600452195,
   unpack 42 1 249735319332,
   unpack 41 1 1734699017787,
   unpack 43 1 1013968627263,
   unpack 86 1 6743685335223324261946668,
   unpack 79 1 479600886167949016803220,
   unpack 73 1 913411846074074493942,
   unpack 70 1 1008515937613520214374,
   unpack 66 1 2176101735532127642,
   unpack 63 1 7435248880131510526,
   unpack 60 1 27392080528704619,
   unpack 58 1 275948247504914064,
   unpack 56 1 2004409644426465,
   unpack 54 1 16371373573114199,
   unpack 52 1 405488562169335,
   unpack 50 1 1002498595245373,
   unpack 48 1 121354484405,
   unpack 46 1 67609818956766,
   unpack 43 1 595971613732,
   unpack 42 1 3304236874685,
   unpack 44 1 13492115298727,
   unpack 42 1 847352628770,
   unpack 43 1 1807316251207,
   unpack 42 1 3953817967845,
   unpack 41 1 414440025613,
   unpack 35 1 27360652353,
   unpack 41 1 1832291228015,
   unpack 43 1 6830671972883,
   unpack 41 1 2050200832916,
   unpack 42 1 3549966599916,
   unpack 86 1 5730892108477569990634330,
   unpack 80 1 1202569723405714732025938,
   unpack 73 1 684369707259259366626,
   unpack 71 1 2097218060461963349626,
   unpack 68 1 38931879504922303281,
   unpack 64 1 15453706374188056073,
   unpack 62 1 770172968749249933,
   unpack 60 1 920417358037097075,
   unpack 58 1 40538672629213911,
   unpack 56 1 59516980352055649,
   unpack 54 1 1801423982583164,
   unpack 52 1 4414005236261490,
   unpack 51 1 374495271443228,
   unpack 49 1 453564623661681,
   unpack 48 1 67236451622751,
   unpack 43 1 8640994812756,
   unpack 45 1 7097883126326,
   unpack 45 1 28346956793639,
   unpack 46 1 13269663402749,
   unpack 46 1 60396144228447,
   unpack 46 1 10745630559551,
   unpack 45 1 33774913797599,
   unpack 46 1 12845954244377,
   unpack 46 1 58196593014534,
   unpack 46 1 4548958529969,
   unpack 43 1 8758379462686,
   unpack 46 1 62631290306132,
   unpack 89 1 145870605351482916507836319,
   unpack 82 1 4042380687170194996394440,
   unpack 76 1 10246094089111420737157,
   unpack 74 1 14410624007556405183946,
   unpack 70 1 114169575589730870311,
   unpack 67 1 127165663394157709489,
   unpack 64 1 1618336307066666837,
   unpack 62 1 4238628253726933364,
   unpack 60 1 103221188160775642,
   unpack 58 1 277780518616209136,
   unpack 57 1 35270424175887252,
   unpack 55 1 33173721724468340,
   unpack 54 1 3848105565892125,
   unpack 53 1 6892947729093569,
   unpack 52 1 960431740505494,
   unpack 52 1 3390319384568773,
   unpack 51 1 96718344081771,
   unpack 51 1 2087193299962888,
   unpack 51 1 277857670879874,
   unpack 51 1 1956897841167426,
   unpack 51 1 335339218436471,
   unpack 51 1 1845725076232046,
   unpack 50 1 3638815587658,
   unpack 50 1 943717504697490,
   unpack 50 1 140872657200140,
   unpack 51 1 1812670907196242,
   unpack 51 1 111062393522230,
   unpack 52 1 3655011722062623]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 68 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 68 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 68 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 68 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 68 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 68 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 68 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 68 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 68 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 68 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 68 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 68 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 68 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 68 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 68 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 68 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 68 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 68 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 68 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 68 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 68 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 68 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 68 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 68 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 68 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 68 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 68 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 68 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 68 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 68 := by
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
  · exact line28

end FermionOffset.Pt28s68

namespace FermionOffset.Pt28s69

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 144 1 21150372599265311570767859136324180752990208

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 139 1 84000006977963761419491227125858120101898,
   unpack 133 1 1312107458945417360143593665752752838789,
   unpack 128 1 275711657349493402732316978600027296886,
   unpack 128 1 69977870803115978066331377557402673000,
   unpack 122 1 4541674543885920018590508116224499631,
   unpack 118 1 69704626194540184606995380200912489,
   unpack 125 1 10607167457205563190644794865177886249,
   unpack 120 1 1004423270928592654557743674813211049,
   unpack 109 1 512721355101173634465698289704364,
   unpack 108 1 300647214871834033856096400253207,
   unpack 122 1 178380261065678945872379028371293720,
   unpack 116 1 20281093584493979521191768332529958,
   unpack 111 1 428036631339972638229588710709957,
   unpack 102 1 1182816341637968352314739289238,
   unpack 102 1 347768569254246407413118251458,
   unpack 120 1 309011840118321692780013820185063824,
   unpack 110 1 1104431399804071883562504427678108,
   unpack 108 1 10161525572987258982106949081745,
   unpack 101 1 453326580579873972946555610233,
   unpack 100 1 243376578409408643444942656499,
   unpack 94 1 14874853824947168310788515365,
   unpack 117 1 25825852783477111232445537174183852,
   unpack 110 1 1079376547134763109027989890227793,
   unpack 106 1 11945411954718108530086494343297,
   unpack 99 1 82159234178749464972634476968,
   unpack 98 1 29458019457195861444564988441,
   unpack 92 1 992412585174285067124494746,
   unpack 88 1 76201636129728116261059734,
   unpack 114 1 1689991539846474224093519818724575,
   unpack 109 1 503647256439821467626151212634390,
   unpack 103 1 2473657864568042602528110181068,
   unpack 99 1 499415697473179796463177275024,
   unpack 95 1 6057060768919071565630050950,
   unpack 91 1 2164278749418669405722890862,
   unpack 89 1 534161968885232203884334392,
   unpack 87 1 150572517743972662112000132,
   unpack 112 1 1179605492344403401953379299791527,
   unpack 104 1 19432629586596547043881144822548,
   unpack 101 1 278771395276146436726909562705,
   unpack 96 1 69615256527959867668680763078,
   unpack 93 1 483477607755148148966684985,
   unpack 88 1 8829298587703191613518951,
   unpack 85 1 5486796455939872775464079,
   unpack 84 1 15381686307469675841186979,
   unpack 83 1 2190186361394998506197896,
   unpack 109 1 72818444743353440710650542499140,
   unpack 104 1 17677174643824286437945498146543,
   unpack 97 1 6150830746825166543986021302,
   unpack 95 1 33778046990907898569051732135,
   unpack 87 1 33429661298876299933753384,
   unpack 87 1 136474949290098511513726282,
   unpack 84 1 15518003396345594410513959,
   unpack 83 1 8685324831295375874448850,
   unpack 79 1 84466770665180805468001,
   unpack 78 1 275451728429198873081214,
   unpack 107 1 32129502041572858074322537981497,
   unpack 101 1 2349076576046804794925646779192,
   unpack 97 1 33343000418153390105143148107,
   unpack 91 1 2086838702771652678402822208,
   unpack 88 1 17814074643899211720282409,
   unpack 84 1 976538261166772174672145,
   unpack 82 1 849619542258753782364984,
   unpack 80 1 918867028351282321465033,
   unpack 78 1 2605662702941430254167,
   unpack 72 1 4131040138827067841665,
   unpack 75 1 8520484839612746480102,
   unpack 104 1 2822686838696600741739262388861,
   unpack 99 1 567788950692112230516212747086,
   unpack 94 1 4889548463745356319153153243,
   unpack 90 1 1116468977034935260093357141,
   unpack 84 1 18521971460833797686552101,
   unpack 83 1 7458846187661877447089046,
   unpack 78 1 43548942427789735051572,
   unpack 78 1 283499364114748636260432,
   unpack 75 1 4390064236506839003295,
   unpack 73 1 8268651119138457292950,
   unpack 69 1 505099074261569648132,
   unpack 70 1 968591383493743587914,
   unpack 102 1 741150904867198703947486502400,
   unpack 98 1 262985103032631483073610035200,
   unpack 92 1 200442180305516845644273042,
   unpack 86 1 13861913405784098016043689,
   unpack 84 1 1753408335611833000722159,
   unpack 78 1 251395676090443783924316,
   unpack 74 1 14546203476257620103592,
   unpack 74 1 17562955219871319236338,
   unpack 75 1 8785069241691531362536,
   unpack 71 1 453580142847187162715,
   unpack 71 1 306559625636923815177,
   unpack 66 1 6573445451959446220,
   unpack 67 1 19194580946037067527,
   unpack 99 1 70421006025304498122879658572,
   unpack 95 1 38534257987419058577443785851,
   unpack 91 1 587870474933676050944009337,
   unpack 84 1 825968323671037204549844,
   unpack 82 1 846395274300351823500866,
   unpack 78 1 286417535640620997817529,
   unpack 75 1 29282888908307001478055,
   unpack 74 1 17819586964619263792793,
   unpack 71 1 296415317616155889718,
   unpack 70 1 1059372534956302526086,
   unpack 66 1 1777959774463530146,
   unpack 68 1 227503996581804735147,
   unpack 63 1 1130445418269658509,
   unpack 64 1 14964063896315447656,
   unpack 97 1 17991157852079931888871356119,
   unpack 92 1 4815615631255963492431802067,
   unpack 89 1 123585626592676287672626911,
   unpack 85 1 31276483304844852073122793,
   unpack 81 1 278713445202956325696443,
   unpack 77 1 130382097808078675374143,
   unpack 74 1 334111585890720280477,
   unpack 73 1 9200255712810604210965,
   unpack 72 1 888241700227822622903,
   unpack 69 1 536473302232742065887,
   unpack 67 1 29691165168116187531,
   unpack 64 1 17449185748498148575,
   unpack 63 1 139841684490657241,
   unpack 61 1 1738279714350008735,
   unpack 60 1 156051355749140399,
   unpack 95 1 4612934184314669839398048520,
   unpack 91 1 2461796935028150791983645189,
   unpack 87 1 7683365143474268476757916,
   unpack 84 1 14688099183285238840857121,
   unpack 81 1 556445557792675952848191,
   unpack 76 1 72746356277943833394137,
   unpack 74 1 4202953510781432418103,
   unpack 73 1 7448111403213230017019,
   unpack 70 1 19254533722750622640,
   unpack 69 1 481885951098929333848,
   unpack 67 1 31456405010922753595,
   unpack 65 1 31910586951201167097,
   unpack 62 1 647621406991830021,
   unpack 59 1 472512531475680352,
   unpack 59 1 56871736287115660,
   unpack 58 1 242909188970719293,
   unpack 95 1 9205321629719389944132258732,
   unpack 91 1 1859087193028648700624380722,
   unpack 86 1 16612727039609949085986506,
   unpack 82 1 4280834853675510521134560,
   unpack 79 1 14825219668342684531756,
   unpack 77 1 114471710930011338570682,
   unpack 75 1 8398278284451818005457,
   unpack 73 1 7098810743299940411201,
   unpack 71 1 556302738284498033214,
   unpack 68 1 294490122177675592396,
   unpack 67 1 32853811063459469317,
   unpack 64 1 17060382309711179472,
   unpack 63 1 2278380300511781394,
   unpack 60 1 950219225340934280,
   unpack 57 1 129324266767635615,
   unpack 52 1 3799940895384497,
   unpack 57 1 8979903887423068,
   unpack 95 1 7268065493706977869332906277,
   unpack 91 1 1986548720268085572273317992,
   unpack 87 1 36619351901327933966129455,
   unpack 82 1 4579157164779538113773448,
   unpack 78 1 16911914198640345380750,
   unpack 76 1 75206533418059245894123,
   unpack 74 1 2472450016761624001422,
   unpack 72 1 4684400396210752596243,
   unpack 71 1 473998579247519531863,
   unpack 69 1 456474512409025502783,
   unpack 67 1 31573044770672878079,
   unpack 65 1 30178898292879747017,
   unpack 62 1 965555886658038330,
   unpack 61 1 1925843591039395754,
   unpack 56 1 7839015477324543,
   unpack 56 1 64018685618173413,
   unpack 56 1 54490172112547687,
   unpack 54 1 16568867104110931,
   unpack 94 1 204377014004347780129190307,
   unpack 91 1 2010971499032898114405523831,
   unpack 87 1 30950679043024396231258292,
   unpack 82 1 4067305459139950729508440,
   unpack 77 1 19206334101202050860285,
   unpack 75 1 33521083987580923032283,
   unpack 73 1 282601224775208040608,
   unpack 72 1 3786399266644865799104,
   unpack 70 1 165180934068780005897,
   unpack 68 1 244372367612203274581,
   unpack 66 1 10721345717022696828,
   unpack 64 1 15059790062719196425,
   unpack 62 1 476423968954883576,
   unpack 58 1 275146952827440538,
   unpack 59 1 100306892846820579,
   unpack 55 1 28728489348587027,
   unpack 57 1 8342753851180934,
   unpack 54 1 2478902418315031,
   unpack 55 1 4220639632693604,
   unpack 94 1 4023302376578820512650099084,
   unpack 90 1 1114810086120482385968044870,
   unpack 86 1 13138132043390485162734289,
   unpack 81 1 1893007773597484791482908,
   unpack 77 1 19479292972302879128788,
   unpack 75 1 31798089805500063643642,
   unpack 74 1 4711509630078591872286,
   unpack 71 1 2213196083081169726734,
   unpack 68 1 22005040272992250071,
   unpack 66 1 71678877585012969970,
   unpack 60 1 1121872999664856490,
   unpack 62 1 1056197074622306296,
   unpack 61 1 1730792933400506579,
   unpack 58 1 220482121841607699,
   unpack 57 1 35196970530148967,
   unpack 57 1 127356189108297974,
   unpack 56 1 66750875247302340,
   unpack 55 1 29338974431167120,
   unpack 53 1 8969849751498731,
   unpack 55 1 35425840018074910,
   unpack 94 1 4164419922628414583334728937,
   unpack 90 1 937452567990744626222098046,
   unpack 85 1 5732689851800591441228656,
   unpack 78 1 242244427589155631757159,
   unpack 77 1 9294596894532221463890,
   unpack 75 1 37259543740811609313093,
   unpack 73 1 1781271433247250850144,
   unpack 71 1 2092362419185440031226,
   unpack 69 1 40128111450701075512,
   unpack 67 1 124744237527707421929,
   unpack 65 1 3953928892292988771,
   unpack 62 1 4482446805283897142,
   unpack 61 1 515061346549202253,
   unpack 59 1 446464381382701143,
   unpack 54 1 1418332208848499,
   unpack 56 1 59640700067220984,
   unpack 56 1 11853051681583924,
   unpack 54 1 14168869910723680,
   unpack 54 1 3110711068110456,
   unpack 54 1 14523450472778349,
   unpack 51 1 425374516794085,
   unpack 94 1 2883917243367190793638702091,
   unpack 90 1 1020876317024399358318780022,
   unpack 85 1 5660316369038464200938142,
   unpack 78 1 263336681662848356604692,
   unpack 76 1 4170597886091439343568,
   unpack 75 1 29421205136069335767592,
   unpack 72 1 939052822345977888640,
   unpack 70 1 1154541424067329720370,
   unpack 69 1 113435704231990988995,
   unpack 67 1 130489925574614791475,
   unpack 65 1 7873804570587131194,
   unpack 63 1 8513079203614277534,
   unpack 61 1 559111008813400000,
   unpack 59 1 573668017267221652,
   unpack 48 1 228995186609058,
   unpack 57 1 124708346464947325,
   unpack 56 1 63152832887145234,
   unpack 53 1 7315289503791593,
   unpack 52 1 3579533081830446,
   unpack 53 1 8227610801218645,
   unpack 53 1 6950716689193877,
   unpack 51 1 406034871862210,
   unpack 94 1 211400799955352680017088153,
   unpack 90 1 1117535808710939311761133544,
   unpack 85 1 6113492254828568560784134,
   unpack 80 1 919739993749289589137642,
   unpack 76 1 10223780488333840966546,
   unpack 73 1 7454132636713289005368,
   unpack 72 1 398995178931257742927,
   unpack 70 1 1003935266586669636567,
   unpack 68 1 11952523226606954532,
   unpack 66 1 58223784989764760855,
   unpack 64 1 2825669080815592341,
   unpack 59 1 485058085747016659,
   unpack 59 1 30662135771724974,
   unpack 58 1 46964190777422331,
   unpack 57 1 19453094579534182,
   unpack 50 1 220099261693256,
   unpack 56 1 2587701565369859,
   unpack 52 1 162850752209589,
   unpack 55 1 3704833812910254,
   unpack 54 1 14618855342111823,
   unpack 55 1 2412684190051962,
   unpack 50 1 1120318433425372,
   unpack 54 1 1212974941550478,
   unpack 95 1 5069329760628547722557880801,
   unpack 90 1 1010655315528595276261193567,
   unpack 85 1 8669607255151355832435239,
   unpack 79 1 531926559668523026865207,
   unpack 77 1 24956131159153377338555,
   unpack 74 1 16495320591629282614893,
   unpack 72 1 1059634008439586459008,
   unpack 70 1 1031130919405494025060,
   unpack 65 1 8334302953736547516,
   unpack 65 1 29497053843459909342,
   unpack 61 1 2147576196941954926,
   unpack 60 1 249374911720570797,
   unpack 58 1 228576884776084883,
   unpack 58 1 224047121815909016,
   unpack 55 1 7500171200888301,
   unpack 54 1 15211421989238914,
   unpack 53 1 8387234650718878,
   unpack 55 1 28812554101390478,
   unpack 54 1 16305116234796031,
   unpack 54 1 15311547974237916,
   unpack 53 1 8190374374272189,
   unpack 51 1 1949359925758213,
   unpack 53 1 6966716465697218,
   unpack 54 1 14948014862106222,
   unpack 96 1 19700502554824513732730275298,
   unpack 88 1 275594470896843003177660643,
   unpack 85 1 5704721285754557668387819,
   unpack 79 1 122844930956524122005699,
   unpack 77 1 36212451509428921162610,
   unpack 74 1 17059260150310282313281,
   unpack 66 1 530161004241211665,
   unpack 69 1 481153951970281462099,
   unpack 67 1 4783390309915060964,
   unpack 64 1 16299730331127309847,
   unpack 64 1 3801367498967867510,
   unpack 59 1 525004130929264810,
   unpack 61 1 573435986542112123,
   unpack 59 1 457684989501653274,
   unpack 57 1 30165057037604480,
   unpack 53 1 626134036574371,
   unpack 57 1 30792412887493474,
   unpack 56 1 68633129327148506,
   unpack 56 1 15145392496908622,
   unpack 54 1 3370923733056430,
   unpack 56 1 57850089631131526,
   unpack 48 1 47387790967038,
   unpack 53 1 1746496878894066,
   unpack 54 1 3817419677691284,
   unpack 53 1 7461020340456687,
   unpack 95 1 4454195968748435166796744783,
   unpack 86 1 63733291949753998794739728,
   unpack 86 1 13963693693052694801904177,
   unpack 82 1 4167986731615105796201192,
   unpack 79 1 123413423859739065254416,
   unpack 75 1 29839388091467728038733,
   unpack 73 1 2111507702292074045089,
   unpack 70 1 1133261186776184807279,
   unpack 66 1 8401504644240050995,
   unpack 63 1 138730830233773060,
   unpack 60 1 887602375938835837,
   unpack 62 1 4228252002052756969,
   unpack 61 1 130354818553582713,
   unpack 60 1 889132938094533275,
   unpack 58 1 40653737301155331,
   unpack 54 1 15826822261024135,
   unpack 57 1 117860917325849331,
   unpack 54 1 13764902382872123,
   unpack 56 1 59670801147835517,
   unpack 54 1 17022582728546729,
   unpack 56 1 6356290588096779,
   unpack 54 1 2144602954893913,
   unpack 54 1 4346286341919358,
   unpack 57 1 20570561833425790,
   unpack 56 1 9104662746081794,
   unpack 56 1 66772986138030778,
   unpack 93 1 2239546771037511798404973415,
   unpack 90 1 1197404031437160487822134994,
   unpack 88 1 51924710710059299633400149,
   unpack 85 1 33620364725135687150160353,
   unpack 82 1 1014528079062879068094724,
   unpack 78 1 249484961783906134690341,
   unpack 75 1 4104299779984070765579,
   unpack 73 1 8994201366258931453068,
   unpack 71 1 293759330441588980567,
   unpack 69 1 557469934487856111788,
   unpack 68 1 57606521317988997605,
   unpack 65 1 34690226628497586826,
   unpack 61 1 2012504134119616842,
   unpack 63 1 2030929650118188283,
   unpack 57 1 130363391376451341,
   unpack 61 1 1894693050356023586,
   unpack 57 1 109450778070465833,
   unpack 57 1 139956018612076666,
   unpack 59 1 488654246277184583,
   unpack 59 1 60959216909128733,
   unpack 60 1 41116797814085990,
   unpack 56 1 12542147590801886,
   unpack 60 1 959794007341445156,
   unpack 57 1 127288532693691375,
   unpack 60 1 242900970848317616,
   unpack 59 1 77903934727166016,
   unpack 62 1 964275495558239616,
   unpack 99 1 155443814746467500627087466382,
   unpack 93 1 7984093688426545524132074523,
   unpack 90 1 61511140194703030387921636,
   unpack 87 1 122881507040100986812889293,
   unpack 84 1 4077023084895236015995206,
   unpack 81 1 2018390054096309181448938,
   unpack 78 1 6211467993186305537952,
   unpack 76 1 73023018823869499296523,
   unpack 74 1 2667922057366353962033,
   unpack 71 1 2031934468739454817996,
   unpack 70 1 187016164088985269377,
   unpack 68 1 273114821365199020607,
   unpack 67 1 31860817036801283527,
   unpack 66 1 66340819109514584908,
   unpack 64 1 647230453018193525,
   unpack 64 1 17298514982130467223,
   unpack 64 1 2156162250264531029,
   unpack 64 1 16779649054595446502,
   unpack 65 1 9015070553895012320,
   unpack 64 1 15867690885186011823,
   unpack 63 1 2303602793536374000,
   unpack 64 1 14380420754073288562,
   unpack 64 1 4210325536555648064,
   unpack 63 1 7840935226594632821,
   unpack 62 1 693101277287267008,
   unpack 62 1 4404312274225754544,
   unpack 62 1 476774883324329774,
   unpack 62 1 1054467505316909611]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 69 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 69 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 69 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 69 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 69 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 69 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 69 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 69 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 69 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 69 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 69 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 69 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 69 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 69 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 69 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 69 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 69 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 69 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 69 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 69 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 69 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 69 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 69 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 69 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 69 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 69 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 69 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 69 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 69 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 69 := by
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
  · exact line28

end FermionOffset.Pt28s69

namespace FermionOffset.Pt28s70

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 138 1 274224571863520493293247799005065324265472

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 132 1 244930032870054718684653633943043496833,
   unpack 126 1 10473757332312060469670427896474996418,
   unpack 121 1 2188529982837653041876883629808111180,
   unpack 123 1 1765782292432012968318352149448280298,
   unpack 115 1 33031727443510877059428477453669597,
   unpack 112 1 478955761929829752704211780072320,
   unpack 118 1 15536276687700333718451977628167180,
   unpack 113 1 9437135934017601042724994675433220,
   unpack 106 1 70930542488698978027475116675613,
   unpack 103 1 8488804462501547574201606570438,
   unpack 116 1 13321774088173053091630557858879579,
   unpack 108 1 7530756581121800654894720832732,
   unpack 104 1 2199504066080725960956462296562,
   unpack 98 1 66634196590913255594581114635,
   unpack 97 1 39246144973494161200491218524,
   unpack 111 1 415781049714041858881768746202643,
   unpack 105 1 31059659993197789729270407542632,
   unpack 101 1 470249683838070043518516879257,
   unpack 96 1 60584899241592820174433672748,
   unpack 93 1 570087107393773718102548840,
   unpack 89 1 491288472997335896311518872,
   unpack 110 1 239313136230782274666420344392078,
   unpack 104 1 15373575934448522066657800501547,
   unpack 99 1 130264906494242149487468083442,
   unpack 92 1 591387956430227209780636961,
   unpack 92 1 897725055447853898564206469,
   unpack 82 1 733144429698280141734778,
   unpack 83 1 759635908903344732167001,
   unpack 106 1 8893083549027509856316893503817,
   unpack 101 1 2471618748289962855825656615647,
   unpack 96 1 15246615966219214409665754825,
   unpack 92 1 4538972975793516664259067039,
   unpack 88 1 34446534001476271969749607,
   unpack 85 1 34044372712845897109442611,
   unpack 82 1 3692219634462457108209683,
   unpack 80 1 924287902424098732126127,
   unpack 104 1 2554740133960722729447614274867,
   unpack 98 1 287992763895422460730942460897,
   unpack 94 1 3775073790426395251271860921,
   unpack 90 1 1021221190080763279180104364,
   unpack 87 1 25036884210311421591978102,
   unpack 81 1 219114541197335505441708,
   unpack 79 1 83734039026927342896753,
   unpack 74 1 3392226542022084407033,
   unpack 75 1 4523890982204743504230,
   unpack 102 1 406725252912229082509616648940,
   unpack 97 1 119277855898840775867333717045,
   unpack 89 1 65615054500700153882108884,
   unpack 89 1 517210253251562248753088112,
   unpack 82 1 4086181660355773262372081,
   unpack 81 1 1899265049357261264290237,
   unpack 75 1 31756594653655912316031,
   unpack 74 1 16667433107705314881856,
   unpack 72 1 87572342046697150200,
   unpack 69 1 588376661966047784971,
   unpack 101 1 212021382527496645349408098121,
   unpack 93 1 9021316648059950963392611270,
   unpack 89 1 20534185563323026580080659,
   unpack 85 1 35098876463192673104006373,
   unpack 82 1 511801625768728629175953,
   unpack 77 1 3278342548794831376734,
   unpack 75 1 5177492723756249887498,
   unpack 70 1 1077478770834228586145,
   unpack 71 1 243020937706955251660,
   unpack 63 1 7993604403182475163,
   unpack 66 1 3218370447126578307,
   unpack 98 1 4195288051405532315536365074,
   unpack 93 1 8119356939320942526232021462,
   unpack 87 1 130684609922555364587119593,
   unpack 85 1 29333160051338990995549562,
   unpack 79 1 579407958892774367200558,
   unpack 77 1 117068729236590072942803,
   unpack 73 1 7957181831009057335806,
   unpack 72 1 3659779458022169630901,
   unpack 67 1 21132825010506990603,
   unpack 67 1 116830613299501319164,
   unpack 62 1 434030732846828850,
   unpack 63 1 7230849566328130670,
   unpack 95 1 80155875353351852842793659,
   unpack 91 1 2129715725898206632874368486,
   unpack 80 1 1070313707928946231606892,
   unpack 78 1 61945968274826848590992,
   unpack 79 1 143903467180630166471645,
   unpack 74 1 713725614450960460707,
   unpack 72 1 845865858848166223491,
   unpack 67 1 19800069082927822954,
   unpack 68 1 48232573528063077927,
   unpack 62 1 364937070185757334,
   unpack 64 1 4560754627668016165,
   unpack 58 1 37685077881206635,
   unpack 59 1 68378174708124826,
   unpack 94 1 4731060285195348366085554213,
   unpack 88 1 271697239745809530022573682,
   unpack 82 1 4226175808783516175220402,
   unpack 79 1 572479407156043761522015,
   unpack 73 1 1871213281243791209839,
   unpack 73 1 7249708383075420130968,
   unpack 68 1 294096514364844636947,
   unpack 68 1 225893430146656128615,
   unpack 65 1 5380987599470772390,
   unpack 63 1 9127426911109825894,
   unpack 60 1 21085854007732474,
   unpack 60 1 915156725959162490,
   unpack 51 1 557222923165523,
   unpack 54 1 17811381280899459,
   unpack 94 1 3014207919761544246401464104,
   unpack 83 1 8274083075911204723371123,
   unpack 82 1 45343724463242900199430,
   unpack 75 1 30227881497361225729341,
   unpack 75 1 752728155336845599559,
   unpack 68 1 367128648037875956,
   unpack 68 1 61502197118006997085,
   unpack 64 1 16495126299518619142,
   unpack 65 1 7348972670062703100,
   unpack 61 1 2104090520697596557,
   unpack 61 1 348575077480896385,
   unpack 57 1 136105774223664582,
   unpack 57 1 32138603892510782,
   unpack 50 1 116400282802116,
   unpack 50 1 938006553602457,
   unpack 93 1 2182874407461803159635563690,
   unpack 81 1 238853071131001107834466,
   unpack 82 1 866039708507089174867159,
   unpack 77 1 132528750970531496407971,
   unpack 74 1 3888950528381696670597,
   unpack 69 1 569123174298641594094,
   unpack 66 1 5778663416760195054,
   unpack 65 1 34843989437852489829,
   unpack 63 1 1082465871780005794,
   unpack 62 1 3970717158702580450,
   unpack 60 1 256418584872188400,
   unpack 58 1 232227205109595275,
   unpack 55 1 8243360458576347,
   unpack 53 1 7386748606418376,
   unpack 52 1 3945817918809467,
   unpack 51 1 2117498997565372,
   unpack 93 1 2370830676281294684675080401,
   unpack 84 1 4350512024421123456182013,
   unpack 82 1 1015431445869865890541640,
   unpack 73 1 7296901017077370492311,
   unpack 73 1 558224256358511175534,
   unpack 68 1 282561870045352987476,
   unpack 67 1 10999370461349911138,
   unpack 64 1 15345725735227533827,
   unpack 63 1 482071801911513044,
   unpack 61 1 1934910833002443621,
   unpack 60 1 259010612496207253,
   unpack 57 1 115212568493727121,
   unpack 56 1 14716310861689347,
   unpack 52 1 638513266179820,
   unpack 52 1 855221747602873,
   unpack 51 1 510384320378327,
   unpack 51 1 499419182063715,
   unpack 91 1 471320807331947166591893617,
   unpack 84 1 15312473904454516880746541,
   unpack 80 1 34707803744604545515155,
   unpack 75 1 28343903450617944621190,
   unpack 72 1 1064761436038031585994,
   unpack 69 1 574786306674654296532,
   unpack 67 1 25925704044261729768,
   unpack 65 1 30856159999691045810,
   unpack 63 1 1762462191108683109,
   unpack 61 1 2032727515410710180,
   unpack 59 1 132337717881547277,
   unpack 57 1 130368215373848705,
   unpack 54 1 3136372499616722,
   unpack 53 1 8978933104215739,
   unpack 50 1 861398788101290,
   unpack 51 1 2080241324279565,
   unpack 46 1 55922221606990,
   unpack 49 1 538407715658235,
   unpack 88 1 30298407853342044894342395,
   unpack 84 1 16957007062441047211080125,
   unpack 80 1 274891789367870624615819,
   unpack 75 1 32325947654834680369926,
   unpack 72 1 1110922790108411900281,
   unpack 69 1 489771922745199898344,
   unpack 67 1 20341998087191369285,
   unpack 65 1 30296933944045662145,
   unpack 63 1 1624102954265628637,
   unpack 61 1 1825719180179798344,
   unpack 59 1 112924060761778722,
   unpack 56 1 66965896302091910,
   unpack 55 1 7249651974668943,
   unpack 44 1 2210504410524,
   unpack 51 1 465725971121288,
   unpack 49 1 127143810748080,
   unpack 50 1 221112029921931,
   unpack 45 1 8674442594861,
   unpack 48 1 31880530440573,
   unpack 87 1 3292816041235827445024792,
   unpack 84 1 14767657846711664117631150,
   unpack 79 1 69896532409672546111580,
   unpack 74 1 14773332263056323187566,
   unpack 71 1 253523559070175688497,
   unpack 69 1 491460537463432458386,
   unpack 67 1 31624776733659947838,
   unpack 65 1 28706494798065398012,
   unpack 63 1 2163458652682864922,
   unpack 61 1 1854219751732075572,
   unpack 58 1 12409792096317713,
   unpack 56 1 71472112444662738,
   unpack 53 1 1032189834214673,
   unpack 53 1 6975654103959209,
   unpack 48 1 231534974067219,
   unpack 50 1 1106891257705186,
   unpack 43 1 6729220963005,
   unpack 49 1 446351234635445,
   unpack 45 1 27739246350195,
   unpack 47 1 135521120237225,
   unpack 88 1 40735181532659986653332677,
   unpack 84 1 14821019863465034781441131,
   unpack 79 1 63576803550239515160333,
   unpack 74 1 15948325233213522470578,
   unpack 71 1 258744681669005283743,
   unpack 69 1 451372511438330434401,
   unpack 66 1 6626464028964304287,
   unpack 64 1 17310410148829758006,
   unpack 62 1 99412894424294846,
   unpack 60 1 1086812740545791995,
   unpack 58 1 12488921171903320,
   unpack 56 1 56893026189684056,
   unpack 54 1 1389377579143120,
   unpack 49 1 116795860612012,
   unpack 51 1 270305063911499,
   unpack 47 1 30443549676797,
   unpack 50 1 197035877210411,
   unpack 47 1 115555778182872,
   unpack 48 1 18498300273284,
   unpack 46 1 53939060816419,
   unpack 47 1 16196585848609,
   unpack 89 1 51550762160918619751867890,
   unpack 84 1 16656835456883203886199246,
   unpack 79 1 135810517064046836192622,
   unpack 75 1 32822988981922868057984,
   unpack 70 1 122090715355011442430,
   unpack 68 1 293450923990865781858,
   unpack 66 1 16858415924109811912,
   unpack 64 1 16347791648766716599,
   unpack 62 1 902372846251274268,
   unpack 60 1 1024774540014113463,
   unpack 58 1 65431916486900861,
   unpack 56 1 59169377420107471,
   unpack 51 1 1773116257216124,
   unpack 53 1 7348075713076809,
   unpack 50 1 907301016654323,
   unpack 51 1 1747436742888780,
   unpack 45 1 27111696877290,
   unpack 49 1 458775424923381,
   unpack 46 1 64561549494319,
   unpack 47 1 122963341012416,
   unpack 42 1 3483523433935,
   unpack 47 1 138596379652900,
   unpack 91 1 412880984399989907236537637,
   unpack 84 1 16841666274447206168030351,
   unpack 79 1 85337212851001038787340,
   unpack 75 1 30902609643697252781524,
   unpack 71 1 318386442007747518668,
   unpack 67 1 120797968865542859392,
   unpack 66 1 13958343731343157408,
   unpack 64 1 14868023141751586412,
   unpack 61 1 21125289170372367,
   unpack 60 1 865387678653106737,
   unpack 57 1 1646655690985962,
   unpack 55 1 27531876474409214,
   unpack 54 1 3383781674033146,
   unpack 51 1 212707396434253,
   unpack 51 1 459602198747234,
   unpack 50 1 263573417504554,
   unpack 50 1 254257451907324,
   unpack 42 1 626079135595,
   unpack 48 1 18460788003155,
   unpack 46 1 6746846177546,
   unpack 47 1 19687627879080,
   unpack 47 1 23691113065276,
   unpack 48 1 37913522496635,
   unpack 91 1 606967807845991227981288926,
   unpack 84 1 14913200745994150196029731,
   unpack 79 1 63578203149824928240584,
   unpack 75 1 32288342191725977646676,
   unpack 72 1 943835355121622057386,
   unpack 68 1 252248558700111349426,
   unpack 65 1 2860886505012830889,
   unpack 64 1 15270542728761884257,
   unpack 62 1 1043730993404270736,
   unpack 59 1 518013748024424543,
   unpack 57 1 18076723318070292,
   unpack 55 1 30187464493925753,
   unpack 49 1 87709748696769,
   unpack 52 1 4031174298427586,
   unpack 48 1 281391112052157,
   unpack 51 1 1887347454432537,
   unpack 49 1 117871664339246,
   unpack 50 1 873993607974244,
   unpack 48 1 70256538665359,
   unpack 48 1 254517697872205,
   unpack 48 1 48863108953305,
   unpack 48 1 277023645339822,
   unpack 48 1 48334173551977,
   unpack 48 1 236246095582196,
   unpack 91 1 456730782178980277088524347,
   unpack 83 1 8250339952411658294002956,
   unpack 79 1 84370204357995982133154,
   unpack 76 1 57679259323229831125647,
   unpack 71 1 94720961239534807221,
   unpack 68 1 294487771315804884304,
   unpack 66 1 9294396066079112385,
   unpack 64 1 16713674356405584310,
   unpack 62 1 535768826584787792,
   unpack 60 1 866149075650027072,
   unpack 58 1 69827131242771253,
   unpack 56 1 56210171889147671,
   unpack 53 1 311975562139418,
   unpack 51 1 502073697590704,
   unpack 50 1 121263347919849,
   unpack 48 1 7069130560167,
   unpack 50 1 242104901252891,
   unpack 49 1 456190672826611,
   unpack 48 1 49284919191216,
   unpack 47 1 128292864909330,
   unpack 42 1 3541758125849,
   unpack 45 1 8563568644551,
   unpack 48 1 54407322617317,
   unpack 48 1 260865960119066,
   unpack 47 1 6125069127274,
   unpack 92 1 1073406581219601780136796506,
   unpack 84 1 16865571687812512928012256,
   unpack 79 1 134071750414569501926524,
   unpack 76 1 68499886228651651321849,
   unpack 73 1 2212391252196781771000,
   unpack 69 1 542543019833839412847,
   unpack 67 1 17857409689841204199,
   unpack 65 1 27990633579283173759,
   unpack 63 1 2081934245908416212,
   unpack 61 1 1742558375037776864,
   unpack 59 1 140247744284727510,
   unpack 57 1 111925050511488906,
   unpack 55 1 8770428317653725,
   unpack 53 1 8128969308023683,
   unpack 49 1 422378925380370,
   unpack 49 1 472424181731828,
   unpack 51 1 1738398934048672,
   unpack 48 1 40449803586373,
   unpack 49 1 5301229620840,
   unpack 48 1 255983764934962,
   unpack 47 1 34366800331421,
   unpack 47 1 1800377473919,
   unpack 46 1 57391612124885,
   unpack 48 1 217632483994864,
   unpack 47 1 8845163289561,
   unpack 49 1 474682686281978,
   unpack 92 1 374930249911286455748690141,
   unpack 86 1 61605496448607464129164805,
   unpack 80 1 45899507450265218803155,
   unpack 78 1 241545389745966562534293,
   unpack 75 1 8824352344812775866601,
   unpack 71 1 2106065678831806086059,
   unpack 68 1 9412478277966635147,
   unpack 66 1 57141545157991440764,
   unpack 64 1 2809877607416197497,
   unpack 62 1 3665329943554931083,
   unpack 60 1 160778289973276187,
   unpack 58 1 248417368948777030,
   unpack 56 1 5552805645650489,
   unpack 54 1 18011112873670301,
   unpack 53 1 724071300768939,
   unpack 49 1 26112987460737,
   unpack 50 1 74360311678943,
   unpack 50 1 90598401527369,
   unpack 48 1 37303747650416,
   unpack 51 1 1928599466409372,
   unpack 50 1 124510274619432,
   unpack 47 1 124091349418708,
   unpack 49 1 89566716852195,
   unpack 49 1 487601528099581,
   unpack 52 1 1104355504929153,
   unpack 51 1 1842577864246182,
   unpack 48 1 226248204572888,
   unpack 95 1 9486133346514991422258201111,
   unpack 87 1 135474288086223673445131666,
   unpack 83 1 1225467273923141608551694,
   unpack 80 1 1022626002868791347055983,
   unpack 77 1 25383747792715352493917,
   unpack 74 1 14961853334806491280801,
   unpack 71 1 508800249685549635131,
   unpack 68 1 245059733911971403560,
   unpack 66 1 12837972796727466166,
   unpack 64 1 15122474983167655606,
   unpack 62 1 492240161409345601,
   unpack 61 1 1843513725873497993,
   unpack 59 1 10666325526071602,
   unpack 58 1 260035066571802622,
   unpack 57 1 16211454049309099,
   unpack 57 1 113924427734896843,
   unpack 57 1 33466525212890726,
   unpack 57 1 108938579535493223,
   unpack 57 1 34231684220604902,
   unpack 57 1 112196726446047449,
   unpack 57 1 30649594612230164,
   unpack 57 1 111838525046915259,
   unpack 56 1 928443477438354,
   unpack 56 1 67717012164661213,
   unpack 56 1 1904896755262462,
   unpack 57 1 123533925046653182,
   unpack 58 1 70802545952905467,
   unpack 58 1 258675531968215766]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 70 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 70 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 70 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 70 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 70 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 70 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 70 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 70 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 70 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 70 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 70 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 70 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 70 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 70 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 70 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 70 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 70 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 70 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 70 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 70 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 70 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 70 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 70 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 70 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 70 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 70 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 70 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 70 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 70 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 70 := by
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
  · exact line28

end FermionOffset.Pt28s70

namespace FermionOffset.Pt28s71

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 138 1 274224571863520493293247799005065324265472

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 132 1 205439798315739084869197809336163101774,
   unpack 126 1 9589474183486507597467358524872380127,
   unpack 121 1 2221960398466014346253236511657484272,
   unpack 123 1 2178938161794089001241671301391300570,
   unpack 115 1 32045193472322355824510389621715899,
   unpack 112 1 575528815120025384654682091815012,
   unpack 118 1 29947957805217811500874073976932250,
   unpack 113 1 9189810497477425265278730710747479,
   unpack 106 1 63450265808334981254207388913534,
   unpack 102 1 4776558479936933719901119058085,
   unpack 116 1 11747016071707166774730991521875312,
   unpack 108 1 48789859824742999630271509451537,
   unpack 104 1 1447236704957118207032334534493,
   unpack 99 1 142074595389138159107733663922,
   unpack 96 1 3678003778521178945703835603,
   unpack 111 1 160700792987990439898243515820627,
   unpack 104 1 15888081950643940702439500140491,
   unpack 101 1 560838007537742442651518238810,
   unpack 95 1 31936384665430890499952775417,
   unpack 93 1 325032084496774104213405878,
   unpack 89 1 520884195019903820208676993,
   unpack 110 1 277116006704188396019151253613261,
   unpack 103 1 10057657661007569401189920104694,
   unpack 99 1 124010700946862669354155629885,
   unpack 92 1 1177897474902589713531244185,
   unpack 92 1 1086366481222076386259119766,
   unpack 85 1 30892402566998338979537492,
   unpack 84 1 4473484364646157066611681,
   unpack 106 1 10709255731706107526600038093369,
   unpack 101 1 2382386472446517841852831823573,
   unpack 96 1 18561300507750415501415235096,
   unpack 92 1 4346423626757113690973766461,
   unpack 88 1 47095209929150126203068378,
   unpack 85 1 34954763888023867335979503,
   unpack 81 1 2313487263068914970085377,
   unpack 79 1 531427078104359455977215,
   unpack 104 1 1936055664830084723339127112049,
   unpack 98 1 307767439172422468724769082590,
   unpack 94 1 4268458593337793416366858157,
   unpack 90 1 951251939244355170883919004,
   unpack 87 1 28002034427072333682539602,
   unpack 81 1 482531414282292586257189,
   unpack 79 1 113145091462158814823353,
   unpack 76 1 10392372656417046244307,
   unpack 75 1 5984834608819737530616,
   unpack 102 1 302299049867317763294507063472,
   unpack 97 1 127445010541379950953606619313,
   unpack 86 1 9970473384146112310311713,
   unpack 89 1 517680910021992990117561815,
   unpack 82 1 4396609516427641504323998,
   unpack 81 1 2003431599337845585652253,
   unpack 76 1 69629664625310371875975,
   unpack 73 1 8770865751849679408119,
   unpack 72 1 640276435339253494671,
   unpack 70 1 962377106102749814228,
   unpack 101 1 1450988018828515947157000816,
   unpack 93 1 8458790435034383188641081152,
   unpack 90 1 250859737345496340979862789,
   unpack 85 1 32046799609589294864537727,
   unpack 82 1 436658438117362635894445,
   unpack 77 1 36919162985137210392141,
   unpack 75 1 8178922584450483196592,
   unpack 68 1 29926308957209339790,
   unpack 71 1 200595430206415983260,
   unpack 64 1 4044507621124858299,
   unpack 67 1 31418226522821958507,
   unpack 98 1 39482123832397491001420884126,
   unpack 93 1 7724282831128808355195617372,
   unpack 85 1 37682396842119841097994207,
   unpack 84 1 17890445128913967599123565,
   unpack 78 1 231219471777046835749210,
   unpack 76 1 72773319063038330785122,
   unpack 72 1 4462664514523112258618,
   unpack 72 1 3670704004496726864182,
   unpack 68 1 55286818393920491960,
   unpack 67 1 120371314018795924809,
   unpack 63 1 1024710004774293443,
   unpack 63 1 7735944490040142931,
   unpack 92 1 568437593722699053735434634,
   unpack 89 1 501659152693328333512719959,
   unpack 85 1 7087150909058494338513378,
   unpack 80 1 1016983698937272191859291,
   unpack 77 1 29580369991524113552303,
   unpack 74 1 15552428209472259978371,
   unpack 69 1 544348012792702425027,
   unpack 69 1 516512429754828502297,
   unpack 67 1 6747077289447526260,
   unpack 64 1 16079151481340634254,
   unpack 63 1 213621928400130079,
   unpack 60 1 908356804037308534,
   unpack 59 1 122054538171147443,
   unpack 93 1 2350395254400434249777354425,
   unpack 88 1 235639881011460015115332313,
   unpack 82 1 935451557333464738193842,
   unpack 78 1 243137842514829739320044,
   unpack 76 1 18708692404034398412984,
   unpack 71 1 2333043524557656422017,
   unpack 68 1 284911018773984488592,
   unpack 67 1 145721062096814273841,
   unpack 65 1 7237736994836153064,
   unpack 63 1 9118922932892994831,
   unpack 61 1 543165344583659447,
   unpack 60 1 926109816725883691,
   unpack 53 1 1325333276671480,
   unpack 50 1 848564492477233,
   unpack 92 1 282303378852808259705509347,
   unpack 87 1 154658786721432244379646916,
   unpack 81 1 248141525782799626730577,
   unpack 76 1 73218696014980292460614,
   unpack 75 1 2835626650187032463013,
   unpack 71 1 564198843928024950786,
   unpack 68 1 65827942899418941320,
   unpack 60 1 46108825023572738,
   unpack 65 1 8654856085094078126,
   unpack 58 1 278441528988754678,
   unpack 61 1 430179431886295993,
   unpack 56 1 69434865666712392,
   unpack 56 1 3232250363567429,
   unpack 49 1 88092085334378,
   unpack 47 1 25095253045285,
   unpack 93 1 2322311009008083542060227851,
   unpack 86 1 58181553108227697209525168,
   unpack 80 1 102712621893933812288713,
   unpack 77 1 146190453214046081387513,
   unpack 71 1 535291252766795416694,
   unpack 70 1 1024033381766013163159,
   unpack 65 1 31075805420324453596,
   unpack 65 1 33053649217414663017,
   unpack 62 1 851266636606154721,
   unpack 62 1 3591284699615749841,
   unpack 59 1 88626402044711053,
   unpack 58 1 225136867814365718,
   unpack 54 1 2408044570456564,
   unpack 53 1 7793822263618013,
   unpack 52 1 3919221491786398,
   unpack 51 1 2022144161848699,
   unpack 92 1 270755011736870689291264525,
   unpack 84 1 15770992923875080666613212,
   unpack 81 1 189065455793947951243023,
   unpack 75 1 4449311677525921921773,
   unpack 73 1 1151314550551950190355,
   unpack 68 1 254253730327555022831,
   unpack 67 1 18048888681926013852,
   unpack 63 1 7795299668127477533,
   unpack 63 1 812662618643978120,
   unpack 60 1 1017482982698679297,
   unpack 60 1 262850857467456668,
   unpack 56 1 65994695758772689,
   unpack 56 1 14491031115711288,
   unpack 52 1 247135749008852,
   unpack 52 1 776787748363965,
   unpack 50 1 226939854053967,
   unpack 50 1 95443351850027,
   unpack 90 1 31534825195597359705556527,
   unpack 85 1 31906936649874772551970056,
   unpack 80 1 169692153325458818790518,
   unpack 73 1 2306369899372440426646,
   unpack 72 1 771868400650068080275,
   unpack 69 1 525877726675416151684,
   unpack 66 1 1194183969167983240,
   unpack 65 1 31295918230399971271,
   unpack 62 1 367715198681476201,
   unpack 61 1 2040879103531515304,
   unpack 58 1 25637954829182489,
   unpack 57 1 131347751464813457,
   unpack 54 1 3798814706055655,
   unpack 53 1 8936771546218175,
   unpack 49 1 454471718720983,
   unpack 51 1 2015931664732255,
   unpack 47 1 134942897150731,
   unpack 48 1 277737556075527,
   unpack 88 1 32597435140658572063540418,
   unpack 84 1 17112045398152823426880795,
   unpack 79 1 580226922918836457518,
   unpack 74 1 18853848872977232194685,
   unpack 71 1 308918072805431376005,
   unpack 69 1 444693890271012799157,
   unpack 67 1 28819579731699266372,
   unpack 65 1 28200946887160578349,
   unpack 63 1 2146712899948439916,
   unpack 60 1 1133147849335874494,
   unpack 59 1 131762592606659907,
   unpack 56 1 64729295610995354,
   unpack 55 1 7361769910846705,
   unpack 48 1 273571983129722,
   unpack 51 1 332102422293746,
   unpack 48 1 45836851824659,
   unpack 49 1 7344623445280,
   unpack 45 1 3066486498928,
   unpack 48 1 55766147704556,
   unpack 87 1 22602735101068522030703287,
   unpack 83 1 8842252233861623781509292,
   unpack 79 1 86610287331465040192388,
   unpack 74 1 15240870465586472993733,
   unpack 70 1 129532535528714893811,
   unpack 68 1 292813210172916841186,
   unpack 66 1 3339981290017248425,
   unpack 64 1 16969884392755131117,
   unpack 62 1 271483424745319920,
   unpack 60 1 1118648299431773512,
   unpack 58 1 35031646836788191,
   unpack 56 1 66505287643722657,
   unpack 53 1 584611124948384,
   unpack 52 1 4215139950051396,
   unpack 48 1 251192011857749,
   unpack 50 1 1055201176503035,
   unpack 46 1 64161709581047,
   unpack 48 1 274710142205349,
   unpack 43 1 8203542060974,
   unpack 47 1 130428296574092,
   unpack 88 1 52626944059393574756859698,
   unpack 84 1 14899542858683817927622384,
   unpack 79 1 81955814777474551333680,
   unpack 73 1 8982999449501419807576,
   unpack 71 1 552354651289088492937,
   unpack 68 1 259228312895475416870,
   unpack 66 1 15897987840059641035,
   unpack 64 1 15678951125884502913,
   unpack 62 1 585385736379199684,
   unpack 60 1 967689016250079762,
   unpack 58 1 29003476884586968,
   unpack 55 1 35296194033348492,
   unpack 54 1 2488127891971995,
   unpack 50 1 208621520571682,
   unpack 51 1 359017199933896,
   unpack 47 1 7160274822065,
   unpack 49 1 36196292672632,
   unpack 44 1 4078953231902,
   unpack 47 1 4931107352197,
   unpack 40 1 1043673535694,
   unpack 47 1 31851968361401,
   unpack 89 1 35016526986618220375360743,
   unpack 84 1 15581795402517964317639071,
   unpack 79 1 139667113058418593946416,
   unpack 75 1 30571369171932474074388,
   unpack 70 1 254652847167738921965,
   unpack 68 1 251955372334477613437,
   unpack 65 1 2669935826337404691,
   unpack 64 1 15627254718571738723,
   unpack 61 1 23225662929593228,
   unpack 60 1 956773577070916213,
   unpack 58 1 65589446422758882,
   unpack 56 1 59396139384789112,
   unpack 50 1 900262902067340,
   unpack 53 1 7029670703484294,
   unpack 50 1 967714020485099,
   unpack 50 1 1034626910019819,
   unpack 47 1 115603568441674,
   unpack 48 1 229752046529148,
   unpack 46 1 56808001805032,
   unpack 46 1 61430988534178,
   unpack 45 1 28994981617898,
   unpack 46 1 59574339786123,
   unpack 91 1 494855922120863868669364777,
   unpack 83 1 8567600789004453417725518,
   unpack 79 1 79854667201464491549740,
   unpack 75 1 31331954040367356450214,
   unpack 71 1 483406632109747570172,
   unpack 67 1 133196711344998434716,
   unpack 66 1 16111996673310870137,
   unpack 64 1 14731064629039205502,
   unpack 62 1 1090808015907469882,
   unpack 60 1 879220446512635484,
   unpack 57 1 6214869236417201,
   unpack 55 1 31086935224286007,
   unpack 54 1 3817999957674849,
   unpack 50 1 120813851983077,
   unpack 51 1 447312123670960,
   unpack 49 1 25019005737194,
   unpack 49 1 105405169711952,
   unpack 41 1 475577104153,
   unpack 48 1 49372981121995,
   unpack 46 1 11720678819818,
   unpack 46 1 12634471036245,
   unpack 46 1 15685472968117,
   unpack 47 1 22664313175484,
   unpack 91 1 527230502957255759560378613,
   unpack 82 1 4443203930170103220892872,
   unpack 79 1 43100157132185890798302,
   unpack 75 1 28941741633406773675441,
   unpack 71 1 306124561846423289861,
   unpack 68 1 225527606611827847832,
   unpack 65 1 647283780082763385,
   unpack 64 1 15345902454621019100,
   unpack 61 1 39791233710158756,
   unpack 59 1 484769277160102821,
   unpack 57 1 7548272098346447,
   unpack 55 1 28597594154390914,
   unpack 52 1 73761105450391,
   unpack 51 1 2227120269441938,
   unpack 48 1 254341520235117,
   unpack 51 1 1691140367630347,
   unpack 48 1 46058195820421,
   unpack 49 1 493277520518341,
   unpack 46 1 1914265174392,
   unpack 47 1 134064225209086,
   unpack 47 1 29142384979725,
   unpack 48 1 220259179269879,
   unpack 47 1 15343115597613,
   unpack 45 1 33740763283088,
   unpack 90 1 140075712164935098561447096,
   unpack 83 1 7781273927087208039282434,
   unpack 79 1 54610213816974320068628,
   unpack 75 1 29219094011465418843159,
   unpack 71 1 535299089918421253472,
   unpack 68 1 221549024334285512854,
   unpack 66 1 9991970224166485546,
   unpack 64 1 14670137945737509668,
   unpack 62 1 1130291853687345264,
   unpack 59 1 518372947598849810,
   unpack 57 1 19477311167754437,
   unpack 55 1 30722606186347120,
   unpack 53 1 330155436653074,
   unpack 50 1 13820157974502,
   unpack 49 1 53382440814000,
   unpack 49 1 90649494802466,
   unpack 49 1 74195904517627,
   unpack 48 1 244686265845907,
   unpack 47 1 8727367270117,
   unpack 47 1 109042184649754,
   unpack 45 1 28468101949357,
   unpack 45 1 7475987053595,
   unpack 47 1 12730707860977,
   unpack 47 1 133429534022526,
   unpack 41 1 450151522425,
   unpack 90 1 124654757071408601492446482,
   unpack 84 1 14609535580963451867544903,
   unpack 79 1 48683378186154606909683,
   unpack 76 1 58206867289485876829701,
   unpack 72 1 918322462942824535628,
   unpack 69 1 496076220187715156116,
   unpack 67 1 33889367067063631677,
   unpack 64 1 18371699699809631137,
   unpack 62 1 598769111080470654,
   unpack 60 1 986096468566602909,
   unpack 58 1 30951129490698398,
   unpack 56 1 70575592445310217,
   unpack 55 1 8197774259194418,
   unpack 53 1 8389166847405272,
   unpack 50 1 1025142874587934,
   unpack 42 1 3380844377999,
   unpack 50 1 1070379553999620,
   unpack 48 1 51827161190637,
   unpack 49 1 44664006123907,
   unpack 48 1 252267434075620,
   unpack 46 1 15926799194272,
   unpack 48 1 51752836481085,
   unpack 47 1 106728392673870,
   unpack 47 1 111071177376351,
   unpack 49 1 133061673017016,
   unpack 47 1 114933763292821,
   unpack 92 1 75553320048734662780788255,
   unpack 83 1 8804977578366613899315901,
   unpack 81 1 431103864490575866076819,
   unpack 77 1 133769848974147378257490,
   unpack 74 1 2818410723355447321123,
   unpack 71 1 1987069721105322231624,
   unpack 68 1 4595604948373717712,
   unpack 66 1 61434771060819617944,
   unpack 64 1 4606644393398778339,
   unpack 61 1 2034558553208751386,
   unpack 59 1 32925565224726825,
   unpack 58 1 238717911808426612,
   unpack 56 1 2197801455346542,
   unpack 55 1 28635881530390035,
   unpack 53 1 1304482208817328,
   unpack 50 1 118868555837875,
   unpack 48 1 254265398306334,
   unpack 50 1 20613639986320,
   unpack 48 1 265400572486131,
   unpack 50 1 892500619734094,
   unpack 49 1 95719926119291,
   unpack 48 1 35728856384325,
   unpack 49 1 478616007578507,
   unpack 47 1 110282436372518,
   unpack 51 1 561293792925625,
   unpack 50 1 1082533158399699,
   unpack 51 1 1885702481584674,
   unpack 95 1 9039773908323010312829574640,
   unpack 83 1 9329467607991700900659020,
   unpack 83 1 862318664420805500694927,
   unpack 79 1 597617351276430560591376,
   unpack 76 1 1928698481556939253866,
   unpack 73 1 8545559127110607722189,
   unpack 70 1 48052230179481787436,
   unpack 68 1 236953496941710657128,
   unpack 66 1 17296736591963347114,
   unpack 63 1 8519498188747603092,
   unpack 62 1 957907965648912458,
   unpack 60 1 1139772876832083430,
   unpack 59 1 22731958130787485,
   unpack 58 1 242443329211632501,
   unpack 57 1 30724641014458306,
   unpack 56 1 62834907085089237,
   unpack 56 1 12623645952445352,
   unpack 56 1 62496297117888666,
   unpack 56 1 7038019644992379,
   unpack 56 1 65225713004417904,
   unpack 56 1 7708162340025542,
   unpack 56 1 62850050953137217,
   unpack 56 1 9980860891999292,
   unpack 56 1 63335990595333254,
   unpack 56 1 8447794874907965,
   unpack 56 1 66068962184968158,
   unpack 57 1 28173247591871828,
   unpack 57 1 132803867337253376]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 71 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 71 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 71 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 71 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 71 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 71 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 71 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 71 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 71 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 71 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 71 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 71 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 71 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 71 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 71 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 71 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 71 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 71 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 71 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 71 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 71 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 71 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 71 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 71 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 71 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 71 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 71 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 71 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 71 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 71 := by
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
  · exact line28

end FermionOffset.Pt28s71

namespace FermionOffset.Pt28s72

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def d : Poly := unpack 134 1 20889035741470030830827987437816582766592

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def t : List Poly :=
  [unpack 129 1 111982806074264977846088725244112772063,
   unpack 124 1 5133756886796823250391288242001013188,
   unpack 118 1 250338358480910992327474060048026887,
   unpack 119 1 54524734450404281867418008462847154,
   unpack 110 1 1000627443509384418567403051357305,
   unpack 109 1 140420445620661272841567602991802,
   unpack 115 1 9589136117517770586116912711150241,
   unpack 110 1 1044537529399673541754777947824577,
   unpack 102 1 283184225284470932991206309151,
   unpack 98 1 240445841929713859839030119965,
   unpack 112 1 75967707073744140289120284553452,
   unpack 104 1 3893567130283868708824071690789,
   unpack 101 1 558065783485830600320927286198,
   unpack 96 1 19428935233429589213961013760,
   unpack 93 1 1990969199146729738204789414,
   unpack 109 1 142101376860959014732063354326556,
   unpack 98 1 51045526569042277660701557221,
   unpack 98 1 76660825156661488573446538682,
   unpack 89 1 93800932210493715164204471,
   unpack 90 1 221190787628345204720934047,
   unpack 86 1 61473540656540216173821798,
   unpack 107 1 34766067626809696136659437161700,
   unpack 99 1 633548423945129778697909676796,
   unpack 96 1 17955520323550227055160820720,
   unpack 89 1 47143200395803832842027371,
   unpack 88 1 26764551152010883957199608,
   unpack 82 1 3642518789507716765384783,
   unpack 79 1 138985208277612940621694,
   unpack 103 1 1471599260535938066390900824424,
   unpack 98 1 274617206910933551312003941804,
   unpack 91 1 476104972665485141212642662,
   unpack 89 1 491909130227407612854897934,
   unpack 84 1 358453554748831049441189,
   unpack 82 1 3700974896497949432441948,
   unpack 78 1 259680349868613844528062,
   unpack 75 1 34043386281835995320119,
   unpack 101 1 596131233770262477279008061657,
   unpack 95 1 38850743891196671539549128196,
   unpack 90 1 43579831446019717982589806,
   unpack 86 1 66974904514580400172728771,
   unpack 83 1 12209137031012247807374,
   unpack 73 1 7543686357017855970844,
   unpack 76 1 17537447020745200230956,
   unpack 73 1 770830565688196055102,
   unpack 72 1 1064490039383086504993,
   unpack 98 1 19722495798537978435401277797,
   unpack 93 1 8326878938958309395603795226,
   unpack 86 1 2431233369292766214455034,
   unpack 85 1 35777730817403085961978045,
   unpack 79 1 101677506509605524616405,
   unpack 77 1 139660191963094179506959,
   unpack 72 1 4715006234529135907194,
   unpack 67 1 137482468851547231533,
   unpack 68 1 37409957558794875084,
   unpack 66 1 73571011810424047319,
   unpack 96 1 9249176472173162248420024084,
   unpack 89 1 495930086440534736980068941,
   unpack 86 1 1066731194256994774234699,
   unpack 82 1 3986472772014163472850598,
   unpack 78 1 47869567715141551953819,
   unpack 74 1 14562271398098115863928,
   unpack 70 1 205479040994377209870,
   unpack 67 1 118890619600962105218,
   unpack 67 1 18652174070655684666,
   unpack 65 1 28572637863712626410,
   unpack 62 1 685262721951060828,
   unpack 92 1 906145631738550166213375231,
   unpack 88 1 287430894371000721291388066,
   unpack 84 1 2590328652392902369364965,
   unpack 79 1 582399445787908369708831,
   unpack 76 1 10246992519472924253357,
   unpack 71 1 1900817877281997812484,
   unpack 66 1 7872498239676849420,
   unpack 68 1 243870999840647534909,
   unpack 64 1 1020225911126800784,
   unpack 63 1 8497944902777635098,
   unpack 60 1 182097467026622363,
   unpack 59 1 533620259795858636,
   unpack 85 1 5635413222640005193451306,
   unpack 83 1 7571860270636671374810426,
   unpack 80 1 94391521323387835806566,
   unpack 77 1 150391636703312852812878,
   unpack 74 1 2205449990392707653745,
   unpack 69 1 547163002695035655084,
   unpack 63 1 7063975736308285508,
   unpack 65 1 33254734155510416073,
   unpack 63 1 235656748671977388,
   unpack 61 1 1759603124101822347,
   unpack 59 1 111591130848822908,
   unpack 57 1 128048262632316716,
   unpack 54 1 850574556900606,
   unpack 88 1 53255890458630446391250546,
   unpack 84 1 17370432468836925383147427,
   unpack 80 1 274197497981154167824356,
   unpack 75 1 34948559483125157908239,
   unpack 73 1 1731532171512322290676,
   unpack 67 1 124664116459327146217,
   unpack 65 1 35042774730732640708,
   unpack 64 1 16541164602679452985,
   unpack 62 1 1118008585033924063,
   unpack 60 1 1083683758659216563,
   unpack 58 1 51782190163188500,
   unpack 57 1 110299429283712398,
   unpack 52 1 194932614896922,
   unpack 50 1 79959662617130,
   unpack 88 1 57235930968388676641890979,
   unpack 84 1 16031162774949343811621123,
   unpack 79 1 85016793969509671843656,
   unpack 73 1 9329358308733016233814,
   unpack 71 1 258194235119517494704,
   unpack 68 1 227881418482353548086,
   unpack 62 1 3598467662053859086,
   unpack 59 1 111537047030711911,
   unpack 61 1 366491244157969741,
   unpack 58 1 221853886838440781,
   unpack 57 1 7141396803466797,
   unpack 53 1 8648967749157774,
   unpack 54 1 4333110784356423,
   unpack 51 1 490618553184435,
   unpack 49 1 7120175962274,
   unpack 87 1 5918529595937880256726194,
   unpack 83 1 8439371114326543325428708,
   unpack 78 1 56441044739645950211270,
   unpack 72 1 4687622085093906152107,
   unpack 70 1 97679539686172658650,
   unpack 67 1 130060654843800460657,
   unpack 62 1 3702759730660085673,
   unpack 61 1 2068080307265587971,
   unpack 57 1 15669087379422013,
   unpack 59 1 447977114214788385,
   unpack 55 1 3454727342818160,
   unpack 54 1 16378640181843184,
   unpack 49 1 535111372926055,
   unpack 47 1 133654789711440,
   unpack 50 1 913939949282878,
   unpack 48 1 248566594971639,
   unpack 87 1 15114248636180409170455503,
   unpack 83 1 8335387454765560598855569,
   unpack 78 1 67802556451785390938151,
   unpack 72 1 4503568916400350099939,
   unpack 70 1 253260829772520835916,
   unpack 65 1 5469022707143317423,
   unpack 63 1 496312405858193795,
   unpack 60 1 267410699142604422,
   unpack 59 1 29342646195216906,
   unpack 55 1 2588119156593593,
   unpack 55 1 4737155554387575,
   unpack 50 1 234726898434234,
   unpack 52 1 236943873915436,
   unpack 48 1 59733663071343,
   unpack 50 1 276743727675865,
   unpack 47 1 11841130500462,
   unpack 46 1 6370919127748,
   unpack 87 1 31857416304067676697381136,
   unpack 82 1 4495557089219077270880918,
   unpack 77 1 30176439148770629715276,
   unpack 71 1 2320843238771070507630,
   unpack 68 1 55426102130568249722,
   unpack 63 1 9162969671719595569,
   unpack 62 1 665971414895744086,
   unpack 62 1 3985723781963263213,
   unpack 58 1 22642723598910943,
   unpack 58 1 240841172233758718,
   unpack 55 1 5147464628287477,
   unpack 54 1 15308851924650870,
   unpack 51 1 446397165198439,
   unpack 50 1 863498181052814,
   unpack 48 1 219080837791859,
   unpack 48 1 216325411853675,
   unpack 42 1 4367601933996,
   unpack 47 1 108422121410138,
   unpack 86 1 16424088227625155654896016,
   unpack 81 1 1840769839784978950018278,
   unpack 76 1 12413332350654388825461,
   unpack 69 1 48702815173698720182,
   unpack 67 1 25683465085342352028,
   unpack 65 1 29681743552088835506,
   unpack 62 1 78214085411832764,
   unpack 60 1 1054873491274112963,
   unpack 58 1 5779314458351621,
   unpack 55 1 32961962832793321,
   unpack 55 1 8219071062933867,
   unpack 49 1 463477164670566,
   unpack 51 1 423581074183785,
   unpack 48 1 231957885948684,
   unpack 49 1 128482808244119,
   unpack 44 1 4140566517096,
   unpack 43 1 1797096539215,
   unpack 43 1 8528572849877,
   unpack 45 1 762580239460,
   unpack 84 1 4751987687288461511873295,
   unpack 80 1 928224932709281887336257,
   unpack 74 1 610246672460265591038,
   unpack 68 1 35066852597386780815,
   unpack 68 1 67190218891966594758,
   unpack 65 1 32121594506962610827,
   unpack 63 1 1874134807631029636,
   unpack 61 1 2021635159424900471,
   unpack 59 1 78658355488275735,
   unpack 57 1 136177549410705767,
   unpack 55 1 6983469988078078,
   unpack 53 1 7382683320961599,
   unpack 50 1 172337521701113,
   unpack 49 1 433498004897096,
   unpack 43 1 8759343370790,
   unpack 46 1 58465652755790,
   unpack 44 1 1160417677799,
   unpack 45 1 26659778217721,
   unpack 41 1 1893206096083,
   unpack 43 1 1443957607632,
   unpack 84 1 3543333763166183060153553,
   unpack 80 1 945349061282227419313101,
   unpack 75 1 8225282520812174306861,
   unpack 71 1 1859923006847110973018,
   unpack 68 1 70007293228601135834,
   unpack 63 1 8493518955507036059,
   unpack 63 1 2225715698121601995,
   unpack 60 1 1143234564587285519,
   unpack 59 1 127735068390232231,
   unpack 57 1 109531504946224776,
   unpack 55 1 6327531500250212,
   unpack 52 1 4449977631853852,
   unpack 50 1 76263033920171,
   unpack 48 1 224220067787830,
   unpack 48 1 60231252811241,
   unpack 46 1 55807413316427,
   unpack 45 1 3127213035743,
   unpack 44 1 17550166565493,
   unpack 45 1 4278664341159,
   unpack 40 1 40703214736,
   unpack 43 1 911126191227,
   unpack 85 1 5679672010355219443821706,
   unpack 79 1 525834285901106883819786,
   unpack 75 1 4537771125426170698637,
   unpack 71 1 2261561674065210654440,
   unpack 66 1 12200504450682717973,
   unpack 64 1 15460707165471204603,
   unpack 62 1 452077372451985550,
   unpack 60 1 1075786508075443586,
   unpack 58 1 50507804483476225,
   unpack 56 1 70611501618079786,
   unpack 55 1 8836671591520179,
   unpack 52 1 3986809812888613,
   unpack 48 1 33530198600292,
   unpack 48 1 240341405662821,
   unpack 44 1 1999051270757,
   unpack 46 1 55794074829322,
   unpack 43 1 2049497678552,
   unpack 45 1 33103825924810,
   unpack 44 1 15424325216334,
   unpack 43 1 7809880486132,
   unpack 42 1 4030282823258,
   unpack 42 1 4305035495202,
   unpack 86 1 10960690646851679381536757,
   unpack 79 1 478395342869343519611385,
   unpack 75 1 5665589025491201031579,
   unpack 71 1 1926409910366724526523,
   unpack 65 1 8293058317205547884,
   unpack 65 1 28451677580958714968,
   unpack 62 1 810501592601652940,
   unpack 60 1 1010993640224581427,
   unpack 58 1 70723808988437801,
   unpack 56 1 65325778884733062,
   unpack 54 1 2911700054881280,
   unpack 51 1 1753423372848329,
   unpack 50 1 257539017779431,
   unpack 45 1 6954068300540,
   unpack 46 1 14377269844681,
   unpack 39 1 487317656404,
   unpack 46 1 17159708596005,
   unpack 43 1 1090862095328,
   unpack 43 1 1116221896671,
   unpack 42 1 3817346982262,
   unpack 43 1 1470902769610,
   unpack 42 1 3437619088973,
   unpack 43 1 1905253877244,
   unpack 87 1 36168860515143849634151608,
   unpack 80 1 994049160221833497485996,
   unpack 74 1 2442569987923276408757,
   unpack 68 1 275874452284667232650,
   unpack 66 1 12809141960881464984,
   unpack 64 1 16974951174876461354,
   unpack 61 1 430986029338267715,
   unpack 59 1 539534861021182896,
   unpack 57 1 35883729448303736,
   unpack 55 1 28837185777762935,
   unpack 53 1 1939459038456704,
   unpack 51 1 1778579651195408,
   unpack 50 1 256829225248470,
   unpack 49 1 430208730788089,
   unpack 48 1 41936687167602,
   unpack 47 1 130643984188164,
   unpack 46 1 756037213177,
   unpack 44 1 16012156030673,
   unpack 43 1 1000844133124,
   unpack 43 1 999236645926,
   unpack 42 1 64748082195,
   unpack 44 1 14985021097197,
   unpack 45 1 7761666117773,
   unpack 45 1 26560343765848,
   unpack 87 1 18160595426372947384939488,
   unpack 80 1 1068049757558486389961086,
   unpack 73 1 2294690237429044621698,
   unpack 68 1 39731610520084685000,
   unpack 67 1 8536883633287199986,
   unpack 64 1 14096684633315392581,
   unpack 61 1 264749185345478373,
   unpack 61 1 1810518739867490264,
   unpack 57 1 20186928823567010,
   unpack 56 1 71411892256571881,
   unpack 52 1 610515625791812,
   unpack 52 1 3990543237657055,
   unpack 47 1 23665696710068,
   unpack 48 1 218483245049233,
   unpack 47 1 129189414626203,
   unpack 45 1 1705001295054,
   unpack 43 1 669817302492,
   unpack 44 1 17033492472412,
   unpack 44 1 2983179860230,
   unpack 41 1 278727792456,
   unpack 43 1 7837583597428,
   unpack 42 1 574135833511,
   unpack 44 1 3734587027907,
   unpack 43 1 7493314449412,
   unpack 44 1 15606970934236,
   unpack 88 1 75265898016520388909157366,
   unpack 78 1 297797787177137953537809,
   unpack 77 1 21354707795510648577269,
   unpack 72 1 4570195295328746701768,
   unpack 68 1 17412861459409705798,
   unpack 64 1 14197045280905489139,
   unpack 63 1 367717666734114742,
   unpack 60 1 882600557671594622,
   unpack 58 1 29638501594946539,
   unpack 57 1 114723494274660111,
   unpack 55 1 8848576743236308,
   unpack 53 1 7049143317980333,
   unpack 52 1 366920258097236,
   unpack 49 1 543036011442655,
   unpack 48 1 227094828712741,
   unpack 47 1 34596697435055,
   unpack 48 1 213543418467075,
   unpack 47 1 116070958619375,
   unpack 45 1 34921173835390,
   unpack 46 1 66047599287708,
   unpack 45 1 29601065340748,
   unpack 40 1 121215583020,
   unpack 45 1 27753628003055,
   unpack 42 1 399346852620,
   unpack 47 1 27742969550183,
   unpack 46 1 10756176701288,
   unpack 88 1 20870714465244907652860943,
   unpack 81 1 1819927541110309213997518,
   unpack 79 1 78336647382978906615884,
   unpack 75 1 31903791791066695709980,
   unpack 70 1 159918280295580393824,
   unpack 67 1 130165101232153375401,
   unpack 65 1 1526232438305759931,
   unpack 60 1 1055305476353563882,
   unpack 57 1 1961074606142361,
   unpack 58 1 282953349366139112,
   unpack 56 1 17010354903199544,
   unpack 54 1 15593478444482361,
   unpack 52 1 281879819668470,
   unpack 50 1 1042825386754299,
   unpack 49 1 55815862644663,
   unpack 48 1 67640319493270,
   unpack 48 1 43864777348869,
   unpack 48 1 53879655583021,
   unpack 46 1 55385240108038,
   unpack 45 1 28388608405411,
   unpack 47 1 22856628661409,
   unpack 46 1 1400027127839,
   unpack 45 1 32035023585953,
   unpack 46 1 65268212947590,
   unpack 45 1 31154843992121,
   unpack 47 1 119883617744706,
   unpack 49 1 462135245614739,
   unpack 89 1 10115665977291634980746937,
   unpack 84 1 15928189665745445940878520,
   unpack 81 1 535213153521579074884302,
   unpack 77 1 120333278424143027499358,
   unpack 72 1 1022312407761060232231,
   unpack 69 1 478327402834178887489,
   unpack 67 1 16092002790229881545,
   unpack 61 1 2240387232395811976,
   unpack 62 1 1131271425798594489,
   unpack 60 1 1045460887667826709,
   unpack 56 1 3322004494660239,
   unpack 57 1 131186292973648317,
   unpack 56 1 10715545220663924,
   unpack 54 1 17091576692948723,
   unpack 54 1 3155901064786678,
   unpack 53 1 7642226071298454,
   unpack 52 1 333891523338439,
   unpack 51 1 2012356508318800,
   unpack 53 1 1988993743469489,
   unpack 52 1 3432997733302968,
   unpack 53 1 1944948941452485,
   unpack 52 1 4499872443138599,
   unpack 52 1 229008904800933,
   unpack 52 1 4093893757812426,
   unpack 51 1 69513338036003,
   unpack 52 1 4477442568103196,
   unpack 53 1 1665383565029937,
   unpack 54 1 15798972215773010]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line0 : Series.rowCheck 28 72 d t 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line1 : Series.rowCheck 28 72 d t 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line2 : Series.rowCheck 28 72 d t 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line3 : Series.rowCheck 28 72 d t 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line4 : Series.rowCheck 28 72 d t 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line5 : Series.rowCheck 28 72 d t 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line6 : Series.rowCheck 28 72 d t 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line7 : Series.rowCheck 28 72 d t 7 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line8 : Series.rowCheck 28 72 d t 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line9 : Series.rowCheck 28 72 d t 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line10 : Series.rowCheck 28 72 d t 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line11 : Series.rowCheck 28 72 d t 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line12 : Series.rowCheck 28 72 d t 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line13 : Series.rowCheck 28 72 d t 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line14 : Series.rowCheck 28 72 d t 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line15 : Series.rowCheck 28 72 d t 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line16 : Series.rowCheck 28 72 d t 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line17 : Series.rowCheck 28 72 d t 17 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line18 : Series.rowCheck 28 72 d t 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line19 : Series.rowCheck 28 72 d t 19 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line20 : Series.rowCheck 28 72 d t 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line21 : Series.rowCheck 28 72 d t 21 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line22 : Series.rowCheck 28 72 d t 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line23 : Series.rowCheck 28 72 d t 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line24 : Series.rowCheck 28 72 d t 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line25 : Series.rowCheck 28 72 d t 25 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line26 : Series.rowCheck 28 72 d t 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line27 : Series.rowCheck 28 72 d t 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line28 : Series.rowCheck 28 72 d t 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Certified 28 72 := by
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
  · exact line28

end FermionOffset.Pt28s72

