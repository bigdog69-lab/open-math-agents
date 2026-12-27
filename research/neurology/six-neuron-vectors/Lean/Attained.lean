import Examples
import DataA1
import DataA2
import DataA3
import DataB1
import DataB2

/-! Upper bounds in real Euclidean space. -/

namespace NeuralPoly
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem agreesA11 : codeA11 = decode wordsA11 := by decide +kernel

theorem jointA11 : JointAt codeA11 3 := by
  rw [agreesA11]
  exact joint_upper exactOpenA11 exactClosedA11
    (by rw [← agreesA11]; unfold AllUsed codeA11; decide +kernel)

theorem flatA11 : ClosedAt codeA11 2 := by
  have h : codeA11 = decode wordsFA11 := by rw [agreesA11]; rfl
  rw [h]
  exact closed_upper exactClosedFA11

theorem agreesA12 : codeA12 = decode wordsA12 := by decide +kernel

theorem jointA12 : JointAt codeA12 2 := by
  rw [agreesA12]
  exact joint_upper exactOpenA12 exactClosedA12
    (by rw [← agreesA12]; unfold AllUsed codeA12; decide +kernel)

theorem agreesA13 : codeA13 = decode wordsA13 := by decide +kernel

theorem jointA13 : JointAt codeA13 2 := by
  rw [agreesA13]
  exact joint_upper exactOpenA13 exactClosedA13
    (by rw [← agreesA13]; unfold AllUsed codeA13; decide +kernel)

theorem agreesA14 : codeA14 = decode wordsA14 := by decide +kernel

theorem jointA14 : JointAt codeA14 2 := by
  rw [agreesA14]
  exact joint_upper exactOpenA14 exactClosedA14
    (by rw [← agreesA14]; unfold AllUsed codeA14; decide +kernel)

theorem agreesA15 : codeA15 = decode wordsA15 := by decide +kernel

theorem jointA15 : JointAt codeA15 2 := by
  rw [agreesA15]
  exact joint_upper exactOpenA15 exactClosedA15
    (by rw [← agreesA15]; unfold AllUsed codeA15; decide +kernel)

theorem agreesA16 : codeA16 = decode wordsA16 := by decide +kernel

theorem jointA16 : JointAt codeA16 3 := by
  rw [agreesA16]
  exact joint_upper exactOpenA16 exactClosedA16
    (by rw [← agreesA16]; unfold AllUsed codeA16; decide +kernel)

theorem flatA16 : ClosedAt codeA16 2 := by
  have h : codeA16 = decode wordsFA16 := by rw [agreesA16]; rfl
  rw [h]
  exact closed_upper exactClosedFA16

theorem agreesA17 : codeA17 = decode wordsA17 := by decide +kernel

theorem jointA17 : JointAt codeA17 2 := by
  rw [agreesA17]
  exact joint_upper exactOpenA17 exactClosedA17
    (by rw [← agreesA17]; unfold AllUsed codeA17; decide +kernel)

theorem agreesA18 : codeA18 = decode wordsA18 := by decide +kernel

theorem jointA18 : JointAt codeA18 2 := by
  rw [agreesA18]
  exact joint_upper exactOpenA18 exactClosedA18
    (by rw [← agreesA18]; unfold AllUsed codeA18; decide +kernel)

theorem agreesA19 : codeA19 = decode wordsA19 := by decide +kernel

theorem jointA19 : JointAt codeA19 2 := by
  rw [agreesA19]
  exact joint_upper exactOpenA19 exactClosedA19
    (by rw [← agreesA19]; unfold AllUsed codeA19; decide +kernel)

theorem agreesA110 : codeA110 = decode wordsA110 := by decide +kernel

theorem jointA110 : JointAt codeA110 3 := by
  rw [agreesA110]
  exact joint_upper exactOpenA110 exactClosedA110
    (by rw [← agreesA110]; unfold AllUsed codeA110; decide +kernel)

theorem flatA110 : ClosedAt codeA110 2 := by
  have h : codeA110 = decode wordsFA110 := by rw [agreesA110]; rfl
  rw [h]
  exact closed_upper exactClosedFA110

theorem agreesA21 : codeA21 = decode wordsA21 := by decide +kernel

theorem jointA21 : JointAt codeA21 2 := by
  rw [agreesA21]
  exact joint_upper exactOpenA21 exactClosedA21
    (by rw [← agreesA21]; unfold AllUsed codeA21; decide +kernel)

theorem agreesA22 : codeA22 = decode wordsA22 := by decide +kernel

theorem jointA22 : JointAt codeA22 2 := by
  rw [agreesA22]
  exact joint_upper exactOpenA22 exactClosedA22
    (by rw [← agreesA22]; unfold AllUsed codeA22; decide +kernel)

theorem agreesA23 : codeA23 = decode wordsA23 := by decide +kernel

theorem jointA23 : JointAt codeA23 2 := by
  rw [agreesA23]
  exact joint_upper exactOpenA23 exactClosedA23
    (by rw [← agreesA23]; unfold AllUsed codeA23; decide +kernel)

theorem agreesA24 : codeA24 = decode wordsA24 := by decide +kernel

theorem jointA24 : JointAt codeA24 3 := by
  rw [agreesA24]
  exact joint_upper exactOpenA24 exactClosedA24
    (by rw [← agreesA24]; unfold AllUsed codeA24; decide +kernel)

theorem flatA24 : ClosedAt codeA24 2 := by
  have h : codeA24 = decode wordsFA24 := by rw [agreesA24]; rfl
  rw [h]
  exact closed_upper exactClosedFA24

theorem agreesA25 : codeA25 = decode wordsA25 := by decide +kernel

theorem jointA25 : JointAt codeA25 3 := by
  rw [agreesA25]
  exact joint_upper exactOpenA25 exactClosedA25
    (by rw [← agreesA25]; unfold AllUsed codeA25; decide +kernel)

theorem flatA25 : ClosedAt codeA25 2 := by
  have h : codeA25 = decode wordsFA25 := by rw [agreesA25]; rfl
  rw [h]
  exact closed_upper exactClosedFA25

theorem agreesA26 : codeA26 = decode wordsA26 := by decide +kernel

theorem jointA26 : JointAt codeA26 2 := by
  rw [agreesA26]
  exact joint_upper exactOpenA26 exactClosedA26
    (by rw [← agreesA26]; unfold AllUsed codeA26; decide +kernel)

theorem agreesA27 : codeA27 = decode wordsA27 := by decide +kernel

theorem jointA27 : JointAt codeA27 3 := by
  rw [agreesA27]
  exact joint_upper exactOpenA27 exactClosedA27
    (by rw [← agreesA27]; unfold AllUsed codeA27; decide +kernel)

theorem flatA27 : ClosedAt codeA27 2 := by
  have h : codeA27 = decode wordsFA27 := by rw [agreesA27]; rfl
  rw [h]
  exact closed_upper exactClosedFA27

theorem agreesA28 : codeA28 = decode wordsA28 := by decide +kernel

theorem jointA28 : JointAt codeA28 2 := by
  rw [agreesA28]
  exact joint_upper exactOpenA28 exactClosedA28
    (by rw [← agreesA28]; unfold AllUsed codeA28; decide +kernel)

theorem agreesA29 : codeA29 = decode wordsA29 := by decide +kernel

theorem jointA29 : JointAt codeA29 3 := by
  rw [agreesA29]
  exact joint_upper exactOpenA29 exactClosedA29
    (by rw [← agreesA29]; unfold AllUsed codeA29; decide +kernel)

theorem flatA29 : ClosedAt codeA29 2 := by
  have h : codeA29 = decode wordsFA29 := by rw [agreesA29]; rfl
  rw [h]
  exact closed_upper exactClosedFA29

theorem agreesA210 : codeA210 = decode wordsA210 := by decide +kernel

theorem jointA210 : JointAt codeA210 2 := by
  rw [agreesA210]
  exact joint_upper exactOpenA210 exactClosedA210
    (by rw [← agreesA210]; unfold AllUsed codeA210; decide +kernel)

theorem agreesA31 : codeA31 = decode wordsA31 := by decide +kernel

theorem jointA31 : JointAt codeA31 2 := by
  rw [agreesA31]
  exact joint_upper exactOpenA31 exactClosedA31
    (by rw [← agreesA31]; unfold AllUsed codeA31; decide +kernel)

theorem agreesA32 : codeA32 = decode wordsA32 := by decide +kernel

theorem jointA32 : JointAt codeA32 2 := by
  rw [agreesA32]
  exact joint_upper exactOpenA32 exactClosedA32
    (by rw [← agreesA32]; unfold AllUsed codeA32; decide +kernel)

theorem agreesA33 : codeA33 = decode wordsA33 := by decide +kernel

theorem jointA33 : JointAt codeA33 2 := by
  rw [agreesA33]
  exact joint_upper exactOpenA33 exactClosedA33
    (by rw [← agreesA33]; unfold AllUsed codeA33; decide +kernel)

theorem agreesA34 : codeA34 = decode wordsA34 := by decide +kernel

theorem openA34 : OpenAt codeA34 2 := by
  rw [agreesA34]
  exact open_upper exactOpenA34

theorem agreesA35 : codeA35 = decode wordsA35 := by decide +kernel

theorem jointA35 : JointAt codeA35 3 := by
  rw [agreesA35]
  exact joint_upper exactOpenA35 exactClosedA35
    (by rw [← agreesA35]; unfold AllUsed codeA35; decide +kernel)

theorem flatA35 : ClosedAt codeA35 2 := by
  have h : codeA35 = decode wordsFA35 := by rw [agreesA35]; rfl
  rw [h]
  exact closed_upper exactClosedFA35

theorem agreesA36 : codeA36 = decode wordsA36 := by decide +kernel

theorem jointA36 : JointAt codeA36 2 := by
  rw [agreesA36]
  exact joint_upper exactOpenA36 exactClosedA36
    (by rw [← agreesA36]; unfold AllUsed codeA36; decide +kernel)

theorem agreesA37 : codeA37 = decode wordsA37 := by decide +kernel

theorem jointA37 : JointAt codeA37 3 := by
  rw [agreesA37]
  exact joint_upper exactOpenA37 exactClosedA37
    (by rw [← agreesA37]; unfold AllUsed codeA37; decide +kernel)

theorem agreesA38 : codeA38 = decode wordsA38 := by decide +kernel

theorem jointA38 : JointAt codeA38 2 := by
  rw [agreesA38]
  exact joint_upper exactOpenA38 exactClosedA38
    (by rw [← agreesA38]; unfold AllUsed codeA38; decide +kernel)

theorem agreesA39 : codeA39 = decode wordsA39 := by decide +kernel

theorem jointA39 : JointAt codeA39 2 := by
  rw [agreesA39]
  exact joint_upper exactOpenA39 exactClosedA39
    (by rw [← agreesA39]; unfold AllUsed codeA39; decide +kernel)

theorem agreesA310 : codeA310 = decode wordsA310 := by decide +kernel

theorem jointA310 : JointAt codeA310 3 := by
  rw [agreesA310]
  exact joint_upper exactOpenA310 exactClosedA310
    (by rw [← agreesA310]; unfold AllUsed codeA310; decide +kernel)

theorem flatA310 : ClosedAt codeA310 2 := by
  have h : codeA310 = decode wordsFA310 := by rw [agreesA310]; rfl
  rw [h]
  exact closed_upper exactClosedFA310

theorem agreesB11 : codeB11 = decode wordsB11 := by decide +kernel

theorem jointB11 : JointAt codeB11 3 := by
  rw [agreesB11]
  exact joint_upper exactOpenB11 exactClosedB11
    (by rw [← agreesB11]; unfold AllUsed codeB11; decide +kernel)

theorem flatB11 : ClosedAt codeB11 2 := by
  have h : codeB11 = decode wordsFB11 := by rw [agreesB11]; rfl
  rw [h]
  exact closed_upper exactClosedFB11

theorem agreesB12 : codeB12 = decode wordsB12 := by decide +kernel

theorem openB12 : OpenAt codeB12 2 := by
  rw [agreesB12]
  exact open_upper exactOpenB12

theorem agreesB13 : codeB13 = decode wordsB13 := by decide +kernel

theorem jointB13 : JointAt codeB13 2 := by
  rw [agreesB13]
  exact joint_upper exactOpenB13 exactClosedB13
    (by rw [← agreesB13]; unfold AllUsed codeB13; decide +kernel)

theorem agreesB14 : codeB14 = decode wordsB14 := by decide +kernel

theorem jointB14 : JointAt codeB14 2 := by
  rw [agreesB14]
  exact joint_upper exactOpenB14 exactClosedB14
    (by rw [← agreesB14]; unfold AllUsed codeB14; decide +kernel)

theorem agreesB15 : codeB15 = decode wordsB15 := by decide +kernel

theorem jointB15 : JointAt codeB15 3 := by
  rw [agreesB15]
  exact joint_upper exactOpenB15 exactClosedB15
    (by rw [← agreesB15]; unfold AllUsed codeB15; decide +kernel)

theorem agreesB16 : codeB16 = decode wordsB16 := by decide +kernel

theorem jointB16 : JointAt codeB16 2 := by
  rw [agreesB16]
  exact joint_upper exactOpenB16 exactClosedB16
    (by rw [← agreesB16]; unfold AllUsed codeB16; decide +kernel)

theorem agreesB17 : codeB17 = decode wordsB17 := by decide +kernel

theorem jointB17 : JointAt codeB17 3 := by
  rw [agreesB17]
  exact joint_upper exactOpenB17 exactClosedB17
    (by rw [← agreesB17]; unfold AllUsed codeB17; decide +kernel)

theorem agreesB18 : codeB18 = decode wordsB18 := by decide +kernel

theorem jointB18 : JointAt codeB18 3 := by
  rw [agreesB18]
  exact joint_upper exactOpenB18 exactClosedB18
    (by rw [← agreesB18]; unfold AllUsed codeB18; decide +kernel)

theorem agreesB19 : codeB19 = decode wordsB19 := by decide +kernel

theorem jointB19 : JointAt codeB19 3 := by
  rw [agreesB19]
  exact joint_upper exactOpenB19 exactClosedB19
    (by rw [← agreesB19]; unfold AllUsed codeB19; decide +kernel)

theorem agreesB110 : codeB110 = decode wordsB110 := by decide +kernel

theorem jointB110 : JointAt codeB110 3 := by
  rw [agreesB110]
  exact joint_upper exactOpenB110 exactClosedB110
    (by rw [← agreesB110]; unfold AllUsed codeB110; decide +kernel)

theorem agreesB21 : codeB21 = decode wordsB21 := by decide +kernel

theorem jointB21 : JointAt codeB21 2 := by
  rw [agreesB21]
  exact joint_upper exactOpenB21 exactClosedB21
    (by rw [← agreesB21]; unfold AllUsed codeB21; decide +kernel)

theorem agreesB22 : codeB22 = decode wordsB22 := by decide +kernel

theorem jointB22 : JointAt codeB22 2 := by
  rw [agreesB22]
  exact joint_upper exactOpenB22 exactClosedB22
    (by rw [← agreesB22]; unfold AllUsed codeB22; decide +kernel)

theorem agreesB23 : codeB23 = decode wordsB23 := by decide +kernel

theorem openB23 : OpenAt codeB23 3 := by
  rw [agreesB23]
  exact open_upper exactOpenB23

theorem agreesB24 : codeB24 = decode wordsB24 := by decide +kernel

theorem agreesB25 : codeB25 = decode wordsB25 := by decide +kernel

theorem jointB25 : JointAt codeB25 2 := by
  rw [agreesB25]
  exact joint_upper exactOpenB25 exactClosedB25
    (by rw [← agreesB25]; unfold AllUsed codeB25; decide +kernel)

theorem agreesB26 : codeB26 = decode wordsB26 := by decide +kernel

theorem jointB26 : JointAt codeB26 3 := by
  rw [agreesB26]
  exact joint_upper exactOpenB26 exactClosedB26
    (by rw [← agreesB26]; unfold AllUsed codeB26; decide +kernel)

theorem agreesB27 : codeB27 = decode wordsB27 := by decide +kernel

theorem agreesB28 : codeB28 = decode wordsB28 := by decide +kernel

theorem jointB28 : JointAt codeB28 3 := by
  rw [agreesB28]
  exact joint_upper exactOpenB28 exactClosedB28
    (by rw [← agreesB28]; unfold AllUsed codeB28; decide +kernel)

theorem agreesB29 : codeB29 = decode wordsB29 := by decide +kernel

theorem openB29 : OpenAt codeB29 3 := by
  rw [agreesB29]
  exact open_upper exactOpenB29

theorem agreesB210 : codeB210 = decode wordsB210 := by decide +kernel

theorem jointB210 : JointAt codeB210 2 := by
  rw [agreesB210]
  exact joint_upper exactOpenB210 exactClosedB210
    (by rw [← agreesB210]; unfold AllUsed codeB210; decide +kernel)

end NeuralPoly
