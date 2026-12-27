import OMAReductions.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R1

-- Credit: @bigdog69-lab
-- Source: https://arxiv.org/abs/2612.04745, Question 7.1 at degree three.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a433612d07e579d90a9c704e6513c38dd1e215e8/reductions/minimum-wiener-cubic-diameter-plus-one.R1.H2.R1.lean (via LTS Wiki)
-- Credit: @drdedge for the ball estimates, layer and pole calculations,
-- and packed adjacency checker in the preceding reduction.

/-!
# Eleven cubic comparison graphs

The three neighbors of vertex i are given by the i-th group of six
digits. The packed checker from the previous reduction now also returns
a bound on diameter. Each displayed order is checked by the kernel.
-/

namespace CubicComparisonTables
open OMA.S_minimum_wiener_cubic_diameter_plus_one SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)}
open OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R1

/-- A reachable vertex j is marked by the bit at position 7j.
Modulo 127 each mark contributes one since 2^7 = 128. Thus the remainder
is a certified lower bound for the size of the marked set. -/
lemma count_marks (m : ℕ) (s : Finset (Fin n))
    (h : ∀ i, m.testBit i → ∃ v ∈ s, 7 * v.val = i) : m % 127 ≤ #s := by
  have sub : m.bitIndices.toFinset ⊆ s.image (fun v => 7 * v.val) := by
    intro i hi
    exact mem_image.mpr (h i (Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi)))
  have hm : (∑ i ∈ m.bitIndices.toFinset, 2 ^ i) ≡
      (∑ _i ∈ m.bitIndices.toFinset, 1) [MOD 127] := by
    apply Nat.ModEq.sum
    intro i hi
    obtain ⟨v, _, rfl⟩ := mem_image.mp (sub hi)
    rw [pow_mul]
    simpa only [one_pow] using (show (2 : ℕ)^7 ≡ 1 [MOD 127] by decide).pow v.val
  rw [List.sum_toFinset _ Nat.bitIndices_nodup, Nat.sum_map_two_pow_bitIndices] at hm
  simp only [sum_const, smul_eq_mul, mul_one] at hm
  exact le_trans (le_of_eq hm) ((Nat.mod_le _ _).trans ((card_le_card sub).trans card_image_le))

/-- In base 100, the three successive digits for vertex i are the
labels of its neighbours in increasing order. Read from left to right
starting at vertex zero. The underscores separate vertices.
Starting at a vertex, form the bit mask of its ball from those of its
neighbours. The final masks certify connectivity. The earlier ones bound
the total distance by the layer formula. -/
lemma table [NeZero n] (r W data : ℕ) (valid :
    let row := fun i : Fin n => data / 1_000_000 ^ (n - 1 - i.val) % 1_000_000
    let a := fun i => Fin.ofNat n (row i / 10_000)
    let b := fun i => Fin.ofNat n (row i / 100 % 100)
    let c := fun i => Fin.ofNat n (row i % 100)
    (∀ i, a i < b i ∧ b i < c i ∧ i ≠ a i ∧ i ≠ b i ∧ i ≠ c i ∧
      (i = a (a i) ∨ i = b (a i) ∨ i = c (a i)) ∧
      (i = a (b i) ∨ i = b (b i) ∨ i = c (b i)) ∧
      (i = a (c i) ∨ i = b (c i) ∨ i = c (c i))) ∧
    (let atIndex := fun (f : Fin n → ℕ) (i : Fin n) =>
      Nat.rec (motive := fun _ => ℕ) (f 0) (fun j _ => f (Fin.ofNat n (j+1))) i.val
    let mark : ℕ → Fin n → ℕ := Nat.rec (motive := fun _ => Fin n → ℕ)
      (atIndex fun v => 2 ^ (7 * v.val))
      (fun _ prev => atIndex fun v =>
        2 ^ (7 * v.val) ||| prev (a v) ||| prev (b v) ||| prev (c v))
    (∀ u, n ≤ mark r u % 127) ∧
    n * (n * r) ≤ W + ∑ u, ∑ k ∈ range r, mark k u % 127)) :
    ∃ G : SimpleGraph (Fin n), ConnCubic G ∧ G.diam ≤ r ∧ (∑ i, ∑ j, G.dist i j) ≤ W := by
  let row := fun i : Fin n => data / 1_000_000 ^ (n - 1 - i.val) % 1_000_000
  let a := fun i => Fin.ofNat n (row i / 10_000)
  let b := fun i => Fin.ofNat n (row i / 100 % 100)
  let c := fun i => Fin.ofNat n (row i % 100)
  obtain ⟨rows,check⟩ := valid
  let K : SimpleGraph (Fin n) := {
    Adj i j := j = a i ∨ j = b i ∨ j = c i
    symm := ⟨by
      intro i j hij
      obtain ⟨_, _, _, _, _, ha, hb, hc⟩ := rows i
      rcases hij with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc⟩
    loopless := ⟨by
      intro i h
      obtain ⟨_, _, ha, hb, hc, _⟩ := rows i
      exact h.elim ha (Or.rec hb hc)⟩ }
  let atIndex := fun (f : Fin n → ℕ) (i : Fin n) =>
    Nat.rec (motive := fun _ => ℕ) (f 0) (fun j _ => f (Fin.ofNat n (j+1))) i.val
  let mark : ℕ → Fin n → ℕ := Nat.rec (motive := fun _ => Fin n → ℕ)
    (atIndex fun v => 2 ^ (7 * v.val))
    (fun _ prev => atIndex fun v =>
      2 ^ (7 * v.val) ||| prev (a v) ||| prev (b v) ||| prev (c v))
  -- Force the index first so routes to the same vertex share kernel reductions.
  have idx (f : Fin n → ℕ) (i : Fin n) : atIndex f i = f i := by
    obtain ⟨_ | i, h⟩ := i
    · rfl
    change f (Fin.ofNat n (i+1)) = f ⟨i+1,h⟩
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt h)
  have seen (k : ℕ) (i : Fin n) (l : ℕ) (hl : (mark k i).testBit l) :
      ∃ j : Fin n, (K.Reachable i j ∧ K.dist i j ≤ k) ∧ 7 * j.val = l := by
    induction k generalizing i with
    | zero =>
      have eq : mark 0 i = 2 ^ (7 * i.val) := idx (fun v => 2 ^ (7 * v.val)) i
      rw [eq] at hl
      rw [Nat.testBit_two_pow] at hl
      exact ⟨i, ⟨.refl i, (SimpleGraph.dist_self).le⟩, of_decide_eq_true hl⟩
    | succ k ih =>
      have via (t : Fin n) (e : K.Adj i t) (ht : (mark k t).testBit l) :
          ∃ j : Fin n, (K.Reachable i j ∧ K.dist i j ≤ k+1) ∧ 7 * j.val = l := by
        obtain ⟨j, ⟨p, h⟩, eq⟩ := ih t ht
        refine ⟨j, ⟨e.reachable.trans p, ?_⟩, eq⟩
        exact (e.reachable.dist_triangle_left j).trans (by rw [dist_eq_one_iff_adj.mpr e]; omega)
      have eq : mark (k+1) i = 2 ^ (7 * i.val) ||| mark k (a i) ||| mark k (b i) |||
          mark k (c i) := idx (fun v => 2 ^ (7 * v.val) |||
            mark k (a v) ||| mark k (b v) ||| mark k (c v)) i
      rw [eq] at hl
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hl
      rcases hl with ((eq | ha) | hb) | hc
      · exact ⟨i, ⟨.refl i, by simp⟩, eq⟩
      · exact via _ (.inl rfl) ha
      · exact via _ (.inr (.inl rfl)) hb
      · exact via _ (.inr (.inr rfl)) hc
  have cover (i j : Fin n) : K.Reachable i j ∧ K.dist i j ≤ r := by
    let s := univ.filter fun v => K.Reachable i v ∧ K.dist i v ≤ r
    have sub : n ≤ #s := by
      refine (check.1 i).trans (count_marks _ _ ?_)
      intro l hl
      obtain ⟨v, hv, eq⟩ := seen r i l hl
      exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, eq⟩
    have full : s = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simpa using sub)
    exact (mem_filter.mp (show j ∈ s from full.symm ▸ mem_univ j)).2
  refine ⟨K, ⟨⟨fun i j => (cover i j).1⟩, ?_⟩, ?_, ?_⟩
  · intro i
    obtain ⟨hab, hbc, _⟩ := rows i
    change a i < b i at hab
    change b i < c i at hbc
    rw [← card_neighborFinset_eq_degree]
    trans #({a i, b i, c i} : Finset (Fin n))
    · congr 1
      ext j
      simp only [mem_neighborFinset, mem_insert, mem_singleton]
      rfl
    · simp [hab.ne, hbc.ne, (hab.trans hbc).ne]
  · obtain ⟨u,v,h⟩ := K.exists_dist_eq_diam
    exact h ▸ (cover u v).2
  · have bound : (∑ i, ∑ k ∈ range r, mark k i % 127) ≤
        ∑ i, ∑ k ∈ range r, #{j | K.dist i j ≤ k} := by
      refine sum_le_sum fun i _ => sum_le_sum fun k _ => count_marks _ _ ?_
      intro l hl
      obtain ⟨v, hv, eq⟩ := seen k i l hl
      exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv.2⟩, eq⟩
    have zero : (∑ i, ∑ j, (K.dist i j - r)) = 0 :=
      sum_eq_zero fun i _ => sum_eq_zero fun j _ => Nat.sub_eq_zero_of_le (cover i j).2
    have eq := layers K r
    rw [zero, add_zero] at eq
    exact Nat.le_of_add_le_add_right (eq.trans_le (check.2.trans (Nat.add_le_add_left bound W)))


set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness46 :
    ∃ G : SimpleGraph (Fin 46), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 6906 := by
  exact table 6 6906
    (((014044_004145_030723_020622_051034_041135_033243_023342_162833_172932_041945_051844 * 1_000_000^12 +
      142137_152036_122325_132224_081938_091839_111724_101625_132740_122641_031545_021444) * 1_000_000^12 +
      151828_141929_213543_203442_082437_092536_323437_333536_060930_070831_042730_052631) * 1_000_000^10 +
      132931_122830_164043_174142_002038_012139_072739_062638_001123_011022)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness48 :
    ∃ G : SimpleGraph (Fin 48), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 7626 := by
  exact table 6 7626
    (((073536_174345_052944_092547_061926_021532_042238_001014_323847_032728_072038_334247 * 1_000_000^12 +
      143940_163243_071224_052124_133036_011925_344042_041721_103345_151946_062334_222830) * 1_000_000^12 +
      141528_031735_043139_093739_092324_023745_162331_263033_050813_112031_182244_002544) * 1_000_000^12 +
      001641_272941_060810_122627_121843_363746_111846_011340_023435_012029_214142_030811)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness52 :
    ∃ G : SimpleGraph (Fin 52), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 9256 := by
  exact table 6 9256
    ((((324048_032326_284951_012125_111823_111329_071630_061436_193436_162233_142043_040545 * 1_000_000^12 +
      333845_054249_071025_182435_060917_162937_041530_083844_103241_034247_093941_010439) * 1_000_000^12 +
      154650_031427_012837_253135_022632_051731_061840_272948_002028_091251_083948_152751) * 1_000_000^12 +
      070849_172644_121947_222334_003047_202246_132146_104550_193750_111243_244142_213840) * 1_000_000^4 +
      003134_021336_244344_023335)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness54 :
    ∃ G : SimpleGraph (Fin 54), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 10136 := by
  exact table 6 10136
    ((((092936_081018_395053_132335_050835_041245_144344_161940_010416_002845_011541_313448 * 1_000_000^12 +
      052630_031746_061733_102551_070821_131422_012932_072838_303942_164448_173151_033438) * 1_000_000^12 +
      414246_152749_123347_253644_091952_001839_122049_112245_183334_142632_112332_030453) * 1_000_000^12 +
      002737_364647_192349_022029_074750_102452_202448_065253_062127_050931_132437_263740) * 1_000_000^6 +
      112142_253038_024051_152250_284143_023543)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness56 :
    ∃ G : SimpleGraph (Fin 56), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 11054 := by
  exact table 6 11054
    ((((152332_244146_043948_044044_020335_233339_133137_123234_183448_222639_222847_252955 * 1_000_000^12 +
      074243_064749_162750_002840_142049_324649_083031_343653_162630_243338_091053_000545) * 1_000_000^12 +
      012151_114648_092043_142954_101529_112728_182051_061845_000717_052150_070819_044254) * 1_000_000^12 +
      194450_064455_214247_020509_031551_015253_123538_122655_033637_233152_011725_101338) * 1_000_000^8 +
      020825_131617_143336_243040_414554_192241_273552_113743)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness64 :
    ∃ G : SimpleGraph (Fin 64), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 15184 := by
  exact table 6 15184
    (((((223235_214260_175153_272938_242836_152452_084454_133040_061550_305361_121655_223457 * 1_000_000^12 +
      104758_071621_203762_050821_101329_025559_253258_485163_143360_011315_001163_273644) * 1_000_000^12 +
      040558_183846_414557_032356_043740_031639_070935_333952_001842_203143_113754_003043) * 1_000_000^12 +
      042345_142834_032562_293157_072848_265061_013259_333544_062343_263659_254850_124961) * 1_000_000^12 +
      194046_475660_084146_021952_053151_020962_063455_101754_274963_112639_121824_174245) * 1_000_000^4 +
      012049_094147_143853_192256)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness66 :
    ∃ G : SimpleGraph (Fin 66), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 16318 := by
  exact table 6 16318
    (((((525364_031126_162359_012838_050914_042742_143152_183056_194048_042263_435460_012344 * 1_000_000^12 +
      313647_305964_040641_182634_025065_265360_071535_082049_194355_344648_093365_021137) * 1_000_000^12 +
      293952_454651_011517_053740_035563_244449_071357_061238_363761_224760_152141_183961) * 1_000_000^12 +
      123246_232732_033158_243565_082753_143462_055456_102062_112945_254454_212536_123357) * 1_000_000^12 +
      082150_192957_164858_256364_000624_001740_104245_202861_074258_304749_385056_021362) * 1_000_000^6 +
      101733_323555_414359_092851_001351_162239)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness68 :
    ∃ G : SimpleGraph (Fin 68), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 17486 := by
  exact table 6 17486
    (((((213459_293842_274052_071259_195458_444863_093543_032464_286266_061130_333945_094562 * 1_000_000^12 +
      031467_464765_123038_273248_182667_525360_163955_043649_343757_003552_253444_373849) * 1_000_000^12 +
      074054_222958_164466_021531_083740_012531_091448_272939_154661_106063_002022_062141) * 1_000_000^12 +
      195661_202328_011423_101831_022428_354256_014147_065455_052226_101150_133257_134264) * 1_000_000^12 +
      051530_192360_455961_586265_021721_176567_042443_184357_364166_204655_042551_000350) * 1_000_000^8 +
      173349_323650_081151_053364_074763_135153_082656_121653)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness72 :
    ∃ G : SimpleGraph (Fin 72), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 19996 := by
  exact table 6 19996
    (((((495269_354367_404556_305962_274071_394771_315870_214455_515263_122442_214864_173239 * 1_000_000^12 +
      091644_183134_496165_164669_121532_112950_132660_225465_234163_071030_192459_204647) * 1_000_000^12 +
      092235_405869_183353_044260_294270_172868_032171_061367_111636_265059_134461_012452) * 1_000_000^12 +
      323757_363862_374561_051167_020425_206270_092728_014566_071234_023843_152353_052365) * 1_000_000^12 +
      105457_001468_173356_085760_000835_264666_194858_075663_025055_364851_062554_032233) * 1_000_000^12 +
      182751_143438_033741_082055_106668_141947_435364_013139_294964_001525_062841_040530)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness74 :
    ∃ G : SimpleGraph (Fin 74), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 21280 := by
  exact table 6 21280
    ((((((022152_253346_001725_287071_253151_152732_105672_124870_184063_244467_063857_414569 * 1_000_000^12 +
      075357_223239_202866_053138_244965_024858_083342_233660_144773_005668_132667_193065) * 1_000_000^12 +
      091651_010204_223446_053559_031431_535462_233452_041528_051363_011837_263066_274149) * 1_000_000^12 +
      193843_334155_101536_135862_086570_113537_184473_364445_094243_114348_012657_205872) * 1_000_000^12 +
      071745_163572_535973_042454_003059_122950_295161_376071_062164_101246_173947_275052) * 1_000_000^12 +
      195562_546469_293960_083264_566163_162340_143469_092268_216771_116166_030740_035568) * 1_000_000^2 +
      064749_204250)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness76 :
    ∃ G : SimpleGraph (Fin 76), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 22630 := by
  exact table 6 22630
    ((((((282930_031464_051928_014656_060744_026375_046266_041430_215460_244475_213169_131864 * 1_000_000^12 +
      424366_114359_010723_263967_264573_213053_114775_023846_415260_081017_444871_143740) * 1_000_000^12 +
      096769_425471_151650_293536_000273_002732_000717_106574_295159_526170_376173_274255) * 1_000_000^12 +
      275667_233449_196668_155768_235558_205962_122535_121349_040922_166265_031974_187072) * 1_000_000^12 +
      225174_374369_265464_324857_203356_176870_082550_354072_033652_395158_405763_133241) * 1_000_000^12 +
      082063_333471_064145_055860_011150_314572_061238_152436_383953_102449_334753_222561) * 1_000_000^4 +
      475565_162834_314648_050918)
    (by decide +kernel)

theorem examples : H1 := by
  intro n w t
  rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨C,hc,hd,hu⟩ := witness46
    exact ⟨C,hc,hd,by unfold wiener; omega⟩
  · obtain ⟨C,hc,hd,hu⟩ := witness48
    exact ⟨C,hc,hd,by unfold wiener; omega⟩
  · obtain ⟨C,hc,hd,hu⟩ := witness52
    exact ⟨C,hc,hd,by unfold wiener; omega⟩
  · obtain ⟨C,hc,hd,hu⟩ := witness54
    exact ⟨C,hc,hd,by unfold wiener; omega⟩
  · obtain ⟨C,hc,hd,hu⟩ := witness56
    exact ⟨C,hc,hd,by unfold wiener; omega⟩
  · obtain ⟨C,hc,hd,hu⟩ := witness64
    exact ⟨C,hc,hd,by unfold wiener; omega⟩
  · obtain ⟨C,hc,hd,hu⟩ := witness66
    exact ⟨C,hc,hd,by unfold wiener; omega⟩
  · obtain ⟨C,hc,hd,hu⟩ := witness68
    exact ⟨C,hc,hd,by unfold wiener; omega⟩
  · obtain ⟨C,hc,hd,hu⟩ := witness72
    exact ⟨C,hc,hd,by unfold wiener; omega⟩
  · obtain ⟨C,hc,hd,hu⟩ := witness74
    exact ⟨C,hc,hd,by unfold wiener; omega⟩
  · obtain ⟨C,hc,hd,hu⟩ := witness76
    exact ⟨C,hc,hd,by unfold wiener; omega⟩

end CubicComparisonTables

theorem OMA.solution : OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R1.H1 := by
  exact CubicComparisonTables.examples
