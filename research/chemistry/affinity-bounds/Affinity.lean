import OMAReductions.R_ionization_energy_exceeds_electron_affinity_R1
import Mathlib

/-!
The hydrogen donor comparison for sufficiently negative ions.
By @bigdog69-lab with OpenAI Codex (GPT-6).

Here n counts the electrons BEFORE addition. For Z ≥ 1 the comparison
E(n,Z) - E(n+1,Z) ≤ 0 holds if 4n ≥ 5Z+5. For 4n ≥ 5Z+4 it is at
most 12/25. In particular these bounds are strict against the hydrogen
ionization energy of 1/2. We also prove the strict comparison for
(Z,n) = (2,3), (3,4), (5,7), (6,8). Outside this range we still get
an upper bound Z(Z+10)/13 whenever n ≥ Z ≥ 2, improving Z²/4 from the
parent reduction when Z ≥ 5. The two remaining hypotheses separate
neutral acceptors from the leftover negative ions.

Divide the trial by the square root of S = ∑ rᵢ² + (n+1)b and omit
electron i with weight rᵢ²+b, where b = 68/(25Z²). A one-orbital
estimate rescaled from charge four and a two-spin occupation bound
leave a cost 11/25 + 107/(50(n+1)) per particle. The repulsion
estimate uses a positive kernel built out of four angular harmonics.
A bivariate polynomial certificate, checked on the whole unit square,
turns that positivity into a quantitative lower bound. For carbon we
also retain the derivative gain R/(2S), where R = ∑ rᵢ².

The single-orbital and spin arguments adapt our lithium and beryllium
comparison on GitHub at commit 670b90d25439ef6e5059b89046938164cbdd1b29,
which in turn builds on waltcf's helium argument (PR 363348). The pair
and weighted omission methods draw on our negative-ion bounds at commit
ac56e89e363513b1a7855c81de940fd770f96036. For background on weighted
bounds and orbital exclusion see Nam (arXiv 2206.15393), Shelley and
Tartakovsky (Hexagon 2611.00041) and Shelley, Yang and Tartakovsky
(Hexagon 2611.00325). See also FormalChem (doi 10.5281/zenodo.25106413).
All estimates use the compact spin trial space of the question.
-/

namespace OMA.R_ionization_energy_exceeds_electron_affinity_R1_H1_R1

open OMA.S_ionization_energy_exceeds_electron_affinity

/-- The neutral atom case, in which no excess electrons are already present. -/
def H1 : Prop :=
  ∀ Z : ℕ, 2 ≤ Z → atomEnergy Z Z - atomEnergy (Z+1) Z < 1/2

/-- Already negative ions in the remaining range.  Helium and lithium are
finished for all such ions. The remaining boron and carbon comparisons here
start at six and seven electrons respectively. -/
def H2 : Prop :=
  ∀ Z n : ℕ, 4 ≤ Z → Z < n → 4*n < 5*Z+4 → (Z ≠ 5 ∨ n ≠ 7) → (Z ≠ 6 ∨ n ≠ 8) →
    atomEnergy n Z - atomEnergy (n+1) Z < 1/2

open OMA.R_ionization_energy_exceeds_electron_affinity_R1
  (compact_grad cont_grad compact_sq mass_int mass_weight kernel_null omit_one omit_pair
   radial_i radial_j uint trial_bound slice_admissible fubini_spin omit_integrable
   residual slice_residual variational_residual has_trial)

section
open BigOperators MeasureTheory
open OMA.S_ionization_energy_exceeds_electron_affinity

section

open MeasureTheory Set

namespace Deletion

/- The orbital is the reciprocal of this cubic on the half-line. -/

lemma Dq_pos {r : ℝ} (h : 0 ≤ r) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    0 < Dq r := by
  intro Dq
  unfold Dq; positivity

-- Exact Bernstein expansions, then a Taylor expansion on the last interval.

set_option maxHeartbeats 5200000 in

set_option maxHeartbeats 800000 in
lemma qp_nn {r : ℝ} (hr : 0 ≤ r) :
    let qp (r : ℝ) : ℝ := (9/100) + (1002/25)*r + (-4988/25)*r^2 + (2656/25)*r^3 + (384/25)*r^4 + (33792/25)*r^5 + (1024/25)*r^6;
    0 ≤ qp r := by
  intro qp
  rcases le_total r (1/4) with hi | hlo
  · have hb : 0 ≤ ((1/4)-r) := sub_nonneg.mpr hi
    have h : qp r =
        (9216/25)*((1/4)-r)^6 + (1081344/25)*r*((1/4)-r)^5 + (3991552/25)*r^2*((1/4)-r)^4 + (5507072/25)*r^3*((1/4)-r)^3 + (3253248/25)*r^4*((1/4)-r)^2 + (735232/25)*r^5*((1/4)-r) + (70656/25)*r^6 := by unfold qp; ring
    rw [h]; positivity
  rcases le_total r (1/2) with hi | hlo
  · have hb : 0 ≤ ((1/2)-r) := sub_nonneg.mpr hi
    have ha : 0 ≤ (r-(1/4)) := sub_nonneg.mpr hlo
    have h : qp r =
        (70656/25)*((1/2)-r)^6 + (22528/5)*(r-(1/4))*((1/2)-r)^5 + (140288/25)*(r-(1/4))^2*((1/2)-r)^4 + (2414592/25)*(r-(1/4))^3*((1/2)-r)^3 + (7165952/25)*(r-(1/4))^4*((1/2)-r)^2 + (7651328/25)*(r-(1/4))^5*((1/2)-r) + (2802688/25)*(r-(1/4))^6 := by unfold qp; ring
    rw [h]; positivity
  rcases le_total r (1) with hi | hlo
  · have hb : 0 ≤ ((1)-r) := sub_nonneg.mpr hi
    have ha : 0 ≤ (r-(1/2)) := sub_nonneg.mpr hlo
    have h : qp r =
        (43792/25)*((1)-r)^6 + (549152/25)*(r-(1/2))*((1)-r)^5 + (2773232/25)*(r-(1/2))^2*((1)-r)^4 + (1440192/5)*(r-(1/2))^3*((1)-r)^3 + (10152944/25)*(r-(1/2))^4*((1)-r)^2 + (7386656/25)*(r-(1/2))^5*((1)-r) + (2167824/25)*(r-(1/2))^6 := by unfold qp; ring
    rw [h]; positivity
  have ha : 0 ≤ (r-(1)) := sub_nonneg.mpr hlo
  have h : qp r =
      (135489/100) + (175634/25)*(r-(1)) + (358564/25)*(r-(1))^2 + (362592/25)*(r-(1))^3 + (184704/25)*(r-(1))^4 + (39936/25)*(r-(1))^5 + (1024/25)*(r-(1))^6 := by unfold qp; ring
  rw [h]; positivity

set_option maxHeartbeats 5200000 in

set_option maxHeartbeats 800000 in
lemma angP_nn {r : ℝ} (hr : 0 ≤ r) :
    let angP (r : ℝ) : ℝ := (459/4) + (3060)*r + (249633/20)*r^2 + (-579132/5)*r^3 + (3875696/25)*r^4 + (-13087472/25)*r^5 + (55245184/25)*r^6 + (73850368/25)*r^7 + (74788864/5)*r^8 + (326877184/25)*r^9 + (619167744/25)*r^10 + (-64159744)*r^11 + (35127296)*r^12;
    0 ≤ angP r := by
  intro angP
  rcases le_total r (1/2) with hi | hlo
  · have hb : 0 ≤ ((1/2)-r) := sub_nonneg.mpr hi
    have h : angP r =
        (470016)*((1/2)-r)^12 + (11907072)*r*((1/2)-r)^11 + (563689728/5)*r^2*((1/2)-r)^10 + (2582954496/5)*r^3*((1/2)-r)^9 + (33695165696/25)*r^4*((1/2)-r)^8 + (52241129472/25)*r^5*((1/2)-r)^7 + (45394944512/25)*r^6*((1/2)-r)^6 + (19365798912/25)*r^7*((1/2)-r)^5 + (3893976576/5)*r^8*((1/2)-r)^4 + (60066562048/25)*r^9*((1/2)-r)^3 + (85888278784/25)*r^10*((1/2)-r)^2 + (2179224064)*r^11*((1/2)-r) + (518650112)*r^12 := by unfold angP; ring
    rw [h]; positivity
  rcases le_total r (1) with hi | hlo
  · have hb : 0 ≤ ((1)-r) := sub_nonneg.mpr hi
    have ha : 0 ≤ (r-(1/2)) := sub_nonneg.mpr hlo
    have h : angP r =
        (518650112)*((1)-r)^12 + (10268378624)*(r-(1/2))*((1)-r)^11 + (2310405782784/25)*(r-(1/2))^2*((1)-r)^10 + (12492571589632/25)*(r-(1/2))^3*((1)-r)^9 + (45176490011136/25)*(r-(1/2))^4*((1)-r)^8 + (115054449540096/25)*(r-(1/2))^5*((1)-r)^7 + (211505899186688/25)*(r-(1/2))^6*((1)-r)^6 + (282681585395712/25)*(r-(1/2))^7*((1)-r)^5 + (54518371516672/5)*(r-(1/2))^8*((1)-r)^4 + (37011920717312/5)*(r-(1/2))^9*((1)-r)^3 + (84109465221376/25)*(r-(1/2))^10*((1)-r)^2 + (23075826101248/25)*(r-(1/2))^11*((1)-r) + (2914539823104/25)*(r-(1/2))^12 := by unfold angP; ring
    rw [h]; positivity
  have ha : 0 ≤ (r-(1)) := sub_nonneg.mpr hlo
  have h : angP r =
      (711557574/25) + (464791085/2)*(r-(1)) + (88417993877/100)*(r-(1))^2 + (10962255524/5)*(r-(1))^3 + (4244885312)*(r-(1))^4 + (174502337552/25)*(r-(1))^5 + (238921042816/25)*(r-(1))^6 + (255335685632/25)*(r-(1))^7 + (201219731456/25)*(r-(1))^8 + (111499034624/25)*(r-(1))^9 + (40935276544/25)*(r-(1))^10 + (357367808)*(r-(1))^11 + (35127296)*(r-(1))^12 := by unfold angP; ring
  rw [h]; positivity

set_option maxHeartbeats 5200000 in

set_option maxHeartbeats 800000 in
lemma radP_nn {r : ℝ} (hr : 0 ≤ r) :
    let radP (r : ℝ) : ℝ := (51/5) + (42214133/132500)*r + (-717820516/33125)*r^2 + (33329696712001/131671875)*r^3 + (-30771828817912/131671875)*r^4 + (493620707325232/395015625)*r^5 + (-1736020118793856/395015625)*r^6 + (377971463285248/79003125)*r^7 + (-1949151058685952/43890625)*r^8 + (935839020068864/7453125)*r^9 + (-10255636730871808/79003125)*r^10 + (16616269041631232/15800625)*r^11 + (-975142125568/6625)*r^12 + (1207959552/25)*r^13;
    0 ≤ radP r := by
  intro radP
  rcases le_total r (1/16) with hi | hlo
  · have hb : 0 ≤ ((1/16)-r) := sub_nonneg.mpr hi
    have h : radP r =
        (229683580995895296/5)*((1/16)-r)^13 + (22752053939030366093312/33125)*r*((1/16)-r)^12 + (141707624724764806873088/33125)*r^2*((1/16)-r)^11 + (1993702965511408383611109376/131671875)*r^3*((1/16)-r)^10 + (1508675551589459523771826176/43890625)*r^4*((1/16)-r)^9 + (20933416612460141064296071168/395015625)*r^5*((1/16)-r)^8 + (22480117541555896271497068544/395015625)*r^6*((1/16)-r)^7 + (3381588053943116705881391104/79003125)*r^7*((1/16)-r)^6 + (8851455439003259076249387008/395015625)*r^8*((1/16)-r)^5 + (1078308262306954078597414912/131671875)*r^9*((1/16)-r)^4 + (299463056324425223380140032/131671875)*r^10*((1/16)-r)^3 + (26633483987009081865928704/43890625)*r^11*((1/16)-r)^2 + (6733894120949969953226752/43890625)*r^12*((1/16)-r) + (17287508828215528390656/828125)*r^13 := by unfold radP; ring
    rw [h]; positivity
  rcases le_total r (1/8) with hi | hlo
  · have hb : 0 ≤ ((1/8)-r) := sub_nonneg.mpr hi
    have ha : 0 ≤ (r-(1/16)) := sub_nonneg.mpr hlo
    have h : radP r =
        (17287508828215528390656/828125)*((1/8)-r)^13 + (17088293044331028169097216/43890625)*(r-(1/16))*((1/8)-r)^12 + (150886271067581780456374272/43890625)*(r-(1/16))^2*((1/8)-r)^11 + (96566406186399259244363776/5266875)*(r-(1/16))^3*((1/8)-r)^10 + (2852490888933173270312648704/43890625)*(r-(1/16))^4*((1/8)-r)^9 + (63690057362982584075816009728/395015625)*(r-(1/16))^5*((1/8)-r)^8 + (37977777757904201788229156864/131671875)*(r-(1/16))^6*((1/8)-r)^7 + (149203201424358864984236621824/395015625)*(r-(1/16))^7*((1/8)-r)^6 + (143450302856512281017594150912/395015625)*(r-(1/16))^8*((1/8)-r)^5 + (100269790392506161457212162048/395015625)*(r-(1/16))^9*((1/8)-r)^4 + (49641564950140464679840907264/395015625)*(r-(1/16))^10*((1/8)-r)^3 + (1101082445005309298094374912/26334375)*(r-(1/16))^11*((1/8)-r)^2 + (3315397927610389545661497344/395015625)*(r-(1/16))^12*((1/8)-r) + (101226211135502567371440128/131671875)*(r-(1/16))^13 := by unfold radP; ring
    rw [h]; positivity
  rcases le_total r (1/4) with hi | hlo
  · have hb : 0 ≤ ((1/4)-r) := sub_nonneg.mpr hi
    have ha : 0 ≤ (r-(1/8)) := sub_nonneg.mpr hlo
    have h : radP r =
        (12356715226501778243584/131671875)*((1/4)-r)^13 + (636312359330202794328064/395015625)*(r-(1/8))*((1/4)-r)^12 + (6224618060224258899968/496875)*(r-(1/8))^2*((1/4)-r)^11 + (23110887533361619661750272/395015625)*(r-(1/8))^3*((1/4)-r)^10 + (72401165604313840215916544/395015625)*(r-(1/8))^4*((1/4)-r)^9 + (160865056729226828031459328/395015625)*(r-(1/8))^5*((1/4)-r)^8 + (52222127254685658740948992/79003125)*(r-(1/8))^6*((1/4)-r)^7 + (34874734367133656806326272/43890625)*(r-(1/8))^7*((1/4)-r)^6 + (279766660114831406482325504/395015625)*(r-(1/8))^8*((1/4)-r)^5 + (1150209699542769959174144/2484375)*(r-(1/8))^9*((1/4)-r)^4 + (28457026214100968142798848/131671875)*(r-(1/8))^10*((1/4)-r)^3 + (3001193672180427330158592/43890625)*(r-(1/8))^11*((1/4)-r)^2 + (578656712406549296840704/43890625)*(r-(1/8))^12*((1/4)-r) + (51571262903762703876096/43890625)*(r-(1/8))^13 := by unfold radP; ring
    rw [h]; positivity
  rcases le_total r (1/2) with hi | hlo
  · have hb : 0 ≤ ((1/2)-r) := sub_nonneg.mpr hi
    have ha : 0 ≤ (r-(1/4)) := sub_nonneg.mpr hlo
    have h : radP r =
        (6295320178681970688/43890625)*((1/2)-r)^13 + (104243875541216657408/43890625)*(r-(1/4))*((1/2)-r)^12 + (798891351793405526016/43890625)*(r-(1/4))^2*((1/2)-r)^11 + (11374980210237619830784/131671875)*(r-(1/4))^3*((1/2)-r)^10 + (37805882522535273168896/131671875)*(r-(1/4))^4*((1/2)-r)^9 + (282704606554550261776384/395015625)*(r-(1/4))^5*((1/2)-r)^8 + (183167080188408504516608/131671875)*(r-(1/4))^6*((1/2)-r)^7 + (845716889776059439906816/395015625)*(r-(1/4))^7*((1/2)-r)^6 + (204878171524887193059328/79003125)*(r-(1/4))^8*((1/2)-r)^5 + (7623416933209176276992/3160125)*(r-(1/4))^9*((1/2)-r)^4 + (130573542797968946495488/79003125)*(r-(1/4))^10*((1/2)-r)^3 + (102786913430320099360768/131671875)*(r-(1/4))^11*((1/2)-r)^2 + (3568966410118369378304/15800625)*(r-(1/4))^12*((1/2)-r) + (6333776187218722816/210675)*(r-(1/4))^13 := by unfold radP; ring
    rw [h]; positivity
  rcases le_total r (1) with hi | hlo
  · have hb : 0 ≤ ((1)-r) := sub_nonneg.mpr hi
    have ha : 0 ≤ (r-(1/2)) := sub_nonneg.mpr hlo
    have h : radP r =
        (773166038478848/210675)*((1)-r)^13 + (1390180972580325376/15800625)*(r-(1/2))*((1)-r)^12 + (128016614964901538816/131671875)*(r-(1/2))^2*((1)-r)^11 + (2586369091389833242624/395015625)*(r-(1/2))^3*((1)-r)^10 + (2366175274902329684992/79003125)*(r-(1/2))^4*((1)-r)^9 + (1551536400075185526784/15800625)*(r-(1/2))^5*((1)-r)^8 + (93719891145944995530752/395015625)*(r-(1/2))^6*((1)-r)^7 + (18765481916693148184576/43890625)*(r-(1/2))^7*((1)-r)^6 + (226901958188929300330496/395015625)*(r-(1/2))^8*((1)-r)^5 + (74791921995269441767424/131671875)*(r-(1/2))^9*((1)-r)^4 + (52891494925016085380096/131671875)*(r-(1/2))^10*((1)-r)^3 + (8439925474716204066816/43890625)*(r-(1/2))^11*((1)-r)^2 + (2450237574581326959616/43890625)*(r-(1/2))^12*((1)-r) + (325655683035824080896/43890625)*(r-(1/2))^13 := by unfold radP; ring
    rw [h]; positivity
  have ha : 0 ≤ (r-(1)) := sub_nonneg.mpr hlo
  have h : radP r =
      (159011563982335977/175562500) + (1741490532113658293/175562500)*(r-(1)) + (2167098562761015069/43890625)*(r-(1))^2 + (19425373064700168193/131671875)*(r-(1))^3 + (12916221980110103624/43890625)*(r-(1))^4 + (32561587971778018928/79003125)*(r-(1))^5 + (163864619678183755648/395015625)*(r-(1))^6 + (119281294068704465408/395015625)*(r-(1))^7 + (4163138664772009984/26334375)*(r-(1))^8 + (23239619597493563392/395015625)*(r-(1))^9 + (1227902259900055552/79003125)*(r-(1))^10 + (48257631004393472/15800625)*(r-(1))^11 + (3186278531072/6625)*(r-(1))^12 + (1207959552/25)*(r-(1))^13 := by unfold radP; ring
  rw [h]; positivity

set_option maxHeartbeats 800000 in
lemma qR_lower {r : ℝ} (h : 0 ≤ r) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    -(1/100) ≤ qR r := by
  intro Dq Nq qR
  let qp (r : ℝ) : ℝ := (9/100) + (1002/25)*r + (-4988/25)*r^2 + (2656/25)*r^3 + (384/25)*r^4 + (33792/25)*r^5 + (1024/25)*r^6
  have Dq_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < Dq r := @Dq_pos
  have qp_nn : ∀ {r : ℝ} (hr : 0 ≤ r), 0 ≤ qp r := @qp_nn
  have hD := Dq_pos h
  unfold qR
  rw [le_div_iff₀ (by positivity : 0 < Dq r ^ 2)]
  have e : Nq r - -(1/100) * (Dq r)^2 = qp r := by unfold qp Nq Dq; ring
  apply sub_nonneg.mp
  rw [e]
  exact qp_nn h

end Deletion

end

end

section
open BigOperators MeasureTheory
open OMA.S_ionization_energy_exceeds_electron_affinity

section

open MeasureTheory Set

namespace Deletion

set_option maxHeartbeats 800000 in
/-- a lower bound for an integral by a function with a smaller derivative, off one point -/

lemma mono_int {g b : ℝ → ℝ} {L t : ℝ} (h0 : 0 ≤ t) (hL : t ≤ L) (hg : Continuous g) (hb : ContinuousOn b (Icc 0 L))
    (h : ∀ r ∈ Ioo 0 L, r ≠ t → ∃ b', HasDerivAt b b' r ∧ b' ≤ g r) : b L - b 0 ≤ ∫ r in (0:ℝ)..L, g r := by
  set Ψ : ℝ → ℝ := fun r => (∫ s in (0:ℝ)..r, g s) - b r with hΨ
  have hG : ∀ r, HasDerivAt (fun r => ∫ s in (0:ℝ)..r, g s) (g r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hc : ContinuousOn Ψ (Icc 0 L) :=
    (continuous_iff_continuousAt.2 fun r => (hG r).continuousAt).continuousOn.sub hb
  have key : ∀ a c, 0 ≤ a → a ≤ c → c ≤ L → (∀ r ∈ Ioo a c, r ≠ t) → Ψ a ≤ Ψ c := by
    intro a c ha hac hcL hne
    have hm : MonotoneOn Ψ (Icc a c) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a c) (hc.mono (Icc_subset_Icc ha hcL)) ?_ ?_
      · rw [interior_Icc]; intro r hr
        obtain ⟨b', h1, h2⟩ := h r ⟨ha.trans_lt hr.1, hr.2.trans_le hcL⟩ (hne r hr)
        exact ((hG r).sub h1).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro r hr
        obtain ⟨b', h1, h2⟩ := h r ⟨ha.trans_lt hr.1, hr.2.trans_le hcL⟩ (hne r hr)
        have h3 : HasDerivAt Ψ (g r - b') r := (hG r).sub h1
        rw [h3.deriv]; linarith
    exact hm (left_mem_Icc.2 hac) (right_mem_Icc.2 hac) hac
  have k1 := key 0 t le_rfl h0 hL (fun r hr => hr.2.ne)
  have k2 := key t L h0 hL le_rfl (fun r hr => hr.1.ne')
  have := k1.trans k2
  simp only [hΨ, intervalIntegral.integral_same] at this
  linarith

set_option maxHeartbeats 800000 in
/-- `r² Q₁(r)` -/

lemma cont_rq_aux :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let rq (r : ℝ) : ℝ := r ^ 2 * qR r + (17/25) * r;
    ContinuousOn rq (Ici 0) := by
  intro Dq Nq qR rq
  unfold rq qR Nq Dq
  refine (((continuous_pow 2).continuousOn).mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => ?_)).add (by fun_prop)
  have hr : (0:ℝ) ≤ r := hr
  positivity

/-- a version of `rq` that is continuous on the whole line -/

lemma rqa_eq {r : ℝ} (h : 0 ≤ r) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let rq (r : ℝ) : ℝ := r ^ 2 * qR r + (17/25) * r;
    let rqa (r : ℝ) : ℝ := rq |r|;
    rqa r = rq r := by
  intro Dq Nq qR rq rqa
  unfold rqa; rw [abs_of_nonneg h]

set_option maxHeartbeats 800000 in
lemma cont_rqa :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let rq (r : ℝ) : ℝ := r ^ 2 * qR r + (17/25) * r;
    let rqa (r : ℝ) : ℝ := rq |r|;
    Continuous rqa := by
  intro Dq Nq qR rq rqa
  have cont_rq_aux : ContinuousOn rq (Ici 0) := @cont_rq_aux
  exact cont_rq_aux.comp_continuous continuous_abs fun r => abs_nonneg r

-- Numerator and denominator of the angular logarithmic derivative.

lemma P1_pos {r : ℝ} (h : 0 ≤ r) :
    let P1 (r : ℝ) : ℝ := 16*r^2 + 5*r + 5;
    0 < P1 r := by
  intro P1
  unfold P1; positivity

set_option maxHeartbeats 800000 in
lemma dP1 (r : ℝ) :
    let P1 (r : ℝ) : ℝ := 16*r^2 + 5*r + 5;
    let P1d (r : ℝ) : ℝ := 32*r + 5;
    HasDerivAt P1 (P1d r) r := by
  intro P1 P1d
  unfold P1 P1d
  have := (((hasDerivAt_pow 2 r).const_mul 16).add ((hasDerivAt_id r).const_mul 5)).add_const 5
  exact this.congr_deriv (by norm_num; try ring)

lemma dU1 (r : ℝ) :
    let U1 (r : ℝ) : ℝ := 40*r + 15;
    let U1d (_ : ℝ) : ℝ := 40;
    HasDerivAt U1 (U1d r) r := by
  intro U1 U1d
  unfold U1 U1d
  have := ((hasDerivAt_id r).const_mul 40).add_const 15
  exact this.congr_deriv (by norm_num)

set_option maxHeartbeats 1600000 in
lemma ang_id {r : ℝ} (h : 0 ≤ r) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let angP (r : ℝ) : ℝ := (459/4) + (3060)*r + (249633/20)*r^2 + (-579132/5)*r^3 + (3875696/25)*r^4 + (-13087472/25)*r^5 + (55245184/25)*r^6 + (73850368/25)*r^7 + (74788864/5)*r^8 + (326877184/25)*r^9 + (619167744/25)*r^10 + (-64159744)*r^11 + (35127296)*r^12;
    let rq (r : ℝ) : ℝ := r ^ 2 * qR r + (17/25) * r;
    let P1 (r : ℝ) : ℝ := 16*r^2 + 5*r + 5;
    let P1d (r : ℝ) : ℝ := 32*r + 5;
    let U1 (r : ℝ) : ℝ := 40*r + 15;
    let U1d (_ : ℝ) : ℝ := 40;
    (2*r)*(r*(r*U1 r/P1 r - 1/2)) + (r^2+17/100)*(r*U1 r/P1 r - 1/2) + (r^2+17/100)*(r*U1 r/P1 r + r^2*U1d r/P1 r - r^2*(U1 r*P1d r)/(P1 r)^2)
      - (r^2+17/100)*(r*U1 r/P1 r - 1/2)^2 + 0.81*(r^2+17/100) - 2*(rq r + 107/100*r^2) = 2 * (angP r / (100 * (P1 r)^2 * (Dq r)^2)) := by
  intro Dq Nq qR angP rq P1 P1d U1 U1d
  have P1_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < P1 r := @P1_pos
  have Dq_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < Dq r := @Dq_pos
  have h1 := P1_pos h
  have h2 := Dq_pos h
  unfold rq qR
  have e1 : P1 r ≠ 0 := h1.ne'
  have e2 : Dq r ≠ 0 := h2.ne'
  field_simp
  unfold P1 P1d U1 U1d Dq Nq angP
  ring

set_option maxHeartbeats 800000 in
/-- the nonradial channel -/

lemma ang_channel {f f' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ r, HasDerivAt f (f' r) r) (hf' : Continuous f') (h0 : f L = 0) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let rq (r : ℝ) : ℝ := r ^ 2 * qR r + (17/25) * r;
    let rqa (r : ℝ) : ℝ := rq |r|;
    0 ≤ ∫ r in (0:ℝ)..L, ((r^2+17/100)/2 * r^2 * f' r ^ 2 + 0.81 * (r^2+17/100)/2 * f r ^ 2 - (rqa r + 107/100 * r^2) * f r ^ 2) := by
  intro Dq Nq qR rq rqa
  let angP (r : ℝ) : ℝ := (459/4) + (3060)*r + (249633/20)*r^2 + (-579132/5)*r^3 + (3875696/25)*r^4 + (-13087472/25)*r^5 + (55245184/25)*r^6 + (73850368/25)*r^7 + (74788864/5)*r^8 + (326877184/25)*r^9 + (619167744/25)*r^10 + (-64159744)*r^11 + (35127296)*r^12
  let P1 (r : ℝ) : ℝ := 16*r^2 + 5*r + 5
  let P1d (r : ℝ) : ℝ := 32*r + 5
  let U1 (r : ℝ) : ℝ := 40*r + 15
  let U1d (_ : ℝ) : ℝ := 40
  have cont_rqa : Continuous rqa := @cont_rqa
  have P1_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < P1 r := @P1_pos
  have dU1 : ∀ (r : ℝ), HasDerivAt U1 (U1d r) r := @dU1
  have dP1 : ∀ (r : ℝ), HasDerivAt P1 (P1d r) r := @dP1
  have rqa_eq : ∀ {r : ℝ} (h : 0 ≤ r), rqa r = rq r := @rqa_eq
  have Dq_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < Dq r := @Dq_pos
  have ang_id : ∀ {r : ℝ} (h : 0 ≤ r), (2*r)*(r*(r*U1 r/P1 r - 1/2)) + (r^2+17/100)*(r*U1 r/P1 r - 1/2) + (r^2+17/100)*(r*U1 r/P1 r + r^2*U1d r/P1 r - r^2*(U1 r*P1d r)/(P1 r)^2) - (r^2+17/100)*(r*U1 r/P1 r - 1/2)^2 + 0.81*(r^2+17/100) - 2*(rq r + 107/100*r^2) = 2 * (angP r / (100 * (P1 r)^2 * (Dq r)^2)) := @ang_id
  have angP_nn : ∀ {r : ℝ} (hr : 0 ≤ r), 0 ≤ angP r := @angP_nn
  have hrq := cont_rqa
  have cf : Continuous f := continuous_iff_continuousAt.2 fun r => (hf r).continuousAt
  set b : ℝ → ℝ := fun r => -(1/2) * (((r^2+17/100) * (r * (r * U1 r / P1 r - 1/2))) * f r ^ 2) with hb
  have hd : ∀ r, 0 ≤ r → HasDerivAt b (-(1/2) * (((2*r) * (r * (r * U1 r / P1 r - 1/2)) + (r^2+17/100) * (1 * (r * U1 r / P1 r - 1/2) +
      r * (((1 * U1 r + r * U1d r) * P1 r - r * U1 r * P1d r) / P1 r ^ 2))) * f r ^ 2 +
      ((r^2+17/100) * (r * (r * U1 r / P1 r - 1/2))) * (2 * f r * f' r))) r := by
    intro r hr
    have h1 := P1_pos hr
    have d1 : HasDerivAt (fun r : ℝ => r^2+17/100) (2*r) r := by simpa using (hasDerivAt_pow 2 r).add_const (17/100)
    have d2 := ((((hasDerivAt_id r).mul (dU1 r)).div (dP1 r) h1.ne').sub_const (1/2))
    have d3 := (d1.mul ((hasDerivAt_id r).mul d2)).mul ((hf r).pow 2)
    have d4 := d3.const_mul (-(1/2))
    refine d4.congr_deriv ?_
    simp
  have := mono_int (g := fun r => (r^2+17/100)/2 * r^2 * f' r ^ 2 + 0.81 * (r^2+17/100)/2 * f r ^ 2 - (rqa r + 107/100 * r^2) * f r ^ 2)
    (b := b) (L := L) (t := 0) le_rfl hL (by fun_prop)
    (fun r hr => (hd r hr.1).continuousAt.continuousWithinAt) (fun r hr _ => ⟨_, hd r hr.1.le, by
      have hr0 := hr.1
      rw [rqa_eq hr0.le]
      have h1 := P1_pos hr0.le
      have h2 := Dq_pos hr0.le
      have id := ang_id hr0.le
      have pos : 0 ≤ angP r / (100 * (P1 r)^2 * (Dq r)^2) * f r ^ 2 := by have := angP_nn hr0.le; positivity
      have sq : 0 ≤ (r^2+17/100)/2 * (r * f' r + (r * U1 r / P1 r - 1/2) * f r)^2 := by positivity
      have e : ((1 * U1 r + r * U1d r) * P1 r - r * U1 r * P1d r) / P1 r ^ 2 = U1 r / P1 r + r * U1d r / P1 r - r * (U1 r*P1d r) / (P1 r)^2 := by
        field_simp
      rw [e]
      have id2 := congrArg (fun z => z * (f r ^ 2 / 2)) id
      have : (r^2+17/100)/2 * r^2 * f' r ^ 2 + 0.81 * (r^2+17/100)/2 * f r ^ 2 - (rq r + 107/100 * r^2) * f r ^ 2 -
        (-(1/2) * (((2*r) * (r * (r * U1 r / P1 r - 1/2)) + (r^2+17/100) * (1 * (r * U1 r / P1 r - 1/2) +
          r * (U1 r / P1 r + r * U1d r / P1 r - r * (U1 r*P1d r) / (P1 r)^2))) * f r ^ 2 +
          ((r^2+17/100) * (r * (r * U1 r / P1 r - 1/2))) * (2 * f r * f' r))) =
        (r^2+17/100)/2 * (r * f' r + (r * U1 r / P1 r - 1/2) * f r)^2 + angP r / (100 * (P1 r)^2 * (Dq r)^2) * f r ^ 2 := by
        linear_combination id2
      linarith⟩)
  have e0 : b 0 = 0 := by simp [hb]
  have eL : b L = 0 := by simp [hb, h0]
  rw [e0, eL, sub_zero] at this
  exact this

/-! the radial channel -/

end Deletion

end

end

section
open BigOperators MeasureTheory
open OMA.S_ionization_energy_exceeds_electron_affinity

section

open MeasureTheory Set

namespace Deletion

set_option maxHeartbeats 800000 in
lemma dDq (r : ℝ) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let D1 (r : ℝ) : ℝ := 192*r^2 + 64*r + 12;
    HasDerivAt Dq (D1 r) r := by
  intro Dq D1
  unfold Dq D1
  have := ((((hasDerivAt_id r).const_mul 12).const_add 3).add ((hasDerivAt_pow 2 r).const_mul 32)).add ((hasDerivAt_pow 3 r).const_mul 64)
  exact this.congr_deriv (by norm_num; try ring)

set_option maxHeartbeats 800000 in
lemma dD1 (r : ℝ) :
    let D1 (r : ℝ) : ℝ := 192*r^2 + 64*r + 12;
    let D2' (r : ℝ) : ℝ := 384*r + 64;
    HasDerivAt D1 (D2' r) r := by
  intro D1 D2'
  unfold D1 D2'
  have := (((hasDerivAt_pow 2 r).const_mul 192).add ((hasDerivAt_id r).const_mul 64)).add_const 12
  exact this.congr_deriv (by norm_num; try ring)

-- U2/P2 is the regular term in kf. Its value at 3/5 cancels

-- the pole in the Riccati residual, allowing a polynomial certificate.

lemma P2_pos {r : ℝ} (h : 0 ≤ r) :
    let P2 (r : ℝ) : ℝ := 768*r^3 + 240*r^2 + 120*r + 1;
    0 < P2 r := by
  intro P2
  unfold P2; positivity

set_option maxHeartbeats 800000 in
lemma dP2 (r : ℝ) :
    let P2 (r : ℝ) : ℝ := 768*r^3 + 240*r^2 + 120*r + 1;
    let P2d (r : ℝ) : ℝ := 2304*r^2 + 480*r + 120;
    HasDerivAt P2 (P2d r) r := by
  intro P2 P2d
  unfold P2 P2d
  have := ((((hasDerivAt_pow 3 r).const_mul 768).add ((hasDerivAt_pow 2 r).const_mul 240)).add ((hasDerivAt_id r).const_mul 120)).add_const 1
  exact this.congr_deriv (by norm_num; try ring)

set_option maxHeartbeats 800000 in
lemma dU2 (r : ℝ) :
    let U2 (r : ℝ) : ℝ := (10752/5)*r^2 + (865136/3975)*r + 17/3;
    let U2d (r : ℝ) : ℝ := (21504/5)*r + 865136/3975;
    HasDerivAt U2 (U2d r) r := by
  intro U2 U2d
  unfold U2 U2d
  have := (((hasDerivAt_pow 2 r).const_mul (10752/5)).add ((hasDerivAt_id r).const_mul (865136/3975))).add_const (17/3)
  exact this.congr_deriv (by norm_num; try ring)

set_option maxHeartbeats 1600000 in
/-- the equation of the trial function `1/Dq` -/

lemma gs_id {r : ℝ} (h : 0 ≤ r) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let rq (r : ℝ) : ℝ := r ^ 2 * qR r + (17/25) * r;
    let D1 (r : ℝ) : ℝ := 192*r^2 + 64*r + 12;
    let D2' (r : ℝ) : ℝ := 384*r + 64;
    2 * rq r = (4*r^3 + 17/50*r) * (D1 r / Dq r) + (r^4+17/100*r^2) * (D2' r / Dq r - (D1 r)^2 / (Dq r)^2) - (r^4+17/100*r^2) * (D1 r / Dq r)^2 := by
  intro Dq Nq qR rq D1 D2'
  have Dq_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < Dq r := @Dq_pos
  have h2 := Dq_pos h
  unfold rq qR
  have e2 : Dq r ≠ 0 := h2.ne'
  field_simp
  unfold D1 D2' Dq Nq
  ring

set_option maxHeartbeats 6400000 in
lemma rad_id {r : ℝ} (h : 0 ≤ r) (ht : r - 3/5 ≠ 0) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let radP (r : ℝ) : ℝ := (51/5) + (42214133/132500)*r + (-717820516/33125)*r^2 + (33329696712001/131671875)*r^3 + (-30771828817912/131671875)*r^4 + (493620707325232/395015625)*r^5 + (-1736020118793856/395015625)*r^6 + (377971463285248/79003125)*r^7 + (-1949151058685952/43890625)*r^8 + (935839020068864/7453125)*r^9 + (-10255636730871808/79003125)*r^10 + (16616269041631232/15800625)*r^11 + (-975142125568/6625)*r^12 + (1207959552/25)*r^13;
    let D1 (r : ℝ) : ℝ := 192*r^2 + 64*r + 12;
    let D2' (r : ℝ) : ℝ := 384*r + 64;
    let P2 (r : ℝ) : ℝ := 768*r^3 + 240*r^2 + 120*r + 1;
    let P2d (r : ℝ) : ℝ := 2304*r^2 + 480*r + 120;
    let U2 (r : ℝ) : ℝ := (10752/5)*r^2 + (865136/3975)*r + 17/3;
    let U2d (r : ℝ) : ℝ := (21504/5)*r + 865136/3975;
    (r^4+17/100*r^2)/2/(Dq r)^2 * (1/(r-3/5) + D1 r/Dq r - U2 r/P2 r)^2
     + (((4*r^3+17/50*r)/2/(Dq r)^2 - (r^4+17/100*r^2) * D1 r/(Dq r)^3) * (1/(r-3/5) + D1 r/Dq r - U2 r/P2 r)
     + (r^4+17/100*r^2)/2/(Dq r)^2 * (-1/(r-3/5)^2 + (D2' r/Dq r - (D1 r)^2/(Dq r)^2) - (U2d r/P2 r - (U2 r*P2d r)/(P2 r)^2)))
     + 107/100*r^2/(Dq r)^2 = -(r * radP r / (2 * (Dq r)^4 * (P2 r)^2)) := by
  intro Dq radP D1 D2' P2 P2d U2 U2d
  have Dq_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < Dq r := @Dq_pos
  have P2_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < P2 r := @P2_pos
  have h2 := Dq_pos h
  have h1 := P2_pos h
  have e2 : Dq r ≠ 0 := h2.ne'
  have e1 : P2 r ≠ 0 := h1.ne'
  set s := r - 3/5 with hs
  have key : ∀ (D E F P Q R T a j : ℝ), D ≠ 0 → P ≠ 0 →
      2*D^4*P^2*s^2*(a/2/D^2*(1/s + E/D - Q/P)^2 + ((j/2/D^2 - a*E/D^3)*(1/s + E/D - Q/P)
        + a/2/D^2*(-1/s^2 + (F/D - E^2/D^2) - (R/P - Q*T/P^2))) + 107/100*r^2/D^2) =
      a*(s*E*P + D*P - s*D*Q)^2 + (j*D - 2*a*E)*(s*D*P^2 + s^2*E*P^2 - s^2*D*Q*P)
        + a*(-D^2*P^2 + s^2*(F*D-E^2)*P^2 - s^2*D^2*(R*P-Q*T)) + (107/50)*r^2*s^2*D^2*P^2 := by
    intro D E F P Q R T a j hD hP
    field_simp
    ring
  have k := key (Dq r) (D1 r) (D2' r) (P2 r) (U2 r) (U2d r) (P2d r) (r^4+17/100*r^2) (4*r^3+17/50*r) e2 e1
  have k2 : (r^4+17/100*r^2)*(s*D1 r*P2 r + Dq r*P2 r - s*Dq r*U2 r)^2
      + ((4*r^3+17/50*r)*Dq r - 2*(r^4+17/100*r^2)*D1 r)*(s*Dq r*(P2 r)^2 + s^2*D1 r*(P2 r)^2 - s^2*Dq r*U2 r*P2 r)
      + (r^4+17/100*r^2)*(-(Dq r)^2*(P2 r)^2 + s^2*(D2' r*Dq r-(D1 r)^2)*(P2 r)^2 - s^2*(Dq r)^2*(U2d r*P2 r-(U2 r*P2d r)))
      + (107/50)*r^2*s^2*(Dq r)^2*(P2 r)^2 = -(s^2 * (r * radP r)) := by
    rw [hs]; unfold P2 P2d U2 U2d D1 D2' Dq radP; ring
  rw [k2] at k
  have hp : 2*(Dq r)^4*(P2 r)^2*s^2 ≠ 0 := by positivity
  have e : -(r * radP r / (2 * (Dq r)^4 * (P2 r)^2)) = -(s^2 * (r * radP r)) / (2*(Dq r)^4*(P2 r)^2*s^2) := by
    field_simp
  rw [e, eq_div_iff hp, mul_comm]
  exact k

end Deletion

end

section

open MeasureTheory Set

namespace Deletion

set_option maxHeartbeats 800000 in
lemma k_pos {L : ℝ} (hL : 10 ≤ L) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let D1 (r : ℝ) : ℝ := 192*r^2 + 64*r + 12;
    let P2 (r : ℝ) : ℝ := 768*r^3 + 240*r^2 + 120*r + 1;
    let U2 (r : ℝ) : ℝ := (10752/5)*r^2 + (865136/3975)*r + 17/3;
    0 ≤ 1/(L-3/5) + D1 L/Dq L - U2 L/P2 L := by
  intro Dq D1 P2 U2
  have Dq_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < Dq r := @Dq_pos
  have P2_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < P2 r := @P2_pos
  obtain ⟨s, rfl⟩ : ∃ s, L = 10 + s := ⟨L - 10, by ring⟩
  have hs : 0 ≤ s := by linarith
  have h1 := Dq_pos (r := 10 + s) (by linarith)
  have h2 := P2_pos (r := 10 + s) (by linarith)
  have h3 : 0 < 10 + s - 3/5 := by linarith
  have e : 1/(10+s-3/5) + D1 (10+s)/Dq (10+s) - U2 (10+s)/P2 (10+s) =
      (Dq (10+s) * P2 (10+s) + (10+s-3/5) * (D1 (10+s) * P2 (10+s) - U2 (10+s) * Dq (10+s))) /
        ((10+s-3/5) * Dq (10+s) * P2 (10+s)) := by
    have n1 := h1.ne'
    have n2 := h2.ne'
    have n3 := h3.ne'
    rw [eq_div_iff (by positivity), sub_mul, add_mul]
    have a1 : 1/(10+s-3/5) * ((10+s-3/5) * Dq (10+s) * P2 (10+s)) = Dq (10+s) * P2 (10+s) := by
      rw [one_div, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ n3, one_mul]
    have a2 : D1 (10+s)/Dq (10+s) * ((10+s-3/5) * Dq (10+s) * P2 (10+s)) = (10+s-3/5) * D1 (10+s) * P2 (10+s) := by
      field_simp
    have a3 : U2 (10+s)/P2 (10+s) * ((10+s-3/5) * Dq (10+s) * P2 (10+s)) = (10+s-3/5) * U2 (10+s) * Dq (10+s) := by
      field_simp
    rw [a1, a2, a3]; ring
  rw [e]
  refine div_nonneg ?_ (by positivity)
  have : Dq (10+s) * P2 (10+s) + (10+s-3/5) * (D1 (10+s) * P2 (10+s) - U2 (10+s) * Dq (10+s)) = (84737650007156/1325) + (250707907259723/6625)*s + (185466266630996/19875)*s^2 + (8131791783072/6625)*s^3 + (601759033664/6625)*s^4 + (14252250112/3975)*s^5 + (294912/5)*s^6 := by
    unfold Dq P2 D1 U2; ring
  rw [this]; positivity

lemma dslope_cont {W : ℝ → ℝ} {W' : ℝ → ℝ} (h : ∀ r, HasDerivAt W (W' r) r) (t : ℝ) : Continuous (dslope W t) := by
  refine continuous_iff_continuousAt.2 fun r => ?_
  by_cases hr : r = t
  · rw [hr]; exact continuousAt_dslope_same.2 (h _).differentiableAt
  · exact (continuousAt_dslope_of_ne hr).2 (h r).continuousAt

set_option maxHeartbeats 800000 in
lemma dkf {r : ℝ} (h : 0 ≤ r) (ht : r - 3/5 ≠ 0) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let D1 (r : ℝ) : ℝ := 192*r^2 + 64*r + 12;
    let D2' (r : ℝ) : ℝ := 384*r + 64;
    let P2 (r : ℝ) : ℝ := 768*r^3 + 240*r^2 + 120*r + 1;
    let P2d (r : ℝ) : ℝ := 2304*r^2 + 480*r + 120;
    let U2 (r : ℝ) : ℝ := (10752/5)*r^2 + (865136/3975)*r + 17/3;
    let U2d (r : ℝ) : ℝ := (21504/5)*r + 865136/3975;
    let kf (r : ℝ) : ℝ := 1/(r-3/5) + D1 r/Dq r - U2 r/P2 r;
    let kf' (r : ℝ) : ℝ := -1/(r-3/5)^2 + (D2' r/Dq r - (D1 r)^2/(Dq r)^2) - (U2d r/P2 r - (U2 r*P2d r)/(P2 r)^2);
    HasDerivAt kf (kf' r) r := by
  intro Dq D1 D2' P2 P2d U2 U2d kf kf'
  have P2_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < P2 r := @P2_pos
  have Dq_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < Dq r := @Dq_pos
  have dD1 : ∀ (r : ℝ), HasDerivAt D1 (D2' r) r := @dD1
  have dDq : ∀ (r : ℝ), HasDerivAt Dq (D1 r) r := @dDq
  have dU2 : ∀ (r : ℝ), HasDerivAt U2 (U2d r) r := @dU2
  have dP2 : ∀ (r : ℝ), HasDerivAt P2 (P2d r) r := @dP2
  have e1 := (P2_pos h).ne'
  have e2 := (Dq_pos h).ne'
  have dq : HasDerivAt (fun r => D1 r/Dq r) (D2' r/Dq r - (D1 r)^2/(Dq r)^2) r :=
    ((dD1 r).div (dDq r) e2).congr_deriv (by field_simp)
  have dp : HasDerivAt (fun r => U2 r/P2 r) (U2d r/P2 r - (U2 r*P2d r)/(P2 r)^2) r :=
    ((dU2 r).div (dP2 r) e1).congr_deriv (by field_simp)
  have di : HasDerivAt (fun r : ℝ => 1/(r-3/5)) (-1/(r-3/5)^2) r := by
    have h2 := ((hasDerivAt_id r).sub_const (3/5)).inv ht
    have e : (fun r : ℝ => 1/(r-3/5)) = (fun x : ℝ => id x - 3/5)⁻¹ := by funext x; simp
    rw [e]; exact h2
  exact (di.add dq).sub dp

set_option maxHeartbeats 800000 in
lemma dA (r : ℝ) : HasDerivAt (fun r : ℝ => (r^4+17/100*r^2)/2) ((4*r^3+17/50*r)/2) r := (((hasDerivAt_pow 4 r).add ((hasDerivAt_pow 2 r).const_mul (17/100))).div_const 2).congr_deriv (by norm_num; ring)

set_option maxHeartbeats 800000 in
lemma dJf {r : ℝ} (h : 0 ≤ r) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let D1 (r : ℝ) : ℝ := 192*r^2 + 64*r + 12;
    let Jf (r : ℝ) : ℝ := (r^4+17/100*r^2)/2/(Dq r)^2;
    let Jf' (r : ℝ) : ℝ := (4*r^3+17/50*r)/2/(Dq r)^2 - (r^4+17/100*r^2) * D1 r/(Dq r)^3;
    HasDerivAt Jf (Jf' r) r := by
  intro Dq D1 Jf Jf'
  have Dq_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < Dq r := @Dq_pos
  have dDq : ∀ (r : ℝ), HasDerivAt Dq (D1 r) r := @dDq
  have e2 := (Dq_pos h).ne'
  refine ((dA r).div ((dDq r).pow 2) (pow_ne_zero 2 e2)).congr_deriv ?_
  unfold Jf'; norm_num; field_simp

set_option maxHeartbeats 800000 in
/-- pointwise algebra behind the radial channel -/

lemma rad_alg {f f' w J' k k' J A D E F r q R c : ℝ} (hD : D ≠ 0) (hw : w = f * D - c) (hJ : J = A / D^2)
    (g1 : 2 * q = (4*r^3+17/50*r) * (E/D) + 2 * A * (F/D - E^2/D^2) - 2 * A * (E/D)^2)
    (g2 : J * k^2 + (J' * k + J * k') + 107/100*r^2/D^2 = -R) : A * f'^2 - q * f^2 - 107/100 * r^2 * (f - c * D⁻¹)^2 -
      ((J' * k + J * k') * w^2 + J * k * (2 * w * (f' * D + f * E))
        - (((4*r^3+17/50*r)/2 * (E/D) + A * (F/D - E^2/D^2)) * f^2 + A * (E/D) * (2 * f * f'))) =
    J * (f' * D + f * E - k * w)^2 + R * w^2 := by
  have e3 : (f - c * D⁻¹)^2 = w^2 / D^2 := by rw [hw]; field_simp
  have e4 : J * (f' * D + f * E)^2 = A * (f' + f * (E/D))^2 := by rw [hJ]; field_simp
  rw [e3]
  linear_combination (-(f^2/2)) * g1 - w^2 * g2 - e4

set_option maxHeartbeats 800000 in
/-- the radial channel -/

lemma rad_channel {f f' : ℝ → ℝ} {L : ℝ} (hL : 10 ≤ L) (hf : ∀ r, HasDerivAt f (f' r) r) (hf' : Continuous f') (h0 : f L = 0) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let rq (r : ℝ) : ℝ := r ^ 2 * qR r + (17/25) * r;
    let rqa (r : ℝ) : ℝ := rq |r|;
    0 ≤ ∫ r in (0:ℝ)..L, ((r^4+17/100*r^2)/2 * f' r ^ 2 - rqa r * f r ^ 2
      - 107/100 * r^2 * (f r - f (3/5) * Dq (3/5) * (max (Dq r) 1)⁻¹) ^ 2) := by
  intro Dq Nq qR rq rqa
  let radP (r : ℝ) : ℝ := (51/5) + (42214133/132500)*r + (-717820516/33125)*r^2 + (33329696712001/131671875)*r^3 + (-30771828817912/131671875)*r^4 + (493620707325232/395015625)*r^5 + (-1736020118793856/395015625)*r^6 + (377971463285248/79003125)*r^7 + (-1949151058685952/43890625)*r^8 + (935839020068864/7453125)*r^9 + (-10255636730871808/79003125)*r^10 + (16616269041631232/15800625)*r^11 + (-975142125568/6625)*r^12 + (1207959552/25)*r^13
  let D1 (r : ℝ) : ℝ := 192*r^2 + 64*r + 12
  let D2' (r : ℝ) : ℝ := 384*r + 64
  let P2 (r : ℝ) : ℝ := 768*r^3 + 240*r^2 + 120*r + 1
  let P2d (r : ℝ) : ℝ := 2304*r^2 + 480*r + 120
  let U2 (r : ℝ) : ℝ := (10752/5)*r^2 + (865136/3975)*r + 17/3
  let U2d (r : ℝ) : ℝ := (21504/5)*r + 865136/3975
  let kf (r : ℝ) : ℝ := 1/(r-3/5) + D1 r/Dq r - U2 r/P2 r
  let Jf (r : ℝ) : ℝ := (r^4+17/100*r^2)/2/(Dq r)^2
  let kf' (r : ℝ) : ℝ := -1/(r-3/5)^2 + (D2' r/Dq r - (D1 r)^2/(Dq r)^2) - (U2d r/P2 r - (U2 r*P2d r)/(P2 r)^2)
  let Jf' (r : ℝ) : ℝ := (4*r^3+17/50*r)/2/(Dq r)^2 - (r^4+17/100*r^2) * D1 r/(Dq r)^3
  have cont_rqa : Continuous rqa := @cont_rqa
  have dDq : ∀ (r : ℝ), HasDerivAt Dq (D1 r) r := @dDq
  have Dq_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < Dq r := @Dq_pos
  have P2_pos : ∀ {r : ℝ} (h : 0 ≤ r), 0 < P2 r := @P2_pos
  have k_pos : ∀ {L : ℝ} (hL : 10 ≤ L), 0 ≤ 1/(L-3/5) + D1 L/Dq L - U2 L/P2 L := @k_pos
  have dD1 : ∀ (r : ℝ), HasDerivAt D1 (D2' r) r := @dD1
  have dJf : ∀ {r : ℝ} (h : 0 ≤ r), HasDerivAt Jf (Jf' r) r := @dJf
  have dkf : ∀ {r : ℝ} (h : 0 ≤ r) (ht : r - 3/5 ≠ 0), HasDerivAt kf (kf' r) r := @dkf
  have gs_id : ∀ {r : ℝ} (h : 0 ≤ r), 2 * rq r = (4*r^3 + 17/50*r) * (D1 r / Dq r) + (r^4+17/100*r^2) * (D2' r / Dq r - (D1 r)^2 / (Dq r)^2) - (r^4+17/100*r^2) * (D1 r / Dq r)^2 := @gs_id
  have rad_id : ∀ {r : ℝ} (h : 0 ≤ r) (ht : r - 3/5 ≠ 0), (r^4+17/100*r^2)/2/(Dq r)^2 * (1/(r-3/5) + D1 r/Dq r - U2 r/P2 r)^2 + (((4*r^3+17/50*r)/2/(Dq r)^2 - (r^4+17/100*r^2) * D1 r/(Dq r)^3) * (1/(r-3/5) + D1 r/Dq r - U2 r/P2 r) + (r^4+17/100*r^2)/2/(Dq r)^2 * (-1/(r-3/5)^2 + (D2' r/Dq r - (D1 r)^2/(Dq r)^2) - (U2d r/P2 r - (U2 r*P2d r)/(P2 r)^2))) + 107/100*r^2/(Dq r)^2 = -(r * radP r / (2 * (Dq r)^4 * (P2 r)^2)) := @rad_id
  have rqa_eq : ∀ {r : ℝ} (h : 0 ≤ r), rqa r = rq r := @rqa_eq
  have radP_nn : ∀ {r : ℝ} (hr : 0 ≤ r), 0 ≤ radP r := @radP_nn
  have hrq := cont_rqa
  have cf : Continuous f := continuous_iff_continuousAt.2 fun r => (hf r).continuousAt
  have cD : Continuous Dq := by unfold Dq; fun_prop
  have D1000 : ∀ r, 0 ≤ r → max (Dq r) 1 = Dq r := fun r hr => max_eq_left (by
    have : 0 ≤ 12*r + 32*r^2 + 64*r^3 := by positivity
    unfold Dq; linarith)
  have cM : Continuous (fun r => (max (Dq r) 1)⁻¹) :=
    (cD.max continuous_const).inv₀ fun r => (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'
  set c := f (3/5) * Dq (3/5) with hc
  set W : ℝ → ℝ := fun r => f r * Dq r - c with hW
  have dW : ∀ r, HasDerivAt W (f' r * Dq r + f r * D1 r) r := fun r => ((hf r).mul (dDq r)).sub_const c
  have W0 : W (3/5) = 0 := by simp [hW, hc]
  set b : ℝ → ℝ := fun r => Jf r * kf r * W r ^ 2 - (r^4+17/100*r^2)/2 * (D1 r/Dq r) * f r ^ 2 with hb
  have hcon : ContinuousOn b (Icc 0 L) := by
    have cs := dslope_cont dW (3/5)
    have cW : Continuous W := continuous_iff_continuousAt.2 fun r => (dW r).continuousAt
    have eb : ∀ r, b r = Jf r * ((D1 r/Dq r - U2 r/P2 r) * W r ^ 2 + W r * dslope W (3/5) r)
        - (r^4+17/100*r^2)/2 * (D1 r/Dq r) * f r ^ 2 := by
      intro r
      by_cases h : r = 3/5
      · simp only [hb]; rw [h, W0]; simp
      · have e : dslope W (3/5) r = W r * (1/(r-3/5)) := by
          rw [dslope_of_ne _ h, slope_def_field, W0]; ring
        simp only [hb, kf]; rw [e]; ring
    rw [show b = _ from funext eb]
    have cP : Continuous P2 := by unfold P2; fun_prop
    have cP' : Continuous U2 := by unfold U2; fun_prop
    have cD1 : Continuous D1 := by unfold D1; fun_prop
    have n1 : ∀ r ∈ Icc 0 L, Dq r ≠ 0 := fun r hr => (Dq_pos hr.1).ne'
    have n2 : ∀ r ∈ Icc 0 L, P2 r ≠ 0 := fun r hr => (P2_pos hr.1).ne'
    have q1 : ContinuousOn (fun r => D1 r/Dq r) (Icc 0 L) := cD1.continuousOn.div cD.continuousOn n1
    have q2 : ContinuousOn (fun r => U2 r/P2 r) (Icc 0 L) := cP'.continuousOn.div cP.continuousOn n2
    have q4 : Continuous (fun r : ℝ => (r^4+17/100*r^2)/2) := by fun_prop
    have q3 : ContinuousOn Jf (Icc 0 L) :=
      q4.continuousOn.div (cD.continuousOn.pow 2) fun r hr => pow_ne_zero 2 (n1 r hr)
    exact (q3.mul (((q1.sub q2).mul (cW.continuousOn.pow 2)).add (cW.continuousOn.mul cs.continuousOn))).sub
      ((q4.continuousOn.mul q1).mul (cf.continuousOn.pow 2))
  have := mono_int (g := fun r => (r^4+17/100*r^2)/2 * f' r ^ 2 - rqa r * f r ^ 2
      - 107/100 * r^2 * (f r - c * (max (Dq r) 1)⁻¹) ^ 2) (b := b) (L := L) (t := 3/5) (by norm_num) (by linarith)
    (by fun_prop) hcon (fun r hr hne => ?_)
  · have e0 : b 0 = 0 := by simp [hb, Jf]
    have eL : 0 ≤ b L := by
      have h1 : 0 ≤ kf L := k_pos hL
      have h2 := Dq_pos (r := L) (by linarith)
      have h3 : 0 ≤ Jf L := by unfold Jf; positivity
      have : 0 ≤ Jf L * kf L * W L ^ 2 := by positivity
      simp only [hb, h0]; simpa using this
    linarith
  · have hr0 := hr.1.le
    have ht : r - 3/5 ≠ 0 := sub_ne_zero.2 hne
    have h2 := Dq_pos hr0
    have e2 := h2.ne'
    have dq : HasDerivAt (fun r => D1 r/Dq r) (D2' r/Dq r - (D1 r)^2/(Dq r)^2) r :=
      ((dD1 r).div (dDq r) e2).congr_deriv (by field_simp)
    have db : HasDerivAt b ((Jf' r * kf r + Jf r * kf' r) * W r ^ 2 + Jf r * kf r * (2 * W r * (f' r * Dq r + f r * D1 r))
        - (((4*r^3+17/50*r)/2 * (D1 r/Dq r) + (r^4+17/100*r^2)/2 * (D2' r/Dq r - (D1 r)^2/(Dq r)^2)) * f r ^ 2
          + (r^4+17/100*r^2)/2 * (D1 r/Dq r) * (2 * f r * f' r))) r :=
      ((((dJf hr0).mul (dkf hr0 ht)).mul ((dW r).pow 2)).sub (((dA r).mul dq).mul ((hf r).pow 2))).congr_deriv (by simp)
    refine ⟨_, db, ?_⟩
    have g1 := gs_id hr0
    have g2 := rad_id hr0 ht
    rw [D1000 r hr0, rqa_eq hr0]
    have al := rad_alg (f := f r) (f' := f' r) (w := W r) (J' := Jf' r) (k := kf r) (k' := kf' r) (J := Jf r)
      (A := (r^4+17/100*r^2)/2) (D := Dq r) (E := D1 r) (F := D2' r) (r := r) (q := rq r)
      (R := r * radP r / (2 * (Dq r)^4 * (P2 r)^2)) (c := c) e2 rfl rfl (by rw [g1]; ring) (by unfold Jf kf Jf' kf'; exact g2)
    have hp := P2_pos hr0
    have p1 : 0 ≤ Jf r * (f' r * Dq r + f r * D1 r - kf r * W r)^2 := by unfold Jf; positivity
    have p2 : 0 ≤ r * radP r / (2 * (Dq r)^4 * (P2 r)^2) * W r ^ 2 := by have := radP_nn hr0; positivity
    linarith

end Deletion

end

end

section
open BigOperators MeasureTheory
open OMA.S_ionization_energy_exceeds_electron_affinity

section

open MeasureTheory Set Metric Real

open scoped RealInnerProductSpace ENNReal

namespace Deletion

lemma fr : Module.finrank ℝ E3 = 3 := by simp

set_option maxHeartbeats 800000 in
lemma polar_l {F : E3 → ℝ≥0∞} (hF : Measurable F) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    ∫⁻ x, F x = ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 2) * F (t • (ω : E3))) ∂sg := by
  intro sg
  have mp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have h1 : ∫⁻ x, F x = ∫⁻ x : ({(0:E3)}ᶜ : Set E3), F (x:E3) ∂(Measure.comap (Subtype.val) (volume : Measure E3)) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl]
    rw [← lintegral_add_compl F (measurableSet_singleton (0:E3)).compl]
    simp
  have hg : Measurable (fun p : ↥(Metric.sphere (0 : E3) 1) × Ioi (0:ℝ) => F ((p.2 : ℝ) • (p.1 : E3))) := by
    refine hF.comp ?_
    fun_prop
  have h2 : ∫⁻ x : ({(0:E3)}ᶜ : Set E3), F (x:E3) ∂(Measure.comap (Subtype.val) (volume : Measure E3)) =
      ∫⁻ p, F ((p.2 : ℝ) • (p.1 : E3)) ∂(sg.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
    rw [← mp.lintegral_comp hg]
    refine lintegral_congr fun x => ?_
    congr 1
    have hx : (x : E3) ≠ 0 := x.2
    simp [smul_smul, norm_ne_zero_iff.2 hx]
  rw [h1, h2, lintegral_prod _ hg.aemeasurable]
  refine lintegral_congr fun ω => ?_
  have hm : Measurable (fun t : Ioi (0:ℝ) => ENNReal.ofReal ((t:ℝ) ^ 2)) := by fun_prop
  rw [fr, Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hm (by exact hg.comp (by fun_prop : Measurable fun t : Ioi (0:ℝ) => (ω, t)))]
  simp only [Pi.mul_apply]
  exact lintegral_subtype_comap measurableSet_Ioi (fun t : ℝ => ENNReal.ofReal (t ^ 2) * F (t • (ω:E3)))

/-- unit vector in the direction of `x` -/

lemma un_smul {t : ℝ} (ht : 0 < t) (ω : ↥(Metric.sphere (0 : E3) 1)) :
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    un (t • (ω:E3)) = ω := by
  intro un
  have : ‖(ω:E3)‖ = 1 := by simpa using ω.2
  unfold un
  rw [norm_smul, this, mul_one, Real.norm_of_nonneg ht.le, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

lemma meas_un :
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    Measurable un := by
  intro un
  unfold un; fun_prop

lemma Ga_pos (x : E3) :
    let Ga (x : E3) : ℝ := Real.exp (-(1/2) * ‖x‖ ^ 2);
    0 < Ga x := by
  intro Ga
  exact exp_pos _

lemma cont_Ga :
    let Ga (x : E3) : ℝ := Real.exp (-(1/2) * ‖x‖ ^ 2);
    Continuous Ga := by
  intro Ga
  unfold Ga; fun_prop

lemma kk_pos :
    let kk : ℝ := √(Real.pi / 2);
    0 < kk := by
  intro kk
  unfold kk; positivity

set_option maxHeartbeats 800000 in
/-- radial Gaussian moments -/

lemma mom (n : ℕ) (c : ℝ) (hc : (1/2:ℝ) ^ (-((n:ℝ)+1)/2) * (1/2) * Gamma (((n:ℝ)+1)/2) = c * Real.sqrt (Real.pi/2)) (h0 : 0 ≤ c) :
    let kk : ℝ := √(Real.pi / 2);
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ n * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal (c * kk) := by
  intro kk
  have kk_pos : 0 < kk := @kk_pos
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := n) (b := 1/2) (by norm_num)
    (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith) (by norm_num)
  rw [hc] at h
  have e : ∀ t ∈ Ioi (0:ℝ), t ^ (n:ℝ) * exp (-(1/2) * t ^ (2:ℝ)) = t ^ n * exp (-(1/2) * t ^ 2) := by
    intro t _; rw [Real.rpow_natCast, Real.rpow_two]
  rw [setIntegral_congr_fun measurableSet_Ioi e] at h
  rw [← h, ofReal_integral_eq_lintegral_ofReal]
  · by_contra hn
    rw [integral_undef hn] at h
    rcases h0.eq_or_lt with h' | h'
    · have hG : 0 < Gamma (((n:ℝ)+1)/2) := Gamma_pos_of_pos (by positivity)
      rw [← h', zero_mul] at hc
      have : 0 < (1/2:ℝ) ^ (-((n:ℝ)+1)/2) * (1/2) * Gamma (((n:ℝ)+1)/2) := by positivity
      linarith
    · have := mul_pos h' kk_pos; linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have : (0:ℝ) < t := ht
    positivity

lemma half_rpow : (1/2:ℝ) ^ (-(1:ℝ)/2) = √2 := by
  rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  norm_num

set_option maxHeartbeats 800000 in
lemma kk_eq :
    let kk : ℝ := √(Real.pi / 2);
    √2 * (1/2) * √π = kk := by
  intro kk
  unfold kk
  rw [Real.sqrt_div pi_pos.le]
  have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : 0 < √2 := by positivity
  field_simp
  nlinarith

set_option maxHeartbeats 800000 in
lemma mom0 :
    let kk : ℝ := √(Real.pi / 2);
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 0 * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal kk := by
  intro kk
  have mom : ∀ (n : ℕ) (c : ℝ) (hc : (1/2:ℝ) ^ (-((n:ℝ)+1)/2) * (1/2) * Gamma (((n:ℝ)+1)/2) = c * kk) (h0 : 0 ≤ c), ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ n * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal (c * kk) := @mom
  have kk_eq : √2 * (1/2) * √π = kk := @kk_eq
  have := mom 0 1 (by
    have : ((0:ℕ):ℝ) = 0 := by norm_num
    rw [this, zero_add, half_rpow, Gamma_one_half_eq, kk_eq, one_mul]) (by norm_num)
  rwa [one_mul] at this

set_option maxHeartbeats 800000 in
lemma mom2 :
    let kk : ℝ := √(Real.pi / 2);
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 2 * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal kk := by
  intro kk
  have mom : ∀ (n : ℕ) (c : ℝ) (hc : (1/2:ℝ) ^ (-((n:ℝ)+1)/2) * (1/2) * Gamma (((n:ℝ)+1)/2) = c * kk) (h0 : 0 ≤ c), ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ n * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal (c * kk) := @mom
  have kk_eq : √2 * (1/2) * √π = kk := @kk_eq
  have := mom 2 1 (by
    have e1 : (-(((2:ℕ):ℝ)+1)/2) = -(1:ℝ)/2 + (-1) := by push_cast; norm_num
    have e2 : ((((2:ℕ):ℝ)+1)/2) = 1/2 + 1 := by push_cast; norm_num
    rw [e1, e2, Real.rpow_add (by norm_num), half_rpow, Gamma_add_one (by norm_num), Gamma_one_half_eq, ← kk_eq, Real.rpow_neg_one]
    ring) (by norm_num)
  rwa [one_mul] at this

set_option maxHeartbeats 800000 in
lemma mom4 :
    let kk : ℝ := √(Real.pi / 2);
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 4 * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal (3 * kk) := by
  intro kk
  have mom : ∀ (n : ℕ) (c : ℝ) (hc : (1/2:ℝ) ^ (-((n:ℝ)+1)/2) * (1/2) * Gamma (((n:ℝ)+1)/2) = c * kk) (h0 : 0 ≤ c), ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ n * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal (c * kk) := @mom
  have kk_eq : √2 * (1/2) * √π = kk := @kk_eq
  exact mom 4 3 (by
    have e1 : (-(((4:ℕ):ℝ)+1)/2) = -(1:ℝ)/2 + (-1) + (-1) := by push_cast; norm_num
    have e2 : ((((4:ℕ):ℝ)+1)/2) = 1/2 + 1 + 1 := by push_cast; norm_num
    rw [e1, e2, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), half_rpow, Gamma_add_one (by norm_num),
      Gamma_add_one (by norm_num), Gamma_one_half_eq, ← kk_eq, Real.rpow_neg_one]
    ring) (by norm_num)

set_option maxHeartbeats 800000 in
lemma gpol_aux (n : ℕ) (c : ℝ≥0∞) {w : ℝ → ℝ} (hw : Measurable w)
    (hc : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (w t) = c) {H : E3 → ℝ≥0∞} (hH : Measurable H) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    ∫⁻ x, ENNReal.ofReal (w ‖x‖) * H (un x) = c * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), H ω ∂sg := by
  intro sg un
  have meas_un : Measurable un := @meas_un
  have polar_l : ∀ {F : E3 → ℝ≥0∞} (hF : Measurable F), ∫⁻ x, F x = ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 2) * F (t • (ω : E3))) ∂sg := @polar_l
  have un_smul : ∀ {t : ℝ} (ht : 0 < t) (ω : ↥(Metric.sphere (0 : E3) 1)), un (t • (ω:E3)) = ω := @un_smul
  have hm : Measurable (fun x : E3 => ENNReal.ofReal (w ‖x‖) * H (un x)) :=
    (hw.comp measurable_norm).ennreal_ofReal.mul (hH.comp meas_un)
  have hH' : Measurable (fun ω : ↥(Metric.sphere (0 : E3) 1) => H ω) := hH.comp measurable_subtype_coe
  rw [polar_l hm, ← lintegral_const_mul _ hH']
  refine lintegral_congr fun ω => ?_
  have hω : ‖(ω:E3)‖ = 1 := by simpa using ω.2
  have : ∀ t ∈ Ioi (0:ℝ), ENNReal.ofReal (t ^ 2) * (ENNReal.ofReal (w ‖t • (ω:E3)‖) * H (un (t • (ω:E3)))) =
      ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (w t) * H ω := by
    intro t ht
    have ht' : (0:ℝ) < t := ht
    rw [un_smul ht', norm_smul, hω, mul_one, Real.norm_of_nonneg ht'.le, mul_assoc]
  rw [setLIntegral_congr_fun measurableSet_Ioi this, lintegral_mul_const _ (by fun_prop), hc]

set_option maxHeartbeats 800000 in
lemma gpol {H : E3 → ℝ≥0∞} (hH : Measurable H) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Ga (x : E3) : ℝ := Real.exp (-(1/2) * ‖x‖ ^ 2);
    let kk : ℝ := √(Real.pi / 2);
    ∫⁻ x, ENNReal.ofReal (Ga x) * H (un x) = ENNReal.ofReal kk * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), H ω ∂sg := by
  intro sg un Ga kk
  have gpol_aux : ∀ (n : ℕ) (c : ℝ≥0∞) {w : ℝ → ℝ} (hw : Measurable w) (hc : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (w t) = c) {H : E3 → ℝ≥0∞} (hH : Measurable H), ∫⁻ x, ENNReal.ofReal (w ‖x‖) * H (un x) = c * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), H ω ∂sg := @gpol_aux
  have mom2 : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 2 * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal kk := @mom2
  refine gpol_aux 0 _ (w := fun t => exp (-(1/2) * t ^ 2)) (by fun_prop) ?_ hH
  rw [← mom2]
  refine lintegral_congr fun t => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]

set_option maxHeartbeats 800000 in
lemma gpol_inv {H : E3 → ℝ≥0∞} (hH : Measurable H) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Ga (x : E3) : ℝ := Real.exp (-(1/2) * ‖x‖ ^ 2);
    let kk : ℝ := √(Real.pi / 2);
    ∫⁻ x, ENNReal.ofReal (Ga x * (‖x‖⁻¹) ^ 2) * H (un x) = ENNReal.ofReal kk * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), H ω ∂sg := by
  intro sg un Ga kk
  have gpol_aux : ∀ (n : ℕ) (c : ℝ≥0∞) {w : ℝ → ℝ} (hw : Measurable w) (hc : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (w t) = c) {H : E3 → ℝ≥0∞} (hH : Measurable H), ∫⁻ x, ENNReal.ofReal (w ‖x‖) * H (un x) = c * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), H ω ∂sg := @gpol_aux
  have mom0 : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 0 * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal kk := @mom0
  refine gpol_aux 0 _ (w := fun t => exp (-(1/2) * t ^ 2) * (t⁻¹) ^ 2) (by fun_prop) ?_ hH
  rw [← mom0]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have : (0:ℝ) < t := ht
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

lemma g_mass :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let Ga (x : E3) : ℝ := Real.exp (-(1/2) * ‖x‖ ^ 2);
    let kk : ℝ := √(Real.pi / 2);
    ∫⁻ x, ENNReal.ofReal (Ga x) = ENNReal.ofReal kk * sg univ := by
  intro sg Ga kk
  let un (x : E3) : E3 := ‖x‖⁻¹ • x
  have gpol : ∀ {H : E3 → ℝ≥0∞} (hH : Measurable H), ∫⁻ x, ENNReal.ofReal (Ga x) * H (un x) = ENNReal.ofReal kk * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), H ω ∂sg := @gpol
  have := gpol (H := fun _ => 1) measurable_const
  simpa using this

set_option maxHeartbeats 800000 in
lemma g_sq :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let Ga (x : E3) : ℝ := Real.exp (-(1/2) * ‖x‖ ^ 2);
    let kk : ℝ := √(Real.pi / 2);
    ∫⁻ x, ENNReal.ofReal (Ga x * ‖x‖ ^ 2) = ENNReal.ofReal (3 * kk) * sg univ := by
  intro sg Ga kk
  let un (x : E3) : E3 := ‖x‖⁻¹ • x
  have gpol_aux : ∀ (n : ℕ) (c : ℝ≥0∞) {w : ℝ → ℝ} (hw : Measurable w) (hc : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (w t) = c) {H : E3 → ℝ≥0∞} (hH : Measurable H), ∫⁻ x, ENNReal.ofReal (w ‖x‖) * H (un x) = c * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), H ω ∂sg := @gpol_aux
  have mom4 : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 4 * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal (3 * kk) := @mom4
  have := gpol_aux 0 (ENNReal.ofReal (3 * kk)) (w := fun t => exp (-(1/2) * t ^ 2) * t ^ 2) (by fun_prop) (by
    rw [← mom4]
    refine lintegral_congr fun t => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring) (H := fun _ => 1) measurable_const
  simp only [mul_one, lintegral_const, one_mul] at this
  exact this

end Deletion

end

section

open MeasureTheory Set Metric Real

open scoped RealInnerProductSpace ENNReal

namespace Deletion

lemma mp_sh2 (b : ℝ) : MeasurePreserving (fun p : E3 × E3 => (p.1, p.2 + b • p.1)) (volume.prod volume) (volume.prod volume) := (MeasurePreserving.id (volume : Measure E3)).skew_product (g := fun x y => y + b • x) (by fun_prop)
    (Filter.Eventually.of_forall fun x => (measurePreserving_add_right (volume : Measure E3) (b • x)).map_eq)

lemma mp_sh1 (a : ℝ) : MeasurePreserving (fun p : E3 × E3 => (p.1 + a • p.2, p.2)) (volume.prod volume) (volume.prod volume) := (Measure.measurePreserving_swap.comp (mp_sh2 a)).comp Measure.measurePreserving_swap

set_option maxHeartbeats 800000 in
lemma mp_rot {θ : ℝ} (h : sin θ ≠ 0) : MeasurePreserving
    (fun p : E3 × E3 => (cos θ • p.1 + sin θ • p.2, (-sin θ) • p.1 + cos θ • p.2)) (volume.prod volume) (volume.prod volume) := by
  have := ((mp_sh1 ((1 - cos θ) / sin θ)).comp (mp_sh2 (-sin θ))).comp (mp_sh1 ((1 - cos θ) / sin θ))
  convert this using 1
  funext p
  have e1 : 1 + (1 - cos θ) / sin θ * (-sin θ) = cos θ := by field_simp; ring
  have e2 : (1 - cos θ) / sin θ * (1 + cos θ) = sin θ := by
    field_simp; have := sin_sq_add_cos_sq θ; nlinarith
  simp only [Function.comp]
  ext1
  · simp only
    have : p.1 + ((1 - cos θ) / sin θ) • p.2 + ((1 - cos θ) / sin θ) • (p.2 + (-sin θ) • (p.1 + ((1 - cos θ) / sin θ) • p.2))
        = (1 + (1 - cos θ) / sin θ * (-sin θ)) • p.1 + ((1 - cos θ) / sin θ * (1 + (1 + (1 - cos θ) / sin θ * (-sin θ)))) • p.2 := by module
    rw [this, e1, e2]
  · simp only
    have : p.2 + (-sin θ) • (p.1 + ((1 - cos θ) / sin θ) • p.2) = (-sin θ) • p.1 + (1 + (1 - cos θ) / sin θ * (-sin θ)) • p.2 := by module
    rw [this, e1]

set_option maxHeartbeats 800000 in
lemma iso_mom (A : E3 →L[ℝ] ℝ) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let Ga (x : E3) : ℝ := Real.exp (-(1/2) * ‖x‖ ^ 2);
    let kk : ℝ := √(Real.pi / 2);
    ∫⁻ q, ENNReal.ofReal (Ga q * (A q) ^ 2) = ENNReal.ofReal kk * sg univ * ENNReal.ofReal (∑ α, (A (bv α)) ^ 2) := by
  intro sg bv Ga kk
  have cont_Ga : Continuous Ga := @cont_Ga
  have Ga_pos : ∀ (x : E3), 0 < Ga x := @Ga_pos
  have g_sq : ∫⁻ x, ENNReal.ofReal (Ga x * ‖x‖ ^ 2) = ENNReal.ofReal (3 * kk) * sg univ := @g_sq
  set M : E3 → ℝ≥0∞ := fun a => ∫⁻ q, ENNReal.ofReal (Ga q * ⟪a, q⟫ ^ 2) with hM
  have inv : ∀ a b : E3, ‖a‖ = ‖b‖ → M a = M b := by
    intro a b hab
    set R := Submodule.reflection (ℝ ∙ (a - b))ᗮ
    have hR : R a = b := Submodule.reflection_sub hab
    have mp := R.measurePreserving
    have hm : Measurable (fun q => ENNReal.ofReal (Ga q * ⟪b, q⟫ ^ 2)) := by have := cont_Ga; fun_prop
    simp only [hM]
    rw [← mp.lintegral_comp hm]
    refine lintegral_congr fun q => ?_
    simp only [Ga]
    rw [← hR, R.inner_map_map, R.norm_map]
  obtain ⟨a, ha⟩ : ∃ a : E3, ∀ q, A q = ⟪a, q⟫ :=
    ⟨(InnerProductSpace.toDual ℝ E3).symm A, fun q => by simp⟩
  have hna : ∑ α, (A (bv α)) ^ 2 = ‖a‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [ha, EuclideanSpace.inner_single_right]; simp
  have h3 : 3 * M a = ENNReal.ofReal (‖a‖ ^ 2) * (ENNReal.ofReal (3 * kk) * sg univ) := by
    have h1 : ∀ α : Fin 3, M a = M (‖a‖ • bv α) := fun α => inv _ _ (by simp [norm_smul,bv])
    calc 3 * M a = ∑ _α : Fin 3, M a := by simp
      _ = ∑ α : Fin 3, M (‖a‖ • bv α) := Finset.sum_congr rfl fun α _ => h1 α
      _ = ∫⁻ q, ∑ α : Fin 3, ENNReal.ofReal (Ga q * ⟪‖a‖ • bv α, q⟫ ^ 2) := by
          rw [lintegral_finsetSum _ fun α _ => by have := cont_Ga; fun_prop]
      _ = ∫⁻ q, ENNReal.ofReal (‖a‖ ^ 2) * ENNReal.ofReal (Ga q * ‖q‖ ^ 2) := by
          refine lintegral_congr fun q => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun α _ => mul_nonneg (Ga_pos q).le (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1
          have hq : ‖q‖ ^ 2 = ∑ α, ‖q α‖ ^ 2 := EuclideanSpace.norm_sq_eq q
          rw [hq, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [inner_smul_left, EuclideanSpace.inner_single_left]; simp; ring
      _ = _ := by rw [lintegral_const_mul _ (by have := cont_Ga; fun_prop), g_sq]
  have h4 : ∫⁻ q, ENNReal.ofReal (Ga q * (A q) ^ 2) = M a := by simp only [hM, ha]
  rw [h4, hna]
  have h5 : ENNReal.ofReal (3 * kk) = 3 * ENNReal.ofReal kk := by
    rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [h5] at h3
  have h6 : 3 * M a = 3 * (ENNReal.ofReal kk * sg univ * ENNReal.ofReal (‖a‖ ^ 2)) := by rw [h3]; ring
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).1 h6

set_option maxHeartbeats 800000 in
/-- Cauchy–Schwarz along a path -/

lemma path_cs {h h' : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hd : ∀ θ ∈ Icc 0 L, HasDerivAt h (h' θ) θ)
    (hc : ContinuousOn h' (Icc 0 L)) : ENNReal.ofReal ((h L - h 0) ^ 2) ≤ ENNReal.ofReal L * ∫⁻ θ in Ioc 0 L, ENNReal.ofReal (h' θ ^ 2) := by
  have hu : uIcc 0 L = Icc 0 L := uIcc_of_le hL.le
  have i1 : IntervalIntegrable h' volume 0 L := (hu ▸ hc).intervalIntegrable
  have i2 : IntervalIntegrable (fun θ => h' θ ^ 2) volume 0 L := (hu ▸ (hc.pow 2)).intervalIntegrable
  have f : ∫ θ in (0:ℝ)..L, h' θ = h L - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ hθ => hd θ (hu ▸ hθ)) i1
  set m := (h L - h 0) / L with hm
  have key : 0 ≤ ∫ θ in (0:ℝ)..L, (h' θ - m) ^ 2 := intervalIntegral.integral_nonneg hL.le fun _ _ => sq_nonneg _
  have e : ∫ θ in (0:ℝ)..L, (h' θ - m) ^ 2 = (∫ θ in (0:ℝ)..L, h' θ ^ 2) - 2 * m * (h L - h 0) + m ^ 2 * L := by
    have : ∀ θ, (h' θ - m) ^ 2 = h' θ ^ 2 - 2 * m * h' θ + m ^ 2 := fun θ => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_add (i2.sub (i1.const_mul _)) (by simp), intervalIntegral.integral_sub i2 (i1.const_mul _),
      intervalIntegral.integral_const_mul, f]
    simp; ring
  have k2 : (h L - h 0) ^ 2 ≤ L * ∫ θ in (0:ℝ)..L, h' θ ^ 2 := by
    rw [e, hm] at key
    have : 0 ≤ L * ((∫ θ in (0:ℝ)..L, h' θ ^ 2) - 2 * ((h L - h 0) / L) * (h L - h 0) + ((h L - h 0) / L) ^ 2 * L) := mul_nonneg hL.le key
    have e2 : L * ((∫ θ in (0:ℝ)..L, h' θ ^ 2) - 2 * ((h L - h 0) / L) * (h L - h 0) + ((h L - h 0) / L) ^ 2 * L) =
      L * (∫ θ in (0:ℝ)..L, h' θ ^ 2) - (h L - h 0) ^ 2 := by field_simp; ring
    linarith
  refine (ENNReal.ofReal_le_ofReal k2).trans ?_
  rw [ENNReal.ofReal_mul hL.le, intervalIntegral.integral_of_le hL.le,
    ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).1 i2)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]

set_option maxHeartbeats 800000 in
/-- derivative of the direction of a moving point -/

lemma hasDerivAt_un {p : ℝ → E3} {p' : E3} {θ : ℝ} (h : HasDerivAt p p' θ) (h0 : p θ ≠ 0) :
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    HasDerivAt (fun θ => un (p θ)) (‖p θ‖⁻¹ • (p' - ⟪un (p θ), p'⟫ • un (p θ))) θ := by
  intro un
  have hn : 0 < ‖p θ‖ := norm_pos_iff.2 h0
  have h1 : HasDerivAt (fun θ => ‖p θ‖ ^ 2) (2 * ⟪p θ, p'⟫) θ := h.norm_sq
  have h2 : HasDerivAt (fun θ => ‖p θ‖) (2 * ⟪p θ, p'⟫ / (2 * ‖p θ‖)) θ := by
    have := h1.sqrt (by positivity)
    simpa only [Real.sqrt_sq (norm_nonneg _)] using this
  have h3 := (h2.inv hn.ne').smul h
  have e : ‖p θ‖⁻¹ • (p' - ⟪un (p θ), p'⟫ • un (p θ)) =
      (‖p θ‖)⁻¹ • p' + (-(2 * ⟪p θ, p'⟫ / (2 * ‖p θ‖)) / ‖p θ‖ ^ 2) • p θ := by
    unfold un
    rw [inner_smul_left]
    simp only [conj_trivial, smul_sub, smul_smul]
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp
  rw [e]
  exact h3

end Deletion

end

section

open MeasureTheory Set Metric Real

open scoped RealInnerProductSpace ENNReal

namespace Deletion

lemma S2_norm (ω : ↥(Metric.sphere (0 : E3) 1)) : ‖(ω:E3)‖ = 1 := by simpa using ω.2

lemma un_S2 (ω : ↥(Metric.sphere (0 : E3) 1)) :
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    un (ω:E3) = ω := by
  intro un
  unfold un; rw [S2_norm]; simp

section

lemma cont_fd {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) : Continuous (fun z : E3 × E3 => fderiv ℝ u z.1 z.2) := ((hu.continuous_fderiv (by norm_num)).comp continuous_fst).clm_apply continuous_snd

set_option maxHeartbeats 800000 in
lemma meas_Tq {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) :
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    Measurable (fun z : E3 × E3 => Tq u r z.1 z.2) := by
  intro un Tq
  have meas_un : Measurable un := @meas_un
  have h1 : Measurable (fun z : E3 × E3 => ((r • un z.1, z.2 - ⟪un z.1, z.2⟫ • un z.1) : E3 × E3)) := by
    have := meas_un
    have h2 : Measurable (fun z : E3 × E3 => un z.1) := this.comp measurable_fst
    have h3 : Measurable (fun z : E3 × E3 => ⟪un z.1, z.2⟫) := h2.inner measurable_snd
    exact (h2.const_smul r).prodMk (measurable_snd.sub (h3.smul h2))
  exact (cont_fd hu).measurable.comp h1

set_option maxHeartbeats 800000 in
lemma meas_Dp {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) :
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    let Dp (u : E3 → ℝ) (r : ℝ) (p : E3) : ℝ := ∑ α, (Tq u r p (bv α)) ^ 2;
    Measurable (Dp u r) := by
  intro bv un Tq Dp
  have meas_Tq : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ), Measurable (fun z : E3 × E3 => Tq u r z.1 z.2) := @meas_Tq
  unfold Dp
  exact Finset.measurable_sum _ fun α _ => ((meas_Tq hu r).comp (measurable_id.prodMk measurable_const)).pow_const 2

set_option maxHeartbeats 800000 in
lemma Tq_mom {u : E3 → ℝ} (r : ℝ) (p : E3) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Ga (x : E3) : ℝ := Real.exp (-(1/2) * ‖x‖ ^ 2);
    let kk : ℝ := √(Real.pi / 2);
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    let Dp (u : E3 → ℝ) (r : ℝ) (p : E3) : ℝ := ∑ α, (Tq u r p (bv α)) ^ 2;
    ∫⁻ q, ENNReal.ofReal (Ga q * (Tq u r p q) ^ 2) = ENNReal.ofReal kk * sg univ * ENNReal.ofReal (Dp u r p) := by
  intro sg bv un Ga kk Tq Dp
  have iso_mom : ∀ (A : E3 →L[ℝ] ℝ), ∫⁻ q, ENNReal.ofReal (Ga q * (A q) ^ 2) = ENNReal.ofReal kk * sg univ * ENNReal.ofReal (∑ α, (A (bv α)) ^ 2) := @iso_mom
  have := iso_mom ((fderiv ℝ u (r • un p)).comp (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ (un p)).smulRight (un p)))
  simpa [Tq, Dp] using this

set_option maxHeartbeats 800000 in
lemma inner_int {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Ga (x : E3) : ℝ := Real.exp (-(1/2) * ‖x‖ ^ 2);
    let kk : ℝ := √(Real.pi / 2);
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    let Dp (u : E3 → ℝ) (r : ℝ) (p : E3) : ℝ := ∑ α, (Tq u r p (bv α)) ^ 2;
    ∫⁻ z : E3 × E3, ENNReal.ofReal (Ga z.1 * Ga z.2 * (r * ‖z.1‖⁻¹ * Tq u r z.1 z.2) ^ 2) ∂(volume.prod volume) =
    ENNReal.ofReal kk * sg univ * (ENNReal.ofReal kk * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), ENNReal.ofReal (r ^ 2 * Dp u r ω) ∂sg) := by
  intro sg bv un Ga kk Tq Dp
  have cont_Ga : Continuous Ga := @cont_Ga
  have meas_Tq : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ), Measurable (fun z : E3 × E3 => Tq u r z.1 z.2) := @meas_Tq
  have meas_Dp : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ), Measurable (Dp u r) := @meas_Dp
  have Ga_pos : ∀ (x : E3), 0 < Ga x := @Ga_pos
  have Tq_mom : ∀ {u : E3 → ℝ} (r : ℝ) (p : E3), ∫⁻ q, ENNReal.ofReal (Ga q * (Tq u r p q) ^ 2) = ENNReal.ofReal kk * sg univ * ENNReal.ofReal (Dp u r p) := @Tq_mom
  have meas_un : Measurable un := @meas_un
  have gpol_inv : ∀ {H : E3 → ℝ≥0∞} (hH : Measurable H), ∫⁻ x, ENNReal.ofReal (Ga x * (‖x‖⁻¹) ^ 2) * H (un x) = ENNReal.ofReal kk * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), H ω ∂sg := @gpol_inv
  have hG1 : Measurable (fun z : E3 × E3 => Ga z.1) := cont_Ga.measurable.comp measurable_fst
  have hG2 : Measurable (fun z : E3 × E3 => Ga z.2) := cont_Ga.measurable.comp measurable_snd
  have hT := meas_Tq hu r
  have hm : Measurable (fun z : E3 × E3 => ENNReal.ofReal (Ga z.1 * Ga z.2 * (r * ‖z.1‖⁻¹ * Tq u r z.1 z.2) ^ 2)) :=
    ((hG1.mul hG2).mul (((measurable_const.mul measurable_fst.norm.inv).mul hT).pow_const 2)).ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  have hD := meas_Dp hu r
  have h1 : ∀ p : E3, ∫⁻ q, ENNReal.ofReal (Ga p * Ga q * (r * ‖p‖⁻¹ * Tq u r p q) ^ 2) =
      ENNReal.ofReal kk * sg univ * (ENNReal.ofReal (Ga p * (‖p‖⁻¹) ^ 2) * ENNReal.ofReal (r ^ 2 * Dp u r (un p))) := by
    intro p
    have hc : 0 ≤ Ga p * (‖p‖⁻¹) ^ 2 * r ^ 2 := by have := Ga_pos p; positivity
    have : ∀ q, ENNReal.ofReal (Ga p * Ga q * (r * ‖p‖⁻¹ * Tq u r p q) ^ 2) =
        ENNReal.ofReal (Ga p * (‖p‖⁻¹) ^ 2 * r ^ 2) * ENNReal.ofReal (Ga q * (Tq u r p q) ^ 2) := by
      intro q; rw [← ENNReal.ofReal_mul hc]; congr 1; ring
    simp_rw [this]
    have hq : Measurable (fun q => ENNReal.ofReal (Ga q * (Tq u r p q) ^ 2)) :=
      (cont_Ga.measurable.mul ((hT.comp (measurable_const.prodMk measurable_id)).pow_const 2)).ennreal_ofReal
    rw [lintegral_const_mul _ hq, Tq_mom, ENNReal.ofReal_mul (by have := Ga_pos p; positivity), ENNReal.ofReal_mul (sq_nonneg r)]
    have hun : Dp u r (un p) = Dp u r p := by
      have : un (un p) = un p := by
        by_cases h : p = 0
        · simp [h, un]
        · have : ‖un p‖ = 1 := by unfold un; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
          conv_lhs => unfold un
          rw [show ‖‖p‖⁻¹ • p‖ = 1 from this]; simp [un]
      simp only [Dp, Tq, this]
    rw [hun]; ring
  simp_rw [h1]
  have hH : Measurable (fun p : E3 => ENNReal.ofReal (r ^ 2 * Dp u r p)) := (hD.const_mul _).ennreal_ofReal
  rw [lintegral_const_mul _ (by
    exact ((cont_Ga.measurable.mul (measurable_norm.inv.pow_const 2)).ennreal_ofReal).mul (hH.comp meas_un)), gpol_inv hH]

lemma dir_deriv (r : ℝ) {p : ℝ → E3} {q : E3} {θ : ℝ} (h : HasDerivAt p q θ) (h0 : p θ ≠ 0) :
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    HasDerivAt (fun θ => r • un (p θ)) (r • (‖p θ‖⁻¹ • (q - ⟪un (p θ), q⟫ • un (p θ)))) θ := by
  intro un
  have hasDerivAt_un : ∀ {p : ℝ → E3} {p' : E3} {θ : ℝ} (h : HasDerivAt p p' θ) (h0 : p θ ≠ 0), HasDerivAt (fun θ => un (p θ)) (‖p θ‖⁻¹ • (p' - ⟪un (p θ), p'⟫ • un (p θ))) θ := @hasDerivAt_un
  exact (hasDerivAt_un h h0).fun_const_smul r

lemma comp_deriv {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) {g : ℝ → E3} {g' : E3} {θ : ℝ} (h : HasDerivAt g g' θ) : HasDerivAt (fun θ => u (g θ)) (fderiv ℝ u (g θ) g') θ := by
  have h1 : HasFDerivAt u (fderiv ℝ u (g θ)) (g θ) := ((hu.differentiable (by norm_num)) (g θ)).hasFDerivAt
  exact h1.comp_hasDerivAt θ h

lemma Tq_scale {u : E3 → ℝ} (r : ℝ) (y q : E3) (c : ℝ) :
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    r * c * Tq u r y q = fderiv ℝ u (r • un y) (r • (c • (q - ⟪un y, q⟫ • un y))) := by
  intro un Tq
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

set_option maxHeartbeats 800000 in
lemma Tq_cont {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) {p p' : ℝ → E3} {K : Set ℝ} (h : ContinuousOn (fun θ => ‖p θ‖⁻¹ • p θ) K) (h' : Continuous p') :
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    ContinuousOn (fun θ => Tq u r (p θ) (p' θ)) K := by
  intro un Tq
  have h2 : ContinuousOn (fun θ => ⟪un (p θ), p' θ⟫) K := ContinuousOn.inner (𝕜 := ℝ) h h'.continuousOn
  have h3 : ContinuousOn (fun θ => ⟪un (p θ), p' θ⟫ • un (p θ)) K := h2.smul h
  have h1 : ContinuousOn (fun θ => ((r • un (p θ), p' θ - ⟪un (p θ), p' θ⟫ • un (p θ)) : E3 × E3)) K :=
    (h.const_smul r).prodMk (h'.continuousOn.sub h3)
  exact (cont_fd hu).comp_continuousOn h1

set_option maxHeartbeats 800000 in
lemma path_gen {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) {p p' : ℝ → E3} {L : ℝ} (hL : 0 < L) (hp : ∀ θ, HasDerivAt p (p' θ) θ) (hcp' : Continuous p')
    (hne : ∀ θ ∈ Icc 0 L, p θ ≠ 0) :
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    ENNReal.ofReal ((u (r • un (p L)) - u (r • un (p 0))) ^ 2) ≤ ENNReal.ofReal L * ∫⁻ θ in Ioc 0 L,
      ENNReal.ofReal ((r * ‖p θ‖⁻¹ * Tq u r (p θ) (p' θ)) ^ 2) := by
  intro un Tq
  have Tq_scale : ∀ {u : E3 → ℝ} (r : ℝ) (y q : E3) (c : ℝ), r * c * Tq u r y q = fderiv ℝ u (r • un y) (r • (c • (q - ⟪un y, q⟫ • un y))) := @Tq_scale
  have dir_deriv : ∀ (r : ℝ) {p : ℝ → E3} {q : E3} {θ : ℝ} (h : HasDerivAt p q θ) (h0 : p θ ≠ 0), HasDerivAt (fun θ => r • un (p θ)) (r • (‖p θ‖⁻¹ • (q - ⟪un (p θ), q⟫ • un (p θ)))) θ := @dir_deriv
  have Tq_cont : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) {p p' : ℝ → E3} {K : Set ℝ} (h : ContinuousOn (fun θ => un (p θ)) K) (h' : Continuous p'), ContinuousOn (fun θ => Tq u r (p θ) (p' θ)) K := @Tq_cont
  have hcp : Continuous p := continuous_iff_continuousAt.2 fun θ => (hp θ).continuousAt
  have hd : ∀ θ ∈ Icc 0 L, HasDerivAt (fun θ => u (r • un (p θ))) (r * ‖p θ‖⁻¹ * Tq u r (p θ) (p' θ)) θ := by
    intro θ hθ
    rw [Tq_scale]
    exact comp_deriv hu (dir_deriv r (hp θ) (hne θ hθ))
  have hinv : ContinuousOn (fun θ => ‖p θ‖⁻¹) (Icc 0 L) := hcp.norm.continuousOn.inv₀ fun θ hθ => norm_ne_zero_iff.2 (hne θ hθ)
  have hcun : ContinuousOn (fun θ => un (p θ)) (Icc 0 L) := hinv.smul hcp.continuousOn
  exact path_cs hL hd ((continuousOn_const.mul hinv).mul (Tq_cont hu r hcun hcp'))

set_option maxHeartbeats 800000 in
lemma circ_ne {x y : E3} (hx : x ≠ 0) (hy : y ∉ Submodule.span ℝ {x}) (θ : ℝ) : cos θ • x + sin θ • y ≠ 0 := by
  intro h
  by_cases hs : sin θ = 0
  · have hc : cos θ ≠ 0 := by intro hc; have := sin_sq_add_cos_sq θ; rw [hs, hc] at this; norm_num at this
    rw [hs, zero_smul, add_zero, smul_eq_zero] at h
    exact h.elim hc hx
  · apply hy
    rw [Submodule.mem_span_singleton]
    refine ⟨-(sin θ)⁻¹ * cos θ, ?_⟩
    have h2 : sin θ • y = -(cos θ • x) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
    have : y = (sin θ)⁻¹ • (sin θ • y) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
    rw [this, h2]; module

set_option maxHeartbeats 800000 in
lemma path_pt {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) {x y : E3} (hx : x ≠ 0) (hy : y ∉ Submodule.span ℝ {x}) :
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    ENNReal.ofReal ((u (r • un x) - u (r • un y)) ^ 2) ≤ ENNReal.ofReal (π/2) * ∫⁻ θ in Ioc 0 (π/2),
      ENNReal.ofReal ((r * ‖cos θ • x + sin θ • y‖⁻¹ * Tq u r (cos θ • x + sin θ • y) ((-sin θ) • x + cos θ • y)) ^ 2) := by
  intro un Tq
  have path_gen : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) {p p' : ℝ → E3} {L : ℝ} (hL : 0 < L) (hp : ∀ θ, HasDerivAt p (p' θ) θ) (hcp' : Continuous p') (hne : ∀ θ ∈ Icc 0 L, p θ ≠ 0), ENNReal.ofReal ((u (r • un (p L)) - u (r • un (p 0))) ^ 2) ≤ ENNReal.ofReal L * ∫⁻ θ in Ioc 0 L, ENNReal.ofReal ((r * ‖p θ‖⁻¹ * Tq u r (p θ) (p' θ)) ^ 2) := @path_gen
  have hp : ∀ θ, HasDerivAt (fun θ => cos θ • x + sin θ • y) ((-sin θ) • x + cos θ • y) θ := fun θ =>
    ((hasDerivAt_cos θ).smul_const x).add ((hasDerivAt_sin θ).smul_const y)
  have := path_gen hu r (L := π/2) (by positivity) hp (by fun_prop) (fun θ _ => circ_ne hx hy θ)
  have e1 : cos (π/2) • x + sin (π/2) • y = y := by simp
  have e2 : cos (0:ℝ) • x + sin (0:ℝ) • y = x := by simp
  simp only [e1, e2] at this
  rwa [← neg_sub, neg_sq] at this

set_option maxHeartbeats 800000 in
lemma gauss_sph {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Ga (x : E3) : ℝ := Real.exp (-(1/2) * ‖x‖ ^ 2);
    let kk : ℝ := √(Real.pi / 2);
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    let Dp (u : E3 → ℝ) (r : ℝ) (p : E3) : ℝ := ∑ α, (Tq u r p (bv α)) ^ 2;
    ∫⁻ x : E3, ∫⁻ y : E3, ENNReal.ofReal (Ga x * Ga y * (u (r • un x) - u (r • un y)) ^ 2) ≤
    ENNReal.ofReal (π/2) * (ENNReal.ofReal (π/2) *
      (ENNReal.ofReal kk * sg univ * (ENNReal.ofReal kk * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), ENNReal.ofReal (r ^ 2 * Dp u r ω) ∂sg))) := by
  intro sg bv un Ga kk Tq Dp
  have cont_Ga : Continuous Ga := @cont_Ga
  have meas_Tq : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ), Measurable (fun z : E3 × E3 => Tq u r z.1 z.2) := @meas_Tq
  have path_pt : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) {x y : E3} (hx : x ≠ 0) (hy : y ∉ Submodule.span ℝ {x}), ENNReal.ofReal ((u (r • un x) - u (r • un y)) ^ 2) ≤ ENNReal.ofReal (π/2) * ∫⁻ θ in Ioc 0 (π/2), ENNReal.ofReal ((r * ‖cos θ • x + sin θ • y‖⁻¹ * Tq u r (cos θ • x + sin θ • y) ((-sin θ) • x + cos θ • y)) ^ 2) := @path_pt
  have Ga_pos : ∀ (x : E3), 0 < Ga x := @Ga_pos
  have inner_int : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ), ∫⁻ z : E3 × E3, ENNReal.ofReal (Ga z.1 * Ga z.2 * (r * ‖z.1‖⁻¹ * Tq u r z.1 z.2) ^ 2) ∂(volume.prod volume) = ENNReal.ofReal kk * sg univ * (ENNReal.ofReal kk * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), ENNReal.ofReal (r ^ 2 * Dp u r ω) ∂sg) := @inner_int
  set F : E3 × E3 → ℝ≥0∞ := fun z => ENNReal.ofReal (Ga z.1 * Ga z.2 * (r * ‖z.1‖⁻¹ * Tq u r z.1 z.2) ^ 2) with hF
  have hG1 : Measurable (fun z : E3 × E3 => Ga z.1) := cont_Ga.measurable.comp measurable_fst
  have hG2 : Measurable (fun z : E3 × E3 => Ga z.2) := cont_Ga.measurable.comp measurable_snd
  have hFm : Measurable F := ((hG1.mul hG2).mul (((measurable_const.mul measurable_fst.norm.inv).mul (meas_Tq hu r)).pow_const 2)).ennreal_ofReal
  set R : ℝ → E3 × E3 → E3 × E3 := fun θ p => (cos θ • p.1 + sin θ • p.2, (-sin θ) • p.1 + cos θ • p.2) with hR
  have hRm : Measurable (fun q : (E3 × E3) × ℝ => R q.2 q.1) := by
    simp only [hR]; exact Continuous.measurable (by fun_prop)
  have hGR : ∀ θ (z : E3 × E3), Ga (R θ z).1 * Ga (R θ z).2 = Ga z.1 * Ga z.2 := by
    intro θ z
    simp only [Ga, hR, ← Real.exp_add]
    congr 1
    rw [norm_add_sq_real, norm_add_sq_real]
    simp only [norm_smul, inner_smul_left, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs, conj_trivial, neg_sq]
    have := sin_sq_add_cos_sq θ
    linear_combination (-(1/2) * (‖z.1‖^2 + ‖z.2‖^2)) * this
  have step : ∀ x : E3, x ≠ 0 → ∫⁻ y : E3, ENNReal.ofReal (Ga x * Ga y * (u (r • un x) - u (r • un y)) ^ 2) ≤
      ∫⁻ y : E3, ENNReal.ofReal (π/2) * ∫⁻ θ in Ioc 0 (π/2), F (R θ (x, y)) := by
    intro x hx
    refine lintegral_mono_ae ?_
    have hsp : (Submodule.span ℝ {x}) ≠ ⊤ := by
      intro h
      have := finrank_span_singleton (K := ℝ) hx
      rw [h, finrank_top, fr] at this; norm_num at this
    have h0 := Measure.addHaar_submodule (volume : Measure E3) _ hsp
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy
    have := path_pt hu r hx hy
    have hg : 0 ≤ Ga x * Ga y := (mul_pos (Ga_pos x) (Ga_pos y)).le
    rw [ENNReal.ofReal_mul hg]
    refine (mul_le_mul_right this _).trans (le_of_eq ?_)
    rw [mul_left_comm]; congr 1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun θ => ?_
    simp only [hF]
    rw [hGR, ← ENNReal.ofReal_mul hg]
  calc _ ≤ ∫⁻ x : E3, ∫⁻ y : E3, ENNReal.ofReal (π/2) * ∫⁻ θ in Ioc 0 (π/2), F (R θ (x, y)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [Measure.ae_ne volume (0:E3)] with x hx using step x hx
    _ = ENNReal.ofReal (π/2) * ∫⁻ z : E3 × E3, (∫⁻ θ in Ioc 0 (π/2), F (R θ z)) ∂(volume.prod volume) := by
        have hm2 : Measurable (fun z : E3 × E3 => ∫⁻ θ in Ioc 0 (π/2), F (R θ z)) :=
          (hFm.comp hRm).lintegral_prod_right'
        rw [lintegral_prod _ hm2.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (π/2) * ∫⁻ θ in Ioc 0 (π/2), ∫⁻ z : E3 × E3, F (R θ z) ∂(volume.prod volume) := by
        congr 1
        exact lintegral_lintegral_swap (hFm.comp hRm).aemeasurable
    _ = ENNReal.ofReal (π/2) * ∫⁻ _θ in Ioc 0 (π/2), (ENNReal.ofReal kk * sg univ * (ENNReal.ofReal kk * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), ENNReal.ofReal (r ^ 2 * Dp u r ω) ∂sg)) := by
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
        have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])).ne'
        rw [(mp_rot hs).lintegral_comp hFm, inner_int hu r]
    _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, volume_Ioc, sub_zero]; ring

end

end Deletion

end

section

open MeasureTheory Set Metric Real

open scoped RealInnerProductSpace ENNReal

namespace Deletion

lemma ci {f : ↥(Metric.sphere (0 : E3) 1) → ℝ} (h : Continuous f) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    Integrable f sg := by
  intro sg
  letI : CompactSpace ↥(Metric.sphere (0 : E3) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere (0:E3) 1)
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma s4_pos :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let s4 : ℝ := sg.real univ;
    0 < s4 := by
  intro sg s4
  unfold s4
  rw [Measure.toSphere_real_apply_univ]
  have : 0 < (volume : Measure E3).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have h2 : (0:ℝ) < Module.finrank ℝ E3 := by rw [fr]; norm_num
  positivity

set_option maxHeartbeats 800000 in
lemma quad_int {f : ↥(Metric.sphere (0 : E3) 1) → ℝ} (cf : Continuous f) (A B C : ℝ) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let s4 : ℝ := sg.real univ;
    ∫ η, (A * f η ^ 2 + B * f η + C) ∂sg = A * (∫ η, f η ^ 2 ∂sg) + B * (∫ η, f η ∂sg) + C * s4 := by
  intro sg s4
  have ci : ∀ {f : ↥(Metric.sphere (0 : E3) 1) → ℝ} (h : Continuous f), Integrable f sg := @ci
  have i1 : Integrable (fun η => A * f η ^ 2) sg := ci (by fun_prop)
  have i2 : Integrable (fun η => B * f η) sg := ci (by fun_prop)
  have i3 : Integrable (fun η => A * f η ^ 2 + B * f η) sg := ci (by fun_prop)
  rw [integral_add i3 (integrable_const _), integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const]
  simp only [s4, smul_eq_mul]; ring

section

set_option maxHeartbeats 800000 in
lemma cont_Tq_S2 {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) (α : Fin 3) :
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    Continuous (fun ω : ↥(Metric.sphere (0 : E3) 1) => Tq u r ω (bv α)) := by
  intro bv un Tq
  have un_S2 : ∀ (ω : ↥(Metric.sphere (0 : E3) 1)), un (ω:E3) = ω := @un_S2
  have h1 : Continuous (fun ω : ↥(Metric.sphere (0 : E3) 1) => ((r • (ω:E3), bv α - ⟪(ω:E3), bv α⟫ • (ω:E3)) : E3 × E3)) := by fun_prop
  have := (cont_fd hu).comp h1
  refine this.congr fun ω => ?_
  simp only [Function.comp, Tq, un_S2]

set_option maxHeartbeats 800000 in
lemma cont_Dp_S2 {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) :
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    let Dp (u : E3 → ℝ) (r : ℝ) (p : E3) : ℝ := ∑ α, (Tq u r p (bv α)) ^ 2;
    Continuous (fun ω : ↥(Metric.sphere (0 : E3) 1) => Dp u r ω) := by
  intro bv un Tq Dp
  have cont_Tq_S2 : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) (α : Fin 3), Continuous (fun ω : ↥(Metric.sphere (0 : E3) 1) => Tq u r ω (bv α)) := @cont_Tq_S2
  unfold Dp; exact continuous_finsetSum _ fun α _ => (cont_Tq_S2 hu r α).pow 2

lemma cont_uS {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) : Continuous (fun ω : ↥(Metric.sphere (0 : E3) 1) => u (r • (ω:E3))) := hu.continuous.comp (by fun_prop)

set_option maxHeartbeats 800000 in
/-- **Poincaré inequality on the sphere of radius `r`**, with the constant `π²/8` -/

lemma sphere_poincare {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    let Dp (u : E3 → ℝ) (r : ℝ) (p : E3) : ℝ := ∑ α, (Tq u r p (bv α)) ^ 2;
    let s4 : ℝ := sg.real univ;
    ∫ ω : ↥(Metric.sphere (0 : E3) 1), (u (r • (ω:E3)) - (∫ η : ↥(Metric.sphere (0 : E3) 1), u (r • (η:E3)) ∂sg) / s4) ^ 2 ∂sg ≤
    π ^ 2 / 8 * ∫ ω : ↥(Metric.sphere (0 : E3) 1), r ^ 2 * Dp u r ω ∂sg := by
  intro sg bv un Tq Dp s4
  let Ga (x : E3) : ℝ := Real.exp (-(1/2) * ‖x‖ ^ 2)
  let kk : ℝ := √(Real.pi / 2)
  have s4_pos : 0 < s4 := @s4_pos
  have kk_pos : 0 < kk := @kk_pos
  have gauss_sph : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ), ∫⁻ x : E3, ∫⁻ y : E3, ENNReal.ofReal (Ga x * Ga y * (u (r • un x) - u (r • un y)) ^ 2) ≤ ENNReal.ofReal (π/2) * (ENNReal.ofReal (π/2) * (ENNReal.ofReal kk * sg univ * (ENNReal.ofReal kk * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), ENNReal.ofReal (r ^ 2 * Dp u r ω) ∂sg))) := @gauss_sph
  have gpol : ∀ {H : E3 → ℝ≥0∞} (hH : Measurable H), ∫⁻ x, ENNReal.ofReal (Ga x) * H (un x) = ENNReal.ofReal kk * ∫⁻ ω : ↥(Metric.sphere (0 : E3) 1), H ω ∂sg := @gpol
  have Ga_pos : ∀ (x : E3), 0 < Ga x := @Ga_pos
  have ci : ∀ {f : ↥(Metric.sphere (0 : E3) 1) → ℝ} (h : Continuous f), Integrable f sg := @ci
  have quad_int : ∀ {f : ↥(Metric.sphere (0 : E3) 1) → ℝ} (cf : Continuous f) (A B C : ℝ), ∫ η, (A * f η ^ 2 + B * f η + C) ∂sg = A * (∫ η, f η ^ 2 ∂sg) + B * (∫ η, f η ∂sg) + C * s4 := @quad_int
  have cont_Dp_S2 : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ), Continuous (fun ω : ↥(Metric.sphere (0 : E3) 1) => Dp u r ω) := @cont_Dp_S2
  set f : ↥(Metric.sphere (0 : E3) 1) → ℝ := fun ω => u (r • (ω:E3)) with hf
  have cf : Continuous f := cont_uS hu r
  set m := ∫ η : ↥(Metric.sphere (0 : E3) 1), f η ∂sg
  have hs := s4_pos
  have hk := kk_pos
  have g := gauss_sph hu r
  -- the left side in terms of the sphere
  have hum : Measurable u := hu.continuous.measurable
  have hfix : ∀ x : E3, ∫⁻ y : E3, ENNReal.ofReal (Ga x * Ga y * (u (r • un x) - u (r • un y)) ^ 2) =
      ENNReal.ofReal (Ga x) * (ENNReal.ofReal kk * ∫⁻ η : ↥(Metric.sphere (0 : E3) 1), ENNReal.ofReal ((u (r • un x) - f η) ^ 2) ∂sg) := by
    intro x
    have hH : Measurable (fun y : E3 => ENNReal.ofReal ((u (r • un x) - u (r • y)) ^ 2)) := by fun_prop
    rw [← gpol hH, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    rw [mul_assoc, ENNReal.ofReal_mul (Ga_pos x).le, ENNReal.ofReal_mul (Ga_pos y).le]
  have hin : ∀ a : ℝ, ∫⁻ η : ↥(Metric.sphere (0 : E3) 1), ENNReal.ofReal ((a - f η) ^ 2) ∂sg = ENNReal.ofReal (a ^ 2 * s4 - 2 * a * m + ∫ η, f η ^ 2 ∂sg) := by
    intro a
    rw [← ofReal_integral_eq_lintegral_ofReal (ci (by fun_prop)) (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    congr 1
    have : ∀ η, (a - f η) ^ 2 = 1 * f η ^ 2 + (-2 * a) * f η + a ^ 2 := fun η => by ring
    simp_rw [this]
    rw [quad_int cf]; ring
  set Q := ∫ η, f η ^ 2 ∂sg
  have hLHS : ∫⁻ x : E3, ∫⁻ y : E3, ENNReal.ofReal (Ga x * Ga y * (u (r • un x) - u (r • un y)) ^ 2) =
      ENNReal.ofReal kk * (ENNReal.ofReal kk * ENNReal.ofReal (2 * s4 * Q - 2 * m ^ 2)) := by
    simp_rw [hfix, hin]
    have hH : Measurable (fun y : E3 => ENNReal.ofReal kk * ENNReal.ofReal (u (r • y) ^ 2 * s4 - 2 * u (r • y) * m + Q)) := by fun_prop
    rw [gpol hH, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 2
    have hnn : ∀ ω : ↥(Metric.sphere (0 : E3) 1), 0 ≤ u (r • (ω:E3)) ^ 2 * s4 - 2 * u (r • (ω:E3)) * m + Q := by
      intro ω
      have h1 : 0 ≤ ∫ η, (f ω - f η) ^ 2 ∂sg := integral_nonneg fun _ => sq_nonneg _
      have h2 : ∫ η, (f ω - f η) ^ 2 ∂sg = f ω ^ 2 * s4 - 2 * f ω * m + Q := by
        have : ∀ η, (f ω - f η) ^ 2 = 1 * f η ^ 2 + (-2 * f ω) * f η + f ω ^ 2 := fun η => by ring
        simp_rw [this]
        rw [quad_int cf]; ring
      rw [h2] at h1; exact h1
    have cc : Continuous (fun ω : ↥(Metric.sphere (0 : E3) 1) => f ω ^ 2 * s4 - 2 * f ω * m + Q) := by fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal (ci cc) (Filter.Eventually.of_forall hnn)]
    congr 1
    show ∫ ω, (f ω ^ 2 * s4 - 2 * f ω * m + Q) ∂sg = _
    have : ∀ ω, f ω ^ 2 * s4 - 2 * f ω * m + Q = s4 * f ω ^ 2 + (-2 * m) * f ω + Q := fun ω => by ring
    simp_rw [this]
    rw [quad_int cf]
    show s4 * Q + -2 * m * m + Q * s4 = _
    ring
  set D := ∫ ω : ↥(Metric.sphere (0 : E3) 1), r ^ 2 * Dp u r ω ∂sg
  have cD : Continuous (fun ω : ↥(Metric.sphere (0 : E3) 1) => r ^ 2 * Dp u r ω) := continuous_const.mul (cont_Dp_S2 hu r)
  have hDn : ∀ ω : ↥(Metric.sphere (0 : E3) 1), 0 ≤ r ^ 2 * Dp u r ω := fun ω =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hD0 : 0 ≤ D := integral_nonneg hDn
  have hsg : sg univ = ENNReal.ofReal s4 := by
    unfold s4; rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hLHS, ← ofReal_integral_eq_lintegral_ofReal (ci cD) (Filter.Eventually.of_forall hDn), hsg,
    ← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_mul hk.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at g
  have g2 : 2 * s4 * Q - 2 * m ^ 2 ≤ π ^ 2 / 4 * s4 * D := by
    have : 0 ≤ (kk * kk) * (π ^ 2 / 4 * s4 * D - (2 * s4 * Q - 2 * m ^ 2)) := by linarith
    have := nonneg_of_mul_nonneg_right this (by positivity)
    linarith
  have e : ∫ ω : ↥(Metric.sphere (0 : E3) 1), (f ω - m / s4) ^ 2 ∂sg = Q - m ^ 2 / s4 := by
    have : ∀ η, (f η - m / s4) ^ 2 = 1 * f η ^ 2 + (-2 * (m / s4)) * f η + (m / s4) ^ 2 := fun η => by ring
    simp_rw [this]
    rw [quad_int cf]
    show 1 * Q + -2 * (m / s4) * m + (m / s4) ^ 2 * s4 = _
    field_simp; ring
  rw [e]
  have : Q - m ^ 2 / s4 = (2 * s4 * Q - 2 * m ^ 2) / (2 * s4) := by field_simp
  rw [this, div_le_iff₀ (by positivity)]
  linarith

set_option maxHeartbeats 800000 in
/-- the tangential part of the gradient -/

lemma Dp_eq {u : E3 → ℝ} (r : ℝ) (ω : ↥(Metric.sphere (0 : E3) 1)) :
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let un (x : E3) : E3 := ‖x‖⁻¹ • x;
    let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p);
    let Dp (u : E3 → ℝ) (r : ℝ) (p : E3) : ℝ := ∑ α, (Tq u r p (bv α)) ^ 2;
    Dp u r ω = ∑ α, (fderiv ℝ u (r • (ω:E3)) (bv α)) ^ 2 - (fderiv ℝ u (r • (ω:E3)) ω) ^ 2 := by
  intro bv un Tq Dp
  have un_S2 : ∀ (ω : ↥(Metric.sphere (0 : E3) 1)), un (ω:E3) = ω := @un_S2
  set B := fderiv ℝ u (r • (ω:E3))
  have hin : ∀ α, ⟪(ω:E3), bv α⟫ = (ω:E3) α := fun α => by rw [EuclideanSpace.inner_single_right]; simp
  have h1 : ∀ α, Tq u r ω (bv α) = B (bv α) - (ω:E3) α * B ω := by
    intro α; simp only [Tq, un_S2, hin, map_sub, map_smul, smul_eq_mul]; rfl
  have h2 : ∑ α, (ω:E3) α * B (bv α) = B ω := by
    have : (ω:E3) = ∑ α, (ω:E3) α • bv α := by
      ext β; simp [bv, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [this, map_sum]
    simp
  have h3 : ∑ α, ((ω:E3) α) ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq (ω:E3)
    rw [S2_norm] at this
    simpa using this.symm
  unfold Dp
  simp_rw [h1]
  have : ∀ α, (B (bv α) - (ω:E3) α * B ω) ^ 2 = B (bv α) ^ 2 - 2 * B ω * ((ω:E3) α * B (bv α)) + B ω ^ 2 * ((ω:E3) α) ^ 2 := fun α => by ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2, h3]; ring

end

end Deletion

end

end

section
open BigOperators MeasureTheory
open OMA.S_ionization_energy_exceeds_electron_affinity

section

open MeasureTheory Set Metric Real

open scoped RealInnerProductSpace ENNReal

namespace Deletion

set_option maxHeartbeats 800000 in
lemma polar_i {F : E3 → ℝ} (hF : Integrable F) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    ∫ x, F x = ∫ ω : ↥(Metric.sphere (0 : E3) 1), (∫ t in Ioi (0:ℝ), t ^ 2 * F (t • (ω : E3))) ∂sg := by
  intro sg
  have mp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  set μ1 := Measure.comap (Subtype.val : ({(0:E3)}ᶜ : Set E3) → E3) volume
  have hms : MeasurableSet ({(0:E3)}ᶜ : Set E3) := (measurableSet_singleton _).compl
  have h0 : ∫ x, F x = ∫ x : ({(0:E3)}ᶜ : Set E3), F (x:E3) ∂μ1 := by
    rw [integral_subtype_comap hms]
    rw [Measure.restrict_eq_self_of_ae_mem]
    exact Measure.ae_ne volume (0:E3)
  have i0 : Integrable (fun x : ({(0:E3)}ᶜ : Set E3) => F (x:E3)) μ1 :=
    (integrableOn_iff_comap_subtypeVal hms).1 hF.integrableOn
  set g : ↥(Metric.sphere (0 : E3) 1) × Ioi (0:ℝ) → ℝ := fun p => F ((p.2 : ℝ) • (p.1 : E3))
  have eg : (g ∘ homeomorphUnitSphereProd E3) = fun x : ({(0:E3)}ᶜ : Set E3) => F (x:E3) := by
    funext x
    have hx : (x : E3) ≠ 0 := x.2
    simp [g, smul_smul, norm_ne_zero_iff.2 hx]
  have me := (homeomorphUnitSphereProd E3).measurableEmbedding
  have i1 : Integrable g (sg.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
    rw [← mp.integrable_comp_emb me, eg]; exact i0
  have h1 : ∫ x : ({(0:E3)}ᶜ : Set E3), F (x:E3) ∂μ1 = ∫ p, g p ∂(sg.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
    rw [← mp.integral_comp me, ← eg]; rfl
  have hw : ∀ ω : ↥(Metric.sphere (0 : E3) 1), ∫ t, g (ω, t) ∂(Measure.volumeIoiPow (Module.finrank ℝ E3 - 1)) = ∫ t in Ioi (0:ℝ), t ^ 2 * F (t • (ω : E3)) := by
    intro ω
    rw [fr, Measure.volumeIoiPow]
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    rw [← integral_subtype_comap measurableSet_Ioi (fun t : ℝ => t ^ 2 * F (t • (ω : E3)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have : (0:ℝ) ≤ (t:ℝ) ^ (3-1) := pow_nonneg (le_of_lt t.2) _
    simp only [g, smul_eq_mul, ENNReal.toReal_ofReal this]
  rw [h0, h1, integral_prod _ i1]
  exact integral_congr_ae (Filter.Eventually.of_forall hw)

set_option maxHeartbeats 800000 in
lemma swap_c {H : ↥(Metric.sphere (0 : E3) 1) × ℝ → ℝ} (hH : Continuous H) {L : ℝ} (hL : 0 ≤ L) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    ∫ ω : ↥(Metric.sphere (0 : E3) 1), (∫ t in (0:ℝ)..L, H (ω, t)) ∂sg = ∫ t in (0:ℝ)..L, (∫ ω : ↥(Metric.sphere (0 : E3) 1), H (ω, t) ∂sg) := by
  intro sg
  simp only [intervalIntegral.integral_of_le hL]
  refine integral_integral_swap (f := fun ω t => H (ω, t)) ?_
  letI : CompactSpace ↥(Metric.sphere (0 : E3) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere (0:E3) 1)
  have hK : IsCompact ((univ : Set ↥(Metric.sphere (0 : E3) 1)) ×ˢ Icc (0:ℝ) L) := isCompact_univ.prod isCompact_Icc
  have h1 : IntegrableOn H (univ ×ˢ Icc (0:ℝ) L) (sg.prod volume) := hH.continuousOn.integrableOn_compact hK
  have h2 : IntegrableOn H (univ ×ˢ Ioc (0:ℝ) L) (sg.prod volume) := h1.mono_set (prod_mono le_rfl Ioc_subset_Icc_self)
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h2
  exact h2

lemma cont_M0 :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    Continuous M0 := by
  intro Dq M0
  have : Continuous Dq := by unfold Dq; fun_prop
  exact (this.max continuous_const).inv₀ fun r => (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'

section

lemma dV {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) (ω : ↥(Metric.sphere (0 : E3) 1)) (r : ℝ) : HasDerivAt (fun r : ℝ => v (r • (ω:E3))) (fderiv ℝ v (r • (ω:E3)) ω) r := by
  have h1 : HasDerivAt (fun r : ℝ => r • (ω:E3)) (ω:E3) r := by simpa using (hasDerivAt_id r).smul_const (ω:E3)
  exact comp_deriv hv h1

lemma cV {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) : Continuous (fun p : ↥(Metric.sphere (0 : E3) 1) × ℝ => v (p.2 • (p.1:E3))) := hv.continuous.comp (by fun_prop)

lemma cV' {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) : Continuous (fun p : ↥(Metric.sphere (0 : E3) 1) × ℝ => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) := by
  have h1 : Continuous (fun p : ↥(Metric.sphere (0 : E3) 1) × ℝ => ((p.2 • (p.1:E3), (p.1:E3)) : E3 × E3)) := by fun_prop
  exact (cont_fd hv).comp h1

set_option maxHeartbeats 800000 in
/-- spherical average and its derivative -/

lemma cont_av {H : ↥(Metric.sphere (0 : E3) 1) × ℝ → ℝ} (h : Continuous H) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let s4 : ℝ := sg.real univ;
    let av (H : ↥(Metric.sphere (0 : E3) 1) × ℝ → ℝ) (r : ℝ) : ℝ := (∫ ω : ↥(Metric.sphere (0 : E3) 1), H (ω, r) ∂sg) / s4;
    Continuous (av H) := by
  intro sg s4 av
  letI : CompactSpace ↥(Metric.sphere (0 : E3) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere (0:E3) 1)
  unfold av
  refine Continuous.div_const ?_ _
  have := continuous_parametric_integral_of_continuous (μ := sg) (f := fun (r : ℝ) (ω : ↥(Metric.sphere (0 : E3) 1)) => H (ω, r))
    (h.comp (by fun_prop : Continuous fun p : ℝ × ↥(Metric.sphere (0 : E3) 1) => (p.2, p.1))) (isCompact_univ)
  simpa using this

set_option maxHeartbeats 800000 in
lemma d_av {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) (r : ℝ) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let s4 : ℝ := sg.real univ;
    let av (H : ↥(Metric.sphere (0 : E3) 1) × ℝ → ℝ) (r : ℝ) : ℝ := (∫ ω : ↥(Metric.sphere (0 : E3) 1), H (ω, r) ∂sg) / s4;
    HasDerivAt (av (fun p => v (p.2 • (p.1:E3)))) (av (fun p => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) r) r := by
  intro sg s4 av
  have ci : ∀ {f : ↥(Metric.sphere (0 : E3) 1) → ℝ} (h : Continuous f), Integrable f sg := @ci
  letI : CompactSpace ↥(Metric.sphere (0 : E3) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere (0:E3) 1)
  unfold av
  refine HasDerivAt.div_const ?_ _
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_Icc (a := r - 1) (b := r + 1))).exists_bound_of_continuousOn (cV' hv).continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C) (s := Icc (r-1) (r+1))
    (F := fun r (ω : ↥(Metric.sphere (0 : E3) 1)) => v (r • (ω:E3))) (F' := fun r (ω : ↥(Metric.sphere (0 : E3) 1)) => fderiv ℝ v (r • (ω:E3)) (ω:E3))
    (Icc_mem_nhds (by linarith) (by linarith)) ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
  · exact Filter.Eventually.of_forall fun r => ((cV hv).comp (by fun_prop : Continuous fun ω : ↥(Metric.sphere (0 : E3) 1) => (ω, r))).aestronglyMeasurable
  · exact ci ((cV hv).comp (by fun_prop : Continuous fun ω : ↥(Metric.sphere (0 : E3) 1) => (ω, r)))
  · exact ((cV' hv).comp (by fun_prop : Continuous fun ω : ↥(Metric.sphere (0 : E3) 1) => (ω, r))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ω t ht => hC (ω, t) ⟨mem_univ _, ht⟩
  · exact Filter.Eventually.of_forall fun ω t _ => dV hv ω t

end

end Deletion

end

section

open MeasureTheory Set Metric Real Filter

open scoped RealInnerProductSpace ENNReal

namespace Deletion

lemma M0_nn (r : ℝ) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    0 ≤ M0 r := by
  intro Dq M0
  exact inv_nonneg.2 (le_trans zero_le_one (le_max_right _ _))

set_option maxHeartbeats 800000 in
lemma M0_le {r : ℝ} (hr : 0 ≤ r) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    M0 r ≤ ((1 + r)^2)⁻¹ := by
  intro Dq M0
  unfold M0
  refine inv_anti₀ (by positivity) (le_trans ?_ (le_max_left _ _))
  have : 0 ≤ r^3 ∧ 0 ≤ r^4 := ⟨by positivity, by positivity⟩
  unfold Dq; nlinarith

lemma M0_pos (r : ℝ) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    0 < M0 r := by
  intro Dq M0
  exact inv_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _))

set_option maxHeartbeats 800000 in
lemma int_M0 :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    Integrable (fun x : E3 => M0 ‖x‖ ^ 2) := by
  intro Dq M0
  have cont_M0 : Continuous M0 := @cont_M0
  have M0_le : ∀ {r : ℝ} (hr : 0 ≤ r), M0 r ≤ ((1 + r)^2)⁻¹ := @M0_le
  have M0_nn : ∀ (r : ℝ), 0 ≤ M0 r := @M0_nn
  have h : Integrable (fun x : E3 => (1 + ‖x‖) ^ (-(4:ℝ))) := integrable_one_add_norm (by rw [fr]; norm_num)
  refine h.mono' ((cont_M0.comp continuous_norm).pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have h1 := M0_le (norm_nonneg x)
  have h0 := M0_nn ‖x‖
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity)]
  have : (1 + ‖x‖) ^ (4:ℝ) = ((1 + ‖x‖)^2)^2 := by rw [← pow_mul]; norm_cast
  rw [this, ← inv_pow]
  gcongr

set_option maxHeartbeats 800000 in
lemma int_M0r :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    IntegrableOn (fun t : ℝ => t^2 * M0 t ^ 2) (Ioi 0) := by
  intro Dq M0
  have cont_M0 : Continuous M0 := @cont_M0
  have M0_le : ∀ {r : ℝ} (hr : 0 ≤ r), M0 r ≤ ((1 + r)^2)⁻¹ := @M0_le
  have M0_nn : ∀ (r : ℝ), 0 ≤ M0 r := @M0_nn
  refine (integrable_inv_one_add_sq.integrableOn (s := Ioi (0:ℝ))).mono' (((continuous_pow 2).mul (cont_M0.pow 2)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht : (0:ℝ) < t := ht
  have h1 := M0_le ht.le
  have h0 := M0_nn t
  rw [Real.norm_of_nonneg (by positivity)]
  calc t^2 * M0 t ^ 2 ≤ t^2 * (((1+t)^2)⁻¹)^2 := by gcongr
    _ ≤ (1+t^2)⁻¹ := by
      rw [← one_div, ← one_div, div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos ht 2, pow_pos ht 3, pow_pos ht 4]

set_option maxHeartbeats 800000 in
lemma NN_eq :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let s4 : ℝ := sg.real univ;
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    let NN : ℝ := ∫ x : E3, M0 ‖x‖ ^ 2;
    NN = s4 * ∫ t in Ioi (0:ℝ), t^2 * M0 t ^ 2 := by
  intro sg s4 Dq M0 NN
  have polar_i : ∀ {F : E3 → ℝ} (hF : Integrable F), ∫ x, F x = ∫ ω : ↥(Metric.sphere (0 : E3) 1), (∫ t in Ioi (0:ℝ), t ^ 2 * F (t • (ω : E3))) ∂sg := @polar_i
  have int_M0 : Integrable (fun x : E3 => M0 ‖x‖ ^ 2) := @int_M0
  unfold NN
  rw [polar_i int_M0]
  have : ∀ ω : ↥(Metric.sphere (0 : E3) 1), ∫ t in Ioi (0:ℝ), t ^ 2 * M0 ‖t • (ω:E3)‖ ^ 2 = ∫ t in Ioi (0:ℝ), t^2 * M0 t ^ 2 := by
    intro ω
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : (0:ℝ) < t := ht
    simp only [norm_smul, S2_norm, mul_one, Real.norm_of_nonneg ht.le]
  simp_rw [this]
  rw [integral_const]; rfl

lemma NN_pos :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    let NN : ℝ := ∫ x : E3, M0 ‖x‖ ^ 2;
    0 < NN := by
  intro Dq M0 NN
  have int_M0 : Integrable (fun x : E3 => M0 ‖x‖ ^ 2) := @int_M0
  have M0_pos : ∀ (r : ℝ), 0 < M0 r := @M0_pos
  unfold NN
  rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) int_M0]
  have : Function.support (fun x : E3 => M0 ‖x‖ ^ 2) = univ := by
    ext x; simp [(M0_pos ‖x‖).ne']
  rw [this]; simp

set_option maxHeartbeats 800000 in
lemma int_inv {w : E3 → ℝ} (h : Continuous w) (hc : HasCompactSupport w) : Integrable (fun x => w x / ‖x‖) := by
  have h1 : LocallyIntegrable (fun x : E3 => ‖x‖⁻¹) volume :=
    locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by rw [fr]; norm_num) (by rw [fr]; norm_num)
      (Eventually.of_forall fun x => by
        rw [Real.rpow_neg (norm_nonneg _), Real.rpow_one, one_mul, Real.norm_of_nonneg (by positivity)])
      (by fun_prop)
  have := h1.integrable_smul_left_of_hasCompactSupport h hc
  simpa [div_eq_mul_inv] using this

section

set_option maxHeartbeats 800000 in
/-- the radial integrand of the form -/

lemma cGf {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) :
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let rq (r : ℝ) : ℝ := r ^ 2 * qR r + (17/25) * r;
    let rqa (r : ℝ) : ℝ := rq |r|;
    let Gf (v : E3 → ℝ) (p : ↥(Metric.sphere (0 : E3) 1) × ℝ) : ℝ := (p.2^4+17/100*p.2^2)/2 * (∑ α, (fderiv ℝ v (p.2 • (p.1:E3)) (bv α))^2) - (rqa p.2 + 107/100*p.2^2) * v (p.2 • (p.1:E3)) ^ 2;
    Continuous (Gf v) := by
  intro bv Dq Nq qR rq rqa Gf
  have cont_rqa : Continuous rqa := @cont_rqa
  have h1 := cV hv
  have h2 : ∀ α, Continuous (fun p : ↥(Metric.sphere (0 : E3) 1) × ℝ => fderiv ℝ v (p.2 • (p.1:E3)) (bv α)) := fun α =>
    (cont_fd hv).comp (by fun_prop : Continuous fun p : ↥(Metric.sphere (0 : E3) 1) × ℝ => ((p.2 • (p.1:E3), bv α) : E3 × E3))
  have h3 := cont_rqa
  unfold Gf; fun_prop

set_option maxHeartbeats 800000 in
/-- splitting into the spherical average and the rest, at a fixed radius -/

lemma split_r {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) (c r : ℝ) :
    let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere;
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let s4 : ℝ := sg.real univ;
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let rq (r : ℝ) : ℝ := r ^ 2 * qR r + (17/25) * r;
    let rqa (r : ℝ) : ℝ := rq |r|;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    let av (H : ↥(Metric.sphere (0 : E3) 1) × ℝ → ℝ) (r : ℝ) : ℝ := (∫ ω : ↥(Metric.sphere (0 : E3) 1), H (ω, r) ∂sg) / s4;
    let Gf (v : E3 → ℝ) (p : ↥(Metric.sphere (0 : E3) 1) × ℝ) : ℝ := (p.2^4+17/100*p.2^2)/2 * (∑ α, (fderiv ℝ v (p.2 • (p.1:E3)) (bv α))^2) - (rqa p.2 + 107/100*p.2^2) * v (p.2 • (p.1:E3)) ^ 2;
    s4 * ((r^4+17/100*r^2)/2 * (av (fun p => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) r)^2 - rqa r * (av (fun p => v (p.2 • (p.1:E3))) r)^2
      - 107/100*r^2*(av (fun p => v (p.2 • (p.1:E3))) r - c * M0 r)^2)
    + ∫ ω : ↥(Metric.sphere (0 : E3) 1), ((r^2+17/100)/2*r^2*(fderiv ℝ v (r • (ω:E3)) (ω:E3) - av (fun p => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) r)^2
        + 0.81*(r^2+17/100)/2*(v (r • (ω:E3)) - av (fun p => v (p.2 • (p.1:E3))) r)^2
        - (rqa r + 107/100*r^2)*(v (r • (ω:E3)) - av (fun p => v (p.2 • (p.1:E3))) r)^2) ∂sg ≤
    (∫ ω : ↥(Metric.sphere (0 : E3) 1), Gf v (ω, r) ∂sg) + s4 * (107/100 * (2*c*(r^2*M0 r*av (fun p => v (p.2 • (p.1:E3))) r) - c^2*(r^2*M0 r^2))) := by
  intro sg bv s4 Dq Nq qR rq rqa M0 av Gf
  let un (x : E3) : E3 := ‖x‖⁻¹ • x
  let Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p)
  let Dp (u : E3 → ℝ) (r : ℝ) (p : E3) : ℝ := ∑ α, (Tq u r p (bv α)) ^ 2
  have s4_pos : 0 < s4 := @s4_pos
  have quad_int : ∀ {f : ↥(Metric.sphere (0 : E3) 1) → ℝ} (cf : Continuous f) (A B C : ℝ), ∫ η, (A * f η ^ 2 + B * f η + C) ∂sg = A * (∫ η, f η ^ 2 ∂sg) + B * (∫ η, f η ∂sg) + C * s4 := @quad_int
  have sphere_poincare : ∀ {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ), ∫ ω : ↥(Metric.sphere (0 : E3) 1), (u (r • (ω:E3)) - (∫ η : ↥(Metric.sphere (0 : E3) 1), u (r • (η:E3)) ∂sg) / s4) ^ 2 ∂sg ≤ π ^ 2 / 8 * ∫ ω : ↥(Metric.sphere (0 : E3) 1), r ^ 2 * Dp u r ω ∂sg := @sphere_poincare
  have ci : ∀ {f : ↥(Metric.sphere (0 : E3) 1) → ℝ} (h : Continuous f), Integrable f sg := @ci
  have Dp_eq : ∀ {u : E3 → ℝ} (r : ℝ) (ω : ↥(Metric.sphere (0 : E3) 1)), Dp u r ω = ∑ α, (fderiv ℝ u (r • (ω:E3)) (bv α)) ^ 2 - (fderiv ℝ u (r • (ω:E3)) ω) ^ 2 := @Dp_eq
  have hs := s4_pos
  set V : ↥(Metric.sphere (0 : E3) 1) → ℝ := fun ω => v (r • (ω:E3)) with hV
  set V' : ↥(Metric.sphere (0 : E3) 1) → ℝ := fun ω => fderiv ℝ v (r • (ω:E3)) (ω:E3) with hV'
  have cv : Continuous V := (cV hv).comp (by fun_prop : Continuous fun ω : ↥(Metric.sphere (0 : E3) 1) => (ω, r))
  have cv' : Continuous V' := (cV' hv).comp (by fun_prop : Continuous fun ω : ↥(Metric.sphere (0 : E3) 1) => (ω, r))
  set m := av (fun p => v (p.2 • (p.1:E3))) r with hm
  set m' := av (fun p => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) r with hm'
  have em : ∫ ω, V ω ∂sg = s4 * m := by rw [hm]; unfold av; field_simp; rfl
  have em' : ∫ ω, V' ω ∂sg = s4 * m' := by rw [hm']; unfold av; field_simp; rfl
  have var : ∀ {f : ↥(Metric.sphere (0 : E3) 1) → ℝ} (_ : Continuous f) (n : ℝ), ∫ ω, f ω ∂sg = s4 * n →
      ∫ ω, (f ω - n)^2 ∂sg = (∫ ω, f ω ^2 ∂sg) - s4 * n^2 := by
    intro f cf n hn
    have : ∀ ω, (f ω - n)^2 = 1 * f ω ^2 + (-2*n) * f ω + n^2 := fun ω => by ring
    simp_rw [this]; rw [quad_int cf, hn]; ring
  have v1 := var cv m em
  have v2 := var cv' m' em'
  have sp := sphere_poincare hv r
  have cS : ∀ α, Continuous (fun ω : ↥(Metric.sphere (0 : E3) 1) => fderiv ℝ v (r • (ω:E3)) (bv α)) := fun α =>
    (cont_fd hv).comp (by fun_prop : Continuous fun ω : ↥(Metric.sphere (0 : E3) 1) => ((r • (ω:E3), bv α) : E3 × E3))
  set S : ↥(Metric.sphere (0 : E3) 1) → ℝ := fun ω => ∑ α, (fderiv ℝ v (r • (ω:E3)) (bv α))^2 with hS
  have cSS : Continuous S := continuous_finsetSum _ fun α _ => (cS α).pow 2
  have hD : ∫ ω : ↥(Metric.sphere (0 : E3) 1), r^2 * Dp v r ω ∂sg = r^2 * ((∫ ω, S ω ∂sg) - ∫ ω, V' ω ^2 ∂sg) := by
    rw [integral_const_mul, ← integral_sub (ci cSS) (ci (by fun_prop : Continuous fun ω => V' ω ^2))]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun ω => Dp_eq r ω)
  have hD0 : 0 ≤ ∫ ω : ↥(Metric.sphere (0 : E3) 1), r^2 * Dp v r ω ∂sg := integral_nonneg fun ω =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have em2 : (∫ η : ↥(Metric.sphere (0 : E3) 1), v (r • (η:E3)) ∂sg) / s4 = m := rfl
  rw [em2] at sp
  have hpi : 0.81 * (π^2/8) ≤ 1 := by
    have h1 := Real.pi_lt_d4
    have h2 := Real.pi_pos
    nlinarith
  have key : 0.81 * ∫ ω, (V ω - m)^2 ∂sg ≤ r^2 * ((∫ ω, S ω ∂sg) - ∫ ω, V' ω ^2 ∂sg) := by
    rw [← hD]
    calc 0.81 * ∫ ω, (V ω - m)^2 ∂sg ≤ 0.81 * (π^2/8 * ∫ ω : ↥(Metric.sphere (0 : E3) 1), r^2 * Dp v r ω ∂sg) := by gcongr
      _ = (0.81 * (π^2/8)) * ∫ ω : ↥(Metric.sphere (0 : E3) 1), r^2 * Dp v r ω ∂sg := by ring
      _ ≤ 1 * ∫ ω : ↥(Metric.sphere (0 : E3) 1), r^2 * Dp v r ω ∂sg := by gcongr
      _ = _ := one_mul _
  have i1 : ∫ ω : ↥(Metric.sphere (0 : E3) 1), ((r^2+17/100)/2*r^2*(V' ω - m')^2 + 0.81*(r^2+17/100)/2*(V ω - m)^2 - (rqa r + 107/100*r^2)*(V ω - m)^2) ∂sg =
      (r^2+17/100)/2*r^2 * ∫ ω, (V' ω - m')^2 ∂sg + (0.81*(r^2+17/100)/2 - (rqa r + 107/100*r^2)) * ∫ ω, (V ω - m)^2 ∂sg := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (ci (by fun_prop)) (ci (by fun_prop))]
    congr 1; ext ω; ring
  have i2 : ∫ ω : ↥(Metric.sphere (0 : E3) 1), Gf v (ω, r) ∂sg = (r^4+17/100*r^2)/2 * (∫ ω, S ω ∂sg) - (rqa r + 107/100*r^2) * ∫ ω, V ω ^2 ∂sg := by
    unfold Gf
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (ci (by fun_prop)) (ci (by fun_prop))]
  have goal1 : ∫ ω : ↥(Metric.sphere (0 : E3) 1), ((r^2+17/100)/2*r^2*(fderiv ℝ v (r • (ω:E3)) (ω:E3) - m')^2
        + 0.81*(r^2+17/100)/2*(v (r • (ω:E3)) - m)^2 - (rqa r + 107/100*r^2)*(v (r • (ω:E3)) - m)^2) ∂sg = _ := i1
  rw [goal1, i2, v2]
  have k2 := mul_le_mul_of_nonneg_left key (show 0 ≤ (r^2+17/100)/2 by positivity)
  rw [v1] at k2 ⊢
  linarith

set_option maxHeartbeats 800000 in
lemma cont_qn :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    Continuous (fun x : E3 => qR ‖x‖) := by
  intro Dq Nq qR
  unfold qR Nq Dq
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  have := norm_nonneg x
  positivity

/-- **the one-electron gap inequality** -/

theorem star {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    let NN : ℝ := ∫ x : E3, M0 ‖x‖ ^ 2;
    0 ≤ (∫ x : E3, ((‖x‖^2+17/100)/2 * (∑ α, (fderiv ℝ v x (bv α))^2) - (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * v x ^2))
      + 107/100 * ((∫ x : E3, M0 ‖x‖ * v x)^2 / NN) := by
  intro bv Dq Nq qR M0 NN
  let sg : Measure ↥(Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere
  let s4 : ℝ := sg.real univ
  let rq (r : ℝ) : ℝ := r ^ 2 * qR r + (17/25) * r
  let rqa (r : ℝ) : ℝ := rq |r|
  let av (H : ↥(Metric.sphere (0 : E3) 1) × ℝ → ℝ) (r : ℝ) : ℝ := (∫ ω : ↥(Metric.sphere (0 : E3) 1), H (ω, r) ∂sg) / s4
  let Gf (v : E3 → ℝ) (p : ↥(Metric.sphere (0 : E3) 1) × ℝ) : ℝ := (p.2^4+17/100*p.2^2)/2 * (∑ α, (fderiv ℝ v (p.2 • (p.1:E3)) (bv α))^2) - (rqa p.2 + 107/100*p.2^2) * v (p.2 • (p.1:E3)) ^ 2
  have s4_pos : 0 < s4 := @s4_pos
  have NN_pos : 0 < NN := @NN_pos
  have cGf : ∀ {v : E3 → ℝ} (hv : ContDiff ℝ 1 v), Continuous (Gf v) := @cGf
  have cont_qn : Continuous (fun x : E3 => qR ‖x‖) := @cont_qn
  have cont_M0 : Continuous M0 := @cont_M0
  have cont_av : ∀ {H : ↥(Metric.sphere (0 : E3) 1) × ℝ → ℝ} (h : Continuous H), Continuous (av H) := @cont_av
  have d_av : ∀ {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) (r : ℝ), HasDerivAt (av (fun p => v (p.2 • (p.1:E3)))) (av (fun p => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) r) r := @d_av
  have polar_i : ∀ {F : E3 → ℝ} (hF : Integrable F), ∫ x, F x = ∫ ω : ↥(Metric.sphere (0 : E3) 1), (∫ t in Ioi (0:ℝ), t ^ 2 * F (t • (ω : E3))) ∂sg := @polar_i
  have swap_c : ∀ {H : ↥(Metric.sphere (0 : E3) 1) × ℝ → ℝ} (hH : Continuous H) {L : ℝ} (hL : 0 ≤ L), ∫ ω : ↥(Metric.sphere (0 : E3) 1), (∫ t in (0:ℝ)..L, H (ω, t)) ∂sg = ∫ t in (0:ℝ)..L, (∫ ω : ↥(Metric.sphere (0 : E3) 1), H (ω, t) ∂sg) := @swap_c
  have rqa_eq : ∀ {r : ℝ} (h : 0 ≤ r), rqa r = rq r := @rqa_eq
  have cont_rqa : Continuous rqa := @cont_rqa
  have rad_channel : ∀ {f f' : ℝ → ℝ} {L : ℝ} (hL : 10 ≤ L) (hf : ∀ r, HasDerivAt f (f' r) r) (hf' : Continuous f') (h0 : f L = 0), 0 ≤ ∫ r in (0:ℝ)..L, ((r^4+17/100*r^2)/2 * f' r ^ 2 - rqa r * f r ^ 2 - 107/100 * r^2 * (f r - f (3/5) * Dq (3/5) * (max (Dq r) 1)⁻¹) ^ 2) := @rad_channel
  have ang_channel : ∀ {f f' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ r, HasDerivAt f (f' r) r) (hf' : Continuous f') (h0 : f L = 0), 0 ≤ ∫ r in (0:ℝ)..L, ((r^2+17/100)/2 * r^2 * f' r ^ 2 + 0.81 * (r^2+17/100)/2 * f r ^ 2 - (rqa r + 107/100 * r^2) * f r ^ 2) := @ang_channel
  have split_r : ∀ {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) (c r : ℝ), s4 * ((r^4+17/100*r^2)/2 * (av (fun p => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) r)^2 - rqa r * (av (fun p => v (p.2 • (p.1:E3))) r)^2 - 107/100*r^2*(av (fun p => v (p.2 • (p.1:E3))) r - c * M0 r)^2) + ∫ ω : ↥(Metric.sphere (0 : E3) 1), ((r^2+17/100)/2*r^2*(fderiv ℝ v (r • (ω:E3)) (ω:E3) - av (fun p => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) r)^2 + 0.81*(r^2+17/100)/2*(v (r • (ω:E3)) - av (fun p => v (p.2 • (p.1:E3))) r)^2 - (rqa r + 107/100*r^2)*(v (r • (ω:E3)) - av (fun p => v (p.2 • (p.1:E3))) r)^2) ∂sg ≤ (∫ ω : ↥(Metric.sphere (0 : E3) 1), Gf v (ω, r) ∂sg) + s4 * (107/100 * (2*c*(r^2*M0 r*av (fun p => v (p.2 • (p.1:E3))) r) - c^2*(r^2*M0 r^2))) := @split_r
  have int_M0r : IntegrableOn (fun t : ℝ => t^2 * M0 t ^ 2) (Ioi 0) := @int_M0r
  have NN_eq : NN = s4 * ∫ t in Ioi (0:ℝ), t^2 * M0 t ^ 2 := @NN_eq
  have hs := s4_pos
  have hN := NN_pos
  obtain ⟨R1, hR1⟩ := hc.isCompact.isBounded.subset_closedBall (0:E3)
  set R0 := max (R1 + 1) 10 with hR0
  have far : ∀ x : E3, R0 ≤ ‖x‖ → x ∉ tsupport v := by
    intro x hx h
    have := hR1 h
    rw [mem_closedBall_zero_iff] at this
    have := le_max_left (R1+1) 10
    linarith
  have v0 : ∀ x : E3, R0 ≤ ‖x‖ → v x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (far x hx)
  have dv0 : ∀ x : E3, R0 ≤ ‖x‖ → fderiv ℝ v x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => far x hx (tsupport_fderiv_subset ℝ h)
  have nrm : ∀ (ω : ↥(Metric.sphere (0 : E3) 1)) {t : ℝ}, 0 ≤ t → ‖t • (ω:E3)‖ = t := fun ω t ht => by
    rw [norm_smul, S2_norm, mul_one, Real.norm_of_nonneg ht]
  have cfd := hv.continuous_fderiv (by norm_num)
  have cv := hv.continuous
  have cS : Continuous (fun x : E3 => ∑ α, (fderiv ℝ v x (bv α))^2) :=
    continuous_finsetSum _ fun α _ => (cfd.clm_apply continuous_const).pow 2
  have hv2 : HasCompactSupport (fun x => v x ^2) := hc.comp_left (g := fun t : ℝ => t^2) (by simp)
  have cGa := cGf hv
  -- integrability
  have I1 : Integrable (fun x : E3 => (‖x‖^2+17/100)/2 * (∑ α, (fderiv ℝ v x (bv α))^2)) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0:E3) R0) fun x hx => ?_
    have : R0 ≤ ‖x‖ := by rw [mem_closedBall_zero_iff] at hx; linarith
    simp [dv0 x this]
  have I2 : Integrable (fun x : E3 => (qR ‖x‖ + 107/100) * v x^2) :=
    Continuous.integrable_of_hasCompactSupport ((cont_qn.add continuous_const).mul (cv.pow 2)) hv2.mul_left
  have I3 := (int_inv (cv.pow 2) hv2).const_mul (17/25)
  have IF : Integrable (fun x : E3 => (‖x‖^2+17/100)/2 * (∑ α, (fderiv ℝ v x (bv α))^2) - (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * v x ^2) := by
    refine (I1.sub (I2.add I3)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply]; ring
  have IM : Integrable (fun x : E3 => M0 ‖x‖ * v x) :=
    Continuous.integrable_of_hasCompactSupport ((cont_M0.comp continuous_norm).mul cv) hc.mul_left
  -- radial functions
  have cVp := cV hv
  have cVp' := cV' hv
  set f : ℝ → ℝ := av (fun p => v (p.2 • (p.1:E3))) with hf
  set f' : ℝ → ℝ := av (fun p => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) with hf'
  have cf : Continuous f := cont_av cVp
  have cf' : Continuous f' := cont_av cVp'
  have df : ∀ r, HasDerivAt f (f' r) r := d_av hv
  have R10 : (10:ℝ) ≤ R0 := le_max_right _ _
  have f0 : ∀ r : ℝ, R0 ≤ r → f r = 0 := by
    intro r hr
    have : ∀ ω : ↥(Metric.sphere (0 : E3) 1), v (r • (ω:E3)) = 0 := fun ω => v0 _ (by rw [nrm ω (by linarith)]; exact hr)
    simp [hf, av, this]
  have tail : ∀ {g : ℝ → ℝ} {L : ℝ}, 0 ≤ L → (∀ t, L < t → g t = 0) → ∫ t in Ioi (0:ℝ), g t = ∫ t in (0:ℝ)..L, g t := by
    intro g L hL hg
    rw [intervalIntegral.integral_of_le hL]
    have hsub : Ioc (0:ℝ) L ⊆ Ioi (0:ℝ) := Ioc_subset_Ioi_self
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi hsub fun t ht => ?_
    refine hg t (not_le.1 fun h => ht.2 ⟨ht.1, h⟩)
  -- the two integrals in polar coordinates
  have E1 : ∀ L, R0 ≤ L → ∫ x : E3, ((‖x‖^2+17/100)/2 * (∑ α, (fderiv ℝ v x (bv α))^2) - (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * v x ^2) =
      ∫ t in (0:ℝ)..L, (∫ ω : ↥(Metric.sphere (0 : E3) 1), Gf v (ω, t) ∂sg) := by
    intro L hL
    have hL0 : 0 ≤ L := by linarith
    rw [polar_i IF, ← swap_c cGa hL0]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← tail hL0 (g := fun t => Gf v (ω, t)) fun t ht => ?_]
    · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht : (0:ℝ) < t := ht
      simp only [Gf, nrm ω ht.le, rqa_eq ht.le, rq]
      field_simp
      try ring
    · have h1 : R0 ≤ ‖t • (ω:E3)‖ := by rw [nrm ω (by linarith)]; linarith
      simp [Gf, v0 _ h1, dv0 _ h1]
  have E2 : ∀ L, R0 ≤ L → ∫ x : E3, M0 ‖x‖ * v x = s4 * ∫ t in (0:ℝ)..L, t^2 * M0 t * f t := by
    intro L hL
    have hL0 : 0 ≤ L := by linarith
    have cH : Continuous (fun p : ↥(Metric.sphere (0 : E3) 1) × ℝ => p.2^2 * (M0 p.2 * v (p.2 • (p.1:E3)))) := by have := cont_M0; fun_prop
    rw [polar_i IM, ← intervalIntegral.integral_const_mul]
    calc _ = ∫ ω : ↥(Metric.sphere (0 : E3) 1), (∫ t in (0:ℝ)..L, t^2 * (M0 t * v (t • (ω:E3)))) ∂sg := by
          refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
          simp only
          rw [← tail hL0 (g := fun t => t^2 * (M0 t * v (t • (ω:E3)))) fun t ht => by
            have h1 : R0 ≤ ‖t • (ω:E3)‖ := by rw [nrm ω (by linarith)]; linarith
            simp [v0 _ h1]]
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have ht : (0:ℝ) < t := ht
          simp only [nrm ω ht.le]
      _ = ∫ t in (0:ℝ)..L, (∫ ω : ↥(Metric.sphere (0 : E3) 1), t^2 * (M0 t * v (t • (ω:E3))) ∂sg) := swap_c cH hL0
      _ = _ := by
          refine intervalIntegral.integral_congr fun t _ => ?_
          show ∫ ω : ↥(Metric.sphere (0 : E3) 1), t^2 * (M0 t * v (t • (ω:E3))) ∂sg = s4 * (t^2 * M0 t * f t)
          rw [integral_const_mul, integral_const_mul, hf]
          unfold av
          field_simp
  set X := ∫ x : E3, ((‖x‖^2+17/100)/2 * (∑ α, (fderiv ℝ v x (bv α))^2) - (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * v x ^2)
  set Y := ∫ x : E3, M0 ‖x‖ * v x
  set c := f (3/5) * Dq (3/5) with hcd
  have main : ∀ L, R0 ≤ L → 0 ≤ X + 107/100 * (2*c*Y - c^2 * (s4 * ∫ t in (0:ℝ)..L, t^2 * M0 t^2)) := by
    intro L hL
    have hL0 : 0 ≤ L := by linarith
    have cM := cont_M0
    have cq := cont_rqa
    have A1 := rad_channel (L := L) (by linarith) df cf' (f0 L hL)
    have A2 : ∀ ω : ↥(Metric.sphere (0 : E3) 1), 0 ≤ ∫ r in (0:ℝ)..L, ((r^2+17/100)/2*r^2*(fderiv ℝ v (r • (ω:E3)) (ω:E3) - f' r)^2
        + 0.81*(r^2+17/100)/2*(v (r • (ω:E3)) - f r)^2 - (rqa r + 107/100*r^2)*(v (r • (ω:E3)) - f r)^2) := by
      intro ω
      refine ang_channel (f := fun r => v (r • (ω:E3)) - f r) (f' := fun r => fderiv ℝ v (r • (ω:E3)) (ω:E3) - f' r) hL0
        (fun r => (dV hv ω r).sub (df r)) ?_ ?_
      · exact (cVp'.comp (by fun_prop : Continuous fun r : ℝ => (ω, r))).sub cf'
      · simp only [f0 L hL, v0 (L • (ω:E3)) (by rw [nrm ω hL0]; exact hL), sub_zero]
    set H : ↥(Metric.sphere (0 : E3) 1) × ℝ → ℝ := fun p => ((p.2^2+17/100)/2*p.2^2*(fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3) - f' p.2)^2
        + 0.81*(p.2^2+17/100)/2*(v (p.2 • (p.1:E3)) - f p.2)^2 - (rqa p.2 + 107/100*p.2^2)*(v (p.2 • (p.1:E3)) - f p.2)^2) with hH
    have cH : Continuous H := by simp only [hH]; fun_prop
    have A3 : 0 ≤ ∫ t in (0:ℝ)..L, (∫ ω : ↥(Metric.sphere (0 : E3) 1), H (ω, t) ∂sg) := by
      rw [← swap_c cH hL0]; exact integral_nonneg A2
    have cI : ∀ {K : ↥(Metric.sphere (0 : E3) 1) × ℝ → ℝ}, Continuous K → Continuous (fun t => ∫ ω : ↥(Metric.sphere (0 : E3) 1), K (ω, t) ∂sg) := by
      intro K hK
      have := (cont_av hK).mul (continuous_const (y := s4))
      refine this.congr fun t => ?_
      show (∫ ω : ↥(Metric.sphere (0 : E3) 1), K (ω, t) ∂sg) / s4 * s4 = _
      field_simp
    set I : ℝ → ℝ := fun r => (r^4+17/100*r^2)/2 * f' r ^ 2 - rqa r * f r ^ 2 - 107/100 * r^2 * (f r - c * M0 r) ^ 2 with hI
    have cII : Continuous I := by simp only [hI]; fun_prop
    set T : ℝ → ℝ := fun r => s4 * (107/100 * (2*c*(r^2*M0 r*f r) - c^2*(r^2*M0 r^2))) with hT
    have cT : Continuous T := by simp only [hT]; fun_prop
    have mono : ∫ r in (0:ℝ)..L, (s4 * I r + ∫ ω : ↥(Metric.sphere (0 : E3) 1), H (ω, r) ∂sg) ≤ ∫ r in (0:ℝ)..L, ((∫ ω : ↥(Metric.sphere (0 : E3) 1), Gf v (ω, r) ∂sg) + T r) := by
      refine intervalIntegral.integral_mono_on hL0 (((cII.const_mul s4).add (cI cH)).intervalIntegrable _ _)
        (((cI cGa).add cT).intervalIntegrable _ _) fun r _ => ?_
      exact split_r hv c r
    rw [intervalIntegral.integral_add ((cII.const_mul s4).intervalIntegrable _ _) ((cI cH).intervalIntegrable _ _),
      intervalIntegral.integral_add ((cI cGa).intervalIntegrable _ _) (cT.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, ← E1 L hL] at mono
    have A1' : 0 ≤ ∫ r in (0:ℝ)..L, I r := A1
    have eT : ∫ r in (0:ℝ)..L, T r = 107/100 * (2*c*Y - c^2 * (s4 * ∫ t in (0:ℝ)..L, t^2 * M0 t^2)) := by
      have j1 : IntervalIntegrable (fun r => r^2*M0 r*f r) volume 0 L := (by fun_prop : Continuous fun r => r^2*M0 r*f r).intervalIntegrable _ _
      have j2 : IntervalIntegrable (fun r => r^2*M0 r^2) volume 0 L := (by fun_prop : Continuous fun r => r^2*M0 r^2).intervalIntegrable _ _
      simp only [hT]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (j1.const_mul _) (j2.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, E2 L hL]
      ring
    rw [eT] at mono
    have := mul_nonneg hs.le A1'
    linarith
  -- let the radius tend to infinity
  have lim : Tendsto (fun L : ℝ => X + 107/100 * (2*c*Y - c^2 * (s4 * ∫ t in (0:ℝ)..L, t^2 * M0 t^2))) atTop
      (nhds (X + 107/100 * (2*c*Y - c^2 * NN))) := by
    have h1 := intervalIntegral_tendsto_integral_Ioi 0 int_M0r tendsto_id
    rw [NN_eq]
    exact (((h1.const_mul s4).const_mul (c^2)).const_sub _ |>.const_mul (107/100)).const_add X
  have h2 := ge_of_tendsto lim (eventually_atTop.2 ⟨R0, main⟩)
  have h3 : 2*c*Y - c^2*NN ≤ Y^2/NN := by
    rw [le_div_iff₀ hN]
    nlinarith [sq_nonneg (c*NN - Y)]
  linarith

end

end Deletion

end

end

section
open BigOperators MeasureTheory
open OMA.S_ionization_energy_exceeds_electron_affinity

section

open MeasureTheory Metric Filter

open scoped RealInnerProductSpace

namespace Deletion

lemma continuous_ins {n : ℕ} (i : Fin (n+1)) (y : E3) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x
    Continuous (ins i y) := by
  intro ins
  refine continuous_pi fun j => ?_
  refine Fin.succAboveCases i ?_ (fun k => ?_) j
  · have : (fun x : (Fin n → E3) => ins i y x i) = fun _ => y := by funext; simp [ins]
    rw [this]; exact continuous_const
  · simpa [ins] using (continuous_apply k : Continuous (fun x : (Fin n → E3) => x k))

lemma cont_insy {n : ℕ} (i : Fin (n+1)) (x : (Fin n → E3)) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x
    Continuous (fun y : E3 => ins i y x) := by
  intro ins
  refine continuous_pi fun k => ?_
  refine Fin.succAboveCases i ?_ (fun l => ?_) k
  · have : (fun y : E3 => ins i y x i) = id := by funext y; simp [ins]
    rw [this]; exact continuous_id
  · simpa [ins] using continuous_const

section

lemma upd_ins {n : ℕ} (i : Fin (n+1)) (y z : E3) (x : (Fin n → E3)) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x
    Function.update (ins i y x) i z = ins i z x := by
  intro ins
  funext k
  refine Fin.succAboveCases i ?_ (fun l => ?_) k
  · simp [ins]
  · simp [ins, Function.update_of_ne (Fin.succAbove_ne i l)]

set_option maxHeartbeats 800000 in
/-- integrate out the `j`-th electron against `φ` -/

lemma cont_Af {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (j : Fin (n+1)) :
    let Af {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := ∫ z, φ z • f (Function.update x j z)
    Continuous (Af φ f j) := by
  intro Af
  have h : Continuous (fun p : (Fin (n+1) → E3) × E3 => φ p.2 • f (Function.update p.1 j p.2)) := by
    refine (hφ.comp continuous_snd).smul (hf.comp ?_)
    exact continuous_fst.update j continuous_snd
  have := continuous_parametric_integral_of_continuous (μ := (volume : Measure E3)) (f := fun (x : (Fin (n+1) → E3)) (z : E3) => φ z • f (Function.update x j z)) h hφc
  refine this.congr fun x => ?_
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]

set_option maxHeartbeats 800000 in
lemma Af_ins {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x
    let Af {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := ∫ z, φ z • f (Function.update x j z)
    Af φ f i (ins i y x) = ∫ z, φ z • f (ins i z x) := by
  intro ins Af
  have upd_ins : ∀ {n : ℕ} (i : Fin (n+1)) (y z : E3) (x : (Fin n → E3)), Function.update (ins i y x) i z = ins i z x := @upd_ins
  unfold Af; simp_rw [upd_ins]

set_option maxHeartbeats 800000 in
/-- the projection of `f` onto the orbital `φ` in the `j`-th electron (up to a constant) -/

lemma cont_vf {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (j : Fin (n+1)) :
    let Af {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := ∫ z, φ z • f (Function.update x j z)
    let vf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := φ (x j) • Af φ f j x
    Continuous (vf φ f j) := by
  intro Af vf
  have cont_Af : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (j : Fin (n+1)), Continuous (Af φ f j) := @cont_Af
  exact (hφ.comp (continuous_apply j)).smul (cont_Af hf hφ hφc j)

set_option maxHeartbeats 800000 in
lemma vf_zero {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) (hx : R < ‖x‖) :
    let Af {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := ∫ z, φ z • f (Function.update x j z)
    let vf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := φ (x j) • Af φ f j x
    vf φ f j x = 0 := by
  intro Af vf
  obtain ⟨k, hk⟩ : ∃ k, R < ‖x k‖ := by
    by_contra h; push Not at h
    exact absurd ((pi_norm_le_iff_of_nonneg hR0).2 h) (not_le.2 hx)
  unfold vf
  by_cases hkj : k = j
  · subst hkj; rw [hφR _ hk, zero_smul]
  · have : ∀ z, f (Function.update x j z) = 0 := by
      intro z
      apply hfR
      refine hk.trans_le ?_
      have := norm_le_pi_norm (Function.update x j z) k
      rwa [Function.update_of_ne hkj] at this
    unfold Af; simp [this]

lemma cs_ball {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {R : ℝ} (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) {g : (Fin (n+1) → E3) → ℂ} (h : ∀ x, R < ‖x‖ → g x = 0) : HasCompactSupport g := HasCompactSupport.intro (isCompact_closedBall (0 : (Fin (n+1) → E3)) R) fun x hx => h x (by simpa using hx)

set_option maxHeartbeats 800000 in
lemma fub {n : ℕ} {F : (Fin (n+1) → E3) → ℝ} (hF : Integrable F) (i : Fin (n+1)) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x
    (∫ x, F x) = ∫ x : (Fin n → E3), ∫ y : E3, F (ins i y x) := by
  intro ins
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => E3) i).symm
  have hi : Integrable (fun p : E3 × (Fin n → E3) => F (ins i p.1 p.2)) (volume.prod volume) :=
    (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  have h1 := mp.integral_comp' F
  rw [← h1]
  exact integral_prod_symm (μ := (volume : Measure E3)) (ν := (volume : Measure ((Fin n → E3)))) _ hi

set_option maxHeartbeats 800000 in
lemma int_vv {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) (a b : (Fin (n+1) → E3) → ℂ) (ca : Continuous a) (cb : Continuous b) (ha : ∀ x, R < ‖x‖ → a x = 0) : Integrable (fun x => ⟪a x, b x⟫) := by
  refine (ca.inner cb).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : (Fin (n+1) → E3)) R) fun x hx => ?_
  rw [ha x (by simpa using hx), inner_zero_left]

set_option maxHeartbeats 800000 in
lemma int_slice {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (i : Fin (n+1)) (x : (Fin n → E3)) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x
    Integrable (fun z => φ z • f (ins i z x)) := by
  intro ins
  have cont_insy : ∀ {n : ℕ} (i : Fin (n+1)) (x : (Fin n → E3)), Continuous (fun y : E3 => ins i y x) := @cont_insy
  have hc := cont_insy i x
  exact (hφ.smul (hf.comp hc)).integrable_of_hasCompactSupport hφc.smul_right

set_option maxHeartbeats 800000 in
lemma fv {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) (i : Fin (n+1)) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x
    let Af {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := ∫ z, φ z • f (Function.update x j z)
    let vf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := φ (x j) • Af φ f j x
    let Sf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (i : Fin (n+1)) : ℝ := ∫ x : (Fin n → E3), ‖∫ z, φ z • f (ins i z x)‖^2
    ∫ x, ⟪f x, vf φ f i x⟫ = Sf φ f i := by
  intro ins Af vf Sf
  have fub : ∀ {n : ℕ} {F : (Fin (n+1) → E3) → ℝ} (hF : Integrable F) (i : Fin (n+1)), (∫ x, F x) = ∫ x : (Fin n → E3), ∫ y : E3, F (ins i y x) := @fub
  have cont_vf : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (j : Fin (n+1)), Continuous (vf φ f j) := @cont_vf
  have Af_ins : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)), Af φ f i (ins i y x) = ∫ z, φ z • f (ins i z x) := @Af_ins
  have int_slice : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (i : Fin (n+1)) (x : (Fin n → E3)), Integrable (fun z => φ z • f (ins i z x)) := @int_slice
  rw [fub (int_vv hf hφ hφc hR0 hfR hφR _ _ hf (cont_vf hf hφ hφc i) hfR) i]
  unfold Sf
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [vf, Af_ins]
  set A := ∫ z, φ z • f (ins i z x)
  have e : ∀ y : E3, ⟪f (ins i y x), φ (ins i y x i) • A⟫ = ⟪A, φ y • f (ins i y x)⟫ := by
    intro y
    have : ins i y x i = y := by simp [ins]
    rw [this, inner_smul_right, inner_smul_right, real_inner_comm]
  simp_rw [e]
  rw [integral_inner (int_slice hf hφ hφc i x) A, real_inner_self_eq_norm_sq]

set_option maxHeartbeats 800000 in
lemma vv {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) (i : Fin (n+1)) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x
    let Af {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := ∫ z, φ z • f (Function.update x j z)
    let vf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := φ (x j) • Af φ f j x
    let Sf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (i : Fin (n+1)) : ℝ := ∫ x : (Fin n → E3), ‖∫ z, φ z • f (ins i z x)‖^2
    ∫ x, ⟪vf φ f i x, vf φ f i x⟫ = (∫ z, φ z^2) * Sf φ f i := by
  intro ins Af vf Sf
  have cont_vf : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (j : Fin (n+1)), Continuous (vf φ f j) := @cont_vf
  have fub : ∀ {n : ℕ} {F : (Fin (n+1) → E3) → ℝ} (hF : Integrable F) (i : Fin (n+1)), (∫ x, F x) = ∫ x : (Fin n → E3), ∫ y : E3, F (ins i y x) := @fub
  have vf_zero : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) (hx : R < ‖x‖), vf φ f j x = 0 := @vf_zero
  have Af_ins : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)), Af φ f i (ins i y x) = ∫ z, φ z • f (ins i z x) := @Af_ins
  have cv := cont_vf hf hφ hφc i
  rw [fub (int_vv hf hφ hφc hR0 hfR hφR _ _ cv cv (vf_zero hR0 hfR hφR i)) i]
  unfold Sf
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [vf, Af_ins]
  set A := ∫ z, φ z • f (ins i z x)
  have e : ∀ y : E3, ⟪φ (ins i y x i) • A, φ (ins i y x i) • A⟫ = φ y^2 * ‖A‖^2 := by
    intro y
    have : ins i y x i = y := by simp [ins]
    rw [this, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]; simp; ring
  simp_rw [e]
  rw [integral_mul_const]

set_option maxHeartbeats 800000 in
lemma vw {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) {i j : Fin (n+1)} (hij : i ≠ j) (anti : ∀ x, f (x ∘ Equiv.swap i j) = -f x) :
    let Af {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := ∫ z, φ z • f (Function.update x j z)
    let vf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := φ (x j) • Af φ f j x
    ∫ x, ⟪vf φ f i x, vf φ f j x⟫ = 0 := by
  intro Af vf
  let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x
  have cont_vf : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (j : Fin (n+1)), Continuous (vf φ f j) := @cont_vf
  have fub : ∀ {n : ℕ} {F : (Fin (n+1) → E3) → ℝ} (hF : Integrable F) (i : Fin (n+1)), (∫ x, F x) = ∫ x : (Fin n → E3), ∫ y : E3, F (ins i y x) := @fub
  have vf_zero : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) (hx : R < ‖x‖), vf φ f j x = 0 := @vf_zero
  have cont_insy : ∀ {n : ℕ} (i : Fin (n+1)) (x : (Fin n → E3)), Continuous (fun y : E3 => ins i y x) := @cont_insy
  have int_slice : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (i : Fin (n+1)) (x : (Fin n → E3)), Integrable (fun z => φ z • f (ins i z x)) := @int_slice
  have cont_Af : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (j : Fin (n+1)), Continuous (Af φ f j) := @cont_Af
  have Af_ins : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)), Af φ f i (ins i y x) = ∫ z, φ z • f (ins i z x) := @Af_ins
  have cv := cont_vf hf hφ hφc
  rw [fub (int_vv hf hφ hφc hR0 hfR hφR _ _ (cv i) (cv j) (vf_zero hR0 hfR hφR i)) i]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
  set A := ∫ z, φ z • f (ins i z x)
  have hB : Continuous (fun p : E3 × E3 => Function.update (ins i p.1 x) j p.2) := by
    have h1 := cont_insy i x
    exact (h1.comp continuous_fst).update j continuous_snd
  set H : E3 × E3 → ℂ := fun p => φ p.1 • (φ p.2 • f (Function.update (ins i p.1 x) j p.2)) with hH
  have cH : Continuous H := (hφ.comp continuous_fst).smul ((hφ.comp continuous_snd).smul (hf.comp hB))
  have sH : HasCompactSupport H := by
    refine HasCompactSupport.intro (hφc.isCompact.prod hφc.isCompact) fun p hp => ?_
    simp only [hH]
    rw [Set.mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · rw [image_eq_zero_of_notMem_tsupport hp, zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport hp, zero_smul, smul_zero]
  have iH : Integrable H (volume.prod volume) := cH.integrable_of_hasCompactSupport sH
  have sw : ∀ p : E3 × E3, H p.swap = - H p := by
    rintro ⟨y, z⟩
    simp only [hH, Prod.swap]
    have : Function.update (ins i z x) j y = (Function.update (ins i y x) j z) ∘ Equiv.swap i j := by
      funext l
      by_cases h1 : l = i
      · subst h1; simp [Function.update_of_ne hij, ins]
      · by_cases h2 : l = j
        · subst h2; simp [Function.update_of_ne hij, ins]
        · rw [Function.comp, Equiv.swap_apply_of_ne_of_ne h1 h2, Function.update_of_ne h2, Function.update_of_ne h2]
          obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq h1
          rw [← hm]; simp [ins]
    rw [this, anti, smul_neg, smul_neg, smul_comm]
  have h0 : ∫ p, H p ∂((volume : Measure E3).prod volume) = 0 := by
    have h1 := integral_prod_swap (μ := (volume : Measure E3)) (ν := (volume : Measure E3)) H
    simp_rw [sw] at h1
    rw [integral_neg] at h1
    exact self_eq_neg.1 h1.symm
  have h2 : ∫ y, φ y • Af φ f j (ins i y x) = 0 := by
    rw [integral_prod _ iH] at h0
    rw [← h0]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hH, Af]
    rw [integral_smul]
  have i2 : Integrable (fun y => φ y • Af φ f j (ins i y x)) :=
    int_slice (cont_Af hf hφ hφc j) hφ hφc i x
  have e : ∀ y : E3, ⟪vf φ f i (ins i y x), vf φ f j (ins i y x)⟫ = φ (x k) * ⟪A, φ y • Af φ f j (ins i y x)⟫ := by
    intro y
    have a1 : ins i y x i = y := by simp [ins]
    have a2 : ins i y x j = x k := by rw [← hk]; simp [ins]
    simp only [vf, Af_ins, a1, a2]
    rw [inner_smul_left, inner_smul_right, inner_smul_right]; simp only [conj_trivial]; ring
  simp only [e, Pi.zero_apply]
  rw [integral_const_mul, integral_inner i2 A, h2, inner_zero_right, mul_zero]

/-- **Pauli principle**: electrons that are antisymmetric under exchange occupy an orbital at most once -/

theorem pauli {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) (I : Finset (Fin (n+1))) (anti : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x, f (x ∘ Equiv.swap i j) = -f x)
    {N : ℝ} (hN : 0 < N) (hle : ∫ z, φ z^2 ≤ N) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x
    let Sf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (i : Fin (n+1)) : ℝ := ∫ x : (Fin n → E3), ‖∫ z, φ z • f (ins i z x)‖^2
    ∑ i ∈ I, Sf φ f i ≤ N * ∫ x, ‖f x‖^2 := by
  intro ins Sf
  let Af {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := ∫ z, φ z • f (Function.update x j z)
  let vf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := φ (x j) • Af φ f j x
  have cont_vf : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (j : Fin (n+1)), Continuous (vf φ f j) := @cont_vf
  have vf_zero : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) (hx : R < ‖x‖), vf φ f j x = 0 := @vf_zero
  have fv : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) (i : Fin (n+1)), ∫ x, ⟪f x, vf φ f i x⟫ = Sf φ f i := @fv
  have vv : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) (i : Fin (n+1)), ∫ x, ⟪vf φ f i x, vf φ f i x⟫ = (∫ z, φ z^2) * Sf φ f i := @vv
  have vw : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) {i j : Fin (n+1)} (hij : i ≠ j) (anti : ∀ x, f (x ∘ Equiv.swap i j) = -f x), ∫ x, ⟪vf φ f i x, vf φ f j x⟫ = 0 := @vw
  have cv := cont_vf hf hφ hφc
  have z := vf_zero hR0 hfR hφR
  set S := ∑ i ∈ I, Sf φ f i
  have S0 : 0 ≤ S := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => by positivity
  set w : (Fin (n+1) → E3) → ℂ := fun x => ∑ i ∈ I, vf φ f i x with hw
  have cw : Continuous w := continuous_finsetSum _ fun i _ => cv i
  have zw : ∀ x, R < ‖x‖ → w x = 0 := fun x hx => Finset.sum_eq_zero fun i _ => z i x hx
  have iv := fun a b ca cb ha => int_vv hf hφ hφc hR0 hfR hφR a b ca cb ha
  have e1 : ∫ x, ⟪f x, w x⟫ = S := by
    simp only [hw, inner_sum]
    rw [integral_finsetSum _ fun i _ => iv _ _ hf (cv i) hfR]
    exact Finset.sum_congr rfl fun i _ => fv hf hφ hφc hR0 hfR hφR i
  have e2 : ∫ x, ⟪w x, w x⟫ = (∫ z, φ z^2) * S := by
    have h0 : ∀ x, ⟪w x, w x⟫ = ∑ i ∈ I, ∑ j ∈ I, ⟪vf φ f i x, vf φ f j x⟫ := by
      intro x; simp only [hw]; rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ => by rw [inner_sum]
    simp_rw [h0]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iv _ _ (cv i) (cv j) (z i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum _ fun j _ => iv _ _ (cv i) (cv j) (z i), Finset.sum_eq_single i]
    · exact vv hf hφ hφc hR0 hfR hφR i
    · intro j hj hji
      exact vw hf hφ hφc hR0 hfR hφR hji.symm (anti i hi j hj hji.symm)
    · intro h; exact absurd hi h
  have key : 0 ≤ ∫ x, ‖f x - (N⁻¹ : ℝ) • w x‖^2 := integral_nonneg fun _ => by positivity
  have e3 : ∫ x, ‖f x - (N⁻¹ : ℝ) • w x‖^2 = (∫ x, ‖f x‖^2) - 2 * N⁻¹ * S + (N⁻¹)^2 * ((∫ z, φ z^2) * S) := by
    have : ∀ x, ‖f x - (N⁻¹ : ℝ) • w x‖^2 = ⟪f x, f x⟫ - 2 * N⁻¹ * ⟪f x, w x⟫ + (N⁻¹)^2 * ⟪w x, w x⟫ := by
      intro x
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [this]
    have i12 : Integrable (fun x => ⟪f x, f x⟫ - 2 * N⁻¹ * ⟪f x, w x⟫) := (iv _ _ hf hf hfR).sub ((iv _ _ hf cw hfR).const_mul _)
    rw [integral_add i12 ((iv _ _ cw cw zw).const_mul _),
      integral_sub (iv _ _ hf hf hfR) ((iv _ _ hf cw hfR).const_mul _), integral_const_mul, integral_const_mul, e1, e2]
    simp_rw [real_inner_self_eq_norm_sq]
  rw [e3] at key
  have h1 : (N⁻¹)^2 * ((∫ z, φ z^2) * S) ≤ (N⁻¹)^2 * (N * S) := by gcongr
  have h2 : (N⁻¹)^2 * (N * S) = N⁻¹ * S := by field_simp
  have h3 : N⁻¹ * S ≤ ∫ x, ‖f x‖^2 := by linarith
  rwa [inv_mul_le_iff₀ hN] at h3

end

end Deletion

end

end

section
open BigOperators MeasureTheory
open OMA.S_ionization_energy_exceeds_electron_affinity

section

open MeasureTheory Metric Filter

open scoped RealInnerProductSpace

namespace Deletion

section

lemma int_cc {N : ℕ} {f : (Fin N → E3) → ℝ} (h : Continuous f) (hc : HasCompactSupport f) : Integrable f := h.integrable_of_hasCompactSupport hc

lemma continuous_kin {N : ℕ} (i : Fin N) {f : (Fin N → E3) → ℂ} (hf : ContDiff ℝ 1 f) :
    let e {N : ℕ} (i : Fin N) (α : Fin 3) : (Fin N → E3) := Pi.single i (EuclideanSpace.single α 1);
    let kin {N : ℕ} (i : Fin N) (f : (Fin N → E3) → ℂ) (x : (Fin N → E3)) : ℝ := ∑ α, ‖fderiv ℝ f x (e i α)‖ ^ 2;
    Continuous (kin i f) := by
  intro e kin
  exact continuous_finsetSum _ fun α _ => (cont_grad hf (e i α)).norm.pow 2

lemma cs_kin {N : ℕ} (i : Fin N) {f : (Fin N → E3) → ℂ} (hc : HasCompactSupport f) :
    let e {N : ℕ} (i : Fin N) (α : Fin 3) : (Fin N → E3) := Pi.single i (EuclideanSpace.single α 1);
    let kin {N : ℕ} (i : Fin N) (f : (Fin N → E3) → ℂ) (x : (Fin N → E3)) : ℝ := ∑ α, ‖fderiv ℝ f x (e i α)‖ ^ 2;
    HasCompactSupport (kin i f) := by
  intro e kin
  exact HasCompactSupport.intro hc fun x h => by
    simp [kin,fderiv_of_notMem_tsupport (𝕜:=ℝ) h]

set_option maxHeartbeats 800000 in
lemma int_nuc {N : ℕ} {f : (Fin N → E3) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (i : Fin N) : Integrable (fun x => ‖f x‖ ^ 2 / ‖x i‖) := (uint hf hc i).congr (Eventually.of_forall fun x => by ring)

end

lemma cs_of {X Y Z : Type*} [TopologicalSpace X] [T2Space X] [Zero Y] [Zero Z] {f : X → Y} (hc : HasCompactSupport f) {g : X → Z}
    (h : ∀ x, f x = 0 → g x = 0) : HasCompactSupport g := HasCompactSupport.intro hc fun x hx => h x (image_eq_zero_of_notMem_tsupport hx)

set_option maxHeartbeats 800000 in
lemma int_Mh (h : E3 → ℝ) (c1 : Continuous h) (c2 : HasCompactSupport h) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    Integrable (fun y : E3 => (M0 ‖y‖ * h y)^2) := by
  intro Dq M0
  have cont_M0 : Continuous M0 := @cont_M0
  have cM : Continuous (fun y : E3 => M0 ‖y‖) := cont_M0.comp continuous_norm
  have c : Continuous (fun y : E3 => (M0 ‖y‖ * h y)^2) := (cM.mul c1).pow 2
  have s : HasCompactSupport (fun y : E3 => (M0 ‖y‖ * h y)^2) := cs_of c2 fun x hx => by simp [hx]
  exact c.integrable_of_hasCompactSupport s

set_option maxHeartbeats 800000 in
lemma int_Mu (u : E3 → ℂ) (c1 : Continuous u) (c2 : HasCompactSupport u) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    Integrable (fun x : E3 => M0 ‖x‖ • u x) := by
  intro Dq M0
  have cont_M0 : Continuous M0 := @cont_M0
  have cM : Continuous (fun y : E3 => M0 ‖y‖) := cont_M0.comp continuous_norm
  have c : Continuous (fun x : E3 => M0 ‖x‖ • u x) := cM.smul c1
  have s : HasCompactSupport (fun x : E3 => M0 ‖x‖ • u x) := cs_of c2 fun x hx => by simp [hx]
  exact c.integrable_of_hasCompactSupport s

set_option maxHeartbeats 800000 in
lemma star_ints {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) :
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    Integrable (fun x : E3 => (‖x‖^2+17/100)/2 * (∑ α, (fderiv ℝ v x (bv α))^2)) ∧
    Integrable (fun x : E3 => (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * v x^2) ∧ Integrable (fun x : E3 => M0 ‖x‖ * v x) := by
  intro bv Dq Nq qR M0
  have cont_qn : Continuous (fun x : E3 => qR ‖x‖) := @cont_qn
  have cont_M0 : Continuous M0 := @cont_M0
  have cfd := hv.continuous_fderiv (by norm_num)
  have cv := hv.continuous
  have hv2 : HasCompactSupport (fun x => v x ^2) := hvc.comp_left (g := fun t : ℝ => t^2) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · have cS : Continuous (fun x : E3 => ∑ α, (fderiv ℝ v x (bv α))^2) :=
      continuous_finsetSum _ fun α _ => (cfd.clm_apply continuous_const).pow 2
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.intro hvc fun x hx => ?_
    have : fderiv ℝ v x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)
    simp [this]
  · have I2 : Integrable (fun x : E3 => (qR ‖x‖ + 107/100) * v x^2) :=
      Continuous.integrable_of_hasCompactSupport ((cont_qn.add continuous_const).mul (cv.pow 2)) hv2.mul_left
    have I3 := (int_inv (cv.pow 2) hv2).const_mul (17/25)
    refine (I2.add I3).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.pow_apply]; ring
  · exact Continuous.integrable_of_hasCompactSupport ((cont_M0.comp continuous_norm).mul cv) hvc.mul_left

set_option maxHeartbeats 800000 in
lemma comb {A1 B1 A2 B2 P Q : ℝ} (h1 : 0 ≤ A1 - B1 + 107/100 * P) (h2 : 0 ≤ A2 - B2 + 107/100 * Q) : B1 + B2 ≤ A1 + A2 + 107/100 * (P + Q) := by linarith

section

set_option maxHeartbeats 800000 in
/-- the gap inequality for complex functions -/

lemma starC {u : E3 → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    let NN : ℝ := ∫ x : E3, M0 ‖x‖ ^ 2;
    ∫ x : E3, (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * ‖u x‖^2 ≤
    (∫ x : E3, (‖x‖^2+17/100)/2 * (∑ α, ‖fderiv ℝ u x (bv α)‖^2)) + 107/100 * (‖∫ x : E3, M0 ‖x‖ • u x‖^2 / NN) := by
  intro bv Dq Nq qR M0 NN
  have star_ints : ∀ {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v), Integrable (fun x : E3 => (‖x‖^2+17/100)/2 * (∑ α, (fderiv ℝ v x (bv α))^2)) ∧ Integrable (fun x : E3 => (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * v x^2) ∧ Integrable (fun x : E3 => M0 ‖x‖ * v x) := @star_ints
  have star : ∀ {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v), 0 ≤ (∫ x : E3, ((‖x‖^2+17/100)/2 * (∑ α, (fderiv ℝ v x (bv α))^2) - (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * v x ^2)) + 107/100 * ((∫ x : E3, M0 ‖x‖ * v x)^2 / NN) := @star
  have int_Mu : ∀ (u : E3 → ℂ) (c1 : Continuous u) (c2 : HasCompactSupport u), Integrable (fun x : E3 => M0 ‖x‖ • u x) := @int_Mu
  set v : E3 → ℝ := fun x => (u x).re with hv
  set w : E3 → ℝ := fun x => (u x).im with hw
  have sv : ContDiff ℝ 1 v := Complex.reCLM.contDiff.comp hu
  have sw : ContDiff ℝ 1 w := Complex.imCLM.contDiff.comp hu
  have cv : HasCompactSupport v := hc.comp_left (g := Complex.re) rfl
  have cw : HasCompactSupport w := hc.comp_left (g := Complex.im) rfl
  have dv : ∀ x y, fderiv ℝ v x y = (fderiv ℝ u x y).re := by
    intro x y
    have h : HasFDerivAt v _ x := Complex.reCLM.hasFDerivAt.comp x (hu.differentiable (by norm_num) x).hasFDerivAt
    rw [h.fderiv]; rfl
  have dw : ∀ x y, fderiv ℝ w x y = (fderiv ℝ u x y).im := by
    intro x y
    have h : HasFDerivAt w _ x := Complex.imCLM.hasFDerivAt.comp x (hu.differentiable (by norm_num) x).hasFDerivAt
    rw [h.fderiv]; rfl
  have nsq : ∀ z : ℂ, ‖z‖^2 = z.re^2 + z.im^2 := fun z => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  obtain ⟨a1, a2, a3⟩ := star_ints sv cv
  obtain ⟨b1, b2, b3⟩ := star_ints sw cw
  have s1 := star sv cv
  have s2 := star sw cw
  rw [integral_sub a1 a2] at s1
  rw [integral_sub b1 b2] at s2
  have e1 : ∫ x : E3, (‖x‖^2+17/100)/2 * (∑ α, ‖fderiv ℝ u x (bv α)‖^2) =
      (∫ x : E3, (‖x‖^2+17/100)/2 * (∑ α, (fderiv ℝ v x (bv α))^2)) + ∫ x : E3, (‖x‖^2+17/100)/2 * (∑ α, (fderiv ℝ w x (bv α))^2) := by
    rw [← integral_add a1 b1]; congr 1; ext x
    rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
    exact Finset.sum_congr rfl fun α _ => by rw [nsq, dv, dw]
  have e2 : ∫ x : E3, (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * ‖u x‖^2 =
      (∫ x : E3, (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * v x^2) + ∫ x : E3, (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * w x^2 := by
    rw [← integral_add a2 b2]; congr 1; ext x; rw [nsq]; ring
  have iu := int_Mu u hu.continuous hc
  have e3 : ‖∫ x : E3, M0 ‖x‖ • u x‖^2 = (∫ x : E3, M0 ‖x‖ * v x)^2 + (∫ x : E3, M0 ‖x‖ * w x)^2 := by
    rw [nsq]
    have r1 : (∫ x : E3, M0 ‖x‖ • u x).re = ∫ x : E3, M0 ‖x‖ * v x := by
      have := Complex.reCLM.integral_comp_comm iu
      simp only [Complex.reCLM_apply, Complex.smul_re, smul_eq_mul] at this
      exact this.symm
    have r2 : (∫ x : E3, M0 ‖x‖ • u x).im = ∫ x : E3, M0 ‖x‖ * w x := by
      have := Complex.imCLM.integral_comp_comm iu
      simp only [Complex.imCLM_apply, Complex.smul_im, smul_eq_mul] at this
      exact this.symm
    rw [r1, r2]
  rw [e1, e2, e3, add_div]
  exact comb s1 s2

end

section

lemma insy_eq {n : ℕ} (i : Fin (n+1)) (x : (Fin n → E3)) (y : E3) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x;
    ins i y x = ContinuousLinearMap.single ℝ (fun _ : Fin (n+1) => E3) i y + ins i 0 x := by
  intro ins
  funext k
  refine Fin.succAboveCases i ?_ (fun l => ?_) k
  · simp [ins]
  · simp [ins, Fin.succAbove_ne i l]

lemma sm_insy {n : ℕ} (i : Fin (n+1)) (x : (Fin n → E3)) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x;
    ContDiff ℝ 1 (fun y : E3 => ins i y x) := by
  intro ins
  have insy_eq : ∀ {n : ℕ} (i : Fin (n+1)) (x : (Fin n → E3)) (y : E3), ins i y x = ContinuousLinearMap.single ℝ (fun _ : Fin (n+1) => E3) i y + ins i 0 x := @insy_eq
  rw [funext (insy_eq i x)]; exact (ContinuousLinearMap.contDiff _).add contDiff_const

set_option maxHeartbeats 800000 in
lemma fd_insy {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} (hf : ContDiff ℝ 1 f) (i : Fin (n+1)) (x : (Fin n → E3)) (y : E3) (α : Fin 3) :
    let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1;
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x;
    let e {N : ℕ} (i : Fin N) (α : Fin 3) : (Fin N → E3) := Pi.single i (EuclideanSpace.single α 1);
    fderiv ℝ (fun y : E3 => f (ins i y x)) y (bv α) = fderiv ℝ f (ins i y x) (e i α) := by
  intro bv ins e
  have insy_eq : ∀ {n : ℕ} (i : Fin (n+1)) (x : (Fin n → E3)) (y : E3), ins i y x = ContinuousLinearMap.single ℝ (fun _ : Fin (n+1) => E3) i y + ins i 0 x := @insy_eq
  have h1 : HasFDerivAt (fun y : E3 => ins i y x) (ContinuousLinearMap.single ℝ (fun _ : Fin (n+1) => E3) i) y := by
    rw [funext (insy_eq i x)]; exact (ContinuousLinearMap.hasFDerivAt _).add_const _
  have h2 : HasFDerivAt (fun y : E3 => f (ins i y x)) _ y := (hf.differentiable (by norm_num) (ins i y x)).hasFDerivAt.comp y h1
  rw [h2.fderiv]; rfl

set_option maxHeartbeats 800000 in
lemma cs_insy {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} (hc : HasCompactSupport f) (i : Fin (n+1)) (x : (Fin n → E3)) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x;
    HasCompactSupport (fun y : E3 => f (ins i y x)) := by
  intro ins
  have cont_insy : ∀ {n : ℕ} (i : Fin (n+1)) (x : (Fin n → E3)), Continuous (fun y : E3 => ins i y x) := @cont_insy
  refine hc.comp_isClosedEmbedding (g := fun y : E3 => ins i y x) ?_
  exact Function.LeftInverse.isClosedEmbedding (f := fun z : (Fin (n+1) → E3) => z i) (fun y => by simp [ins]) (by fun_prop) (cont_insy i x)

set_option maxHeartbeats 800000 in
lemma fub_int {n : ℕ} {F : (Fin (n+1) → E3) → ℝ} (hF : Integrable F) (i : Fin (n+1)) :
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x;
    Integrable (fun x : (Fin n → E3) => ∫ y : E3, F (ins i y x)) := by
  intro ins
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => E3) i).symm
  have hi : Integrable (fun p : E3 × (Fin n → E3) => F (ins i p.1 p.2)) (volume.prod volume) :=
    (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  exact hi.integral_prod_right

set_option maxHeartbeats 800000 in
lemma bump_ex (R : ℝ) (hR : 0 ≤ R) : ∃ h : E3 → ℝ, Continuous h ∧ HasCompactSupport h ∧ (∀ y, 0 ≤ h y ∧ h y ≤ 1) ∧
    (∀ y, ‖y‖ ≤ R → h y = 1) ∧ (∀ y, R + 2 < ‖y‖ → h y = 0) := by
  let h : ContDiffBump (0 : E3) := ⟨R+1, R+2, by linarith, by linarith⟩
  refine ⟨h, h.continuous, h.hasCompactSupport, fun y => ⟨h.nonneg, h.le_one⟩, fun y hy => h.one_of_mem_closedBall ?_, fun y hy => h.zero_of_le_dist ?_⟩
  · rw [mem_closedBall_zero_iff]; exact hy.trans (by show R ≤ R + 1; linarith)
  · rw [dist_zero_right]; exact hy.le

set_option maxHeartbeats 800000 in
lemma ph_exists (R : ℝ) (hR : 0 ≤ R) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    let NN : ℝ := ∫ x : E3, M0 ‖x‖ ^ 2;
    ∃ (φ : E3 → ℝ), Continuous φ ∧ HasCompactSupport φ ∧
    (∀ y, ‖y‖ ≤ R → φ y = M0 ‖y‖) ∧ (∀ y, R + 2 < ‖y‖ → φ y = 0) ∧ ∫ y, φ y^2 ≤ NN := by
  intro Dq M0 NN
  have cont_M0 : Continuous M0 := @cont_M0
  have int_Mh : ∀ (h : E3 → ℝ) (c1 : Continuous h) (c2 : HasCompactSupport h), Integrable (fun y : E3 => (M0 ‖y‖ * h y)^2) := @int_Mh
  have int_M0 : Integrable (fun x : E3 => M0 ‖x‖ ^ 2) := @int_M0
  obtain ⟨h, c1, c2, c3, c4, c5⟩ := bump_ex R hR
  have cM : Continuous (fun y : E3 => M0 ‖y‖) := cont_M0.comp continuous_norm
  have cp : Continuous (fun y : E3 => M0 ‖y‖ * h y) := cM.mul c1
  have sp : HasCompactSupport (fun y : E3 => M0 ‖y‖ * h y) := cs_of c2 fun x hx => by simp [hx]
  refine ⟨fun y => M0 ‖y‖ * h y, cp, sp, fun y hy => by simp only [c4 y hy, mul_one], fun y hy => by simp only [c5 y hy, mul_zero], ?_⟩
  unfold NN
  have i1 := int_Mh h c1 c2
  refine integral_mono i1 int_M0 fun y => ?_
  obtain ⟨h0, h1⟩ := c3 y
  have : h y^2 ≤ 1 := by nlinarith
  have := mul_le_mul_of_nonneg_left this (sq_nonneg (M0 ‖y‖))
  calc (M0 ‖y‖ * h y)^2 = M0 ‖y‖^2 * h y^2 := by ring
    _ ≤ M0 ‖y‖^2 := by linarith

set_option maxHeartbeats 800000 in
/-- the gap inequality in the `i`-th electron -/

lemma kin_slice {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin (n+1)) {φ : E3 → ℝ} {R : ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφM : ∀ y, ‖y‖ ≤ R → φ y = (max ((3:ℝ)+12*‖y‖+32*‖y‖^2+64*‖y‖^3) 1)⁻¹) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5;
    let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    let NN : ℝ := ∫ x : E3, M0 ‖x‖ ^ 2;
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x;
    let Sf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (i : Fin (n+1)) : ℝ := ∫ x : (Fin n → E3), ‖∫ z, φ z • f (ins i z x)‖^2;
    let e {N : ℕ} (i : Fin N) (α : Fin 3) : (Fin N → E3) := Pi.single i (EuclideanSpace.single α 1);
    let kin {N : ℕ} (i : Fin N) (f : (Fin N → E3) → ℂ) (x : (Fin N → E3)) : ℝ := ∑ α, ‖fderiv ℝ f x (e i α)‖ ^ 2;
    ∫ x : (Fin (n+1) → E3), (qR ‖x i‖ + (17/25)/‖x i‖ + 107/100) * ‖f x‖^2 ≤
      (∫ x : (Fin (n+1) → E3), (‖x i‖^2+17/100)/2 * kin i f x) + 107/100 * (Sf φ f i / NN) := by
  intro Dq Nq qR M0 NN ins Sf e kin
  let bv (α : Fin 3) : E3 := EuclideanSpace.single α 1
  let Af {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (j : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℂ := ∫ z, φ z • f (Function.update x j z)
  have continuous_kin : ∀ {N : ℕ} (i : Fin N) {f : (Fin N → E3) → ℂ} (hf : ContDiff ℝ 1 f), Continuous (kin i f) := @continuous_kin
  have cs_kin : ∀ {N : ℕ} (i : Fin N) {f : (Fin N → E3) → ℂ} (hc : HasCompactSupport f), HasCompactSupport (kin i f) := @cs_kin
  have cont_qn : Continuous (fun x : E3 => qR ‖x‖) := @cont_qn
  have cont_Af : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (j : Fin (n+1)), Continuous (Af φ f j) := @cont_Af
  have Af_ins : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)), Af φ f i (ins i y x) = ∫ z, φ z • f (ins i z x) := @Af_ins
  have continuous_ins : ∀ {n : ℕ} (i : Fin (n+1)) (y : E3), Continuous (ins i y) := @continuous_ins
  have starC : ∀ {u : E3 → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u), ∫ x : E3, (qR ‖x‖ + (17/25)/‖x‖ + 107/100) * ‖u x‖^2 ≤ (∫ x : E3, (‖x‖^2+17/100)/2 * (∑ α, ‖fderiv ℝ u x (bv α)‖^2)) + 107/100 * (‖∫ x : E3, M0 ‖x‖ • u x‖^2 / NN) := @starC
  have sm_insy : ∀ {n : ℕ} (i : Fin (n+1)) (x : (Fin n → E3)), ContDiff ℝ 1 (fun y : E3 => ins i y x) := @sm_insy
  have cs_insy : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} (hc : HasCompactSupport f) (i : Fin (n+1)) (x : (Fin n → E3)), HasCompactSupport (fun y : E3 => f (ins i y x)) := @cs_insy
  have fd_insy : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} (hf : ContDiff ℝ 1 f) (i : Fin (n+1)) (x : (Fin n → E3)) (y : E3) (α : Fin 3), fderiv ℝ (fun y : E3 => f (ins i y x)) y (bv α) = fderiv ℝ f (ins i y x) (e i α) := @fd_insy
  have fub : ∀ {n : ℕ} {F : (Fin (n+1) → E3) → ℝ} (hF : Integrable F) (i : Fin (n+1)), (∫ x, F x) = ∫ x : (Fin n → E3), ∫ y : E3, F (ins i y x) := @fub
  have fub_int : ∀ {n : ℕ} {F : (Fin (n+1) → E3) → ℝ} (hF : Integrable F) (i : Fin (n+1)), Integrable (fun x : (Fin n → E3) => ∫ y : E3, F (ins i y x)) := @fub_int
  have cn : Continuous (fun x : (Fin (n+1) → E3) => ‖x i‖) := (continuous_apply i).norm
  have J1 : Integrable (fun x : (Fin (n+1) → E3) => (‖x i‖^2+17/100)/2 * kin i f x) := by
    refine int_cc (((cn.pow 2).add continuous_const |>.div_const 2).mul (continuous_kin i hf)) (cs_kin i hc).mul_left
  have J2 : Integrable (fun x : (Fin (n+1) → E3) => (qR ‖x i‖ + (17/25)/‖x i‖ + 107/100) * ‖f x‖^2) := by
    have cq : Continuous (fun x : (Fin (n+1) → E3) => qR ‖x i‖) := cont_qn.comp (continuous_apply i)
    have a : Integrable (fun x : (Fin (n+1) → E3) => (qR ‖x i‖ + 107/100) * ‖f x‖^2) :=
      int_cc ((cq.add continuous_const).mul (hf.continuous.norm.pow 2)) (compact_sq hc).mul_left
    refine (a.add ((int_nuc hf hc i).const_mul (17/25))).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]; ring
  have cA := cont_Af hf.continuous hφ hφc i
  have J3 : Integrable (fun x : (Fin n → E3) => ‖∫ z, φ z • f (ins i z x)‖^2) := by
    have c1 : Continuous (fun x : (Fin n → E3) => ∫ z, φ z • f (ins i z x)) := by
      have : (fun x : (Fin n → E3) => ∫ z, φ z • f (ins i z x)) = fun x => Af φ f i (ins i 0 x) := by funext x; rw [Af_ins]
      rw [this]; exact cA.comp (continuous_ins i 0)
    refine int_cc (c1.norm.pow 2) (HasCompactSupport.intro (isCompact_closedBall (0 : (Fin n → E3)) (max R 0)) fun x hx => ?_)
    have hx : max R 0 < ‖x‖ := by simpa using hx
    have : ∀ z, f (ins i z x) = 0 := by
      intro z; apply hfR
      refine (le_max_left R 0).trans_lt (hx.trans_le ?_)
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
      have := norm_le_pi_norm (ins i z x) (i.succAbove k)
      simpa [ins] using this
    simp [this]
  have key : ∀ x : (Fin n → E3), ∫ y : E3, (qR ‖y‖ + (17/25)/‖y‖ + 107/100) * ‖f (ins i y x)‖^2 ≤
      (∫ y : E3, (‖y‖^2+17/100)/2 * kin i f (ins i y x)) + 107/100 * (‖∫ z, φ z • f (ins i z x)‖^2 / NN) := by
    intro x
    have h := starC (hf.comp (sm_insy i x)) (cs_insy hc i x)
    simp only [Function.comp] at h
    have e1 : ∫ y : E3, M0 ‖y‖ • f (ins i y x) = ∫ z, φ z • f (ins i z x) := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      by_cases hy : ‖y‖ ≤ R
      · rw [hφM y hy]
      · have : f (ins i y x) = 0 := by
          apply hfR
          refine (not_le.1 hy).trans_le ?_
          have := norm_le_pi_norm (ins i y x) i
          simpa [ins] using this
        rw [this, smul_zero, smul_zero]
    rw [e1] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [kin]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    have := fd_insy hf i x y α
    exact congrArg (fun z : ℂ => ‖z‖^2) this
  have ii : ∀ y x, ins i y x i = y := fun y x => by simp [ins]
  rw [fub J2 i, fub J1 i]
  unfold Sf
  have k1 := fub_int J2 i
  have k2 := fub_int J1 i
  simp only [ii] at k1 k2 ⊢
  rw [← integral_div, ← integral_const_mul, ← integral_add k2 ((J3.div_const _).const_mul _)]
  exact integral_mono k1 (k2.add ((J3.div_const _).const_mul _)) key

end

end Deletion

end

end

section
open BigOperators MeasureTheory
open OMA.S_ionization_energy_exceeds_electron_affinity

section
variable {N : ℕ} {f : (Fin N → E3) → ℂ}

set_option maxHeartbeats 800000 in
lemma coordinate_cross (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (i : Fin N) (a : Fin 3) :
    Integrable (fun x => x i a * fderiv ℝ (fun y => ‖f y‖^2) x
      (Pi.single i (EuclideanSpace.single a (1:ℝ)))) ∧
    (∫ x, x i a * fderiv ℝ (fun y => ‖f y‖^2) x
      (Pi.single i (EuclideanSpace.single a (1:ℝ)))) = -(∫ x, ‖f x‖^2) := by
  let v : Fin N → E3 := Pi.single i (EuclideanSpace.single a (1:ℝ))
  let A : (Fin N → E3) →L[ℝ] E3 := ContinuousLinearMap.proj i
  let q : (Fin N → E3) →L[ℝ] ℝ := (EuclideanSpace.proj a).comp A
  have eq (x) : fderiv ℝ q x v = 1 := by
    rw [q.hasFDerivAt.fderiv]
    change A v a = 1
    dsimp only [v,A]
    rw [radial_i, PiLp.single_apply, if_pos rfl]
  have ha : Integrable (fun x => fderiv ℝ q x v * ‖f x‖^2) := by
    simpa only [eq, one_mul] using mass_int hf hc
  have hb : Integrable (fun x => q x * fderiv ℝ (fun y => ‖f y‖^2) x v) :=
    (q.continuous.mul (cont_grad (hf.norm_sq ℂ) v)).integrable_of_hasCompactSupport
      ((compact_grad (compact_sq hc) v).mul_left (f:=q))
  have p := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f:=q) (g:=fun x => ‖f x‖^2) (v:=v) ha hb (mass_weight hf hc q.continuous)
    (fun x _ => q.differentiable x) (fun x _ => (hf.norm_sq ℂ).differentiable one_ne_zero x)
  simp only [eq, one_mul] at p
  exact ⟨hb,p⟩

set_option maxHeartbeats 800000 in
lemma cross_integral (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (i : Fin N) :
    Integrable (fun x => ∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x
      (Pi.single i (EuclideanSpace.single a (1:ℝ)))) ∧
    (∫ x, ∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x
      (Pi.single i (EuclideanSpace.single a (1:ℝ)))) = -3*(∫ x, ‖f x‖^2) := by
  have h (a : Fin 3) := coordinate_cross hf hc i a
  refine ⟨integrable_finsetSum _ (fun a _ => (h a).1), ?_⟩
  rw [integral_finsetSum _ (fun a _ => (h a).1)]
  simp only [fun a => (h a).2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

end

namespace Deletion

section

set_option maxHeartbeats 800000 in
lemma term_energy {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (i : Fin (n+1)) {φ : E3 → ℝ} {R : ℝ} (hp : Continuous φ) (hp' : HasCompactSupport φ)
    (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφM : ∀ y, ‖y‖ ≤ R → φ y = (max ((3:ℝ)+12*‖y‖+32*‖y‖^2+64*‖y‖^3) 1)⁻¹) :
    let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3;
    let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹;
    let NN : ℝ := ∫ x : E3, M0 ‖x‖ ^ 2;
    let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x;
    let Sf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (i : Fin (n+1)) : ℝ := ∫ x : (Fin n → E3), ‖∫ z, φ z • f (ins i z x)‖^2;
    let e {N : ℕ} (i : Fin N) (α : Fin 3) : (Fin N → E3) := Pi.single i (EuclideanSpace.single α 1);
    let kin {N : ℕ} (i : Fin N) (f : (Fin N → E3) → ℂ) (x : (Fin N → E3)) : ℝ := ∑ α, ‖fderiv ℝ f x (e i α)‖ ^ 2;
    let term (f : (Fin (n+1) → E3) → ℂ) (i : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℝ := 1/2*((‖x i‖^2+17/100)*kin i f x) - 17/100*4*(1/‖x i‖*‖f x‖^2) + (11/25+(107/50/((n:ℝ)+1)))*‖f x‖^2 + 1/2*(∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x (e i a));
    Integrable (term f i) ∧
    (107/50/((n:ℝ)+1))*(∫ x, ‖f x‖^2) - 107/100*(Sf φ f i/NN) ≤ ∫ x, term f i x := by
  intro Dq M0 NN ins Sf e kin term
  let Nq (r : ℝ) : ℝ := (984/25)*r + (-5072/25)*r^2 + (2368/25)*r^3 + (-256/25)*r^4 + (32768/25)*r^5
  let qR (r : ℝ) : ℝ := Nq r / (Dq r)^2
  have continuous_kin : ∀ {N : ℕ} (i : Fin N) {f : (Fin N → E3) → ℂ} (hf : ContDiff ℝ 1 f), Continuous (kin i f) := @continuous_kin
  have cs_kin : ∀ {N : ℕ} (i : Fin N) {f : (Fin N → E3) → ℂ} (hc : HasCompactSupport f), HasCompactSupport (kin i f) := @cs_kin
  have cont_qn : Continuous (fun x : E3 => qR ‖x‖) := @cont_qn
  have qR_lower : ∀ {r : ℝ} (h : 0 ≤ r), -(1/100) ≤ qR r := @qR_lower
  have kin_slice : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin (n+1)) {φ : E3 → ℝ} {R : ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφM : ∀ y, ‖y‖ ≤ R → φ y = M0 ‖y‖), ∫ x : (Fin (n+1) → E3), (qR ‖x i‖ + (17/25)/‖x i‖ + 107/100) * ‖f x‖^2 ≤ (∫ x : (Fin (n+1) → E3), (‖x i‖^2+17/100)/2 * kin i f x) + 107/100 * (Sf φ f i / NN) := @kin_slice
  have h := cross_integral hf hc i
  have m := (mass_int hf hc).const_mul ((11/25+(107/50/((n:ℝ)+1))))
  have u := (uint hf hc i).const_mul (17/100*4)
  have cn : Continuous (fun x : (Fin (n+1) → E3) => ‖x i‖) := (continuous_apply i).norm
  have w : Integrable (fun x => (‖x i‖^2+17/100)*kin i f x) :=
    int_cc (((cn.pow 2).add continuous_const).mul (continuous_kin i hf)) (cs_kin i hc).mul_left
  have k := w.const_mul (1/2)
  have d := h.1.const_mul (1/2)
  refine ⟨((k.sub' u).fun_add m).fun_add d, ?_⟩
  have J2 : Integrable (fun x : (Fin (n+1) → E3) => (qR ‖x i‖ + (17/25)/‖x i‖ + 107/100) * ‖f x‖^2) := by
    have cq : Continuous (fun x : (Fin (n+1) → E3) => qR ‖x i‖) := cont_qn.comp (continuous_apply i)
    have a : Integrable (fun x : (Fin (n+1) → E3) => (qR ‖x i‖ + 107/100) * ‖f x‖^2) :=
      int_cc ((cq.add continuous_const).mul (hf.continuous.norm.pow 2)) (compact_sq hc).mul_left
    refine (a.add ((int_nuc hf hc i).const_mul (17/25))).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]; ring
  have d0 := (mass_int hf hc).const_mul (106/100)
  have dc := d0.fun_add u
  have mono : (∫ x, (106/100*‖f x‖^2+17/100*4*(1/‖x i‖*‖f x‖^2))) ≤
      ∫ x, (qR ‖x i‖ + (17/25)/‖x i‖ + 107/100) * ‖f x‖^2 := by
    apply integral_mono dc J2
    intro x
    have a := mul_le_mul_of_nonneg_right (qR_lower (norm_nonneg (x i))) (sq_nonneg ‖f x‖)
    simp only [div_eq_mul_inv] at a ⊢
    linarith only [a]
  have p := mono.trans (kin_slice hf hc i hp hp' hfR hφM)
  have hs : (∫ x : (Fin (n+1) → E3), (‖x i‖^2+17/100)/2 * kin i f x) =
      1/2*(∫ x : (Fin (n+1) → E3), (‖x i‖^2+17/100)*kin i f x) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  rw [hs,integral_add d0 u,integral_const_mul,integral_const_mul] at p
  unfold term e
  rw [integral_add ((k.sub' u).fun_add m) d,
    integral_add (k.sub' u) m, integral_sub k u,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,h.2]
  linarith only [p]

end

set_option maxHeartbeats 800000 in
/-- Apply the orbital estimate once in each of the two spin classes. -/

lemma by_spin {n : ℕ} {u : (Fin (n+1) → Fin 2) → (Fin (n+1) → E3) → ℂ}
    (h : Admissible u) (s : Fin (n+1) → Fin 2) :
    let e {N : ℕ} (i : Fin N) (α : Fin 3) : (Fin N → E3) := Pi.single i (EuclideanSpace.single α 1);
    let kin {N : ℕ} (i : Fin N) (f : (Fin N → E3) → ℂ) (x : (Fin N → E3)) : ℝ := ∑ α, ‖fderiv ℝ f x (e i α)‖ ^ 2;
    let term (f : (Fin (n+1) → E3) → ℂ) (i : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℝ := 1/2*((‖x i‖^2+17/100)*kin i f x) - 17/100*4*(1/‖x i‖*‖f x‖^2) + (11/25+(107/50/((n:ℝ)+1)))*‖f x‖^2 + 1/2*(∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x (e i a));
    (∀ i, Integrable (term (u s) i)) ∧ 0 ≤ ∑ i, ∫ x, term (u s) i x := by
  intro e kin term
  let Dq (r : ℝ) : ℝ := (3) + (12)*r + (32)*r^2 + (64)*r^3
  let M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹
  let NN : ℝ := ∫ x : E3, M0 ‖x‖ ^ 2
  let ins {n : ℕ} (i : Fin (n+1)) (y : E3) (x : (Fin n → E3)) : (Fin (n+1) → E3) := i.insertNth (α := fun _ => E3) y x
  let Sf {n : ℕ} (φ : E3 → ℝ) (f : (Fin (n+1) → E3) → ℂ) (i : Fin (n+1)) : ℝ := ∫ x : (Fin n → E3), ‖∫ z, φ z • f (ins i z x)‖^2
  have ph_exists : ∀ (R : ℝ) (hR : 0 ≤ R), ∃ (φ : E3 → ℝ), Continuous φ ∧ HasCompactSupport φ ∧ (∀ y, ‖y‖ ≤ R → φ y = M0 ‖y‖) ∧ (∀ y, R + 2 < ‖y‖ → φ y = 0) ∧ ∫ y, φ y^2 ≤ NN := @ph_exists
  have NN_pos : 0 < NN := @NN_pos
  have pauli : ∀ {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} {φ : E3 → ℝ} {R : ℝ} (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0) (I : Finset (Fin (n+1))) (anti : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x, f (x ∘ Equiv.swap i j) = -f x) {N : ℝ} (hN : 0 < N) (hle : ∫ z, φ z^2 ≤ N), ∑ i ∈ I, Sf φ f i ≤ N * ∫ x, ‖f x‖^2 := @pauli
  have term_energy : ∀ {f : (Fin (n+1) → E3) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin (n+1)) {φ : E3 → ℝ} {R : ℝ} (hp : Continuous φ) (hp' : HasCompactSupport φ) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφM : ∀ y, ‖y‖ ≤ R → φ y = M0 ‖y‖), Integrable (term f i) ∧ (107/50/((n:ℝ)+1))*(∫ x, ‖f x‖^2) - 107/100*(Sf φ f i/NN) ≤ ∫ x, term f i x := @term_energy n
  set f := u s with hfd
  have hf : ContDiff ℝ 1 f := (h.1 s).1
  have hc : HasCompactSupport f := (h.1 s).2
  have hx : IsCompact (tsupport f) := hc
  obtain ⟨L,b⟩ := hx.isBounded.exists_norm_le
  let R := max L 0
  have hr : 0 ≤ R := le_max_right _ _
  have hz (x : (Fin (n+1) → E3)) (he : R < ‖x‖) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx => he.not_ge ((b x hx).trans (le_max_left _ _)))
  obtain ⟨φ,cφ,sφ,φ1,φ2,φ3⟩ := ph_exists R hr
  have N0 := NN_pos
  have spin : ∀ σ : Fin 2, ∑ i ∈ Finset.univ.filter (fun i => s i = σ), Sf φ f i ≤ NN * ∫ x, ‖f x‖^2 := by
    intro σ
    refine pauli (R := R + 2) hf.continuous cφ sφ (by linarith) (fun x hx => hz x (by linarith)) φ2 _ ?_ N0 φ3
    intro i hi j hj hij x
    have hi := (Finset.mem_filter.1 hi).2
    have hj := (Finset.mem_filter.1 hj).2
    have a := h.2 (Equiv.swap i j) s x
    have : s ∘ Equiv.swap i j = s := by
      funext k
      simp only [Function.comp]
      by_cases h1 : k = i
      · subst h1; rw [Equiv.swap_apply_left, hi, hj]
      · by_cases h2 : k = j
        · subst h2; rw [Equiv.swap_apply_right, hi, hj]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [this, Equiv.Perm.sign_swap hij] at a
    rw [hfd, a]; simp
  have pau : ∑ i, Sf φ f i ≤ 2 * (NN * ∫ x, ‖f x‖^2) := by
    have : ∑ i, Sf φ f i = ∑ σ : Fin 2, ∑ i ∈ Finset.univ.filter (fun i => s i = σ), Sf φ f i :=
      (Finset.sum_fiberwise _ _ _).symm
    rw [this, Fin.sum_univ_two]
    linarith [spin 0, spin 1]
  have a (i) := term_energy hf hc i cφ sφ hz φ1
  refine ⟨fun i => (a i).1, ?_⟩
  have z := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (a i).2)
  refine le_trans ?_ z
  rw [Finset.sum_sub_distrib,Finset.sum_const, Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
  have h2 : (∑ i, Sf φ f i)/NN ≤ 2 * ∫ x, ‖f x‖^2 := by
    rw [div_le_iff₀ N0]; linarith only [pau]
  push_cast
  have hc0 : (n:ℝ)+1 ≠ 0 := by positivity
  have hc1 : ((n:ℝ)+1) * (107/50/((n:ℝ)+1) * (∫ x, ‖f x‖^2)) =
      107/50 * (∫ x, ‖f x‖^2) := by field_simp
  linarith only [h2,hc1]

end Deletion
end

section
open BigOperators MeasureTheory
open OMA.S_ionization_energy_exceeds_electron_affinity

namespace Deletion

/-- Change all electron coordinates at once.  The common scale preserves
the antisymmetry required by the variational problem. -/
lemma scale_admissible {N : ℕ} {u : (Fin N → Fin 2) → (Fin N → E3) → ℂ}
    (h : Admissible u) {t : ℝ} (ht : 0 < t) :
    Admissible (fun s x => u s (t • x)) := by
  constructor
  · intro s
    exact ⟨(h.1 s).1.comp (t • ContinuousLinearMap.id ℝ (Fin N → E3)).contDiff,
      (h.1 s).2.comp_homeomorph (Homeomorph.smulOfNeZero t ht.ne')⟩
  · exact fun σ s x => h.2 σ s (t • x)

lemma scale_deriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : Differentiable ℝ f) (t : ℝ) (x v : E) :
    fderiv ℝ (fun y => f (t • y)) x v = t • fderiv ℝ f (t • x) v := by
  let D := t • ContinuousLinearMap.id ℝ E
  change fderiv ℝ (f ∘ D) x v = _
  rw [fderiv_comp x (hf _) D.differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  exact map_smul (fderiv ℝ f (t • x)) t v

set_option maxHeartbeats 800000 in
lemma scale_spin {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {F G : ι → E → ℝ} {t : ℝ} (ht : 0 < t)
    (he : ∀ i x, G i x = F i (t • x))
    (h : (∀ i, Integrable (G i)) ∧ 0 ≤ ∑ i, ∫ x, G i x) :
    (∀ i, Integrable (F i)) ∧ 0 ≤ ∑ i, ∫ x, F i x := by
  have e : G = (fun i x => F i (t • x)) := funext fun i => funext (he i)
  rw [e] at h
  refine ⟨fun i => (integrable_comp_smul_iff volume (F i) ht.ne').mp (h.1 i), ?_⟩
  have hp : 0 < |(t ^ Module.finrank ℝ E)⁻¹| := by positivity
  have h2 := h.2
  simp only [Measure.integral_comp_smul volume, smul_eq_mul, ← Finset.mul_sum] at h2
  exact nonneg_of_mul_nonneg_right h2 hp

set_option maxHeartbeats 1000000 in
lemma scaled_term {n : ℕ} {f : (Fin (n+1) → E3) → ℂ} (hf : ContDiff ℝ 1 f)
    {t b Z : ℝ} (ht : 0 < t) (hz : t*Z = 4) (hb : b = 17/100*t^2)
    (i : Fin (n+1)) (x : Fin (n+1) → E3) :
    let e {N : ℕ} (i : Fin N) (α : Fin 3) : (Fin N → E3) := Pi.single i (EuclideanSpace.single α 1);
    let kin {N : ℕ} (i : Fin N) (f : (Fin N → E3) → ℂ) (x : (Fin N → E3)) : ℝ := ∑ α, ‖fderiv ℝ f x (e i α)‖ ^ 2;
    let raw (f : (Fin (n+1) → E3) → ℂ) (i : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℝ := 1/2*((‖x i‖^2+17/100)*kin i f x) - 17/100*4*(1/‖x i‖*‖f x‖^2) + (11/25+(107/50/((n:ℝ)+1)))*‖f x‖^2 + 1/2*(∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x (e i a));
    let term (f : (Fin (n+1) → E3) → ℂ) (i : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℝ := 1/2*((‖x i‖^2+b)*kin i f x) - b*Z*(1/‖x i‖*‖f x‖^2) + (11/25+(107/50/((n:ℝ)+1)))*‖f x‖^2 + 1/2*(∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x (e i a));
    raw (fun y => f (t • y)) i x = term f i (t • x) := by
  intro e kin raw term
  have d := hf.differentiable one_ne_zero
  have d2 : Differentiable ℝ (fun y => ‖f y‖^2) := d.norm_sq ℂ
  have k : kin i (fun y => f (t • y)) x = t^2 * kin i f (t • x) := by
    unfold kin
    simp only [scale_deriv d, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]
  have a (α : Fin 3) :
      x i α * fderiv ℝ (fun y => ‖f (t • y)‖^2) x (e i α) =
      (t • x) i α * fderiv ℝ (fun y => ‖f y‖^2) (t • x) (e i α) := by
    rw [scale_deriv d2]
    change x i α * (t * _) = t * x i α * _
    ring
  have r : ‖(t • x) i‖ = t * ‖x i‖ := by
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have p : b*Z*(1/‖(t • x) i‖*‖f (t • x)‖^2) =
      17/100*4*(1/‖x i‖*‖f (t • x)‖^2) := by
    rw [r,hb]
    have ht1 : t*t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
    rw [one_div, mul_inv_rev]
    conv_rhs => rw [one_div, ← hz]
    linear_combination 17/100 * t * Z * ‖x i‖⁻¹ * ‖f (t • x)‖^2 * ht1
  unfold raw term
  rw [k,p,r]
  simp_rw [a]
  rw [hb]
  ring

set_option maxHeartbeats 800000 in
/-- Summing the dilation of the one-orbital inequality at nuclear charge four. -/
lemma by_spin_charge {n : ℕ} {u : (Fin (n+1) → Fin 2) → (Fin (n+1) → E3) → ℂ}
    (h : Admissible u) (s : Fin (n+1) → Fin 2) {b Z : ℝ} (hz : 0 < Z) (hb : b = 68/(25*Z^2)) :
    let e {N : ℕ} (i : Fin N) (α : Fin 3) : (Fin N → E3) := Pi.single i (EuclideanSpace.single α 1);
    let kin {N : ℕ} (i : Fin N) (f : (Fin N → E3) → ℂ) (x : (Fin N → E3)) : ℝ := ∑ α, ‖fderiv ℝ f x (e i α)‖ ^ 2;
    let term (f : (Fin (n+1) → E3) → ℂ) (i : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℝ := 1/2*((‖x i‖^2+b)*kin i f x) - b*Z*(1/‖x i‖*‖f x‖^2) + (11/25+(107/50/((n:ℝ)+1)))*‖f x‖^2 + 1/2*(∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x (e i a));
    (∀ i, Integrable (term (u s) i)) ∧ 0 ≤ ∑ i, ∫ x, term (u s) i x := by
  intro e kin term
  let raw (f : (Fin (n+1) → E3) → ℂ) (i : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℝ := 1/2*((‖x i‖^2+17/100)*kin i f x) - 17/100*4*(1/‖x i‖*‖f x‖^2) + (11/25+(107/50/((n:ℝ)+1)))*‖f x‖^2 + 1/2*(∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x (e i a))
  have ht : 0 < 4/Z := by positivity
  have htZ : 4/Z*Z = 4 := div_mul_cancel₀ _ hz.ne'
  have hb' : b = 17/100*(4/Z)^2 := by rw [hb]; ring
  exact scale_spin (G:=raw (fun x => u s ((4/Z) • x))) ht
    (scaled_term (h.1 s).1 ht htZ hb') (by_spin (scale_admissible h ht) s)

end Deletion
end

section
open BigOperators MeasureTheory
open OMA.S_ionization_energy_exceeds_electron_affinity

namespace Deletion

set_option maxHeartbeats 800000 in
lemma wq0_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ -462000*t^9 + 1543500*t^7 - 2016750*t^5 + 1333200*t^3 - 8736*t^2 - 556625*t + 168000 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 86016000*(1/2-t)^9 +
        631648000*t*(1/2-t)^8 +
        1955489792*t^2*(1/2-t)^7 +
        3312953344*t^3*(1/2-t)^6 +
        3346706432*t^4*(1/2-t)^5 +
        2071762720*t^5*(1/2-t)^4 +
        783854720*t^6*(1/2-t)^3 +
        175643632*t^7*(1/2-t)^2 +
        21573344*t^8*(1/2-t) +
        1170592*t^9 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma wq0_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 3/4) :
    0 ≤ -462000*t^9 + 1543500*t^7 - 2016750*t^5 + 1333200*t^3 - 8736*t^2 - 556625*t + 168000 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (3/4:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 599343104*(3/4-t)^9 +
        2568355840*(t-1/2)*(3/4-t)^8 +
        4755863552*(t-1/2)^2*(3/4-t)^7 +
        7877217280*(t-1/2)^3*(3/4-t)^6 +
        15590081024*(t-1/2)^4*(3/4-t)^5 +
        22606476544*(t-1/2)^5*(3/4-t)^4 +
        19132603520*(t-1/2)^6*(3/4-t)^3 +
        8995193152*(t-1/2)^7*(3/4-t)^2 +
        2184778400*(t-1/2)^8*(3/4-t) +
        214964784*(t-1/2)^9 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma wq0_2 {t : ℝ} (hlo : 3/4 ≤ t) (hhi : t ≤ 1) :
    0 ≤ -462000*t^9 + 1543500*t^7 - 2016750*t^5 + 1333200*t^3 - 8736*t^2 - 556625*t + 168000 := by
  have ha : 0 ≤ t-3/4 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 214964784*(1-t)^9 +
        1684587712*(t-3/4)*(1-t)^8 +
        4993667648*(t-3/4)^2*(1-t)^7 +
        6561254656*(t-3/4)^3*(1-t)^6 +
        3199740416*(t-3/4)^4*(1-t)^5 +
        958756864*(t-3/4)^5*(1-t)^4 +
        4035018752*(t-3/4)^6*(1-t)^3 +
        5243404288*(t-3/4)^7*(1-t)^2 +
        2159476736*(t-3/4)^8*(1-t) +
        154402816*(t-3/4)^9 := by positivity
    _ = _ := by ring

lemma wq0 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ -462000*t^9 + 1543500*t^7 - 2016750*t^5 + 1333200*t^3 - 8736*t^2 - 556625*t + 168000 := by
  rcases le_total t (1/2) with h0|h0
  · exact wq0_0 ht h0
  rcases le_total t (3/4) with h1|h1
  · exact wq0_1 h0 h1
  exact wq0_2 h1 ht'

set_option maxHeartbeats 800000 in
lemma wq1_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ -13860000*t^9 + 47372250*t^7 - 62964900*t^5 + 42031275*t^3 - 111552*t^2 - 17812000*t + 5376000 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 2752512000*(1/2-t)^9 +
        20212736000*t*(1/2-t)^8 +
        62597177344*t^2*(1/2-t)^7 +
        106124643008*t^3*(1/2-t)^6 +
        107303837824*t^4*(1/2-t)^5 +
        66468304640*t^5*(1/2-t)^4 +
        25128701440*t^6*(1/2-t)^3 +
        5609046824*t^7*(1/2-t)^2 +
        682915408*t^8*(1/2-t) +
        36553544*t^9 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma wq1_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 7/8) :
    0 ≤ -13860000*t^9 + 47372250*t^7 - 62964900*t^5 + 42031275*t^3 - 111552*t^2 - 17812000*t + 5376000 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (7/8:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 19683 by norm_num)
  calc
    0 ≤ 9582292238336*(7/8-t)^9 +
        16654470217728*(t-1/2)*(7/8-t)^8 +
        3802472251392*(t-1/2)^2*(7/8-t)^7 +
        153254301302784*(t-1/2)^3*(7/8-t)^6 +
        552394610171904*(t-1/2)^4*(7/8-t)^5 +
        714035041990656*(t-1/2)^5*(7/8-t)^4 +
        399498157721088*(t-1/2)^6*(7/8-t)^3 +
        87076065927552*(t-1/2)^7*(7/8-t)^2 +
        6454732888704*(t-1/2)^8*(7/8-t) +
        439579452704*(t-1/2)^9 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma wq1_2 {t : ℝ} (hlo : 7/8 ≤ t) (hhi : t ≤ 1) :
    0 ≤ -13860000*t^9 + 47372250*t^7 - 62964900*t^5 + 42031275*t^3 - 111552*t^2 - 17812000*t + 5376000 := by
  have ha : 0 ≤ t-7/8 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 439579452704*(1-t)^9 +
        3123375802880*(t-7/8)*(1-t)^8 +
        14858042027392*(t-7/8)^2*(1-t)^7 +
        55929277475840*(t-7/8)^3*(1-t)^6 +
        141098142736384*(t-7/8)^4*(1-t)^5 +
        222002559647744*(t-7/8)^5*(1-t)^4 +
        213316485775360*(t-7/8)^6*(1-t)^3 +
        120344167841792*(t-7/8)^7*(1-t)^2 +
        35857692098560*(t-7/8)^8*(1-t) +
        4170547462144*(t-7/8)^9 := by positivity
    _ = _ := by ring

lemma wq1 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ -13860000*t^9 + 47372250*t^7 - 62964900*t^5 + 42031275*t^3 - 111552*t^2 - 17812000*t + 5376000 := by
  rcases le_total t (1/2) with h0|h0
  · exact wq1_0 ht h0
  rcases le_total t (7/8) with h1|h1
  · exact wq1_1 h0 h1
  exact wq1_2 h1 ht'

set_option maxHeartbeats 800000 in
lemma wq2_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ -51942000*t^9 + 181633400*t^7 - 245609075*t^5 + 165600600*t^3 + 225792*t^2 - 71248000*t + 21504000 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 11010048000*(1/2-t)^9 +
        80850944000*t*(1/2-t)^8 +
        250474725376*t^2*(1/2-t)^7 +
        424939116032*t^3*(1/2-t)^6 +
        430052279296*t^4*(1/2-t)^5 +
        266560266960*t^5*(1/2-t)^4 +
        100694039360*t^6*(1/2-t)^3 +
        22387631296*t^7*(1/2-t)^2 +
        2701554432*t^8*(1/2-t) +
        142746176*t^9 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma wq2_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 3/4) :
    0 ≤ -51942000*t^9 + 181633400*t^7 - 245609075*t^5 + 165600600*t^3 + 225792*t^2 - 71248000*t + 21504000 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (3/4:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 73086042112*(3/4-t)^9 +
        295063633920*(t-1/2)*(3/4-t)^8 +
        486411001856*(t-1/2)^2*(3/4-t)^7 +
        793781002240*(t-1/2)^3*(3/4-t)^6 +
        1838305423872*(t-1/2)^4*(3/4-t)^5 +
        2940108376832*(t-1/2)^5*(3/4-t)^4 +
        2618731068160*(t-1/2)^6*(3/4-t)^3 +
        1271255440256*(t-1/2)^7*(3/4-t)^2 +
        314832800800*(t-1/2)^8*(3/4-t) +
        31105941552*(t-1/2)^9 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma wq2_2 {t : ℝ} (hlo : 3/4 ≤ t) (hhi : t ≤ 7/8) :
    0 ≤ -51942000*t^9 + 181633400*t^7 - 245609075*t^5 + 165600600*t^3 + 225792*t^2 - 71248000*t + 21504000 := by
  have ha : 0 ≤ t-3/4 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (7/8:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 15926242074624*(7/8-t)^9 +
        134407071002624*(t-3/4)*(7/8-t)^8 +
        485579940339712*(t-3/4)^2*(7/8-t)^7 +
        978434740195328*(t-3/4)^3*(7/8-t)^6 +
        1200328704910336*(t-3/4)^4*(7/8-t)^5 +
        917932079553024*(t-3/4)^5*(7/8-t)^4 +
        430375597935104*(t-3/4)^6*(7/8-t)^3 +
        117370044113152*(t-3/4)^7*(7/8-t)^2 +
        17164531356768*(t-3/4)^8*(7/8-t) +
        1231029810416*(t-3/4)^9 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma wq2_3 {t : ℝ} (hlo : 7/8 ≤ t) (hhi : t ≤ 1) :
    0 ≤ -51942000*t^9 + 181633400*t^7 - 245609075*t^5 + 165600600*t^3 + 225792*t^2 - 71248000*t + 21504000 := by
  have ha : 0 ≤ t-7/8 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 1231029810416*(1-t)^9 +
        4994005230720*(t-7/8)*(1-t)^8 +
        20005835104768*(t-7/8)^2*(1-t)^7 +
        117629540290560*(t-7/8)^3*(1-t)^6 +
        404554659803136*(t-7/8)^4*(1-t)^5 +
        759305642213376*(t-7/8)^5*(1-t)^4 +
        819393386250240*(t-7/8)^6*(1-t)^3 +
        507977261907968*(t-7/8)^7*(1-t)^2 +
        166829532119040*(t-7/8)^8*(1-t) +
        22107941502976*(t-7/8)^9 := by positivity
    _ = _ := by ring

lemma wq2 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ -51942000*t^9 + 181633400*t^7 - 245609075*t^5 + 165600600*t^3 + 225792*t^2 - 71248000*t + 21504000 := by
  rcases le_total t (1/2) with h0|h0
  · exact wq2_0 ht h0
  rcases le_total t (3/4) with h1|h1
  · exact wq2_1 h0 h1
  rcases le_total t (7/8) with h2|h2
  · exact wq2_2 h1 h2
  exact wq2_3 h2 ht'

set_option maxHeartbeats 800000 in
lemma wq3_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ -778140000*t^9 + 2783964875*t^7 - 3830278800*t^5 + 2609217600*t^3 + 14364672*t^2 - 1139968000*t + 344064000 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 176160768000*(1/2-t)^9 +
        1293615104000*t*(1/2-t)^8 +
        4008971862016*t^2*(1/2-t)^7 +
        6806074560512*t^3*(1/2-t)^6 +
        6894227316736*t^4*(1/2-t)^5 +
        4275948373760*t^5*(1/2-t)^4 +
        1613937679360*t^6*(1/2-t)^3 +
        357387253036*t^7*(1/2-t)^2 +
        42736628312*t^8*(1/2-t) +
        2230823116*t^9 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma wq3_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 3/4) :
    0 ≤ -778140000*t^9 + 2783964875*t^7 - 3830278800*t^5 + 2609217600*t^3 + 14364672*t^2 - 1139968000*t + 344064000 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (3/4:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 1142181435392*(3/4-t)^9 +
        4478872529920*(t-1/2)*(3/4-t)^8 +
        6975342480896*(t-1/2)^2*(3/4-t)^7 +
        11588552119040*(t-1/2)^3*(3/4-t)^6 +
        29480309863552*(t-1/2)^4*(3/4-t)^5 +
        49296405307712*(t-1/2)^5*(3/4-t)^4 +
        44990897299360*(t-1/2)^6*(3/4-t)^3 +
        22293861114896*(t-1/2)^7*(3/4-t)^2 +
        5640358393600*(t-1/2)^8*(3/4-t) +
        570620261232*(t-1/2)^9 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma wq3_2 {t : ℝ} (hlo : 3/4 ≤ t) (hhi : t ≤ 7/8) :
    0 ≤ -778140000*t^9 + 2783964875*t^7 - 3830278800*t^5 + 2609217600*t^3 + 14364672*t^2 - 1139968000*t + 344064000 := by
  have ha : 0 ≤ t-3/4 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (7/8:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 292157573750784*(7/8-t)^9 +
        2500195496873984*(t-3/4)*(7/8-t)^8 +
        9191196711380992*(t-3/4)^2*(7/8-t)^7 +
        18942503897627648*(t-3/4)^3*(7/8-t)^6 +
        23952911988645376*(t-3/4)^4*(7/8-t)^5 +
        19108999273673984*(t-3/4)^5*(7/8-t)^4 +
        9528146617761664*(t-3/4)^6*(7/8-t)^3 +
        2848505019149632*(t-3/4)^7*(7/8-t)^2 +
        472757534257088*(t-3/4)^8*(7/8-t) +
        36965960330656*(t-3/4)^9 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma wq3_3 {t : ℝ} (hlo : 7/8 ≤ t) (hhi : t ≤ 1) :
    0 ≤ -778140000*t^9 + 2783964875*t^7 - 3830278800*t^5 + 2609217600*t^3 + 14364672*t^2 - 1139968000*t + 344064000 := by
  have ha : 0 ≤ t-7/8 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 36965960330656*(1-t)^9 +
        192629751694720*(t-7/8)*(1-t)^8 +
        607482758650688*(t-7/8)^2*(1-t)^7 +
        2243205155740160*(t-7/8)^3*(1-t)^6 +
        6773662148530176*(t-7/8)^4*(1-t)^5 +
        12588002729558016*(t-7/8)^5*(1-t)^4 +
        13886032166256640*(t-7/8)^6*(1-t)^3 +
        8911709261529088*(t-7/8)^7*(1-t)^2 +
        3064169171517440*(t-7/8)^8*(1-t) +
        432764528623616*(t-7/8)^9 := by positivity
    _ = _ := by ring

lemma wq3 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ -778140000*t^9 + 2783964875*t^7 - 3830278800*t^5 + 2609217600*t^3 + 14364672*t^2 - 1139968000*t + 344064000 := by
  rcases le_total t (1/2) with h0|h0
  · exact wq3_0 ht h0
  rcases le_total t (3/4) with h1|h1
  · exact wq3_1 h0 h1
  rcases le_total t (7/8) with h2|h2
  · exact wq3_2 h1 h2
  exact wq3_3 h2 ht'

set_option maxHeartbeats 800000 in
lemma wq4_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ -182028825*t^9 + 666315275*t^7 - 932838600*t^5 + 642206400*t^3 + 6279168*t^2 - 284992000*t + 86016000 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 44040192000*(1/2-t)^9 +
        323403776000*t*(1/2-t)^8 +
        1002587029504*t^2*(1/2-t)^7 +
        1703280816128*t^3*(1/2-t)^6 +
        1726904541184*t^4*(1/2-t)^5 +
        1071730951040*t^5*(1/2-t)^4 +
        404184010240*t^6*(1/2-t)^3 +
        89133559084*t^7*(1/2-t)^2 +
        10560355928*t^8*(1/2-t) +
        544997779*t^9 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma wq4_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 3/4) :
    0 ≤ -182028825*t^9 + 666315275*t^7 - 932838600*t^5 + 642206400*t^3 + 6279168*t^2 - 284992000*t + 86016000 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (3/4:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 279038862848*(3/4-t)^9 +
        1063573530880*(t-1/2)*(3/4-t)^8 +
        1569830042624*(t-1/2)^2*(3/4-t)^7 +
        2717823964160*(t-1/2)^3*(3/4-t)^6 +
        7604819293888*(t-1/2)^4*(3/4-t)^5 +
        13199288992928*(t-1/2)^5*(3/4-t)^4 +
        12309175325440*(t-1/2)^6*(3/4-t)^3 +
        6228845481824*(t-1/2)^7*(3/4-t)^2 +
        1615319938750*(t-1/2)^8*(3/4-t) +
        168469464933*(t-1/2)^9 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma wq4_2 {t : ℝ} (hlo : 3/4 ≤ t) (hhi : t ≤ 7/8) :
    0 ≤ -182028825*t^9 + 666315275*t^7 - 932838600*t^5 + 642206400*t^3 + 6279168*t^2 - 284992000*t + 86016000 := by
  have ha : 0 ≤ t-3/4 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (7/8:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 86256366045696*(7/8-t)^9 +
        750939037296896*(t-3/4)*(7/8-t)^8 +
        2821795019534848*(t-3/4)^2*(7/8-t)^7 +
        5985580908538112*(t-3/4)^3*(7/8-t)^6 +
        7869489309310144*(t-3/4)^4*(7/8-t)^5 +
        6627821625526496*(t-3/4)^5*(7/8-t)^4 +
        3570725561293216*(t-3/4)^6*(7/8-t)^3 +
        1192864674134608*(t-3/4)^7*(7/8-t)^2 +
        229508108836922*(t-3/4)^8*(7/8-t) +
        20567937495889*(t-3/4)^9 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma wq4_3 {t : ℝ} (hlo : 7/8 ≤ t) (hhi : t ≤ 1) :
    0 ≤ -182028825*t^9 + 666315275*t^7 - 932838600*t^5 + 642206400*t^3 + 6279168*t^2 - 284992000*t + 86016000 := by
  have ha : 0 ≤ t-7/8 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 20567937495889*(1-t)^9 +
        140714766089080*(t-7/8)*(1-t)^8 +
        482517932151872*(t-7/8)^2*(1-t)^7 +
        1246125684093440*(t-7/8)^3*(1-t)^6 +
        2625076750086144*(t-7/8)^4*(1-t)^5 +
        4048144112123904*(t-7/8)^5*(1-t)^4 +
        4125360105717760*(t-7/8)^6*(1-t)^3 +
        2579128303747072*(t-7/8)^7*(1-t)^2 +
        889092791336960*(t-7/8)^8*(1-t) +
        128502468706304*(t-7/8)^9 := by positivity
    _ = _ := by ring

lemma wq4 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ -182028825*t^9 + 666315275*t^7 - 932838600*t^5 + 642206400*t^3 + 6279168*t^2 - 284992000*t + 86016000 := by
  rcases le_total t (1/2) with h0|h0
  · exact wq4_0 ht h0
  rcases le_total t (3/4) with h1|h1
  · exact wq4_1 h0 h1
  rcases le_total t (7/8) with h2|h2
  · exact wq4_2 h1 h2
  exact wq4_3 h2 ht'

set_option maxHeartbeats 800000 in
lemma wq5_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ -377942400*t^9 + 1834334675*t^7 - 3038883600*t^5 + 2286081600*t^3 + 100380672*t^2 - 1139968000*t + 344064000 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 176160768000*(1/2-t)^9 +
        1293615104000*t*(1/2-t)^8 +
        4019981910016*t^2*(1/2-t)^7 +
        6862464192512*t^3*(1/2-t)^6 +
        7001354100736*t^4*(1/2-t)^5 +
        4363751816960*t^5*(1/2-t)^4 +
        1636324572160*t^6*(1/2-t)^3 +
        350563119436*t^7*(1/2-t)^2 +
        38774991512*t^8*(1/2-t) +
        1824167116*t^9 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma wq5_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 3/4) :
    0 ≤ -377942400*t^9 + 1834334675*t^7 - 3038883600*t^5 + 2286081600*t^3 + 100380672*t^2 - 1139968000*t + 344064000 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (3/4:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 933973563392*(3/4-t)^9 +
        2682245278720*(t-1/2)*(3/4-t)^8 +
        1407163997696*(t-1/2)^2*(3/4-t)^7 +
        5850502019840*(t-1/2)^3*(3/4-t)^6 +
        36992048359552*(t-1/2)^4*(3/4-t)^5 +
        77302410619712*(t-1/2)^5*(3/4-t)^4 +
        78957329318560*(t-1/2)^6*(3/4-t)^3 +
        43266027614096*(t-1/2)^7*(3/4-t)^2 +
        12207729284800*(t-1/2)^8*(3/4-t) +
        1396681049232*(t-1/2)^9 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma wq5_2 {t : ℝ} (hlo : 3/4 ≤ t) (hhi : t ≤ 1) :
    0 ≤ -377942400*t^9 + 1834334675*t^7 - 3038883600*t^5 + 2286081600*t^3 + 100380672*t^2 - 1139968000*t + 344064000 := by
  have ha : 0 ≤ t-3/4 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 1396681049232*(1-t)^9 +
        12932529601376*(t-3/4)*(1-t)^8 +
        49064430146704*(t-3/4)^2*(1-t)^7 +
        98071042465088*(t-3/4)^3*(1-t)^6 +
        110807054042368*(t-3/4)^4*(1-t)^5 +
        71841222198272*(t-3/4)^5*(1-t)^4 +
        30119755165696*(t-3/4)^6*(1-t)^3 +
        14746453786624*(t-3/4)^7*(1-t)^2 +
        8318407344128*(t-3/4)^8*(1-t) +
        2114701754368*(t-3/4)^9 := by positivity
    _ = _ := by ring

lemma wq5 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ -377942400*t^9 + 1834334675*t^7 - 3038883600*t^5 + 2286081600*t^3 + 100380672*t^2 - 1139968000*t + 344064000 := by
  rcases le_total t (1/2) with h0|h0
  · exact wq5_0 ht h0
  rcases le_total t (3/4) with h1|h1
  · exact wq5_1 h0 h1
  exact wq5_2 h1 ht'

set_option maxHeartbeats 800000 in
lemma wq6_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ -10639200*t^9 + 73326875*t^7 - 148310675*t^5 + 125208600*t^3 + 10977792*t^2 - 71248000*t + 21504000 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 11010048000*(1/2-t)^9 +
        80850944000*t*(1/2-t)^8 +
        251850981376*t^2*(1/2-t)^7 +
        431987820032*t^3*(1/2-t)^6 +
        443443127296*t^4*(1/2-t)^5 +
        277509681360*t^5*(1/2-t)^4 +
        103388336960*t^6*(1/2-t)^3 +
        21420107596*t^7*(1/2-t)^2 +
        2185463832*t^8*(1/2-t) +
        98765276*t^9 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma wq6_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 3/4) :
    0 ≤ -10639200*t^9 + 73326875*t^7 - 148310675*t^5 + 125208600*t^3 + 10977792*t^2 - 71248000*t + 21504000 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (3/4:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 50567821312*(3/4-t)^9 +
        123186846720*(t-1/2)*(3/4-t)^8 +
        124022406656*(t-1/2)^2*(3/4-t)^7 +
        1260587703040*(t-1/2)^3*(3/4-t)^6 +
        5391905427072*(t-1/2)^4*(3/4-t)^5 +
        10179097197632*(t-1/2)^5*(3/4-t)^4 +
        10328346451360*(t-1/2)^6*(3/4-t)^3 +
        5896016477456*(t-1/2)^7*(3/4-t)^2 +
        1789417504000*(t-1/2)^8*(3/4-t) +
        225360746352*(t-1/2)^9 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma wq6_2 {t : ℝ} (hlo : 3/4 ≤ t) (hhi : t ≤ 1) :
    0 ≤ -10639200*t^9 + 73326875*t^7 - 148310675*t^5 + 125208600*t^3 + 10977792*t^2 - 71248000*t + 21504000 := by
  have ha : 0 ≤ t-3/4 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 225360746352*(1-t)^9 +
        2267075930336*(t-3/4)*(1-t)^8 +
        9717283888144*(t-3/4)^2*(1-t)^7 +
        23243545333568*(t-3/4)^3*(1-t)^6 +
        34172546741248*(t-3/4)^4*(1-t)^5 +
        32089817966592*(t-3/4)^5*(1-t)^4 +
        19426232569856*(t-3/4)^6*(1-t)^3 +
        7507625918464*(t-3/4)^7*(1-t)^2 +
        1781450539008*(t-3/4)^8*(1-t) +
        214798696448*(t-3/4)^9 := by positivity
    _ = _ := by ring

lemma wq6 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ -10639200*t^9 + 73326875*t^7 - 148310675*t^5 + 125208600*t^3 + 10977792*t^2 - 71248000*t + 21504000 := by
  rcases le_total t (1/2) with h0|h0
  · exact wq6_0 ht h0
  rcases le_total t (3/4) with h1|h1
  · exact wq6_1 h0 h1
  exact wq6_2 h1 ht'

set_option maxHeartbeats 800000 in
lemma wq7_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ -950400*t^9 + 10364275*t^7 - 27087750*t^5 + 26884275*t^3 + 3920448*t^2 - 17812000*t + 5376000 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 2752512000*(1/2-t)^9 +
        20212736000*t*(1/2-t)^8 +
        63113273344*t^2*(1/2-t)^7 +
        108767907008*t^3*(1/2-t)^6 +
        112325405824*t^4*(1/2-t)^5 +
        70564579040*t^5*(1/2-t)^4 +
        26100039040*t^6*(1/2-t)^3 +
        5202117324*t^7*(1/2-t)^2 +
        479213208*t^8*(1/2-t) +
        22153644*t^9 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma wq7_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 3/4) :
    0 ≤ -950400*t^9 + 10364275*t^7 - 27087750*t^5 + 26884275*t^3 + 3920448*t^2 - 17812000*t + 5376000 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (3/4:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 11342665728*(3/4-t)^9 +
        30447406080*(t-1/2)*(3/4-t)^8 +
        112483966464*(t-1/2)^2*(3/4-t)^7 +
        808138300160*(t-1/2)^3*(3/4-t)^6 +
        2735800663168*(t-1/2)^4*(3/4-t)^5 +
        4796804211008*(t-1/2)^5*(3/4-t)^4 +
        4808991137440*(t-1/2)^6*(3/4-t)^3 +
        2800081138064*(t-1/2)^7*(3/4-t)^2 +
        884322577600*(t-1/2)^8*(3/4-t) +
        117469004688*(t-1/2)^9 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma wq7_2 {t : ℝ} (hlo : 3/4 ≤ t) (hhi : t ≤ 1) :
    0 ≤ -950400*t^9 + 10364275*t^7 - 27087750*t^5 + 26884275*t^3 + 3920448*t^2 - 17812000*t + 5376000 := by
  have ha : 0 ≤ t-3/4 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 117469004688*(1-t)^9 +
        1230119506784*(t-3/4)*(1-t)^8 +
        5566456571536*(t-3/4)^2*(1-t)^7 +
        14287187254592*(t-3/4)^3*(1-t)^6 +
        22936724845312*(t-3/4)^4*(1-t)^5 +
        23909231848448*(t-3/4)^5*(1-t)^4 +
        16208066904064*(t-3/4)^6*(1-t)^3 +
        6909233135616*(t-3/4)^7*(1-t)^2 +
        1689205604352*(t-3/4)^8*(1-t) +
        182150234112*(t-3/4)^9 := by positivity
    _ = _ := by ring

lemma wq7 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ -950400*t^9 + 10364275*t^7 - 27087750*t^5 + 26884275*t^3 + 3920448*t^2 - 17812000*t + 5376000 := by
  rcases le_total t (1/2) with h0|h0
  · exact wq7_0 ht h0
  rcases le_total t (3/4) with h1|h1
  · exact wq7_1 h0 h1
  exact wq7_2 h1 ht'

set_option maxHeartbeats 800000 in
lemma wq8_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ -6600*t^9 + 139625*t^7 - 547275*t^5 + 702075*t^3 + 159264*t^2 - 556625*t + 168000 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 86016000*(1/2-t)^9 +
        631648000*t*(1/2-t)^8 +
        1976993792*t^2*(1/2-t)^7 +
        3423089344*t^3*(1/2-t)^6 +
        3555938432*t^4*(1/2-t)^5 +
        2242034320*t^5*(1/2-t)^4 +
        822701120*t^6*(1/2-t)^3 +
        156801732*t^7*(1/2-t)^2 +
        12564744*t^8*(1/2-t) +
        634092*t^9 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma wq8_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 3/4) :
    0 ≤ -6600*t^9 + 139625*t^7 - 547275*t^5 + 702075*t^3 + 159264*t^2 - 556625*t + 168000 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (3/4:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 324655104*(3/4-t)^9 +
        1166269440*(t-1/2)*(3/4-t)^8 +
        7768791552*(t-1/2)^2*(3/4-t)^7 +
        47484186880*(t-1/2)^3*(3/4-t)^6 +
        145362929024*(t-1/2)^4*(3/4-t)^5 +
        245761476544*(t-1/2)^5*(3/4-t)^4 +
        245259549920*(t-1/2)^6*(3/4-t)^3 +
        144754223152*(t-1/2)^7*(3/4-t)^2 +
        46892778800*(t-1/2)^8*(3/4-t) +
        6442541784*(t-1/2)^9 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma wq8_2 {t : ℝ} (hlo : 3/4 ≤ t) (hhi : t ≤ 1) :
    0 ≤ -6600*t^9 + 139625*t^7 - 547275*t^5 + 702075*t^3 + 159264*t^2 - 556625*t + 168000 := by
  have ha : 0 ≤ t-3/4 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 6442541784*(1-t)^9 +
        69072973312*(t-3/4)*(1-t)^8 +
        322195779248*(t-3/4)^2*(1-t)^7 +
        858696427456*(t-3/4)^3*(1-t)^6 +
        1442200956416*(t-3/4)^4*(1-t)^5 +
        1584277540864*(t-3/4)^5*(1-t)^4 +
        1139121815552*(t-3/4)^6*(1-t)^3 +
        517263065088*(t-3/4)^7*(1-t)^2 +
        134674907136*(t-3/4)^8*(1-t) +
        15325986816*(t-3/4)^9 := by positivity
    _ = _ := by ring

lemma wq8 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ -6600*t^9 + 139625*t^7 - 547275*t^5 + 702075*t^3 + 159264*t^2 - 556625*t + 168000 := by
  rcases le_total t (1/2) with h0|h0
  · exact wq8_0 ht h0
  rcases le_total t (3/4) with h1|h1
  · exact wq8_1 h0 h1
  exact wq8_2 h1 ht'

set_option maxHeartbeats 2500000 in
lemma angleA {t u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1/8) :
    0 ≤ -11*t^9*u^4/560 + 11*t^9*u^3/28 - 99*t^9*u^2/56 + 11*t^9*u/4 - 11*t^9/8 - 2173*t^7*u^3/13440 + 1117*t^7*u^2/560 - 2693*t^7*u/448 + 147*t^7/32 - 271*t^5*u^2/896 + 5237*t^5*u/1120 - 2689*t^5/448 - 1683*t^3*u/896 + 1111*t^3/280 + t^2*u/2 - 13*t^2/500 - 4453*t/2688 + 1/2 := by
  have h0 := wq0 ht ht'
  have h1 := wq1 ht ht'
  have h2 := wq2 ht ht'
  have h3 := wq3 ht ht'
  have h4 := wq4 ht ht'
  have hhi : 0 ≤ (1/8-u) := sub_nonneg.mpr hu'
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1/4096 by norm_num)
  calc
    0 ≤ (1/336000)*(-462000*t^9 + 1543500*t^7 - 2016750*t^5 + 1333200*t^3 - 8736*t^2 - 556625*t + 168000)*(1/8-u)^4 +
        (1/2688000)*(-13860000*t^9 + 47372250*t^7 - 62964900*t^5 + 42031275*t^3 - 111552*t^2 - 17812000*t + 5376000)*u*(1/8-u)^3 +
        (1/7168000)*(-51942000*t^9 + 181633400*t^7 - 245609075*t^5 + 165600600*t^3 + 225792*t^2 - 71248000*t + 21504000)*u^2*(1/8-u)^2 +
        (1/172032000)*(-778140000*t^9 + 2783964875*t^7 - 3830278800*t^5 + 2609217600*t^3 + 14364672*t^2 - 1139968000*t + 344064000)*u^3*(1/8-u) +
        (1/172032000)*(-182028825*t^9 + 666315275*t^7 - 932838600*t^5 + 642206400*t^3 + 6279168*t^2 - 284992000*t + 86016000)*u^4 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
lemma angleB {t u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 1/8 ≤ u) (hu' : u ≤ 1) :
    0 ≤ -11*t^9*u^4/560 + 11*t^9*u^3/28 - 99*t^9*u^2/56 + 11*t^9*u/4 - 11*t^9/8 - 2173*t^7*u^3/13440 + 1117*t^7*u^2/560 - 2693*t^7*u/448 + 147*t^7/32 - 271*t^5*u^2/896 + 5237*t^5*u/1120 - 2689*t^5/448 - 1683*t^3*u/896 + 1111*t^3/280 + t^2*u/2 - 13*t^2/500 - 4453*t/2688 + 1/2 := by
  have h0 := wq4 ht ht'
  have h1 := wq5 ht ht'
  have h2 := wq6 ht ht'
  have h3 := wq7 ht ht'
  have h4 := wq8 ht ht'
  have hhi : 0 ≤ (1-u) := sub_nonneg.mpr hu'
  have hlo : 0 ≤ (u-1/8) := sub_nonneg.mpr hu
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 2401/4096 by norm_num)
  calc
    0 ≤ (1/172032000)*(-182028825*t^9 + 666315275*t^7 - 932838600*t^5 + 642206400*t^3 + 6279168*t^2 - 284992000*t + 86016000)*(1-u)^4 +
        (1/172032000)*(-377942400*t^9 + 1834334675*t^7 - 3038883600*t^5 + 2286081600*t^3 + 100380672*t^2 - 1139968000*t + 344064000)*(u-1/8)*(1-u)^3 +
        (1/7168000)*(-10639200*t^9 + 73326875*t^7 - 148310675*t^5 + 125208600*t^3 + 10977792*t^2 - 71248000*t + 21504000)*(u-1/8)^2*(1-u)^2 +
        (1/2688000)*(-950400*t^9 + 10364275*t^7 - 27087750*t^5 + 26884275*t^3 + 3920448*t^2 - 17812000*t + 5376000)*(u-1/8)^3*(1-u) +
        (1/336000)*(-6600*t^9 + 139625*t^7 - 547275*t^5 + 702075*t^3 + 159264*t^2 - 556625*t + 168000)*(u-1/8)^4 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
lemma angle_panel {t u p z : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hp : p = (1-u*t^2)/4) (hz : z = (1-2*p-t^2)/2) :
    t * (4/5 + 13/500*t +
      (8*(p*z) + 47/2*(p*(z^2-p^2/3)) + 59/4*(z^3-3/5*z*p^2) +
        22*(z^4-6/7*z^2*p^2+3/35*p^4))) ≤ 1-2*p := by
  have h : 0 ≤ -11*t^9*u^4/560 + 11*t^9*u^3/28 - 99*t^9*u^2/56 + 11*t^9*u/4 - 11*t^9/8 - 2173*t^7*u^3/13440 + 1117*t^7*u^2/560 - 2693*t^7*u/448 + 147*t^7/32 - 271*t^5*u^2/896 + 5237*t^5*u/1120 - 2689*t^5/448 - 1683*t^3*u/896 + 1111*t^3/280 + t^2*u/2 - 13*t^2/500 - 4453*t/2688 + 1/2 := by
    rcases le_total u (1/8) with h|h
    · exact angleA ht ht' hu h
    · exact angleB ht ht' h hu'
  subst z p
  linarith only [h]

end Deletion
end

section
open BigOperators MeasureTheory
open OMA.S_ionization_energy_exceeds_electron_affinity

section
variable {n : ℕ}

set_option maxHeartbeats 800000 in
lemma omit_coulomb_diff (z : ℝ) (x : Fin (n+1) → E3) (i : Fin (n+1)) :
    coulomb (fun _ : Fin 1 => z) (fun _ => 0) x -
      coulomb (fun _ : Fin 1 => z) (fun _ => 0) (x ∘ i.succAbove) =
    -(z/‖x i‖) + ∑ j, 1/dist (x i) (x j) := by
  let w (i j : Fin (n+1)) := if i < j then 1 / dist (x i) (x j) else 0
  have hw (i) : w i i = 0 := if_neg (lt_irrefl i)
  have align (j k : Fin n) :
      (if j < k then 1 / dist (x (i.succAbove j)) (x (i.succAbove k)) else 0) =
        w (i.succAbove j) (i.succAbove k) := by
    simp only [w, Fin.succAbove_lt_succAbove_iff]
  have ds (j) : 1/dist (x i) (x j) = w i j + w j i := by
    unfold w
    rcases lt_trichotomy i j with h|h|h
    · rw [if_pos h, if_neg (not_lt.mpr h.le), add_zero]
    · subst j; simp
    · rw [if_neg (not_lt.mpr h.le), if_pos h, zero_add, dist_comm]
  simp only [coulomb, Fin.sum_univ_one, Function.comp_apply, dist_zero_right, align]
  rw [omit_one (fun j => -(z / ‖x j‖)) i, omit_pair w hw,
      Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => ds j), Finset.sum_add_distrib]
  unfold w
  ring

set_option maxHeartbeats 800000 in
lemma collision_free {N : ℕ} : ∀ᵐ x : Fin N → E3, (∀ i, 0 < ‖x i‖) ∧ Function.Injective x := by
  have one (i : Fin N) : ∀ᵐ x : Fin N → E3, 0 < ‖x i‖ := by
    have a := kernel_null (E:=Fin N → E3) (ContinuousLinearMap.proj i)
      (fun t => Pi.single i (EuclideanSpace.single t (1:ℝ))) (radial_i i)
    simpa only [ContinuousLinearMap.proj_apply] using a
  have two (i j : Fin N) : ∀ᵐ x : Fin N → E3, x i = x j → i = j := by
    by_cases e : i = j
    · exact Filter.Eventually.of_forall fun _ _ => e
    let A := (ContinuousLinearMap.proj i : (Fin N → E3) →L[ℝ] E3)
    let B := (ContinuousLinearMap.proj j : (Fin N → E3) →L[ℝ] E3)
    let v : Fin 3 → (Fin N → E3) := fun a => Pi.single i (EuclideanSpace.single a 1)
    have d (a) : (A-B) (v a) = EuclideanSpace.single a 1 := by
      dsimp only [A, B, v]
      rw [sub_apply, radial_i, radial_j (Ne.symm e), sub_zero]
    filter_upwards [kernel_null (A-B) v d] with x hx eq
    simp only [A,B,sub_apply,ContinuousLinearMap.proj_apply,
      eq, sub_self, norm_zero, lt_self_iff_false] at hx
  filter_upwards [ae_all_iff.mpr one, ae_all_iff.mpr fun i => ae_all_iff.mpr (two i)] with x hx hy
  exact ⟨hx,fun {i j} => hy i j⟩

end

section
variable {N : ℕ}

lemma radial_total_smooth (b : ℝ) :
    ContDiff ℝ 1 (fun x : Fin N → E3 => ∑ i, (‖x i‖^2+b)) := by
  apply ContDiff.sum
  intro i _
  let A : (Fin N → E3) →L[ℝ] E3 := ContinuousLinearMap.proj i
  exact (A.contDiff.norm_sq ℝ).add contDiff_const

lemma radial_total_pos [Nonempty (Fin N)] {b : ℝ} (hb : 0 < b) (x : Fin N → E3) :
    0 < ∑ i, (‖x i‖^2+b) :=
  Finset.sum_pos (fun _ _ => by positivity) Finset.univ_nonempty

set_option maxHeartbeats 800000 in
lemma radial_total_deriv (b : ℝ) (x : Fin N → E3) (i : Fin N) (a : Fin 3) :
    fderiv ℝ (fun y : Fin N → E3 => ∑ j, (‖y j‖^2+b)) x
      (Pi.single i (EuclideanSpace.single a (1:ℝ))) = 2*x i a := by
  let v : Fin N → E3 := Pi.single i (EuclideanSpace.single a (1:ℝ))
  let A (j : Fin N) : (Fin N → E3) →L[ℝ] E3 := ContinuousLinearMap.proj j
  have hd (j : Fin N) := (((A j).hasFDerivAt (x:=x)).norm_sq).add_const b
  have he (j : Fin N) :
      fderiv ℝ (fun y : Fin N → E3 => ‖A j y‖^2+b) x v =
      if j = i then 2*x i a else 0 := by
    rw [(hd j).fderiv, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    dsimp only [A,v]
    split
    next h =>
      subst j
      rw [radial_i, EuclideanSpace.inner_single_right]
      simp [two_smul,two_mul]
    next h =>
      rw [radial_j h,inner_zero_right,smul_zero]
  change fderiv ℝ (fun y => ∑ j, (‖A j y‖^2+b)) x v = _
  rw [fderiv_fun_sum (fun j _ => (hd j).differentiableAt), sum_apply]
  simp only [he, Finset.sum_ite_eq', Finset.mem_univ, if_true]

set_option maxHeartbeats 800000 in
lemma root_deriv [Nonempty (Fin N)] {b : ℝ} (hb : 0 < b) (x : Fin N → E3)
    (i : Fin N) (a : Fin 3) :
    fderiv ℝ (fun y : Fin N → E3 => √(∑ j, (‖y j‖^2+b))) x
      (Pi.single i (EuclideanSpace.single a (1:ℝ))) =
       x i a / √(∑ j, (‖x j‖^2+b)) := by
  have h := ((radial_total_smooth b).differentiable one_ne_zero x).hasFDerivAt.sqrt
    (radial_total_pos hb x).ne'
  rw [h.fderiv, smul_apply, radial_total_deriv b, smul_eq_mul]
  ring

end

section
set_option maxHeartbeats 800000 in
lemma mass_cross_lower {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ} (hf : ContDiff ℝ 1 f) (x v : E) (z : ℝ) :
    -(z * fderiv ℝ (fun y => ‖f y‖^2) x v) - z^2 * ‖f x‖^2 ≤ ‖fderiv ℝ f x v‖^2 := by
  have d := (hf.differentiable one_ne_zero x).hasFDerivAt.norm_sq.fderiv
  have h := sq_nonneg ‖z • f x + fderiv ℝ f x v‖
  rw [norm_add_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  rw [d, smul_apply, ContinuousLinearMap.comp_apply, two_smul]
  change -(z * (inner ℝ (f x) (fderiv ℝ f x v) + inner ℝ (f x) (fderiv ℝ f x v))) - _ ≤ _
  linarith only [h]

variable {N : ℕ} {f : (Fin N → E3) → ℂ}

set_option maxHeartbeats 800000 in
lemma grad_norm_cross (hf : ContDiff ℝ 1 f) (x v : Fin N → E3) (l : ℝ)
    {s S : ℝ} (hs : 0 < s) (he : s^2=S) :
    ‖s • fderiv ℝ f x v + (l/s) • f x‖^2 =
      S * ‖fderiv ℝ f x v‖^2 + l * fderiv ℝ (fun y => ‖f y‖^2) x v +
        l^2/S * ‖f x‖^2 := by
  have e := (hf.differentiable one_ne_zero x).hasFDerivAt.norm_sq.fderiv
  subst S
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      e, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, two_smul, real_inner_comm]
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma rooted_diff [Nonempty (Fin N)] {b : ℝ} (hb : 0 < b)
    (hf : ContDiff ℝ 1 f) (x : Fin N → E3) (i : Fin N) (a : Fin 3) :
    let w := fun y : Fin N → E3 => √(∑ j, (‖y j‖^2+b))
    let v : Fin N → E3 := Pi.single i (EuclideanSpace.single a (1:ℝ))
    fderiv ℝ (fun y => w y • f y) x v =
      w x • fderiv ℝ f x v + (x i a / w x) • f x := by
  intro w v
  have hd : ContDiff ℝ 1 w :=
    (radial_total_smooth b).sqrt (fun y => (radial_total_pos hb y).ne')
  have h := (hd.differentiable one_ne_zero x).hasFDerivAt.smul
    (hf.differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ (w • f) x v = _
  rw [h.fderiv, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  have aux : fderiv ℝ w x v = x i a/w x := root_deriv hb x i a
  rw [aux]

end

section
variable {N : ℕ} [Nonempty (Fin N)] {f : (Fin N → E3) → ℂ}

set_option maxHeartbeats 800000 in
lemma kinetic_component {b S : ℝ} (hb : 0 < b) (hf : ContDiff ℝ 1 f)
    (x : Fin N → E3) (hS : S = (∑ i, (‖x i‖^2+b))) (i : Fin N) (a : Fin 3) :
    S*‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2 + x i a*fderiv ℝ (fun y => ‖f y‖^2) x (Pi.single i (EuclideanSpace.single a (1:ℝ))) +
      (x i a)^2/S*‖f x‖^2 ≤
    ‖fderiv ℝ (fun y : Fin N → E3 => √(∑ j, (‖y j‖^2+b)) • f y) x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2 := by
  subst S
  have hr := radial_total_pos hb x
  have h := rooted_diff hb hf x i a
  dsimp only at h
  rw [h, grad_norm_cross hf x _ _ (Real.sqrt_pos.mpr hr) (Real.sq_sqrt hr.le)]

set_option maxHeartbeats 800000 in
lemma kinetic_single {b S : ℝ} (hb : 0 < b) (hf : ContDiff ℝ 1 f)
    (x : Fin N → E3) (hS : S = (∑ i, (‖x i‖^2+b))) (i : Fin N) :
    S*(∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2) + (∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x (Pi.single i (EuclideanSpace.single a (1:ℝ)))) + (‖x i‖^2/S)*‖f x‖^2 ≤
    ∑ a : Fin 3, ‖fderiv ℝ (fun y : Fin N → E3 => √(∑ j, (‖y j‖^2+b)) • f y) x (Pi.single i (EuclideanSpace.single a (1:ℝ)))‖^2 := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => kinetic_component hb hf x hS i a)
  have e : ∑ a, (x i a)^2 = ‖x i‖^2 := by
    simp only [EuclideanSpace.norm_sq_eq (x i),Real.norm_eq_abs,sq_abs]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.sum_div, e] at h
  simpa only [Finset.sum_add_distrib] using h

end

section
variable {n : ℕ} {f : (Fin (n+1) → E3) → ℂ}

set_option maxHeartbeats 800000 in
lemma integrable_tsmul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] {F w : E → ℝ} {g : E → ℂ}
    (hg : HasCompactSupport g) (hi : Integrable F) (hw : Continuous w)
    (hz : ∀ x, x ∉ tsupport g → F x = 0) : Integrable (fun x => w x * F x) := by
  have hk : IsCompact (tsupport g) := hg
  obtain ⟨c,hc⟩ := hk.exists_bound_of_continuousOn hw.continuousOn
  apply (hi.norm.const_mul c).mono' (hw.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro x
  rw [Pi.mul_apply, norm_mul]
  by_cases h : x ∈ tsupport g
  · exact mul_le_mul_of_nonneg_right (hc x h) (norm_nonneg _)
  · simp [hz x h]

set_option maxHeartbeats 800000 in
lemma omit_weight_int (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (i : Fin (n+1)) (z E : ℝ) {b : ℝ} (_hb : 0 ≤ b) :
    Integrable (fun x => (‖x i‖^2+b)*((1/2:ℝ)*(∑ j, ∑ a : Fin 3, ‖fderiv ℝ f x (Pi.single (i.succAbove j) (EuclideanSpace.single a (1:ℝ)))‖^2) + coulomb (fun _ : Fin 1 => z) (fun _ => 0) (x ∘ i.succAbove)*‖f x‖^2 - E*‖f x‖^2)) := by
  have hw : Continuous (fun x : Fin (n+1) → E3 => (‖x i‖^2+b)) :=
    ((continuous_apply i).norm.pow 2).add continuous_const
  refine integrable_tsmul hc (omit_integrable hf hc z E i) hw ?_
  intro x h
  simp [image_eq_zero_of_notMem_tsupport h, fderiv_of_notMem_tsupport (𝕜:=ℝ) h]

end

section
variable {n : ℕ}

set_option maxHeartbeats 800000 in
lemma omit_weight_positive {ψ : (Fin (n+1) → Fin 2) → (Fin (n+1) → E3) → ℂ}
    (h : Admissible ψ) (Z : ℕ) (i : Fin (n+1)) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ ∑ s, ∫ x, (‖x i‖^2+b)*((1/2:ℝ)*(∑ j, ∑ a : Fin 3, ‖fderiv ℝ (ψ s) x (Pi.single (i.succAbove j) (EuclideanSpace.single a (1:ℝ)))‖^2) + coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) (x ∘ i.succAbove)*‖ψ s x‖^2 - atomEnergy n Z*‖ψ s x‖^2) := by
  refine fubini_spin i (fun s => omit_weight_int (h.1 s).1 (h.1 s).2 i (Z:ℝ)
    (atomEnergy n Z) hb) ?_
  intro q a
  dsimp only
  have hr := variational_residual (slice_admissible h i q a) Z
  have eq (t) := slice_residual (h.1 (i.insertNth (α:=fun _ => Fin 2) q t)).1 i a
    (Z:ℝ) (atomEnergy n Z)
  dsimp only at eq
  simp only [Fin.insertNth_apply_same]
  have eq' (t : Fin n → Fin 2) (y : Fin n → E3) := congrFun (eq t) y
  simp_rw [eq']
  refine ⟨fun t => (hr.1 t).const_mul (‖a‖^2+b),?_⟩
  simp_rw [integral_const_mul, ← Finset.mul_sum]
  exact mul_nonneg (by positivity) hr.2

end

section
variable {N : ℕ} [Nonempty (Fin N)]

set_option maxHeartbeats 800000 in
lemma divide_trial {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ}
    (h : Admissible ψ) {b : ℝ} (hb : 0 < b) :
    ∃ φ : (Fin N → Fin 2) → (Fin N → E3) → ℂ,
      Admissible φ ∧ ∀ s x, ψ s x = √(∑ i, (‖x i‖^2+b)) • φ s x := by
  let q (x : Fin N → E3) := √(∑ i, (‖x i‖^2+b))
  have hp (x) : 0 < q x := Real.sqrt_pos.mpr (radial_total_pos hb x)
  have hq : ContDiff ℝ 1 q :=
    (radial_total_smooth b).sqrt (fun x => (radial_total_pos hb x).ne')
  have hq' : ContDiff ℝ 1 (fun x => (q x)⁻¹) := hq.inv (fun x => (hp x).ne')
  refine ⟨fun s x => (q x)⁻¹ • ψ s x, ⟨fun s => ⟨hq'.smul (h.1 s).1,
    (h.1 s).2.smul_left (f:=fun x => (q x)⁻¹)⟩, ?_⟩,?_⟩
  · intro σ s x
    have he : q (x ∘ σ) = q x := by
      unfold q
      rw [← Equiv.sum_comp σ (fun i => ‖x i‖^2+b)]
      rfl
    dsimp only
    rw [he, h.2 σ, mul_smul_comm]
  · intro s x
    exact (smul_inv_smul₀ (hp x).ne' (ψ s x)).symm

end

section
set_option maxHeartbeats 800000 in
/-- Algebra for one omitted particle and its three directions. -/
lemma one_balance {w r z b m F V U K G D E S c : ℝ}
    (h : S*K + D + (r/S)*m ≤ G) :
    w*(1/2*(F-K) + V*m - E*m) + (1/2*(w*K) - b*z*(U*m) + c*m + 1/2*D) ≤
      w*(1/2*F-E*m) + (w*V-b*z*U+c)*m + (G-S*K)/2 - (r/S)*m/2 := by
  linarith only [h]

set_option maxHeartbeats 800000 in
lemma total_balance {N : ℕ} {w r U V K G D : Fin N → ℝ} {z b m P E S c : ℝ}
    (hS : (∑ i, w i) = S) (hm : 0 ≤ m)
    (hV : (∑ i, w i*V i) + c*N ≤ S*P + (∑ i, r i)/S/2 + b*z*(∑ i, U i))
    (hK : ∀ i, S*K i + D i + (r i/S)*m ≤ G i) :
    (∑ i, (w i*(1/2*((∑ j, K j)-K i) + V i*m - E*m) +
      (1/2*(w i*K i) - b*z*(U i*m) + c*m + 1/2*D i))) ≤
      1/2*(∑ i, G i) + P*(S*m) - E*(S*m) := by
  have a := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => one_balance (F:=∑ j,K j) (E:=E) (V:=V i) (U:=U i)
      (c:=c) (w:=w i) (z:=z) (b:=b) (hK i))
  refine a.trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hS, ← Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul,
      ← Finset.sum_div]
  linarith only [mul_le_mul_of_nonneg_right hV hm]

end

end

section
open BigOperators MeasureTheory
open OMA.S_ionization_energy_exceeds_electron_affinity

namespace Deletion

/- Reducing the two numerical comparisons to a polynomial in the particle count. -/
set_option maxHeartbeats 1000000 in
lemma strip_test {n Z D J β : ℝ} (hn : 2 ≤ n) (hz : 0 < Z)
    (hw : Z ≤ 4/5*n-β) (hl : 11513/13440 ≤ β + D)
    (hp : (4/5*n-β)^2*((11/25+J)*(n+1)+107/50)^2 ≤
      2*(68/25)*n*(13/500*n+D+β-11513/13440)*(n+1)^2) :
    (Z+11513/13440-D)/n ≤ 4/5 ∧
      ((11/25+107/50/(n+1)+J)/n)^2 ≤
      2*(68/(25*Z^2))*(413/500-(Z+11513/13440-D)/n) := by
  have h : 0 < n := by linarith only [hn]
  constructor
  · rw [div_le_iff₀ h]; linarith
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le hw 2)
    (sq_nonneg ((11/25+J)*(n+1)+107/50))
  have c := mul_le_mul_of_nonneg_right hw (show 0 ≤ n*(n+1)^2 by positivity)
  field_simp
  linarith only [b,hp,c]

set_option maxHeartbeats 800000 in
lemma outer_cost {n Z : ℝ} (hn : 2 ≤ n) (hz : 0 < Z)
    (hw : 5*Z+5 ≤ 4*n) :
    (Z+11513/13440-0)/n ≤ 4/5 ∧
      ((11/25+107/50/(n+1)+0)/n)^2 ≤
      2*(68/(25*Z^2))*(413/500-(Z+11513/13440-0)/n) := by
  apply strip_test (β:=1) hn hz (by linarith only [hw]) (by norm_num)
  have a : 0 ≤ n-2 := sub_nonneg.mpr hn
  rw [← sub_nonneg]
  calc
    0 ≤ 12968931/875000 + 3069259/250000*(n-2) + 537181/656250*(n-2)^2 +
      314203/5250000*(n-2)^3 + 274/15625*(n-2)^4 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma frontier_cost {n Z : ℝ} (hn : 2 ≤ n) (hz : 0 < Z)
    (hw : 5*Z+4 ≤ 4*n) :
    (Z+11513/13440-6/25)/n ≤ 4/5 ∧
      ((11/25+107/50/(n+1)+3/100)/n)^2 ≤
      2*(68/(25*Z^2))*(413/500-(Z+11513/13440-6/25)/n) := by
  apply strip_test (β:=4/5) hn hz (by linarith only [hw]) (by norm_num)
  have a : 0 ≤ n-2 := sub_nonneg.mpr hn
  rw [← sub_nonneg]
  calc
    0 ≤ 2621957/175000 + 558431/50000*(n-2) + 74693/131250*(n-2)^2 +
      379/5250000*(n-2)^3 + 1/15625*(n-2)^2*(n-53)^2 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- A second consequence at and above neutrality. -/
lemma neutral_cost {n Z : ℝ} (hz : 2 ≤ Z) (hn : Z ≤ n) :
    (Z+11513/13440-(Z/5+11513/13440))/n ≤ 4/5 ∧
      ((11/25+107/50/(n+1)+(3/8-(11/25+107/50/(n+1))))/n)^2 ≤
      2*(68/(25*Z^2))*(413/500-(Z+11513/13440-(Z/5+11513/13440))/n) := by
  have z : 0 < Z := by linarith only [hz]
  have h := z.trans_le hn
  have a : (Z+11513/13440-(Z/5+11513/13440))/n ≤ 4/5 := by
    rw [div_le_iff₀ h]; linarith only [hn]
  refine ⟨a,?_⟩
  calc
    _ = (3/8/n)^2 := by ring
    _ ≤ (3/8/Z)^2 := pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by norm_num) z hn) _
    _ ≤ 2*(68/(25*Z^2))*(413/500-4/5) := by field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left a _) (by positivity)

set_option maxHeartbeats 1100000 in
lemma neutral_square {Z : ℝ} (hz : 2 ≤ Z) :
    (Z/5+11513/13440)^2 ≤
      4*(Z*(Z+10)/13)*(3/8-(11/25+107/50/(Z+1))+Z*(Z+10)/13*(68/(25*Z^2))) := by
  have h : 0 < Z := by linarith only [hz]
  have p : 0 ≤ Z-2 := sub_nonneg.mpr hz
  apply le_of_mul_le_mul_right _ (show 0 < Z+1 by positivity)
  rw [← sub_nonneg]
  calc
    0 ≤ 59336743847/10175692800 + 8556493991/30527078400*(Z-2) +
        665023/5678400*(Z-2)^2 + 37/8450*(Z-2)^3 := by positivity
    _ = _ := by field_simp; ring

set_option maxHeartbeats 800000 in
lemma neutral_right {Z n : ℝ} (hz : 2 ≤ Z) (hn : Z ≤ n) (r : ℝ) :
    (Z/5+11513/13440)*r ≤
      (3/8-(11/25+107/50/(n+1))) + Z*(Z+10)/13*(r^2+68/(25*Z^2)) := by
  have z : 0 < Z := by linarith only [hz]
  have q := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 107/50 by norm_num)
    (show 0 < Z+1 by positivity) (show Z+1 ≤ n+1 by linarith only [hn])
  refine le_trans (b:=3/8-(11/25+107/50/(Z+1)) + Z*(Z+10)/13*(r^2+68/(25*Z^2))) ?_
    (by linarith only [q])
  apply le_of_mul_le_mul_left _ (show 0 < 4*(Z*(Z+10)/13) by positivity)
  linarith only [neutral_square hz,sq_nonneg (2*(Z*(Z+10)/13)*r-(Z/5+11513/13440))]

end Deletion
end

section
open BigOperators MeasureTheory
open OMA.S_ionization_energy_exceeds_electron_affinity
section
set_option maxHeartbeats 800000 in
lemma radius_entry {a r s : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) (x y : ℝ) (k : ℕ) :
    x * y / (r+s)^(k+1) =
    ((r-a)/(r+a)*x) * ((s-a)/(s+a)*y) / (r+s)^(k+1)
      + 2*a*((x/(r+a)) * (y/(s+a)) / (r+s)^k) := by
  rw [pow_succ]
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma radial_power_gram {ι : Type} [DecidableEq ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (k : ℕ) (s : Finset ι) (x : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, x i * x j / (r i + r j)^k := by
  induction k generalizing s x with
  | zero =>
    simp only [pow_zero, div_one, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_self_nonneg _
  | succ k ik =>
    induction s using Finset.induction_on generalizing x with
    | empty => simp
    | @insert i s hi ih =>
      let u (j : ι) := (r j-r i)/(r j+r i)*x j
      let v (j : ι) := x j/(r j+r i)
      have ui : u i = 0 := by simp [u]
      have ex (j l : ι) : x j * x l / (r j+r l)^(k+1) =
          u j * u l / (r j+r l)^(k+1) + 2*r i*(v j * v l / (r j+r l)^k) :=
        radius_entry (hr i) (hr j) (hr l) _ _ _
      simp_rw [ex, Finset.sum_add_distrib, ← Finset.mul_sum]
      apply add_nonneg
      · simpa only [Finset.sum_insert hi, ui, zero_mul, mul_zero,
          zero_div, Finset.sum_const_zero, zero_add] using ih u
      · exact mul_nonneg (by have := hr i; positivity) (ik _ v)

open scoped RealInnerProductSpace

lemma real_E3_tensor (x y : E3) : ⟪x,y⟫ = ∑ a, x a*y a := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

lemma real_E3_sq (x : E3) : ‖x‖^2 = ∑ a, (x a)^2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

set_option maxHeartbeats 800000 in
lemma pay_diagonal {N : ℕ} {b k c h : ℝ} (x : Fin N → E3)
    (g : Fin N → Fin N → ℝ) (dg : ∀ i, g i i = 2*h*‖x i‖)
    (hp : ∀ i j, i ≠ j → k*(‖x i‖+‖x j‖) + c +
       g i j ≤
       (‖x i‖^2+‖x j‖^2+2*b)/dist (x i) (x j)) (i j : Fin N) :
    k*(‖x i‖+‖x j‖) + c + g i j ≤
      (‖x i‖^2+b)*(1/dist (x i) (x j)) + (‖x j‖^2+b)*(1/dist (x j) (x i)) +
        if j = i then 2*(k+h)*‖x i‖ + c else 0 := by
  by_cases he : j = i
  · subst j
    rw [if_pos rfl, dist_self, div_zero, dg]
    linarith
  · rw [if_neg he, dist_comm (x j) (x i)]
    exact (hp i j (Ne.symm he)).trans_eq (by ring)

set_option maxHeartbeats 800000 in
lemma sum_geom {N : ℕ} {b k c h : ℝ} (x : Fin N → E3)
    (g : Fin N → Fin N → ℝ) (dg : ∀ i, g i i = 2*h*‖x i‖)
    (hG : 0 ≤ ∑ i, ∑ j, g i j)
    (hp : ∀ i j, i ≠ j → k*(‖x i‖+‖x j‖) + c +
       g i j ≤
       (‖x i‖^2+‖x j‖^2+2*b)/dist (x i) (x j)) :
    (k*((N:ℝ)-1)-h)*(∑ i, ‖x i‖) + N*((N:ℝ)-1)*c/2 ≤
      ∑ i, (‖x i‖^2+b)*∑ j, 1/dist (x i) (x j) := by
  let w (i j : Fin N) := (‖x i‖^2+b)*(1/dist (x i) (x j))
  have hw : (∑ i, ∑ j, w i j) = ∑ i, (‖x i‖^2+b)*∑ j, 1/dist (x i) (x j) := by
    simp only [w, Finset.mul_sum]
  have hw' := Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun i j => w j i)
  have hp' (i : Fin N) :
      k*((N:ℝ)*‖x i‖ + ∑ j, ‖x j‖) + N*c + (∑ j, g i j) ≤
        (∑ j, w i j) + (∑ j, w j i) + (2*(k+h)*‖x i‖ + c) := by
    have z := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => pay_diagonal x g dg hp i j)
    simpa only [w, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, ← Finset.mul_sum] using z
  have z := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hp' i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at z
  rw [hw',hw] at z
  linarith only [z,hG]

end

namespace Deletion

open scoped RealInnerProductSpace

set_option maxHeartbeats 1200000 in
lemma tensor1 {N : ℕ} (x : Fin N → E3) (hx : ∀ i, 0 < ‖x i‖) :
    0 ≤ ∑ i, ∑ j, ((‖x i‖*‖x j‖*⟪x i,x j⟫)/(‖x i‖+‖x j‖)^3) := by
  let f0 (z : E3) : ℝ := ‖z‖*((z 0))
  let f1 (z : E3) : ℝ := ‖z‖*((z 1))
  let f2 (z : E3) : ℝ := ‖z‖*((z 2))
  have h (i j : Fin N) : ((‖x i‖*‖x j‖*⟪x i,x j⟫)/(‖x i‖+‖x j‖)^3) =
      1*((f0 (x i) * f0 (x j))/(‖x i‖+‖x j‖)^3) +
      1*((f1 (x i) * f1 (x j))/(‖x i‖+‖x j‖)^3) +
      1*((f2 (x i) * f2 (x j))/(‖x i‖+‖x j‖)^3) := by
    simp only [f0, f1, f2, real_E3_tensor, Fin.sum_univ_three]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (radial_power_gram _ hx 3 Finset.univ (fun i => f0 (x i))))
    (mul_nonneg (by norm_num) (radial_power_gram _ hx 3 Finset.univ (fun i => f1 (x i)))))
    (mul_nonneg (by norm_num) (radial_power_gram _ hx 3 Finset.univ (fun i => f2 (x i)))))

set_option maxHeartbeats 1200000 in
lemma tensor2 {N : ℕ} (x : Fin N → E3) (hx : ∀ i, 0 < ‖x i‖) :
    0 ≤ ∑ i, ∑ j, ((‖x i‖*‖x j‖*(⟪x i,x j⟫^2-‖x i‖^2*‖x j‖^2/3))/(‖x i‖+‖x j‖)^5) := by
  let f0 (z : E3) : ℝ := ‖z‖*(2*(z 0)^2 - (z 1)^2 - (z 2)^2)
  let f1 (z : E3) : ℝ := ‖z‖*((z 0)*(z 1))
  let f2 (z : E3) : ℝ := ‖z‖*((z 0)*(z 2))
  let f3 (z : E3) : ℝ := ‖z‖*((z 1)^2 - (z 2)^2)
  let f4 (z : E3) : ℝ := ‖z‖*((z 1)*(z 2))
  have h (i j : Fin N) : ((‖x i‖*‖x j‖*(⟪x i,x j⟫^2-‖x i‖^2*‖x j‖^2/3))/(‖x i‖+‖x j‖)^5) =
      1/6*((f0 (x i) * f0 (x j))/(‖x i‖+‖x j‖)^5) +
      2*((f1 (x i) * f1 (x j))/(‖x i‖+‖x j‖)^5) +
      2*((f2 (x i) * f2 (x j))/(‖x i‖+‖x j‖)^5) +
      1/2*((f3 (x i) * f3 (x j))/(‖x i‖+‖x j‖)^5) +
      2*((f4 (x i) * f4 (x j))/(‖x i‖+‖x j‖)^5) := by
    simp only [f0, f1, f2, f3, f4, real_E3_tensor, real_E3_sq, Fin.sum_univ_three]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (radial_power_gram _ hx 5 Finset.univ (fun i => f0 (x i))))
    (mul_nonneg (by norm_num) (radial_power_gram _ hx 5 Finset.univ (fun i => f1 (x i)))))
    (mul_nonneg (by norm_num) (radial_power_gram _ hx 5 Finset.univ (fun i => f2 (x i)))))
    (mul_nonneg (by norm_num) (radial_power_gram _ hx 5 Finset.univ (fun i => f3 (x i)))))
    (mul_nonneg (by norm_num) (radial_power_gram _ hx 5 Finset.univ (fun i => f4 (x i)))))

set_option maxHeartbeats 1200000 in
lemma tensor3 {N : ℕ} (x : Fin N → E3) (hx : ∀ i, 0 < ‖x i‖) :
    0 ≤ ∑ i, ∑ j, ((⟪x i,x j⟫^3-3/5*⟪x i,x j⟫*‖x i‖^2*‖x j‖^2)/(‖x i‖+‖x j‖)^5) := by
  let f0 (z : E3) : ℝ := 2*(z 0)^3 - 3*(z 0)*(z 1)^2 - 3*(z 0)*(z 2)^2
  let f1 (z : E3) : ℝ := 4*(z 0)^2*(z 1) - (z 1)^3 - (z 1)*(z 2)^2
  let f2 (z : E3) : ℝ := 4*(z 0)^2*(z 2) - (z 1)^2*(z 2) - (z 2)^3
  let f3 (z : E3) : ℝ := (z 0)*(z 1)^2 - (z 0)*(z 2)^2
  let f4 (z : E3) : ℝ := (z 0)*(z 1)*(z 2)
  let f5 (z : E3) : ℝ := (z 1)^3 - 3*(z 1)*(z 2)^2
  let f6 (z : E3) : ℝ := 3*(z 1)^2*(z 2) - (z 2)^3
  have h (i j : Fin N) : ((⟪x i,x j⟫^3-3/5*⟪x i,x j⟫*‖x i‖^2*‖x j‖^2)/(‖x i‖+‖x j‖)^5) =
      1/10*((f0 (x i) * f0 (x j))/(‖x i‖+‖x j‖)^5) +
      3/20*((f1 (x i) * f1 (x j))/(‖x i‖+‖x j‖)^5) +
      3/20*((f2 (x i) * f2 (x j))/(‖x i‖+‖x j‖)^5) +
      3/2*((f3 (x i) * f3 (x j))/(‖x i‖+‖x j‖)^5) +
      6*((f4 (x i) * f4 (x j))/(‖x i‖+‖x j‖)^5) +
      1/4*((f5 (x i) * f5 (x j))/(‖x i‖+‖x j‖)^5) +
      1/4*((f6 (x i) * f6 (x j))/(‖x i‖+‖x j‖)^5) := by
    simp only [f0, f1, f2, f3, f4, f5, f6, real_E3_tensor, real_E3_sq, Fin.sum_univ_three]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (radial_power_gram _ hx 5 Finset.univ (fun i => f0 (x i))))
    (mul_nonneg (by norm_num) (radial_power_gram _ hx 5 Finset.univ (fun i => f1 (x i)))))
    (mul_nonneg (by norm_num) (radial_power_gram _ hx 5 Finset.univ (fun i => f2 (x i)))))
    (mul_nonneg (by norm_num) (radial_power_gram _ hx 5 Finset.univ (fun i => f3 (x i)))))
    (mul_nonneg (by norm_num) (radial_power_gram _ hx 5 Finset.univ (fun i => f4 (x i)))))
    (mul_nonneg (by norm_num) (radial_power_gram _ hx 5 Finset.univ (fun i => f5 (x i)))))
    (mul_nonneg (by norm_num) (radial_power_gram _ hx 5 Finset.univ (fun i => f6 (x i)))))

set_option maxHeartbeats 2400000 in
lemma tensor4 {N : ℕ} (x : Fin N → E3) (hx : ∀ i, 0 < ‖x i‖) :
    0 ≤ ∑ i, ∑ j, ((⟪x i,x j⟫^4-6/7*⟪x i,x j⟫^2*‖x i‖^2*‖x j‖^2+3/35*‖x i‖^4*‖x j‖^4)/(‖x i‖+‖x j‖)^7) := by
  let f0 (z : E3) : ℝ := 8*(z 0)^4 - 24*(z 0)^2*(z 1)^2 - 24*(z 0)^2*(z 2)^2 + 3*(z 1)^4 + 6*(z 1)^2*(z 2)^2 + 3*(z 2)^4
  let f1 (z : E3) : ℝ := 4*(z 0)^3*(z 1) - 3*(z 0)*(z 1)^3 - 3*(z 0)*(z 1)*(z 2)^2
  let f2 (z : E3) : ℝ := 4*(z 0)^3*(z 2) - 3*(z 0)*(z 1)^2*(z 2) - 3*(z 0)*(z 2)^3
  let f3 (z : E3) : ℝ := 6*(z 0)^2*(z 1)^2 - 6*(z 0)^2*(z 2)^2 - (z 1)^4 + (z 2)^4
  let f4 (z : E3) : ℝ := 6*(z 0)^2*(z 1)*(z 2) - (z 1)^3*(z 2) - (z 1)*(z 2)^3
  let f5 (z : E3) : ℝ := (z 0)*(z 1)^3 - 3*(z 0)*(z 1)*(z 2)^2
  let f6 (z : E3) : ℝ := 3*(z 0)*(z 1)^2*(z 2) - (z 0)*(z 2)^3
  let f7 (z : E3) : ℝ := (z 1)^4 - 6*(z 1)^2*(z 2)^2 + (z 2)^4
  let f8 (z : E3) : ℝ := (z 1)^3*(z 2) - (z 1)*(z 2)^3
  have h (i j : Fin N) : ((⟪x i,x j⟫^4-6/7*⟪x i,x j⟫^2*‖x i‖^2*‖x j‖^2+3/35*‖x i‖^4*‖x j‖^4)/(‖x i‖+‖x j‖)^7) =
      1/280*((f0 (x i) * f0 (x j))/(‖x i‖+‖x j‖)^7) +
      1/7*((f1 (x i) * f1 (x j))/(‖x i‖+‖x j‖)^7) +
      1/7*((f2 (x i) * f2 (x j))/(‖x i‖+‖x j‖)^7) +
      1/14*((f3 (x i) * f3 (x j))/(‖x i‖+‖x j‖)^7) +
      2/7*((f4 (x i) * f4 (x j))/(‖x i‖+‖x j‖)^7) +
      1*((f5 (x i) * f5 (x j))/(‖x i‖+‖x j‖)^7) +
      1*((f6 (x i) * f6 (x j))/(‖x i‖+‖x j‖)^7) +
      1/8*((f7 (x i) * f7 (x j))/(‖x i‖+‖x j‖)^7) +
      2*((f8 (x i) * f8 (x j))/(‖x i‖+‖x j‖)^7) := by
    rw [show ‖x i‖^4 = (‖x i‖^2)^2 by ring, show ‖x j‖^4 = (‖x j‖^2)^2 by ring]
    simp only [f0, f1, f2, f3, f4, f5, f6, f7, f8, real_E3_tensor, real_E3_sq, Fin.sum_univ_three]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (radial_power_gram _ hx 7 Finset.univ (fun i => f0 (x i))))
    (mul_nonneg (by norm_num) (radial_power_gram _ hx 7 Finset.univ (fun i => f1 (x i)))))
    (mul_nonneg (by norm_num) (radial_power_gram _ hx 7 Finset.univ (fun i => f2 (x i)))))
    (mul_nonneg (by norm_num) (radial_power_gram _ hx 7 Finset.univ (fun i => f3 (x i)))))
    (mul_nonneg (by norm_num) (radial_power_gram _ hx 7 Finset.univ (fun i => f4 (x i)))))
    (mul_nonneg (by norm_num) (radial_power_gram _ hx 7 Finset.univ (fun i => f5 (x i)))))
    (mul_nonneg (by norm_num) (radial_power_gram _ hx 7 Finset.univ (fun i => f6 (x i)))))
    (mul_nonneg (by norm_num) (radial_power_gram _ hx 7 Finset.univ (fun i => f7 (x i)))))
    (mul_nonneg (by norm_num) (radial_power_gram _ hx 7 Finset.univ (fun i => f8 (x i)))))

set_option maxHeartbeats 800000 in
lemma harmonic_nonneg {N : ℕ} (x : Fin N → E3) (hx : ∀ i, 0 < ‖x i‖) :
    0 ≤ ∑ i, ∑ j,
        (8*((‖x i‖*‖x j‖*⟪x i,x j⟫)/(‖x i‖+‖x j‖)^3) +
         47/2*((‖x i‖*‖x j‖*(⟪x i,x j⟫^2-‖x i‖^2*‖x j‖^2/3))/(‖x i‖+‖x j‖)^5) +
         59/4*((⟪x i,x j⟫^3-3/5*⟪x i,x j⟫*‖x i‖^2*‖x j‖^2)/(‖x i‖+‖x j‖)^5) +
         22*((⟪x i,x j⟫^4-6/7*⟪x i,x j⟫^2*‖x i‖^2*‖x j‖^2+3/35*‖x i‖^4*‖x j‖^4)/(‖x i‖+‖x j‖)^7)) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (tensor1 x hx))
    (mul_nonneg (by norm_num) (tensor2 x hx))) (mul_nonneg (by norm_num) (tensor3 x hx)))
    (mul_nonneg (by norm_num) (tensor4 x hx))

set_option maxHeartbeats 800000 in
lemma harmonic_diag (x : E3) (hx : 0 < ‖x‖) :
    8*((‖x‖*‖x‖*⟪x,x⟫)/(‖x‖+‖x‖)^3) +
         47/2*((‖x‖*‖x‖*(⟪x,x⟫^2-‖x‖^2*‖x‖^2/3))/(‖x‖+‖x‖)^5) +
         59/4*((⟪x,x⟫^3-3/5*⟪x,x⟫*‖x‖^2*‖x‖^2)/(‖x‖+‖x‖)^5) +
         22*((⟪x,x⟫^4-6/7*⟪x,x⟫^2*‖x‖^2*‖x‖^2+3/35*‖x‖^4*‖x‖^4)/(‖x‖+‖x‖)^7) = 2*(11513/13440)*‖x‖ := by
  rw [real_inner_self_eq_norm_sq]
  field_simp
  <;> ring

end Deletion
end

section
open BigOperators MeasureTheory
open OMA.S_ionization_energy_exceeds_electron_affinity

namespace Deletion

set_option maxHeartbeats 800000 in
lemma point_ratios {r s L X d : ℝ} (hr : 0 < L) (hd : 0 < d) (h : L = r+s)
    (hi : 2*X = r^2+s^2-d^2) :
    r*s/L^2=(1- (r-s)^2/d^2*(d/L)^2)/4 ∧
    X/L^2=(1-2*(r*s/L^2)-(d/L)^2)/2 ∧
    L^2*(1-2*(r*s/L^2))=r^2+s^2 := by
  subst L
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    linarith only [hi]
  · field_simp
    ring

set_option maxHeartbeats 900000 in
lemma pair_scale {r s L X p z : ℝ} (hr : 0 < L)
    (hp : p=r*s/L^2) (hz : z=X/L^2) :
    L*(8*(p*z) + 47/2*(p*(z^2-p^2/3)) + 59/4*(z^3-3/5*z*p^2) +
        22*(z^4-6/7*z^2*p^2+3/35*p^4)) =
      8*((r*s*X)/L^3) +
         47/2*((r*s*(X^2-r^2*s^2/3))/L^5) +
         59/4*((X^3-3/5*X*r^2*s^2)/L^5) +
         22*((X^4-6/7*X^2*r^2*s^2+3/35*r^4*s^4)/L^7) := by
  subst z p
  field_simp
  <;> ring

set_option maxHeartbeats 800000 in
lemma pair_energy_scale {k B G W L t d r s p : ℝ} (hr : 0 < L)
    (ht : t=d/L) (he : L^2*(1-2*p) = r^2+s^2) (hw : L*W=G)
    (h : t*(k+B*t+W) ≤ 1-2*p) :
    (k*L+G)*d + B*d^2 ≤ r^2+s^2 := by
  have e : L*t=d := by rw [ht,mul_div_cancel₀ _ hr.ne']
  rw [← he,← hw,← e]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg L)]

set_option maxHeartbeats 800000 in
lemma distance_charge {b d B C : ℝ} (hd : 0 < d) (hb : 0 < b)
    (h : C^2 ≤ 2*b*B) :
    2*C*d ≤ 2*b+B*d^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*b by positivity)
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg d), sq_nonneg (2*b-C*d)]

open scoped RealInnerProductSpace

set_option maxHeartbeats 800000 in
lemma harmonics_est {k C b : ℝ} (hk : k ≤ 4/5) (hb : 0 < b)
    (hc : C^2 ≤ 2*b*(413/500-k))
    (x y : E3) (hd : 0 < dist x y) :
    k*(‖x‖+‖y‖) + 2*C + (
      8*((‖x‖*‖y‖*⟪x,y⟫)/(‖x‖+‖y‖)^3) +
         47/2*((‖x‖*‖y‖*(⟪x,y⟫^2-‖x‖^2*‖y‖^2/3))/(‖x‖+‖y‖)^5) +
         59/4*((⟪x,y⟫^3-3/5*⟪x,y⟫*‖x‖^2*‖y‖^2)/(‖x‖+‖y‖)^5) +
         22*((⟪x,y⟫^4-6/7*⟪x,y⟫^2*‖x‖^2*‖y‖^2+3/35*‖x‖^4*‖y‖^4)/(‖x‖+‖y‖)^7)) ≤
      (‖x‖^2 + ‖y‖^2 + 2*b) / dist x y := by
  have ht : dist x y ≤ ‖x‖+‖y‖ := dist_le_norm_add_norm x y
  have hl := hd.trans_le ht
  have ha : |‖x‖-‖y‖| ≤ dist x y := abs_norm_sub_norm_le x y
  have hu : (‖x‖-‖y‖)^2/(dist x y)^2 ≤ 1 :=
    (div_le_one (by positivity)).mpr (sq_le_sq.mpr (by rwa [abs_of_pos hd]))
  have hi : 2*⟪x,y⟫ = ‖x‖^2+‖y‖^2-(dist x y)^2 := by
    rw [dist_eq_norm, norm_sub_sq_real]
    ring
  obtain ⟨a,b,c⟩ := point_ratios hl hd rfl hi
  have hlo := div_nonneg hd.le hl.le
  have hhi := (div_le_one hl).mpr ht
  have f := angle_panel hlo hhi (by positivity) hu a b
  have o := pair_energy_scale hl rfl c (pair_scale hl rfl rfl) f
  have h := distance_charge hd hb hc
  apply (le_div_iff₀ hd).mpr
  linarith only [o,h,mul_nonneg (sub_nonneg.mpr hk) (mul_nonneg (sub_nonneg.mpr ht) hd.le)]

set_option maxHeartbeats 800000 in
lemma geom_cost {n Z : ℕ} (hn : 0 < n) {b D c : ℝ} (hb : 0 < b)
    (hk : ((Z:ℝ)+11513/13440-D)/n ≤ 4/5)
    (hc : (c/n)^2 ≤ 2*b*(413/500-((Z:ℝ)+11513/13440-D)/n))
    (x : Fin (n+1) → E3) (hx : ∀ i, 0 < ‖x i‖) (hinj : Function.Injective x) :
    ((Z:ℝ)-D) * (∑ i, ‖x i‖) + c*((n:ℝ)+1) ≤
      (∑ i, (‖x i‖^2+b)*∑ j, 1/dist (x i) (x j)) := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have q := sum_geom (h:=11513/13440) (k:=((Z:ℝ)+11513/13440-D)/n) (b:=b) (c:=2*(c/n)) x
    (fun i j =>
      8*((‖x i‖*‖x j‖*⟪x i,x j⟫)/(‖x i‖+‖x j‖)^3) +
         47/2*((‖x i‖*‖x j‖*(⟪x i,x j⟫^2-‖x i‖^2*‖x j‖^2/3))/(‖x i‖+‖x j‖)^5) +
         59/4*((⟪x i,x j⟫^3-3/5*⟪x i,x j⟫*‖x i‖^2*‖x j‖^2)/(‖x i‖+‖x j‖)^5) +
         22*((⟪x i,x j⟫^4-6/7*⟪x i,x j⟫^2*‖x i‖^2*‖x j‖^2+3/35*‖x i‖^4*‖x j‖^4)/(‖x i‖+‖x j‖)^7))
    (fun i => harmonic_diag (x i) (hx i)) (harmonic_nonneg x hx)
    (fun i j h => harmonics_est hk hb hc (x i) (x j) (dist_pos.mpr (hinj.ne h)))
  refine le_trans (le_of_eq ?_) q
  push_cast
  field_simp
  <;> ring

end Deletion
end

section
open BigOperators MeasureTheory
open OMA.S_ionization_energy_exceeds_electron_affinity

namespace Deletion

open scoped RealInnerProductSpace

set_option maxHeartbeats 750000 in
lemma lithiumCoeff0_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ -1500*t^5 + 3750*t^3 - 573*t^2 - 3145*t + 1500 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 192000*(1/2-t)^7 +
        1142720*t*(1/2-t)^6 +
        2805984*t^2*(1/2-t)^5 +
        3669120*t^3*(1/2-t)^4 +
        2751040*t^4*(1/2-t)^3 +
        1183440*t^5*(1/2-t)^2 +
        272640*t^6*(1/2-t) +
        26384*t^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 750000 in
lemma lithiumCoeff0_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 1) :
    0 ≤ -1500*t^5 + 3750*t^3 - 573*t^2 - 3145*t + 1500 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 26384*(1-t)^7 +
        96736*(t-1/2)*(1-t)^6 +
        128016*(t-1/2)^2*(1-t)^5 +
        112480*(t-1/2)^3*(1-t)^4 +
        151040*(t-1/2)^4*(1-t)^3 +
        155424*(t-1/2)^5*(1-t)^2 +
        63296*(t-1/2)^6*(1-t) +
        4096*(t-1/2)^7 := by positivity
    _ = _ := by ring

lemma lithiumCoeff0 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ -1500*t^5 + 3750*t^3 - 573*t^2 - 3145*t + 1500 := by
  rcases le_total t (1/2) with h0|h0
  · exact lithiumCoeff0_0 ht h0
  exact lithiumCoeff0_1 h0 ht'

set_option maxHeartbeats 750000 in
lemma lithiumCoeff1_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 500*t^7 - 2250*t^5 + 3500*t^3 - 73*t^2 - 3145*t + 1500 := by
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 1500*(1-t)^7 +
        7355*t*(1-t)^6 +
        12557*t^2*(1-t)^5 +
        8460*t^3*(1-t)^4 +
        2870*t^4*(1-t)^3 +
        2345*t^5*(1-t)^2 +
        765*t^6*(1-t) +
        32*t^7 := by positivity
    _ = _ := by ring

lemma lithiumCoeff1 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 500*t^7 - 2250*t^5 + 3500*t^3 - 73*t^2 - 3145*t + 1500 := by
  exact lithiumCoeff1_0 ht ht'

set_option maxHeartbeats 750000 in
lemma lithiumCoeff2_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 500*t^7 - 2375*t^5 + 3250*t^3 + 427*t^2 - 3145*t + 1500 := by
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 1500*(1-t)^7 +
        7355*t*(1-t)^6 +
        13057*t^2*(1-t)^5 +
        10710*t^3*(1-t)^4 +
        6870*t^4*(1-t)^3 +
        5720*t^5*(1-t)^2 +
        2015*t^6*(1-t) +
        157*t^7 := by positivity
    _ = _ := by ring

lemma lithiumCoeff2 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 500*t^7 - 2375*t^5 + 3250*t^3 + 427*t^2 - 3145*t + 1500 := by
  exact lithiumCoeff2_0 ht ht'

set_option maxHeartbeats 750000 in
lemma lithiumCoeff3_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 250*t^7 - 1875*t^5 + 3000*t^3 + 927*t^2 - 3145*t + 1500 := by
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 1500*(1-t)^7 +
        7355*t*(1-t)^6 +
        13557*t^2*(1-t)^5 +
        12960*t^3*(1-t)^4 +
        10870*t^4*(1-t)^3 +
        9720*t^5*(1-t)^2 +
        4515*t^6*(1-t) +
        657*t^7 := by positivity
    _ = _ := by ring

lemma lithiumCoeff3 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 250*t^7 - 1875*t^5 + 3000*t^3 + 927*t^2 - 3145*t + 1500 := by
  exact lithiumCoeff3_0 ht ht'

set_option maxHeartbeats 1700000 in
lemma lithiumAll {t u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    0 ≤ t^7*u^3/12 - t^7*u^2/2 + t^7*u/2 + 5*t^5*u^2/8 - 3*t^5*u/4 - t^5/2 - t^3*u/4 + 5*t^3/4 + t^2*u/2 - 191*t^2/1000 - 629*t/600 + 1/2 := by
  have h0 := lithiumCoeff0 ht ht'
  have h1 := lithiumCoeff1 ht ht'
  have h2 := lithiumCoeff2 ht ht'
  have h3 := lithiumCoeff3 ht ht'
  have hhi : 0 ≤ (1-u) := sub_nonneg.mpr hu'
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ (1/3000)*(-1500*t^5 + 3750*t^3 - 573*t^2 - 3145*t + 1500)*(1-u)^3 +
        (1/1000)*(500*t^7 - 2250*t^5 + 3500*t^3 - 73*t^2 - 3145*t + 1500)*u*(1-u)^2 +
        (1/1000)*(500*t^7 - 2375*t^5 + 3250*t^3 + 427*t^2 - 3145*t + 1500)*u^2*(1-u) +
        (1/3000)*(250*t^7 - 1875*t^5 + 3000*t^3 + 927*t^2 - 3145*t + 1500)*u^3 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
lemma lithium_panel {t u p z : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hp : p = (1-u*t^2)/4) (hz : z = (1-2*p-t^2)/2) :
    t * (59/100 + 191/1000*t + (6*(p*z) + 8*(p*(z^2-p^2/3)))) ≤ 1-2*p := by
  have h : 0 ≤ t^7*u^3/12 - t^7*u^2/2 + t^7*u/2 + 5*t^5*u^2/8 - 3*t^5*u/4 - t^5/2 - t^3*u/4 + 5*t^3/4 + t^2*u/2 - 191*t^2/1000 - 629*t/600 + 1/2 := by
    exact lithiumAll ht ht' hu hu'
  subst z p
  linarith only [h]

set_option maxHeartbeats 800000 in
lemma lithium_scale {r s L X p z : ℝ} (hr : 0 < L)
    (hp : p=r*s/L^2) (hz : z=X/L^2) :
    L*(6*(p*z) + 8*(p*(z^2-p^2/3))) =
      6*((r*s*X)/L^3) +
         8*((r*s*(X^2-r^2*s^2/3))/L^5) := by
  subst z p
  field_simp
  <;> ring

lemma lithium_nonneg {N : ℕ} (x : Fin N → E3) (hx : ∀ i, 0 < ‖x i‖) :
    0 ≤ ∑ i, ∑ j,
        (6*((‖x i‖*‖x j‖*⟪x i,x j⟫)/(‖x i‖+‖x j‖)^3) +
         8*((‖x i‖*‖x j‖*(⟪x i,x j⟫^2-‖x i‖^2*‖x j‖^2/3))/(‖x i‖+‖x j‖)^5)) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_nonneg (mul_nonneg (by norm_num) (tensor1 x hx)) (mul_nonneg (by norm_num) (tensor2 x hx))

set_option maxHeartbeats 800000 in
lemma lithium_diag (x : E3) (hx : 0 < ‖x‖) :
    6*((‖x‖*‖x‖*⟪x,x⟫)/(‖x‖+‖x‖)^3) +
         8*((‖x‖*‖x‖*(⟪x,x⟫^2-‖x‖^2*‖x‖^2/3))/(‖x‖+‖x‖)^5) = 2*(11/24)*‖x‖ := by
  rw [real_inner_self_eq_norm_sq]
  field_simp
  <;> ring

set_option maxHeartbeats 800000 in
lemma lithium_pair {K C b : ℝ} (hk : K ≤ 59/100) (hb : 0 < b)
    (hc : C^2 ≤ 2*b*(781/1000-K))
    (x y : E3) (hd : 0 < dist x y) :
    K*(‖x‖+‖y‖) + 2*C + (
      6*((‖x‖*‖y‖*⟪x,y⟫)/(‖x‖+‖y‖)^3) +
         8*((‖x‖*‖y‖*(⟪x,y⟫^2-‖x‖^2*‖y‖^2/3))/(‖x‖+‖y‖)^5)) ≤
      (‖x‖^2+‖y‖^2+2*b)/dist x y := by
  have ht : dist x y ≤ ‖x‖+‖y‖ := dist_le_norm_add_norm x y
  have hl := hd.trans_le ht
  have ha : |‖x‖-‖y‖| ≤ dist x y := abs_norm_sub_norm_le x y
  have hu : (‖x‖-‖y‖)^2/(dist x y)^2 ≤ 1 :=
    (div_le_one (by positivity)).mpr (sq_le_sq.mpr (by rwa [abs_of_pos hd]))
  have hi : 2*⟪x,y⟫ = ‖x‖^2+‖y‖^2-(dist x y)^2 := by
    rw [dist_eq_norm, norm_sub_sq_real]
    ring
  obtain ⟨a,b,c⟩ := point_ratios hl hd rfl hi
  have hlo := div_nonneg hd.le hl.le
  have hhi := (div_le_one hl).mpr ht
  have f := lithium_panel hlo hhi (by positivity) hu a b
  have o := pair_energy_scale hl rfl c (lithium_scale hl rfl rfl) f
  have h := distance_charge hd hb hc
  apply (le_div_iff₀ hd).mpr
  linarith only [o,h,mul_nonneg (sub_nonneg.mpr hk) (mul_nonneg (sub_nonneg.mpr ht) hd.le)]

set_option maxHeartbeats 800000 in
lemma lithium_geometry {n Z : ℕ} (hn : 0 < n) {b D c : ℝ} (hb : 0 < b)
    (hk : ((Z:ℝ)+11/24-D)/n ≤ 59/100)
    (hc : (c/n)^2 ≤ 2*b*(781/1000-((Z:ℝ)+11/24-D)/n))
    (x : Fin (n+1) → E3) (hx : ∀ i, 0 < ‖x i‖) (hinj : Function.Injective x) :
    ((Z:ℝ)-D) * (∑ i, ‖x i‖) + c*((n:ℝ)+1) ≤
      (∑ i, (‖x i‖^2+b)*∑ j, 1/dist (x i) (x j)) := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have q := sum_geom (h:=11/24) (k:=((Z:ℝ)+11/24-D)/n) (b:=b) (c:=2*(c/n)) x
    (fun i j =>
      6*((‖x i‖*‖x j‖*⟪x i,x j⟫)/(‖x i‖+‖x j‖)^3) +
         8*((‖x i‖*‖x j‖*(⟪x i,x j⟫^2-‖x i‖^2*‖x j‖^2/3))/(‖x i‖+‖x j‖)^5))
    (fun i => lithium_diag (x i) (hx i)) (lithium_nonneg x hx)
    (fun i j h => lithium_pair hk hb hc (x i) (x j) (dist_pos.mpr (hinj.ne h)))
  refine le_trans (le_of_eq ?_) q
  push_cast
  field_simp
  <;> ring

set_option maxHeartbeats 750000 in
lemma carbonCoeff0_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ 292500*t^7 - 739950*t^5 + 714300*t^3 - 22200*t^2 - 361393*t + 120000 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 15360000*(1/2-t)^7 +
        84390848*t*(1/2-t)^6 +
        183074688*t^2*(1/2-t)^5 +
        198539520*t^3*(1/2-t)^4 +
        113628160*t^4*(1/2-t)^3 +
        34131720*t^5*(1/2-t)^2 +
        4988688*t^6*(1/2-t) +
        281948*t^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 750000 in
lemma carbonCoeff0_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 5/8) :
    0 ≤ 292500*t^7 - 739950*t^5 + 714300*t^3 - 22200*t^2 - 361393*t + 120000 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (5/8:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 4619436032*(5/8-t)^7 +
        19986399232*(t-1/2)*(5/8-t)^6 +
        33273630720*(t-1/2)^2*(5/8-t)^5 +
        26221911040*(t-1/2)^3*(5/8-t)^4 +
        9907124480*(t-1/2)^4*(5/8-t)^3 +
        2389305792*(t-1/2)^5*(5/8-t)^2 +
        1167261872*(t-1/2)^6*(5/8-t) +
        370129540*(t-1/2)^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 750000 in
lemma carbonCoeff0_2 {t : ℝ} (hlo : 5/8 ≤ t) (hhi : t ≤ 7/8) :
    0 ≤ 292500*t^7 - 739950*t^5 + 714300*t^3 - 22200*t^2 - 361393*t + 120000 := by
  have ha : 0 ≤ t-5/8 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (7/8:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 32 by norm_num)
  calc
    0 ≤ 92532385*(7/8-t)^7 +
        1359549149*(t-5/8)*(7/8-t)^6 +
        9372569709*(t-5/8)^2*(7/8-t)^5 +
        24678265385*(t-5/8)^3*(7/8-t)^4 +
        29322783955*(t-5/8)^4*(7/8-t)^3 +
        16024045095*(t-5/8)^5*(7/8-t)^2 +
        3603319519*(t-5/8)^6*(7/8-t) +
        338705939*(t-5/8)^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 750000 in
lemma carbonCoeff0_3 {t : ℝ} (hlo : 7/8 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 292500*t^7 - 739950*t^5 + 714300*t^3 - 22200*t^2 - 361393*t + 120000 := by
  have ha : 0 ≤ t-7/8 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 1354823756*(1-t)^7 +
        7019010400*(t-7/8)*(1-t)^6 +
        15179716224*(t-7/8)^2*(1-t)^5 +
        22333434880*(t-7/8)^3*(1-t)^4 +
        32351928320*(t-7/8)^4*(1-t)^3 +
        38272106496*(t-7/8)^5*(1-t)^2 +
        25568215040*(t-7/8)^6*(1-t) +
        6830424064*(t-7/8)^7 := by positivity
    _ = _ := by ring

lemma carbonCoeff0 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 292500*t^7 - 739950*t^5 + 714300*t^3 - 22200*t^2 - 361393*t + 120000 := by
  rcases le_total t (1/2) with h0|h0
  · exact carbonCoeff0_0 ht h0
  rcases le_total t (5/8) with h1|h1
  · exact carbonCoeff0_1 h0 h1
  rcases le_total t (7/8) with h2|h2
  · exact carbonCoeff0_2 h1 h2
  exact carbonCoeff0_3 h2 ht'

set_option maxHeartbeats 750000 in
lemma carbonCoeff1_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ 1124150*t^7 - 2863500*t^5 + 2763125*t^3 - 48800*t^2 - 1445572*t + 480000 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 61440000*(1/2-t)^7 +
        337563392*t*(1/2-t)^6 +
        733578752*t^2*(1/2-t)^5 +
        799052880*t^3*(1/2-t)^4 +
        461291840*t^4*(1/2-t)^3 +
        140680880*t^5*(1/2-t)^2 +
        21104352*t^6*(1/2-t) +
        1241942*t^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 750000 in
lemma carbonCoeff1_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 5/8) :
    0 ≤ 1124150*t^7 - 2863500*t^5 + 2763125*t^3 - 48800*t^2 - 1445572*t + 480000 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (5/8:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 20347977728*(5/8-t)^7 +
        91601379328*(t-1/2)*(5/8-t)^6 +
        163399546880*(t-1/2)^2*(5/8-t)^5 +
        147224168960*(t-1/2)^3*(5/8-t)^4 +
        73602389120*(t-1/2)^4*(5/8-t)^3 +
        24938915168*(t-1/2)^5*(5/8-t)^2 +
        8173512488*(t-1/2)^6*(5/8-t) +
        1760086910*(t-1/2)^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 750000 in
lemma carbonCoeff1_2 {t : ℝ} (hlo : 5/8 ≤ t) (hhi : t ≤ 7/8) :
    0 ≤ 1124150*t^7 - 2863500*t^5 + 2763125*t^3 - 48800*t^2 - 1445572*t + 480000 := by
  have ha : 0 ≤ t-5/8 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (7/8:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 64 by norm_num)
  calc
    0 ≤ 880043455*(7/8-t)^7 +
        10307400067*(t-5/8)*(7/8-t)^6 +
        69082818547*(t-5/8)^2*(7/8-t)^5 +
        181974777655*(t-5/8)^3*(7/8-t)^4 +
        215109855565*(t-5/8)^4*(7/8-t)^3 +
        114689633785*(t-5/8)^5*(7/8-t)^2 +
        23477862977*(t-5/8)^6*(7/8-t) +
        1650714637*(t-5/8)^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 750000 in
lemma carbonCoeff1_3 {t : ℝ} (hlo : 7/8 ≤ t) (hhi : t ≤ 15/16) :
    0 ≤ 1124150*t^7 - 2863500*t^5 + 2763125*t^3 - 48800*t^2 - 1445572*t + 480000 := by
  have ha : 0 ≤ t-7/8 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (15/16:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 422582947072*(15/16-t)^7 +
        2195017556352*(t-7/8)*(15/16-t)^6 +
        4431662862400*(t-7/8)^2*(15/16-t)^5 +
        4279235638240*(t-7/8)^3*(15/16-t)^4 +
        1966911354480*(t-7/8)^4*(15/16-t)^3 +
        494821346632*(t-7/8)^5*(15/16-t)^2 +
        259671746092*(t-7/8)^6*(15/16-t) +
        111755492970*(t-7/8)^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 750000 in
lemma carbonCoeff1_4 {t : ℝ} (hlo : 15/16 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 1124150*t^7 - 2863500*t^5 + 2763125*t^3 - 48800*t^2 - 1445572*t + 480000 := by
  have ha : 0 ≤ t-15/16 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 111755492970*(1-t)^7 +
        1304905155488*(t-15/16)*(1-t)^6 +
        6766221803008*(t-15/16)^2*(1-t)^5 +
        18692535377920*(t-15/16)^3*(1-t)^4 +
        29372395356160*(t-15/16)^4*(1-t)^3 +
        26402058403840*(t-15/16)^5*(1-t)^2 +
        12673223753728*(t-15/16)^6*(1-t) +
        2524098592768*(t-15/16)^7 := by positivity
    _ = _ := by ring

lemma carbonCoeff1 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 1124150*t^7 - 2863500*t^5 + 2763125*t^3 - 48800*t^2 - 1445572*t + 480000 := by
  rcases le_total t (1/2) with h0|h0
  · exact carbonCoeff1_0 ht h0
  rcases le_total t (5/8) with h1|h1
  · exact carbonCoeff1_1 h0 h1
  rcases le_total t (7/8) with h2|h2
  · exact carbonCoeff1_2 h1 h2
  rcases le_total t (15/16) with h3|h3
  · exact carbonCoeff1_3 h2 h3
  exact carbonCoeff1_4 h3 ht'

set_option maxHeartbeats 750000 in
lemma carbonCoeff2_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ 4271300*t^7 - 11022875*t^5 + 10676200*t^3 - 35200*t^2 - 5782288*t + 1920000 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 245760000*(1/2-t)^7 +
        1350253568*t*(1/2-t)^6 +
        2939435008*t^2*(1/2-t)^5 +
        3215790720*t^3*(1/2-t)^4 +
        1872284160*t^4*(1/2-t)^3 +
        579523220*t^5*(1/2-t)^2 +
        89383208*t^6*(1/2-t) +
        5566168*t^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 750000 in
lemma carbonCoeff2_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 3/4) :
    0 ≤ 4271300*t^7 - 11022875*t^5 + 10676200*t^3 - 35200*t^2 - 5782288*t + 1920000 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (3/4:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 712469504*(3/4-t)^7 +
        1760404480*(t-1/2)*(3/4-t)^6 +
        724199296*(t-1/2)^2*(3/4-t)^5 +
        221757120*(t-1/2)^3*(3/4-t)^4 +
        3348996480*(t-1/2)^4*(3/4-t)^3 +
        4696655264*(t-1/2)^5*(3/4-t)^2 +
        2247291640*(t-1/2)^6*(3/4-t) +
        358411356*(t-1/2)^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 750000 in
lemma carbonCoeff2_2 {t : ℝ} (hlo : 3/4 ≤ t) (hhi : t ≤ 15/16) :
    0 ≤ 4271300*t^7 - 11022875*t^5 + 10676200*t^3 - 35200*t^2 - 5782288*t + 1920000 := by
  have ha : 0 ≤ t-3/4 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (15/16:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 729 by norm_num)
  calc
    0 ≤ 1957403885568*(15/16-t)^7 +
        14773291040768*(t-3/4)*(15/16-t)^6 +
        43662143508480*(t-3/4)^2*(15/16-t)^5 +
        62845761346560*(t-3/4)^3*(15/16-t)^4 +
        44121750449920*(t-3/4)^4*(15/16-t)^3 +
        12235893311808*(t-3/4)^5*(15/16-t)^2 +
        203967938928*(t-3/4)^6*(15/16-t) +
        93433861460*(t-3/4)^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 750000 in
lemma carbonCoeff2_3 {t : ℝ} (hlo : 15/16 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 4271300*t^7 - 11022875*t^5 + 10676200*t^3 - 35200*t^2 - 5782288*t + 1920000 := by
  have ha : 0 ≤ t-15/16 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 280301584380*(1-t)^7 +
        2412180181952*(t-15/16)*(1-t)^6 +
        12911480076032*(t-15/16)^2*(1-t)^5 +
        40103962234880*(t-15/16)^3*(1-t)^4 +
        70027004477440*(t-15/16)^4*(1-t)^3 +
        68293031362560*(t-15/16)^5*(1-t)^2 +
        34874916339712*(t-15/16)^6*(1-t) +
        7284532969472*(t-15/16)^7 := by positivity
    _ = _ := by ring

lemma carbonCoeff2 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 4271300*t^7 - 11022875*t^5 + 10676200*t^3 - 35200*t^2 - 5782288*t + 1920000 := by
  rcases le_total t (1/2) with h0|h0
  · exact carbonCoeff2_0 ht h0
  rcases le_total t (3/4) with h1|h1
  · exact carbonCoeff2_1 h0 h1
  rcases le_total t (15/16) with h2|h2
  · exact carbonCoeff2_2 h1 h2
  exact carbonCoeff2_3 h2 ht'

set_option maxHeartbeats 750000 in
lemma carbonCoeff3_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ 16051975*t^7 - 42183300*t^5 + 41199600*t^3 + 499200*t^2 - 23129152*t + 7680000 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 983040000*(1/2-t)^7 +
        5401014272*t*(1/2-t)^6 +
        11778220032*t^2*(1/2-t)^5 +
        12941479680*t^3*(1/2-t)^4 +
        7597603840*t^4*(1/2-t)^3 +
        2386026480*t^5*(1/2-t)^2 +
        378865632*t^6*(1/2-t) +
        25261047*t^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 750000 in
lemma carbonCoeff3_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 3/4) :
    0 ≤ 16051975*t^7 - 42183300*t^5 + 41199600*t^3 + 499200*t^2 - 23129152*t + 7680000 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (3/4:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 3233414016*(3/4-t)^7 +
        9703446720*(t-1/2)*(3/4-t)^6 +
        10905055584*(t-1/2)^2*(3/4-t)^5 +
        14681959280*(t-1/2)^3*(3/4-t)^4 +
        28321950120*(t-1/2)^4*(3/4-t)^3 +
        28948077156*(t-1/2)^5*(3/4-t)^2 +
        12944373010*(t-1/2)^6*(3/4-t) +
        2087361549*(t-1/2)^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 750000 in
lemma carbonCoeff3_2 {t : ℝ} (hlo : 3/4 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 16051975*t^7 - 42183300*t^5 + 41199600*t^3 + 499200*t^2 - 23129152*t + 7680000 := by
  have ha : 0 ≤ t-3/4 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 2087361549*(1-t)^7 +
        16278688676*(t-3/4)*(1-t)^6 +
        48953971152*(t-3/4)^2*(1-t)^5 +
        68957674560*(t-3/4)^3*(1-t)^4 +
        43852230400*(t-3/4)^4*(1-t)^3 +
        9363508224*(t-3/4)^5*(1-t)^2 +
        1628860416*(t-3/4)^6*(1-t) +
        1938604032*(t-3/4)^7 := by positivity
    _ = _ := by ring

lemma carbonCoeff3 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 16051975*t^7 - 42183300*t^5 + 41199600*t^3 + 499200*t^2 - 23129152*t + 7680000 := by
  rcases le_total t (1/2) with h0|h0
  · exact carbonCoeff3_0 ht h0
  rcases le_total t (3/4) with h1|h1
  · exact carbonCoeff3_1 h0 h1
  exact carbonCoeff3_2 h1 ht'

set_option maxHeartbeats 750000 in
lemma carbonCoeff4_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ 3238075*t^7 - 9114675*t^5 + 9171000*t^3 + 604800*t^2 - 5782288*t + 1920000 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 245760000*(1/2-t)^7 +
        1350253568*t*(1/2-t)^6 +
        2959915008*t^2*(1/2-t)^5 +
        3294107520*t^3*(1/2-t)^4 +
        1980751360*t^4*(1/2-t)^3 +
        647456820*t^5*(1/2-t)^2 +
        110716008*t^6*(1/2-t) +
        8562543*t^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 750000 in
lemma carbonCoeff4_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 3238075*t^7 - 9114675*t^5 + 9171000*t^3 + 604800*t^2 - 5782288*t + 1920000 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 8562543*(1-t)^7 +
        9159594*(t-1/2)*(1-t)^6 +
        38118336*(t-1/2)^2*(1-t)^5 +
        248368400*(t-1/2)^3*(1-t)^4 +
        426832240*(t-1/2)^4*(1-t)^3 +
        245430048*(t-1/2)^5*(1-t)^2 +
        30931584*(t-1/2)^6*(1-t) +
        4724736*(t-1/2)^7 := by positivity
    _ = _ := by ring

lemma carbonCoeff4 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 3238075*t^7 - 9114675*t^5 + 9171000*t^3 + 604800*t^2 - 5782288*t + 1920000 := by
  rcases le_total t (1/2) with h0|h0
  · exact carbonCoeff4_0 ht h0
  exact carbonCoeff4_1 h0 ht'

set_option maxHeartbeats 750000 in
lemma carbonCoeff5_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ 541525*t^7 - 1817550*t^5 + 2010525*t^3 + 271200*t^2 - 1445572*t + 480000 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 61440000*(1/2-t)^7 +
        337563392*t*(1/2-t)^6 +
        743818752*t^2*(1/2-t)^5 +
        838211280*t^3*(1/2-t)^4 +
        515525440*t^4*(1/2-t)^3 +
        175015080*t^5*(1/2-t)^2 +
        32505552*t^6*(1/2-t) +
        3041517*t^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 750000 in
lemma carbonCoeff5_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 541525*t^7 - 1817550*t^5 + 2010525*t^3 + 271200*t^2 - 1445572*t + 480000 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 3041517*(1-t)^7 +
        10075686*(t-1/2)*(1-t)^6 +
        40435884*(t-1/2)^2*(1-t)^5 +
        135917000*(t-1/2)^3*(1-t)^4 +
        216972160*(t-1/2)^4*(1-t)^3 +
        156611712*(t-1/2)^5*(1-t)^2 +
        46749696*(t-1/2)^6*(1-t) +
        5136384*(t-1/2)^7 := by positivity
    _ = _ := by ring

lemma carbonCoeff5 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 541525*t^7 - 1817550*t^5 + 2010525*t^3 + 271200*t^2 - 1445572*t + 480000 := by
  rcases le_total t (1/2) with h0|h0
  · exact carbonCoeff5_0 ht h0
  exact carbonCoeff5_1 h0 ht'

set_option maxHeartbeats 750000 in
lemma carbonCoeff6_0 {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 1/2) :
    0 ≤ 64825*t^7 - 313275*t^5 + 432075*t^3 + 97800*t^2 - 361393*t + 120000 := by
  have hb : 0 ≤ (1/2:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 15360000*(1/2-t)^7 +
        84390848*t*(1/2-t)^6 +
        186914688*t^2*(1/2-t)^5 +
        213223920*t^3*(1/2-t)^4 +
        133965760*t^4*(1/2-t)^3 +
        47144820*t^5*(1/2-t)^2 +
        9539688*t^6*(1/2-t) +
        1085373*t^7 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 750000 in
lemma carbonCoeff6_1 {t : ℝ} (hlo : 1/2 ≤ t) (hhi : t ≤ 1) :
    0 ≤ 64825*t^7 - 313275*t^5 + 432075*t^3 + 97800*t^2 - 361393*t + 120000 := by
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr hlo
  have hb : 0 ≤ (1:ℝ)-t := sub_nonneg.mpr hhi
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1 by norm_num)
  calc
    0 ≤ 1085373*(1-t)^7 +
        5655534*(t-1/2)*(1-t)^6 +
        23839896*(t-1/2)^2*(1-t)^5 +
        69005600*(t-1/2)^3*(1-t)^4 +
        108749440*(t-1/2)^4*(1-t)^3 +
        88681728*(t-1/2)^5*(1-t)^2 +
        34727424*(t-1/2)^6*(1-t) +
        5124096*(t-1/2)^7 := by positivity
    _ = _ := by ring

lemma carbonCoeff6 {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 64825*t^7 - 313275*t^5 + 432075*t^3 + 97800*t^2 - 361393*t + 120000 := by
  rcases le_total t (1/2) with h0|h0
  · exact carbonCoeff6_0 ht h0
  exact carbonCoeff6_1 h0 ht'

set_option maxHeartbeats 1700000 in
lemma carbonA {t u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) :
    0 ≤ 1423*t^7*u^3/9600 - 419*t^7*u^2/800 - 917*t^7*u/1600 + 39*t^7/32 + 1837*t^5*u^2/3200 + 963*t^5*u/800 - 4933*t^5/1600 - 3763*t^3*u/3200 + 2381*t^3/800 + t^2*u/2 - 37*t^2/400 - 361393*t/240000 + 1/2 := by
  have h0 := carbonCoeff0 ht ht'
  have h1 := carbonCoeff1 ht ht'
  have h2 := carbonCoeff2 ht ht'
  have h3 := carbonCoeff3 ht ht'
  have hhi : 0 ≤ (1/4-u) := sub_nonneg.mpr hu'
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 1/64 by norm_num)
  calc
    0 ≤ (1/240000)*(292500*t^7 - 739950*t^5 + 714300*t^3 - 22200*t^2 - 361393*t + 120000)*(1/4-u)^3 +
        (1/320000)*(1124150*t^7 - 2863500*t^5 + 2763125*t^3 - 48800*t^2 - 1445572*t + 480000)*u*(1/4-u)^2 +
        (1/1280000)*(4271300*t^7 - 11022875*t^5 + 10676200*t^3 - 35200*t^2 - 5782288*t + 1920000)*u^2*(1/4-u) +
        (1/15360000)*(16051975*t^7 - 42183300*t^5 + 41199600*t^3 + 499200*t^2 - 23129152*t + 7680000)*u^3 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 1700000 in
lemma carbonB {t u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 1/4 ≤ u) (hu' : u ≤ 1) :
    0 ≤ 1423*t^7*u^3/9600 - 419*t^7*u^2/800 - 917*t^7*u/1600 + 39*t^7/32 + 1837*t^5*u^2/3200 + 963*t^5*u/800 - 4933*t^5/1600 - 3763*t^3*u/3200 + 2381*t^3/800 + t^2*u/2 - 37*t^2/400 - 361393*t/240000 + 1/2 := by
  have h0 := carbonCoeff3 ht ht'
  have h1 := carbonCoeff4 ht ht'
  have h2 := carbonCoeff5 ht ht'
  have h3 := carbonCoeff6 ht ht'
  have hhi : 0 ≤ (1-u) := sub_nonneg.mpr hu'
  have hlo : 0 ≤ (u-1/4) := sub_nonneg.mpr hu
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 27/64 by norm_num)
  calc
    0 ≤ (1/15360000)*(16051975*t^7 - 42183300*t^5 + 41199600*t^3 + 499200*t^2 - 23129152*t + 7680000)*(1-u)^3 +
        (1/1280000)*(3238075*t^7 - 9114675*t^5 + 9171000*t^3 + 604800*t^2 - 5782288*t + 1920000)*(u-1/4)*(1-u)^2 +
        (1/320000)*(541525*t^7 - 1817550*t^5 + 2010525*t^3 + 271200*t^2 - 1445572*t + 480000)*(u-1/4)^2*(1-u) +
        (1/240000)*(64825*t^7 - 313275*t^5 + 432075*t^3 + 97800*t^2 - 361393*t + 120000)*(u-1/4)^3 := by positivity
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
lemma carbon_panel {t u p z : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hp : p = (1-u*t^2)/4) (hz : z = (1-2*p-t^2)/2) :
    t * (7407/10000 + 37/400*t + (198/25*(p*z) + 502/25*(p*(z^2-p^2/3)) + 39/4*(z^3-3/5*z*p^2))) ≤ 1-2*p := by
  have h : 0 ≤ 1423*t^7*u^3/9600 - 419*t^7*u^2/800 - 917*t^7*u/1600 + 39*t^7/32 + 1837*t^5*u^2/3200 + 963*t^5*u/800 - 4933*t^5/1600 - 3763*t^3*u/3200 + 2381*t^3/800 + t^2*u/2 - 37*t^2/400 - 361393*t/240000 + 1/2 := by
    rcases le_total u (1/4) with h|h
    · exact carbonA ht ht' hu h
    · exact carbonB ht ht' h hu'
  subst z p
  linarith only [h]

set_option maxHeartbeats 800000 in
lemma carbon_scale {r s L X p z : ℝ} (hr : 0 < L)
    (hp : p=r*s/L^2) (hz : z=X/L^2) :
    L*(198/25*(p*z) + 502/25*(p*(z^2-p^2/3)) + 39/4*(z^3-3/5*z*p^2)) =
      198/25*((r*s*X)/L^3) +
         502/25*((r*s*(X^2-r^2*s^2/3))/L^5) +
         39/4*((X^3-3/5*X*r^2*s^2)/L^5) := by
  subst z p
  field_simp
  <;> ring

lemma carbon_nonneg {N : ℕ} (x : Fin N → E3) (hx : ∀ i, 0 < ‖x i‖) :
    0 ≤ ∑ i, ∑ j,
        (198/25*((‖x i‖*‖x j‖*⟪x i,x j⟫)/(‖x i‖+‖x j‖)^3) +
         502/25*((‖x i‖*‖x j‖*(⟪x i,x j⟫^2-‖x i‖^2*‖x j‖^2/3))/(‖x i‖+‖x j‖)^5) +
         39/4*((⟪x i,x j⟫^3-3/5*⟪x i,x j⟫*‖x i‖^2*‖x j‖^2)/(‖x i‖+‖x j‖)^5)) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (tensor1 x hx)) (mul_nonneg (by norm_num) (tensor2 x hx)))
    (mul_nonneg (by norm_num) (tensor3 x hx))

set_option maxHeartbeats 800000 in
lemma carbon_diag (x : E3) (hx : 0 < ‖x‖) :
    198/25*((‖x‖*‖x‖*⟪x,x⟫)/(‖x‖+‖x‖)^3) +
         502/25*((‖x‖*‖x‖*(⟪x,x⟫^2-‖x‖^2*‖x‖^2/3))/(‖x‖+‖x‖)^5) +
         39/4*((⟪x,x⟫^3-3/5*⟪x,x⟫*‖x‖^2*‖x‖^2)/(‖x‖+‖x‖)^5) = 2*(1469/1920)*‖x‖ := by
  rw [real_inner_self_eq_norm_sq]
  field_simp
  <;> ring

set_option maxHeartbeats 800000 in
lemma carbon_pair {K C b : ℝ} (hk : K ≤ 7407/10000) (hb : 0 < b)
    (hc : C^2 ≤ 2*b*(2083/2500-K))
    (x y : E3) (hd : 0 < dist x y) :
    K*(‖x‖+‖y‖) + 2*C + (
      198/25*((‖x‖*‖y‖*⟪x,y⟫)/(‖x‖+‖y‖)^3) +
         502/25*((‖x‖*‖y‖*(⟪x,y⟫^2-‖x‖^2*‖y‖^2/3))/(‖x‖+‖y‖)^5) +
         39/4*((⟪x,y⟫^3-3/5*⟪x,y⟫*‖x‖^2*‖y‖^2)/(‖x‖+‖y‖)^5)) ≤
      (‖x‖^2+‖y‖^2+2*b)/dist x y := by
  have ht : dist x y ≤ ‖x‖+‖y‖ := dist_le_norm_add_norm x y
  have hl := hd.trans_le ht
  have ha : |‖x‖-‖y‖| ≤ dist x y := abs_norm_sub_norm_le x y
  have hu : (‖x‖-‖y‖)^2/(dist x y)^2 ≤ 1 :=
    (div_le_one (by positivity)).mpr (sq_le_sq.mpr (by rwa [abs_of_pos hd]))
  have hi : 2*⟪x,y⟫ = ‖x‖^2+‖y‖^2-(dist x y)^2 := by
    rw [dist_eq_norm, norm_sub_sq_real]
    ring
  obtain ⟨a,b,c⟩ := point_ratios hl hd rfl hi
  have hlo := div_nonneg hd.le hl.le
  have hhi := (div_le_one hl).mpr ht
  have f := carbon_panel hlo hhi (by positivity) hu a b
  have o := pair_energy_scale hl rfl c (carbon_scale hl rfl rfl) f
  have h := distance_charge hd hb hc
  apply (le_div_iff₀ hd).mpr
  linarith only [o,h,mul_nonneg (sub_nonneg.mpr hk) (mul_nonneg (sub_nonneg.mpr ht) hd.le)]

set_option maxHeartbeats 800000 in
lemma carbon_geometry {n Z : ℕ} (hn : 0 < n) {b D c : ℝ} (hb : 0 < b)
    (hk : ((Z:ℝ)+1469/1920-D)/n ≤ 7407/10000)
    (hc : (c/n)^2 ≤ 2*b*(2083/2500-((Z:ℝ)+1469/1920-D)/n))
    (x : Fin (n+1) → E3) (hx : ∀ i, 0 < ‖x i‖) (hinj : Function.Injective x) :
    ((Z:ℝ)-D) * (∑ i, ‖x i‖) + c*((n:ℝ)+1) ≤
      (∑ i, (‖x i‖^2+b)*∑ j, 1/dist (x i) (x j)) := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have q := sum_geom (h:=1469/1920) (k:=((Z:ℝ)+1469/1920-D)/n) (b:=b) (c:=2*(c/n)) x
    (fun i j =>
      198/25*((‖x i‖*‖x j‖*⟪x i,x j⟫)/(‖x i‖+‖x j‖)^3) +
         502/25*((‖x i‖*‖x j‖*(⟪x i,x j⟫^2-‖x i‖^2*‖x j‖^2/3))/(‖x i‖+‖x j‖)^5) +
         39/4*((⟪x i,x j⟫^3-3/5*⟪x i,x j⟫*‖x i‖^2*‖x j‖^2)/(‖x i‖+‖x j‖)^5))
    (fun i => carbon_diag (x i) (hx i)) (carbon_nonneg x hx)
    (fun i j h => carbon_pair hk hb hc (x i) (x j) (dist_pos.mpr (hinj.ne h)))
  refine le_trans (le_of_eq ?_) q
  push_cast
  field_simp
  <;> ring

end Deletion
end

section
open BigOperators MeasureTheory
open OMA.S_ionization_energy_exceeds_electron_affinity

namespace Deletion

set_option maxHeartbeats 800000 in
lemma weighted_potential {n Z : ℕ} {b D J δ c : ℝ} (_hn : 0 < n)
    (_hb : 0 < b)
    (hw : ∀ (x : Fin (n+1) → E3), (∀ i, 0 < ‖x i‖) → Function.Injective x →
      ((Z:ℝ)-D) * (∑ i, ‖x i‖) + (c+J)*((n:ℝ)+1) ≤
        (∑ i, (‖x i‖^2+b)*∑ j, 1/dist (x i) (x j)))
    (ht : ∀ (x : Fin (n+1) → E3) {R S : ℝ}, R = ∑ i, ‖x i‖^2 →
      S = R + ((n:ℝ)+1)*b →
      D*(∑ i, ‖x i‖) ≤ J*((n:ℝ)+1) + δ*S + R/S/2)
    (x : Fin (n+1) → E3) (hx : ∀ i, 0 < ‖x i‖) (hinj : Function.Injective x)
    {R S : ℝ} (hr : R = ∑ i, ‖x i‖^2)
    (hs : S = R + ((n:ℝ)+1)*b) :
    (∑ i, (‖x i‖^2+b)*coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) (x ∘ i.succAbove)) +
      c*((n:ℝ)+1) ≤
    S*(coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) x + δ) + R/S/2 +
      b*(Z:ℝ)*(∑ i, 1/‖x i‖) := by
  let V := fun y : Fin (n+1) → E3 => coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) y
  have e (i : Fin (n+1)) :
      (‖x i‖^2+b)*(∑ j, 1/dist (x i) (x j)) =
      (‖x i‖^2+b)*V x -
        (‖x i‖^2+b)*coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) (x ∘ i.succAbove) +
        (Z:ℝ)*‖x i‖ + b*(Z:ℝ)*(1/‖x i‖) := by
    unfold V
    rw [← mul_sub, omit_coulomb_diff]
    have hi := hx i
    generalize (∑ j, 1/dist (x i) (x j)) = W
    field_simp
    ring

  have a := hw x hx hinj
  have ev := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => e i
  rw [ev, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, ← hr, ← hs] at a
  unfold V at a

  linarith only [a,ht x hr hs]

set_option maxHeartbeats 1300000 in
lemma weighted_energy {n Z : ℕ} {b D J δ : ℝ} (hn : 0 < n)
    (hz : (0:ℝ) < Z) (hb : b = 68/(25*(Z:ℝ)^2))
   
    (hw : ∀ (x : Fin (n+1) → E3), (∀ i, 0 < ‖x i‖) → Function.Injective x →
      ((Z:ℝ)-D) * (∑ i, ‖x i‖) + ((11/25+(107/50/((n:ℝ)+1)))+J)*((n:ℝ)+1) ≤
        (∑ i, (‖x i‖^2+b)*∑ j, 1/dist (x i) (x j)))
    (ht : ∀ (x : Fin (n+1) → E3) {R S : ℝ}, R = ∑ i, ‖x i‖^2 →
      S = R + ((n:ℝ)+1)*b →
      D*(∑ i, ‖x i‖) ≤ J*((n:ℝ)+1) + δ*S + R/S/2)
    {f g : (Fin (n+1) → E3) → ℂ} (hf : ContDiff ℝ 1 f) {E : ℝ}
    (hg : ∀ x, g x = √(∑ i, (‖x i‖^2+b)) • f x)
    (x : (Fin (n+1) → E3)) (hx : ∀ i, 0 < ‖x i‖) (hinj : Function.Injective x) :
    let e {N : ℕ} (i : Fin N) (α : Fin 3) : (Fin N → E3) := Pi.single i (EuclideanSpace.single α 1);
    let kin {N : ℕ} (i : Fin N) (f : (Fin N → E3) → ℂ) (x : (Fin N → E3)) : ℝ := ∑ α, ‖fderiv ℝ f x (e i α)‖ ^ 2;
    let term (f : (Fin (n+1) → E3) → ℂ) (i : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℝ := 1/2*((‖x i‖^2+b)*kin i f x) - b*(Z:ℝ)*(1/‖x i‖*‖f x‖^2) + (11/25+(107/50/((n:ℝ)+1)))*‖f x‖^2 + 1/2*(∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x (e i a));
    let omission (f : (Fin (n+1) → E3) → ℂ) (E : ℝ) (i : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℝ := (‖x i‖^2+b)*((1/2:ℝ)*(∑ j : Fin n, kin (i.succAbove j) f x) + coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) (x ∘ i.succAbove)*‖f x‖^2 - E*‖f x‖^2);
    (∑ i, (omission f E i x + term f i x)) ≤
      ((1/2:ℝ)*(∑ i, kin i g x) + coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) x*‖g x‖^2 - (E-δ)*‖g x‖^2) := by
  intro e kin term omission
  let K (i : Fin (n+1)) := kin i f x
  let G (i : Fin (n+1)) := kin i g x
  let V (i : Fin (n+1)) := coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) (x ∘ i.succAbove)
  let Y (i : Fin (n+1)) := ∑ a : Fin 3, x i a*fderiv ℝ (fun y => ‖f y‖^2) x (e i a)
  let S := ∑ i, (‖x i‖^2+b)
  have hb' : 0 < b := by rw [hb]; positivity
  have hS : S = (∑ i, ‖x i‖^2) + ((n:ℝ)+1)*b := by
    simp only [S,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hK (i : Fin (n+1)) :
      S*K i + Y i + (‖x i‖^2/S)*‖f x‖^2 ≤ G i := by
    unfold G
    rw [funext hg]
    exact kinetic_single hb' hf x rfl i
  have hV := weighted_potential hn hb' hw ht x hx hinj rfl hS
  have q := total_balance (w:=fun i => ‖x i‖^2+b) (r:=fun i => ‖x i‖^2) (U:=fun i => 1/‖x i‖)
    (V:=V) (K:=K) (G:=G) (D:=Y) (z:=(Z:ℝ)) (b:=b) (c:=(11/25+(107/50/((n:ℝ)+1)))) (m:=‖f x‖^2)
    (E:=E) (S:=S) (P:=coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) x + δ) rfl (sq_nonneg _)
    (by push_cast; exact hV) hK
  have hm : ‖g x‖^2 = S*‖f x‖^2 := by
    rw [hg,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (radial_total_pos hb' x).le]
  have eq (i : Fin (n+1)) : (∑ j : Fin n, kin (i.succAbove j) f x) = (∑ j, K j)-K i :=
    omit_one K i
  simp only [omission,eq,hm]
  refine q.trans_eq ?_
  unfold G
  ring

set_option maxHeartbeats 1300000 in
lemma weighted_spin {n Z : ℕ} {b D J δ : ℝ} (hn : 0 < n)
    (hz : (0:ℝ) < Z) (hb : b = 68/(25*(Z:ℝ)^2))
    (hw : ∀ (x : Fin (n+1) → E3), (∀ i, 0 < ‖x i‖) → Function.Injective x →
      ((Z:ℝ)-D) * (∑ i, ‖x i‖) + ((11/25+(107/50/((n:ℝ)+1)))+J)*((n:ℝ)+1) ≤
        (∑ i, (‖x i‖^2+b)*∑ j, 1/dist (x i) (x j)))
    (ht : ∀ (x : Fin (n+1) → E3) {R S : ℝ}, R = ∑ i, ‖x i‖^2 →
      S = R + ((n:ℝ)+1)*b →
      D*(∑ i, ‖x i‖) ≤ J*((n:ℝ)+1) + δ*S + R/S/2)
    {g : (Fin (n+1) → E3) → ℂ} {u : (Fin (n+1) → Fin 2) → (Fin (n+1) → E3) → ℂ}
    (h : Admissible u) (s : Fin (n+1) → Fin 2) (hg : ContDiff ℝ 1 g) (hd : HasCompactSupport g)
    {E : ℝ}
    (he : ∀ x, g x = √(∑ i, (‖x i‖^2+b)) • u s x) :
    let e {N : ℕ} (i : Fin N) (α : Fin 3) : (Fin N → E3) := Pi.single i (EuclideanSpace.single α 1);
    let kin {N : ℕ} (i : Fin N) (f : (Fin N → E3) → ℂ) (x : (Fin N → E3)) : ℝ := ∑ α, ‖fderiv ℝ f x (e i α)‖ ^ 2;
    let omission (f : (Fin (n+1) → E3) → ℂ) (E : ℝ) (i : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℝ := (‖x i‖^2+b)*((1/2:ℝ)*(∑ j : Fin n, kin (i.succAbove j) f x) + coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) (x ∘ i.succAbove)*‖f x‖^2 - E*‖f x‖^2);
    (∑ i, ∫ x, omission (u s) E i x) ≤
    ∫ x, ((1/2:ℝ)*(∑ i, kin i g x) + coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) x*‖g x‖^2 - (E-δ)*‖g x‖^2) := by
  intro e kin omission
  let term (f : (Fin (n+1) → E3) → ℂ) (i : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℝ := 1/2*((‖x i‖^2+b)*kin i f x) - b*(Z:ℝ)*(1/‖x i‖*‖f x‖^2) + (11/25+(107/50/((n:ℝ)+1)))*‖f x‖^2 + 1/2*(∑ a : Fin 3, x i a * fderiv ℝ (fun y => ‖f y‖^2) x (e i a))
  have hb' : 0 < b := by rw [hb]; positivity
  have q (i : Fin (n+1)) : Integrable (omission (u s) E i) :=
    omit_weight_int (h.1 s).1 (h.1 s).2 i (Z:ℝ) E hb'.le
  have sc : (∀ i, Integrable (term (u s) i)) ∧ 0 ≤ ∑ i, ∫ x, term (u s) i x :=
    by_spin_charge h s hz hb
  obtain ⟨r,rn⟩ := sc
  have z (i : Fin (n+1)) : Integrable (fun x => omission (u s) E i x + term (u s) i x) :=
    (q i).fun_add (r i)
  refine le_trans (b:= ∫ x, ∑ i, (omission (u s) E i x + term (u s) i x)) ?_ ?_
  · rw [integral_finsetSum _ (fun i _ => z i)]
    simp_rw [fun i => integral_add (q i) (r i)]
    rw [Finset.sum_add_distrib]
    exact le_add_of_nonneg_right rn
  · refine integral_mono_ae (integrable_finsetSum _ fun i _ => z i) (residual hg hd (Z:ℝ) (E-δ)).1 ?_
    filter_upwards [collision_free (N:=n+1)] with x hx
    exact weighted_energy hn hz hb hw ht (h.1 s).1 he x hx.1 hx.2

set_option maxHeartbeats 1300000 in
lemma weighted_trial {n Z : ℕ} {b D J δ : ℝ} (hn : 0 < n)
    (hz : (0:ℝ) < Z) (hb : b = 68/(25*(Z:ℝ)^2))
    (hw : ∀ (x : Fin (n+1) → E3), (∀ i, 0 < ‖x i‖) → Function.Injective x →
      ((Z:ℝ)-D) * (∑ i, ‖x i‖) + ((11/25+(107/50/((n:ℝ)+1)))+J)*((n:ℝ)+1) ≤
        (∑ i, (‖x i‖^2+b)*∑ j, 1/dist (x i) (x j)))
    (ht : ∀ (x : Fin (n+1) → E3) {R S : ℝ}, R = ∑ i, ‖x i‖^2 →
      S = R + ((n:ℝ)+1)*b →
      D*(∑ i, ‖x i‖) ≤ J*((n:ℝ)+1) + δ*S + R/S/2)
    {ψ : (Fin (n+1) → Fin 2) → (Fin (n+1) → E3) → ℂ} (h : Admissible ψ) :
    (atomEnergy n Z-δ) * normSq ψ ≤ kinetic ψ + potential (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) ψ := by
  let e {N : ℕ} (i : Fin N) (α : Fin 3) : (Fin N → E3) := Pi.single i (EuclideanSpace.single α 1)
  let kin {N : ℕ} (i : Fin N) (f : (Fin N → E3) → ℂ) (x : (Fin N → E3)) : ℝ := ∑ α, ‖fderiv ℝ f x (e i α)‖ ^ 2
  let omission (f : (Fin (n+1) → E3) → ℂ) (E : ℝ) (i : Fin (n+1)) (x : (Fin (n+1) → E3)) : ℝ := (‖x i‖^2+b)*((1/2:ℝ)*(∑ j : Fin n, kin (i.succAbove j) f x) + coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) (x ∘ i.succAbove)*‖f x‖^2 - E*‖f x‖^2)
  have hb' : 0 < b := by rw [hb]; positivity
  obtain ⟨φ, a, he⟩ := divide_trial h hb'
  have pos : 0 ≤ ∑ i, ∑ s, ∫ x, omission (φ s) (atomEnergy n Z) i x := by
    apply Finset.sum_nonneg
    intro i _
    exact omit_weight_positive a Z i hb'.le
  rw [Finset.sum_comm] at pos
  have r (s) : (∑ i, ∫ x, omission (φ s) (atomEnergy n Z) i x) ≤
      ∫ x, ((1/2:ℝ)*(∑ i, kin i (ψ s) x) + coulomb (fun _ : Fin 1 => (Z:ℝ)) (fun _ => 0) x*
        ‖ψ s x‖^2 - (atomEnergy n Z-δ)*‖ψ s x‖^2) :=
    weighted_spin hn hz hb hw ht a s (h.1 s).1 (h.1 s).2 (he s)
  have el := pos.trans (Finset.sum_le_sum fun s _ => r s)
  have ev := Finset.sum_congr (s₁:=Finset.univ) rfl fun s _ =>
    (residual (h.1 s).1 (h.1 s).2 (Z:ℝ) (atomEnergy n Z-δ)).2
  unfold kin e at el
  rw [ev, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at el
  exact sub_nonneg.mp el

set_option maxHeartbeats 800000 in
/-- Scalar conditions giving an affinity bound, including zero. -/
lemma weighted_transfer {n Z : ℕ} {b D J δ : ℝ} (hn : 0 < n)
    (hz : (0:ℝ) < Z) (hb : b = 68/(25*(Z:ℝ)^2))
    (hw : ∀ (x : Fin (n+1) → E3), (∀ i, 0 < ‖x i‖) → Function.Injective x →
      ((Z:ℝ)-D) * (∑ i, ‖x i‖) + ((11/25+(107/50/((n:ℝ)+1)))+J)*((n:ℝ)+1) ≤
        (∑ i, (‖x i‖^2+b)*∑ j, 1/dist (x i) (x j)))
    (ht : ∀ (x : Fin (n+1) → E3) {R S : ℝ}, R = ∑ i, ‖x i‖^2 →
      S = R + ((n:ℝ)+1)*b →
      D*(∑ i, ‖x i‖) ≤ J*((n:ℝ)+1) + δ*S + R/S/2) :
    atomEnergy n Z - atomEnergy (n+1) Z ≤ δ := by
  rw [sub_le_comm]
  obtain ⟨ψ,h,hp⟩ := has_trial (n+1)
  unfold atomEnergy groundEnergy
  apply le_csInf
  · exact ⟨_,ψ,h,hp,rfl⟩
  refine trial_bound (Z:=Z) (N:=n+1) (fun _ h' _ => ?_)
  exact weighted_trial hn hz hb hw ht h'

set_option maxHeartbeats 800000 in
lemma scalar_sum {n : ℕ} {b D J δ : ℝ} (hb : 0 < b)
    (ht : ∀ r : ℝ, D*r ≤ J + δ*(r^2+b))
    (x : Fin (n+1) → E3) {R S : ℝ} (hr : R = ∑ i, ‖x i‖^2)
    (hs : S = R + ((n:ℝ)+1)*b) :
    D*(∑ i, ‖x i‖) ≤ J*((n:ℝ)+1) + δ*S + R/S/2 := by
  have v := Finset.sum_le_sum (s:=Finset.univ) fun i _ => ht ‖x i‖
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    ← hr, ← hs] at v
  have hR : 0 ≤ R := by rw [hr]; positivity
  have hS : R ≤ S := by rw [hs]; exact le_add_of_nonneg_right (by positivity)
  have j : 0 ≤ R/S/2 := by have : 0 ≤ S := hR.trans hS; positivity
  linarith only [v,j]

/-- Scalar conditions giving an affinity bound, including zero. -/
lemma principal_transfer {n Z : ℕ} {b D J δ : ℝ} (hn : 0 < n)
    (hz : (0:ℝ) < Z) (hb : b = 68/(25*(Z:ℝ)^2))
    (hk : ((Z:ℝ)+11513/13440-D)/n ≤ 4/5)
    (hc : (((11/25+(107/50/((n:ℝ)+1)))+J)/n)^2 ≤ 2*b*(413/500-((Z:ℝ)+11513/13440-D)/n))
    (_hδ : 0 ≤ δ) (ht : ∀ r : ℝ, D*r ≤ J + δ*(r^2+b)) :
    atomEnergy n Z - atomEnergy (n+1) Z ≤ δ := by
  have h : 0 < b := by rw [hb]; positivity
  exact weighted_transfer (D:=D) (J:=J) hn hz hb
    (geom_cost hn h hk hc) (scalar_sum h ht)

end Deletion
end

section
open BigOperators MeasureTheory
open OMA.S_ionization_energy_exceeds_electron_affinity

namespace Deletion

/-- Further addition cannot decrease the energy in the outer range. -/
lemma no_binding {n Z : ℕ} (hZ : 1 ≤ Z) (hw : 5*Z+5 ≤ 4*n) :
    atomEnergy n Z ≤ atomEnergy (n+1) Z := by
  have hz : (0:ℝ) < Z := Nat.cast_pos.mpr hZ
  have hn : 2 ≤ n := by omega
  have h := outer_cost (n:=n) (by exact_mod_cast hn) hz (by exact_mod_cast hw)
  exact sub_nonpos.mp (principal_transfer (δ:=0) (by omega) hz rfl h.1 h.2 le_rfl
    (fun r => by simp))

set_option maxHeartbeats 800000 in
/-- In the larger range the affinity is strictly below a hydrogen ionization. -/
lemma frontier {n Z : ℕ} (hZ : 1 ≤ Z) (hw : 5*Z+4 ≤ 4*n) :
    atomEnergy n Z - atomEnergy (n+1) Z ≤ 12/25 := by
  have hz : (0:ℝ) < Z := Nat.cast_pos.mpr hZ
  have hn : 2 ≤ n := by omega
  have h := frontier_cost (n:=n) (by exact_mod_cast hn) hz (by exact_mod_cast hw)
  refine principal_transfer (by omega) hz rfl h.1 h.2 (by norm_num) ?_
  intro r
  have c : 0 ≤ 68/(25*(Z:ℝ)^2) := by positivity
  linarith only [sq_nonneg (4*r-1),c]

set_option maxHeartbeats 800000 in
lemma helium_three : atomEnergy 3 2 - atomEnergy 4 2 ≤ 12/25 := by
  refine principal_transfer (n:=3) (Z:=2) (D:=24/25) (J:=12/25)
    (by decide) (by norm_num) rfl (by norm_num) (by norm_num) (by norm_num) ?_
  intro r
  norm_num
  linarith only [sq_nonneg (r-1)]

set_option maxHeartbeats 800000 in
lemma boron_seven : atomEnergy 7 5 - atomEnergy 8 5 ≤ 12/25 := by
  refine principal_transfer (n:=7) (Z:=5) (D:=18/25) (J:=27/100)
    (by decide) (by norm_num) rfl (by norm_num) (by norm_num) (by norm_num) ?_
  intro r
  norm_num
  linarith only [sq_nonneg (4*r-3)]

set_option maxHeartbeats 800000 in
lemma lithium_four : atomEnergy 4 3 - atomEnergy 5 3 ≤ 12/25 := by
  refine weighted_transfer (n:=4) (Z:=3) (D:=11/10) (J:=49/100)
    (by decide) (by norm_num) rfl ?_ ?_
  · exact lithium_geometry (by decide) (by norm_num) (by norm_num) (by norm_num)
  · apply scalar_sum (by norm_num)
    intro r
    norm_num
    linarith only [sq_nonneg (48*r-55)]

set_option maxHeartbeats 800000 in
lemma quadratic_allowance {N : ℕ} {D a c : ℝ}
    (ha : 0 < a) (hd : D^2 ≤ 4*a*c) (x : Fin N → E3) :
    D*(∑ i, ‖x i‖) ≤ a*(∑ i, ‖x i‖^2) + c*N := by
  have h (i : Fin N) : D*‖x i‖ ≤ a*‖x i‖^2+c := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*a by positivity)
    linarith only [hd,sq_nonneg (2*a*‖x i‖-D)]
  have v := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at v
  linarith only [v]

set_option maxHeartbeats 800000 in
/-- On the two sides of R = 5, retain a different part of the
nonnegative derivative term R/(2S). -/
lemma carbon_sum (x : Fin (8+1) → E3) {R S : ℝ} (hr : R = ∑ i, ‖x i‖^2)
    (hs : S = R + (((8:ℕ):ℝ)+1)*(68/(25*(((6:ℕ):ℝ))^2))) :
    21/25*(∑ i, ‖x i‖) ≤ 267/1000*(((8:ℕ):ℝ)+1) + 499/1000*S + R/S/2 := by
  norm_num at hs ⊢
  have hR : 0 ≤ R := by rw [hr]; positivity
  have hS : 0 < S := by linarith only [hs,hR]
  rcases le_total R 5 with small|large
  · have q := quadratic_allowance (D:=21/25) (a:=499/1000+25/284)
      (c:=267/1000+499/1000*(17/225)) (by norm_num) (by norm_num) x
    rw [← hr] at q
    norm_num at q
    have r : 25/284*R ≤ R/S/2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), le_div_iff₀ hS]
      linarith only [mul_le_mul_of_nonneg_left (show S ≤ 142/25 by linarith only [hs,small]) hR]
    linarith only [q,r,hs]
  · have q := quadratic_allowance (D:=21/25) (a:=499/1000)
      (c:=267/1000+499/1000*(17/225)+125/2556) (by norm_num) (by norm_num) x
    rw [← hr] at q
    norm_num at q
    have r : 125/284 ≤ R/S/2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), le_div_iff₀ hS]
      linarith only [hs,large]
    linarith only [q,r,hs]

lemma carbon_eight : atomEnergy 8 6 - atomEnergy 9 6 ≤ 499/1000 := by
  refine weighted_transfer (n:=8) (Z:=6) (D:=21/25) (J:=267/1000)
    (by decide) (by norm_num) rfl ?_ carbon_sum
  exact carbon_geometry (by decide) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 800000 in
/-- Also valid in the range left to H1 and H2.  For Z ≥ 5 this sharpens the
quadratic bound from the parent reduction. -/
lemma general_affinity {n Z : ℕ} (hZ : 2 ≤ Z) (hn : Z ≤ n) :
    atomEnergy n Z - atomEnergy (n+1) Z ≤ (Z:ℝ)*(Z+10)/13 := by
  have hz : (2:ℝ) ≤ Z := by exact_mod_cast hZ
  have hp : (0:ℝ) < Z := by linarith only [hz]
  have h := neutral_cost (n:=n) hz (by exact_mod_cast hn)
  exact principal_transfer (by omega) hp rfl h.1 h.2 (by positivity)
    (neutral_right hz (by exact_mod_cast hn))

end Deletion

end

theorem main : H1 → H2 → OMA.R_ionization_energy_exceeds_electron_affinity_R1.H1 := by
  intro h1 h2 Z n hz hn
  by_cases e : Z = n
  · subst n; exact h1 Z hz
  by_cases w : 5*Z+4 ≤ 4*n
  · exact lt_of_le_of_lt (Deletion.frontier (by omega) w) (by norm_num)
  by_cases z : Z = 2
  · subst Z
    have hn3 : n = 3 := by omega
    subst n
    exact lt_of_le_of_lt Deletion.helium_three (by norm_num)
  by_cases z : Z = 3
  · subst Z
    have hn4 : n = 4 := by omega
    subst n
    exact lt_of_le_of_lt Deletion.lithium_four (by norm_num)
  by_cases p : Z = 5 ∧ n = 7
  · rcases p with ⟨rfl,rfl⟩
    exact lt_of_le_of_lt Deletion.boron_seven (by norm_num)
  by_cases k : Z = 6 ∧ n = 8
  · rcases k with ⟨rfl,rfl⟩
    exact lt_of_le_of_lt Deletion.carbon_eight (by norm_num)
  exact h2 Z n (by omega) (by omega) (by omega) (by omega) (by omega)

end OMA.R_ionization_energy_exceeds_electron_affinity_R1_H1_R1
