import AdS5CFT4.SUSY.HarmonicIntegratedGram
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Actual kernel of the two-site physical one-loop harmonic link
The positive measured squared distance formula turns the
integrated link's zero energy into pointwise rotation invariance.
No assumption on a label-wise supermultiplet decomposition or
positivity of a color-rewired finite-N Hamiltonian. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open MeasureTheory Set Filter
open scoped Classical Interval

def rotationDiff (θ:ℝ)(v:PairFock):PairFock:=physical v-T θ (physical v)

lemma energy_distance (θ:ℝ)(v:PairFock):
    (gram (rotationDiff θ v) (rotationDiff θ v)).re=
      2*(gram v (angular θ v)).re := by
  let u:=physical v
  have E:gram v (angular θ v)=gram u (u-T θ u) := by
    unfold angular
    change gram v (physical ((1-T θ) u))=_
    rw [←physical_Adj]
    rfl
  change (gram (u-T θ u) (u-T θ u)).re=_
  rw [E,gram_sub_left,gram_sub_right,gram_sub_right,rotation_isometry]
  have R:(gram (T θ u) u).re=(gram u (T θ u)).re:=by
    rw [←gram_hermitian u (T θ u)]
    simp [Complex.star_def]
  simp only [Complex.sub_re,R]
  ring

def energyDensity (v:PairFock)(θ:ℝ):ℝ:=
  (gram v (measureW θ • angular θ v)).re

lemma density_continuous(v:PairFock):Continuous (energyDensity v):=
  Complex.continuous_re.comp (weighted_test_continuous (gramRight v) v)

lemma density_read (v:PairFock)(θ:ℝ):
    energyDensity v θ=(measureW θ).re*(gram v (angular θ v)).re := by
  unfold energyDensity
  rw [gram_smul_right,Complex.mul_re,show (measureW θ).im=0 from Complex.ofReal_im _,
    zero_mul,sub_zero]

lemma density_nonneg(v:PairFock){θ:ℝ}(H:θ∈Icc 0 (Real.pi/2)):0≤energyDensity v θ:=by
  rw [density_read]
  exact mul_nonneg (measureW_nonneg H) (angular_nonneg θ v)

lemma density_integral(v:PairFock):
    (∫ θ in (0:ℝ)..Real.pi/2,energyDensity v θ)=(gram v (integratedH v)).re:=by
  have I:=actual_integrated_test (gramRight v) v
  change (∫θ in (0:ℝ)..Real.pi/2,gram v (measureW θ • angular θ v))=gram v (integratedH v) at I
  have H:IntervalIntegrable (fun θ=>gram v (measureW θ • angular θ v)) volume 0 (Real.pi/2):=
    (weighted_test_continuous (gramRight v) v).intervalIntegrable _ _
  rw [←I]
  exact intervalIntegral.intervalIntegral_re H

lemma measureW_pos {θ:ℝ}(H:θ∈Ioo 0 (Real.pi/2)):0<(measureW θ).re:=by
  change 0<2*(Real.cos θ/Real.sin θ)
  apply mul_pos (by norm_num)
  apply div_pos
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,H.1],H.2⟩
  · exact Real.sin_pos_of_pos_of_lt_pi H.1 (by linarith [Real.pi_pos,H.2])

lemma density_strict_pos(v:PairFock){θ:ℝ}(H:θ∈Ioo 0 (Real.pi/2))
    (D:rotationDiff θ v≠0):0<energyDensity v θ:=by
  have P:=gram_positive _ D
  rw [energy_distance] at P
  rw [density_read]
  exact mul_pos (measureW_pos H) (by linarith)

/-- One actual nontrivial rotation anywhere in the interior
    forces strictly positive energy, by a nonempty open
    set of positive scalar energy density. -/
theorem positive_of_rotates(v:PairFock){θ:ℝ}(H:θ∈Ioo 0 (Real.pi/2))
    (D:rotationDiff θ v≠0):0<(gram v (integratedH v)).re:=by
  rw [←density_integral]
  have hp:0<(Real.pi/2):=by positivity
  have C:=density_continuous v
  have hn:0≤ᵐ[volume.restrict (Set.uIoc 0 (Real.pi/2))] energyDensity v:=by
    rw [uIoc_of_le hp.le,EventuallyLE,ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with x hx using density_nonneg v ⟨hx.1.le,hx.2⟩
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hn (C.intervalIntegrable _ _)]
  refine ⟨hp,?_⟩
  let U:=Ioo 0 (Real.pi/2) ∩ energyDensity v ⁻¹' Ioi 0
  have O:IsOpen U:=isOpen_Ioo.inter (isOpen_Ioi.preimage C)
  have M:θ∈U:=⟨H,density_strict_pos v H D⟩
  apply (O.measure_pos volume ⟨θ,M⟩).trans_le
  apply measure_mono
  intro x hx
  exact ⟨Function.mem_support.mpr (show 0<energyDensity v x from hx.2).ne',
    hx.1.1,hx.1.2.le⟩

theorem zero_implies_rotation (v:PairFock)(H: (gram v (integratedH v)).re=0)
    {θ:ℝ}(hθ:θ∈Ioo 0 (Real.pi/2)):T θ (physical v)=physical v :=by
  by_contra E
  have N:rotationDiff θ v≠0:=sub_ne_zero.mpr (Ne.symm E)
  exact (ne_of_gt (positive_of_rotates v hθ N)) H

#print axioms energy_distance
#print axioms positive_of_rotates
#print axioms zero_implies_rotation
end AdS5CFT4.SUSY.HarmonicPair
