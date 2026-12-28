import AdS5CFT4.Localization.ThermalString

/-! # Connected and disconnected heavy-quark free energies at finite temperature
The AdS₅ black factor combines with the actual slope in the NG determinant
to reduce *only the radial integral* to the previously calibrated vacuum
integrand at a new effective slope. The physical contour still has the
thermal shape and separation. This is not an imported AdS₄ thermal result. -/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ThermalString
open VacuumStripMath

def effective (Z t : ℝ) := sqrt (black Z)*turnSlope t
def cost (Z : ℝ) := branchArea (effective Z)
def freeEnergy (Z : ℝ) := 2/Z*(cost Z-1)
def connectedCut (Z ε : ℝ) := 2*((∫ z in ε..Z, gram5 z QuarkPotential.timeTangent
  (QuarkPotential.branchTangent (slope Z (z/Z)))) - sqrt (metric5 ε QuarkPotential.timeTangent QuarkPotential.timeTangent))
def straightCut (ε : ℝ) := 2*((∫ z in ε..1, gram5 z QuarkPotential.timeTangent
  (QuarkPotential.branchTangent 0))-sqrt (metric5 ε QuarkPotential.timeTangent QuarkPotential.timeTangent))

theorem effective_sq {Z t : ℝ} (hZ : Z∈Icc (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) :
    black (Z*t)*(slope Z t)^2=(effective Z t)^2 := by
  have h := interior_scaled hZ ht
  simp only [slope,effective,mul_pow,div_pow,sq_sqrt h.le]
  field_simp [h.ne']

theorem cost_bound {Z t : ℝ} (hZ : Z∈Icc (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) :
    0≤counterDensity t (effective Z t) ∧ counterDensity t (effective Z t) ≤ counterDensity t (turnSlope t) := by
  have b : 0≤black Z := sub_nonneg.mpr (pow_le_one₀ hZ.1 hZ.2)
  have b1 : black Z≤1 := sub_le_self _ (by positivity)
  have a : turnSlope t ≥ effective Z t := by
    unfold effective; exact (mul_le_mul_of_nonneg_right (show sqrt (black Z)≤1 by simpa using sqrt_le_sqrt b1)
      (turnSlope_nonneg t)).trans_eq (one_mul _)
  unfold counterDensity
  constructor
  · apply div_nonneg _ (sq_nonneg _)
    apply sub_nonneg.mpr
    exact (Real.sqrt_one.symm.le).trans (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply sub_le_sub_right
    apply sqrt_le_sqrt
    exact add_le_add_right (sq_le_sq₀ (mul_nonneg (sqrt_nonneg _) (turnSlope_nonneg _)) (turnSlope_nonneg _) |>.2 a) 1

theorem effective_admissible {Z : ℝ} (hZ : Z∈Icc (0:ℝ) 1) : admissible (effective Z) := by
  refine ⟨slope_integrable.const_mul _,?_⟩
  apply slope_admissible.2.mono' (by apply Measurable.aestronglyMeasurable;unfold counterDensity effective black turnSlope;fun_prop)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
  have h := cost_bound hZ ht
  simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2

theorem cost_continuous : ContinuousOn cost (Icc 0 1) := by
  unfold cost branchArea
  apply continuousOn_of_dominated (bound:=fun t ↦ counterDensity t (turnSlope t))
  · intro Z _;apply Measurable.aestronglyMeasurable;unfold counterDensity effective black turnSlope;fun_prop
  · intro Z hZ;filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    have h := cost_bound hZ ht;simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  · exact slope_admissible.2
  · filter_upwards with t;unfold counterDensity effective black;fun_prop

theorem cost_endpoints : cost 0=1-widthConstant ∧ cost 1=0 := by
  constructor
  · convert exact_branch_area using 1
    change branchArea (effective 0)=branchArea turnSlope
    congr 1;funext t;simp [effective,black]
  · simp [cost,branchArea,effective,black,counterDensity]

theorem connected_renormalized {Z : ℝ} (hZ : Z∈Ioo (0:ℝ) 1) :
    Tendsto (connectedCut Z) (𝓝[>] (0:ℝ)) (𝓝 (freeEnergy Z)) := by
  have h := ((physicalCut_limit hZ.1 (effective_admissible (Ioo_subset_Icc_self hZ))).add true_cutoff_term).const_mul 2
  simp only [add_zero] at h
  have htarget : 2*((branchArea (effective Z)-1)/Z)=freeEnergy Z := by unfold freeEnergy cost;ring
  rw [htarget] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hZ.1).filter_mono nhdsWithin_le_nhds] with ε he hε
  have he' : 0<ε := he
  have eq : (∫ z in ε..Z, gram5 z QuarkPotential.timeTangent (QuarkPotential.branchTangent (slope Z (z/Z)))) =
      ∫ z in ε..Z, areaDensity z (effective Z (z/Z)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hε.le
    intro z hz
    have ez := he'.trans hz.1
    have ht : z/Z∈Ioo (0:ℝ) 1 := ⟨div_pos ez hZ.1,(div_lt_one hZ.1).mpr hz.2⟩
    have HE := effective_sq (Ioo_subset_Icc_self hZ) ht
    rw [mul_div_cancel₀ z hZ.1.ne'] at HE
    change gram5 z _ _ = areaDensity z _
    rw [actual_static_density ⟨ez,hz.2.trans hZ.2⟩,area,HE,induced_area ez]
  change 2*(physicalCut Z (effective Z) ε+_) = connectedCut Z ε
  unfold connectedCut physicalCut;rw [eq];ring

theorem disconnected_renormalized : Tendsto straightCut (𝓝[>] (0:ℝ)) (𝓝 (-2)) := by
  have hp : admissible (fun _ ↦ 0) := by simp [admissible,counterDensity]
  have h := ((physicalCut_limit (show (0:ℝ)<1 by norm_num) hp).add true_cutoff_term).const_mul 2
  simp [branchArea,counterDensity] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with ε he h1
  have eq : (∫ z in ε..1,gram5 z QuarkPotential.timeTangent (QuarkPotential.branchTangent 0)) =
      ∫ z in ε..1, areaDensity z 0 := by
    apply intervalIntegral.integral_congr_Ioo_of_le h1.le
    intro z hz
    have ez := (show 0<ε from he).trans hz.1
    change gram5 z _ _=areaDensity z 0
    rw [actual_static_density ⟨ez,hz.2⟩,induced_area ez];simp [area]
  unfold straightCut;rw [eq];unfold physicalCut;ring

theorem short_width_energy : Tendsto (fun Z ↦ width Z*freeEnergy Z) (𝓝[>] (0:ℝ)) (𝓝 (-4*widthConstant^2)) := by
  have hsub : 𝓝[>] (0:ℝ)≤𝓝[Icc 0 1] 0 := by
    apply nhdsWithin_le_iff.mpr
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with z h0 h1 using ⟨le_of_lt h0,h1.le⟩
  have hc := ((cost_continuous 0 (by norm_num : (0:ℝ)∈Icc 0 1)).tendsto.mono_left hsub)
  have HI := (mean_continuous 0 (by norm_num : (0:ℝ)∈Icc 0 1)).tendsto.mono_left hsub
  have h0 : (∫ t in Ioo (0:ℝ) 1,slope 0 t)=widthConstant := by simp [slope,black,widthConstant]
  rw [h0] at HI
  rw [cost_endpoints.1] at hc
  have H := (HI.mul (hc.sub_const 1)).const_mul 4
  have hlim : 4*(widthConstant*(1-widthConstant-1)) = -4*widthConstant^2 := by ring
  rw [hlim] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  unfold width freeEnergy
  field_simp [(show 0<z from hz).ne'] <;> ring

end AdS5CFT4.Localization.ThermalString
