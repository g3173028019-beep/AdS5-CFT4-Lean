import AdS5CFT4.Moduli.TrailingVolterra
/-! The horizon-regular solution of the compact retarded problem is constructed,
not postulated. The area weight d ranges from 0 to 4, sharing a real blackening quartic.
d=2 is a fundamental string; d=3 is the Einstein shear benchmark. -/
noncomputable section
namespace AdS5CFT4.Moduli.Trailing.Volterra
open AdS5CFT4.Gauge.ShearVolterra Real Set Filter MeasureTheory
open scoped Topology NNReal BigOperators Interval
variable (d : Fin 5)
def geom (n : ℕ) (x : ℝ) : ℝ:= ∑ j ∈ Finset.range n, x^j
def srcSeed (d : Fin 5) (x : Seg) : ℝ:= geom d.val x/q x
private theorem qpos (x : Seg) : 0<q x:=zero_lt_one.trans_le (q_one x)
theorem seed_bound (x : Seg) : 0 ≤ srcSeed d x ∧ srcSeed d x ≤ 1:=by
  unfold srcSeed; have hx:=x.property.1
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg hx i) (qpos x).le
  · apply (div_le_one (qpos x)).mpr
    have D : d.val ≤ 4:=by omega
    have le := Finset.sum_le_sum_of_subset_of_nonneg (s:=Finset.range d.val) (t:=Finset.range 4) (f:=fun i=> (x:ℝ)^i)
      (Finset.range_subset_range.mpr D) (fun i _ _ => pow_nonneg hx i)
    simpa [geom,q,Finset.sum_range_succ] using le
def affine (s : ℂ) (X : Space) : Space where
  toFun x := s*((srcSeed d x:ℂ) - wintegralOp d.val X x/(q x:ℂ))
  continuous_toFun := by
    have qc : Continuous q := by unfold q; fun_prop
    have sc : Continuous (srcSeed d) := by unfold srcSeed geom; fun_prop (disch:=intro x; exact (qpos x).ne')
    exact continuous_const.mul ((Complex.continuous_ofReal.comp sc).sub
      ((woperator_cont d.val X).div (Complex.continuous_ofReal.comp qc) (fun x =>
        Complex.ofReal_ne_zero.mpr (qpos x).ne')))

theorem aff_diff (s : ℂ) (X Y : Space) :
    ‖affine d s X-affine d s Y‖≤2*‖s‖*‖X-Y‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  change ‖s*(_-wintegralOp d.val X x/_) - s*(_-wintegralOp d.val Y x/_)‖ ≤ _
  rw [show s*((srcSeed d x:ℂ)-wintegralOp d.val X x/(q x:ℂ))-
      s*((srcSeed d x:ℂ)-wintegralOp d.val Y x/(q x:ℂ))=
      -s*(wintegralOp d.val (X-Y) x/(q x:ℂ)) by rw [wop_sub d.val]; ring,
    norm_mul,norm_neg,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (qpos x)]
  calc
    _ ≤ ‖s‖*(2*‖X-Y‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (div_le_self (norm_nonneg _) (q_one _)).trans (wop_bound d.val _ _)
    _ = _ := by ring

theorem contracting {s : ℂ} (h : ‖s‖<1/4) : ContractingWith (1/2:ℝ≥0) (affine d s) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro X Y; rw [dist_eq_norm,dist_eq_norm]
  exact (aff_diff d s X Y).trans (mul_le_mul_of_nonneg_right (by norm_num; linarith) (norm_nonneg _))

def slope (s : ℂ) : Space := if h : ‖s‖<1/4 then (contracting d h).fixedPoint else 0
theorem slope_fixed {s : ℂ} (h : ‖s‖<1/4) : affine d s (slope d s) = slope d s := by
  rw [slope,dif_pos h]; exact (contracting d h).fixedPoint_isFixedPt
theorem slope_unique {s : ℂ} (h : ‖s‖<1/4) {X : Space} (sol : affine d s X=X) : X=slope d s := by
  rw [slope,dif_pos h]; exact (contracting d h).fixedPoint_unique sol

private theorem aff_zero (s : ℂ) : ‖affine d s 0‖≤‖s‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  have t : wintegralOp d.val (0:Space) x = 0 := by
    simp [wintegralOp,wintegrand]
  change ‖s*((srcSeed d x:ℂ)-wintegralOp d.val (0:Space) x/(q x:ℂ))‖≤_
  rw [t,zero_div,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (seed_bound d _).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (seed_bound d x).2

theorem slope_bound (s : ℂ) : ‖slope d s‖≤2*‖s‖ := by
  by_cases h : ‖s‖<1/4
  · have e := (contracting d h).dist_fixedPoint_le (0:Space)
    rw [slope,dif_pos h]
    simpa [dist_eq_norm] using e.trans (show dist (0:Space) (affine d s 0)/(1-((1/2:ℝ≥0):ℝ)) ≤
      2*‖s‖ by norm_num [dist_eq_norm]; linarith [aff_zero d s])
  · rw [slope,dif_neg h,norm_zero]; positivity

def liftSlope (s : ℂ) (x : ℝ) := slope d s (clip x)
def profile (s : ℂ) (x : ℝ) : ℂ := 1-∫ t in x..1, liftSlope d s t

theorem slope_cont (s : ℂ) : Continuous (liftSlope d s) := (slope d s).continuous.comp clipC
theorem profile_horizon (s : ℂ) : profile d s 1=1 := by simp [profile]
theorem profile_deriv (s : ℂ) (x : ℝ) :
    HasDerivAt (profile d s) (liftSlope d s x) x := by
  have h := intervalIntegral.integral_hasDerivAt_left (a:=x) (b:=1) ((slope_cont d s).intervalIntegrable x 1)
    ((slope_cont d s).stronglyMeasurableAtFilter ..) (slope_cont d s).continuousAt
  apply ((hasDerivAt_const x (1:ℂ)).fun_sub h).congr_deriv
  simp

theorem profile_bound (s : ℂ) (x : Seg) : ‖profile d s x - 1‖ ≤ 2*‖s‖ := by
  rw [profile,sub_sub_cancel_left,norm_neg]
  have e := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(x:ℝ)) (b:=1)
    (f:=liftSlope d s) (fun t _ => ((slope d s).norm_coe_le_norm (clip t)).trans (slope_bound d _))
  rw [abs_of_nonneg (sub_nonneg.mpr x.property.2)] at e
  exact e.trans (by nlinarith [mul_nonneg (norm_nonneg s) x.property.1])

theorem UV_tendsto : Tendsto (fun s : ℂ => profile d s 0) (𝓝 0) (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun s => profile_bound d s (0:unitInterval))
  simpa using (continuous_norm.continuousAt (x:=(0:ℂ))).tendsto.const_mul 2

theorem UV_nonzero {s : ℂ} (h : ‖s‖<1/4) : profile d s 0≠0 := by
  intro z; have b := profile_bound d s (0:unitInterval)
  change ‖profile d s 0-1‖≤_ at b; rw [z] at b; norm_num at b; linarith

theorem normalized_horizon_zero_frequency :
    Tendsto (fun s : ℂ => profile d s 1/profile d s 0) (𝓝 0) (𝓝 1) := by
  simp only [profile_horizon d,one_div]; simpa using (UV_tendsto d).inv₀ (one_ne_zero : (1:ℂ)≠0)


#print axioms slope_unique
#print axioms normalized_horizon_zero_frequency
end AdS5CFT4.Moduli.Trailing.Volterra
