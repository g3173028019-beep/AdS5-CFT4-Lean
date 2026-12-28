import AdS5CFT4.Localization.SurfaceAngularResidue
/-! # Absolute convergence of the complex one-point D3 vertex
The zero of the holomorphic denominator is removable at the level of its
norm for J≥2; the uniform algebraic majorant includes the whole plane. -/
open Real Complex MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.SurfaceVertexBound
open SurfaceAngularResidue
def amp (n:ℕ) (a b:ℝ) (u:ℂ):=
  weight (n+1) ((a:ℂ)+u)/(↑((‖u‖^2+b)^(n+3)):ℂ)
def original (n:ℕ) (a b:ℝ) (w:ℂ):=weight (n+1) w/(↑((‖w-(a:ℂ)‖^2+b)^(n+3)):ℂ)
theorem weight_bound (n:ℕ) (w:ℂ):‖weight (n+1) w‖≤‖w‖^n := by
  by_cases W:w=0
  · simp [weight,W]
  · simp [weight,norm_div,norm_pow,pow_succ,norm_ne_zero_iff.mpr W]
theorem pointwise (n:ℕ) {a b:ℝ} (A:0≤a) (B:0<b) (u:ℂ):
    ‖amp n a b u‖≤(1+a)^n/(min b 1)^(n+3)*(1+‖u‖^2)⁻¹^3 := by
  let t:=‖u‖
  have T:0≤t:=norm_nonneg _
  let c:=min b 1
  have C:0<c:=lt_min B zero_lt_one
  have DC:0<1+t^2:=by positivity
  have D:0<t^2+b:=by positivity
  have U:‖(a:ℂ)+u‖≤(1+a)*(1+t^2):=by
    apply (norm_add_le ..).trans
    rw [Complex.norm_real,Real.norm_of_nonneg A]
    change a+t≤_
    nlinarith [sq_nonneg (t-1/2),mul_nonneg A (sq_nonneg t)]
  have L:c*(1+t^2)≤t^2+b := by
    nlinarith only [show c≤b from min_le_left ..,mul_le_mul_of_nonneg_right (show c≤1 from min_le_right ..) (sq_nonneg t)]
  have P:0<c*(1+t^2):=mul_pos C DC
  rw [amp,norm_div,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (by positivity) _)]
  apply (div_le_div_of_nonneg_right ((weight_bound n _).trans (pow_le_pow_left₀ (norm_nonneg _) U n)) (pow_nonneg D.le _)).trans
  apply (div_le_div_of_nonneg_left (pow_nonneg (by positivity) n) (pow_pos P _) (pow_le_pow_left₀ P.le L _)).trans_eq
  change _=_*(1+t^2)⁻¹^3
  rw [mul_pow,mul_pow,show n+3=n+3 by rfl,pow_add (1+t^2)]
  unfold c;field_simp [C.ne',DC.ne'] <;>ring
theorem L1 (n:ℕ) {a b:ℝ} (A:0≤a) (B:0<b):Integrable (amp n a b) := by
  have H:=integrable_rpow_neg_one_add_norm_sq (μ:=(volume:Measure ℂ)) (r:=6) (by norm_num)
  have I:Integrable (fun u:ℂ ↦(1+‖u‖^2)⁻¹^3):=by
    convert H using 2;rw [show -(6:ℝ)/2= -(3:ℝ) by norm_num,Real.rpow_neg (by positivity),Real.rpow_ofNat,inv_pow]
  apply (I.const_mul ((1+a)^n/(min b 1)^(n+3))).mono'
  · apply Measurable.aestronglyMeasurable;unfold amp weight;fun_prop
  · exact Filter.Eventually.of_forall (pointwise n A B)
theorem cartesian (n:ℕ) (a b:ℝ):
    (∫w:ℂ,original n a b w)=∫u:ℂ,amp n a b u := by
  rw [←integral_add_left_eq_self (a:ℂ) (μ:=volume) (f:=original n a b)]
  simp only [original,add_sub_cancel_left,amp]
#print axioms L1
end AdS5CFT4.Localization.SurfaceVertexBound

