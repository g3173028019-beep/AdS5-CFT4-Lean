import AdS5CFT4.Localization.ChiralTracePlanar
import AdS5CFT4.Localization.ChiralLeadingTrace
import AdS5CFT4.Localization.ChiralBesselRecurrence
/-! # Full fixed-charge planar Wilson/local-primary OPE vs the KK disk
All J are mathematical U(N) oscillator observables; J≥2 are the ordinary
single-trace holographic primaries. In particular this does not call the
decoupled centre singleton a propagating closed-string particle in AdS. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ChiralDiskMatchAll
open ChiralEdgeLimit ChiralTracePlanar ChiralBesselRecurrence WilsonChiralBessel
def ratioI (J : ℕ) (x : ℝ) := edgeI J (x^2)/edgeI 1 (x^2)
theorem edge_one_pos {u : ℝ} (hu : 0<u) : 0<edgeI 1 u := by
  change 0<(√u)^1*besselRatio u
  exact mul_pos (pow_pos (sqrt_pos.mpr hu) _) (WilsonChiralMatched.bpos hu.le)

theorem second : Tendsto (ratioI 2) atTop (𝓝 1) := by
  have T := WilsonChiralMatched.strong_subtracted.comp
    ((tendsto_pow_atTop (α:=ℝ) (by decide : 2≠0)).const_mul_atTop (by norm_num : 0<(4:ℝ)))
  have I := (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (1/√2)
  have S := (T.mul I).const_add 1
  simp only [mul_zero,add_zero] at S
  apply S.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [Function.comp_apply,show (4:ℝ)*x^2/4=x^2 by ring]
  have X : √(2*(4*x^2))=√2*(2*x) := by
    rw [show (4:ℝ)*x^2=(2*x)^2 by ring,Real.sqrt_mul (by norm_num : 0≤(2:ℝ)),Real.sqrt_sq (by positivity)]
  rw [X]
  change 1+(2*x^2*WilsonGenus.besselSlope (x^2)/besselRatio (x^2)/√2-√2*(2*x)/2)*(1/√2*x⁻¹)=
    (√(x^2))^2*WilsonGenus.besselSlope (x^2)/((√(x^2))^1*besselRatio (x^2))
  rw [Real.sqrt_sq hx.le,pow_one]
  field_simp (disch := first | exact (WilsonChiralMatched.bpos (sq_nonneg x)).ne' | positivity)
  ring_nf
  simp only [Real.sq_sqrt (by norm_num : 0≤(2:ℝ))];ring

theorem fixed_ratio (n : ℕ) : Tendsto (ratioI (n+1)) atTop (𝓝 1) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    apply tendsto_const_nhds.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (div_self (edge_one_pos (sq_pos_of_pos hx)).ne').symm
  | one => exact second
  | more n h0 h1 =>
    have I := (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (((n+1:ℕ):ℝ)+1)
    have T := h0.sub (I.mul h1)
    simp only [mul_zero,zero_mul,sub_zero] at T
    apply T.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [ratioI,ratioI,ratioI,show n+2+1=(n+1)+2 by omega,mode_rec (n+1) (sq_pos_of_pos hx),Real.sqrt_sq hx.le]
    ring

theorem all_fixed_strong {J : ℕ} (jpos : 0<J) :
    Tendsto (fun lam : ℝ ↦limitCoeff J (lam/4)/√lam) atTop (𝓝 (√(J:ℝ)/2)) := by
  have e : J=(J-1)+1 := by omega
  have R:=fixed_ratio (J-1)
  rw [←e] at R
  have H := (R.comp (Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const (by norm_num : 0<(4:ℝ))))).const_mul (√(J:ℝ)/2)
  simp only [mul_one] at H
  apply H.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  simp only [Function.comp_apply,ratioI,Real.sq_sqrt (by positivity : 0≤L/4),id_eq,limitCoeff]
  change √(J:ℝ)/2*(edgeI J (L/4)/((√(L/4))^1*besselRatio (L/4)))=_
  rw [pow_one,Real.sqrt_div hL.le]
  norm_num
  ring

#print axioms all_fixed_strong
#print axioms ChiralLeadingTrace.top_trace
#print axioms ChiralTracePlanar.all_charges
#print axioms WilsonChiralDisk.primary_disk
end AdS5CFT4.Localization.ChiralDiskMatchAll
