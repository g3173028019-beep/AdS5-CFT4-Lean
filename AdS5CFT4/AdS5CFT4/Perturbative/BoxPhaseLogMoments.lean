import AdS5CFT4.Perturbative.TwistTwoEulerDiagonals
import AdS5CFT4.Perturbative.InclusiveBPSVirtualTriangle
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Actual endpoint logarithmic moments on the real three-body
box parameter measure of arXiv:1410.8485 Eq.(E.6).
No termwise differentiation of a divergent raw box is used;
these integrals are finite absolute moments. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BoxPhase
open Real Set Filter MeasureTheory
open scoped Topology Interval
open TwistTwo (pos pos_pos H Z)

abbrev μ : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

theorem power_mass (n:ℕ) : (∫y:ℝ,y^n ∂μ)=1/pos n:=by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  simp [pos]

theorem power_L1 (n:ℕ):Integrable (fun y:ℝ=>y^n) μ:=by
  apply Integrable.of_integral_ne_zero
  rw [power_mass]
  exact one_div_ne_zero (pos_pos n).ne'

theorem log_one_mass (n:ℕ) :
    (∫y:ℝ,y^n*(-log (1-y)) ∂μ)=H (n+1)/pos n:=by
  let f:=fun (k:ℕ) (y:ℝ)=>y^(n+k+1)/pos k
  have L (k:ℕ):Integrable (f k) μ:= (power_L1 _).div_const _
  have V (k:ℕ):(∫y,f k y ∂μ)=pos n*TwistTwo.term n k:=by
    unfold f
    rw [integral_div,power_mass]
    unfold TwistTwo.term pos
    push_cast
    field_simp (disch:=positivity) <;>ring
  have N (k:ℕ):(∫y,‖f k y‖ ∂μ)=pos n*TwistTwo.term n k:=by
    rw [←V]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact Real.norm_of_nonneg (div_nonneg (pow_nonneg hy.1.le _) (pos_pos k).le)
  have S:Summable (fun k=>∫y,‖f k y‖ ∂μ):=by
    simp_rw [N]
    exact ((TwistTwo.row_sum n).mul_left (pos n)).summable
  have E : (fun y:ℝ=>y^n*(-log (1-y)))=ᵐ[μ] fun y=>∑'k,f k y:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have G:= (Real.hasSum_pow_div_log_of_abs_lt_one (show |y|<1 by rw [abs_of_pos hy.1];exact hy.2)).mul_left (y^n)
    have Eq(k:ℕ):y^n*(y^(k+1)/((k:ℝ)+1))=f k y:=by unfold f pos;rw [show n+k+1=n+(k+1) by omega,pow_add];ring
    simp_rw [Eq] at G
    exact G.tsum_eq.symm
  rw [integral_congr_ae E,←integral_tsum_of_summable_integral_norm L S]
  simp_rw [V]
  rw [tsum_mul_left,(TwistTwo.row_sum n).tsum_eq]
  field_simp [(pos_pos n).ne']

theorem log_one_L1 (n:ℕ):Integrable (fun y:ℝ=>y^n*(-log (1-y))) μ:=by
  apply Integrable.of_integral_ne_zero
  rw [log_one_mass]
  have Hn:0≤H n:=Finset.sum_nonneg (fun k _=>div_nonneg zero_le_one (pos_pos k).le)
  have P:0<H (n+1):=by rw [TwistTwo.H_succ];exact add_pos_of_nonneg_of_pos Hn (one_div_pos.mpr (pos_pos n))
  exact (div_pos P (pos_pos n)).ne'

theorem negExp_image : (fun t:ℝ=>exp (-t)) '' Ioi (0:ℝ)=Ioo (0:ℝ) 1:=by
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨exp_pos _,Real.exp_lt_one_iff.mpr (by linarith [show 0<t from ht])⟩
  · intro hy
    refine ⟨-log y,neg_pos.mpr (Real.log_neg hy.1 hy.2),?_⟩
    simp [exp_log hy.1]

theorem log_y_mass (n:ℕ) :
    (∫y:ℝ,y^n*(-log y) ∂μ)=1/(pos n)^2:=by
  have F:∀t:ℝ,HasDerivAt (fun t:ℝ=>exp (-t)) (-exp (-t)) t:=by
    intro t
    convert ((hasDerivAt_id t).neg).exp using 1 <;>simp
  have E:=integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a:=(0:ℝ)))
    (fun t _=>(F t).hasDerivWithinAt)
    (show InjOn (fun t:ℝ=>exp (-t)) (Ioi (0:ℝ)) from
      fun a _ b _ h=>neg_injective (exp_injective h))
    (fun y:ℝ=>y^n*(-log y))
  rw [negExp_image] at E
  rw [E]
  have T (t:ℝ):|-exp (-t)| • ((exp (-t))^n*(-log (exp (-t))))=
    t*exp (-(pos n*t)):=by
    rw [abs_neg,abs_of_pos (exp_pos _),log_exp,neg_neg]
    simp only [smul_eq_mul]
    rw [←Real.exp_nat_mul,show (n:ℝ)*(-t)= -((n:ℝ)*t) by ring,←mul_assoc,←exp_add]
    unfold pos
    rw [show -t+ -((n:ℝ)*t)= -(((n:ℝ)+1)*t) by ring]
    ring
  simp_rw [T]
  rw [show (fun t:ℝ=>t*exp (-(pos n*t)))=fun t=>t^((2:ℝ)-1)*exp (-(pos n*t)) by
    funext t;norm_num,
    integral_rpow_mul_exp_neg_mul_Ioi (by norm_num:0<(2:ℝ)) (pos_pos n)]
  norm_num [Gamma_two,one_div,Real.rpow_natCast]

theorem log_y_L1 (n:ℕ):Integrable (fun y:ℝ=>y^n*(-log y)) μ:=by
  apply Integrable.of_integral_ne_zero
  rw [log_y_mass]
  exact one_div_ne_zero (pow_ne_zero _ (pos_pos n).ne')

#print axioms log_one_mass
#print axioms log_y_mass
end AdS5CFT4.Perturbative.BoxPhase
