import AdS5CFT4.Gauge.RindlerLaplace
/-! Actual Bose spectral integral decomposed into positive-frequency
thermal images. Both complex time and its complementary thermal
time are covered by the Re(a)>0 estimate. Absolute integrability
is verified before exchanging the spectral integral and the series. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Complex Filter Set MeasureTheory
open scoped Topology
def shift(a:ℂ)(β:ℝ)(n:ℕ):ℂ:=a+(β:ℂ)*n
def boseLaplace (a:ℂ)(β:ℝ)(p:ℝ):ℂ:=laplaceMode a p/(1-Complex.exp (-(β:ℂ)*(p:ℂ)))
theorem re_shift(a:ℂ)(β:ℝ)(n:ℕ):(shift a β n).re=a.re+β*n:=by simp [shift,Complex.mul_re]
theorem shift_positive {a:ℂ}{β:ℝ}(A:0<a.re)(B:0<β)(n:ℕ):0<(shift a β n).re:=by rw [re_shift];positivity
theorem thermal_shift (a:ℂ)(β p:ℝ)(n:ℕ):
    laplaceMode (shift a β n) p=laplaceMode a p*(Complex.exp (-(β:ℂ)*(p:ℂ)))^n:=by
  unfold laplaceMode expMode shift
  rw [←Complex.exp_natCast_mul,mul_assoc,←Complex.exp_add]
  congr 2
  ring
theorem thermal_image_sum {a:ℂ}{β p:ℝ}(B:0<β)(P:0<p):
    HasSum (fun n:ℕ=>laplaceMode (shift a β n) p) (boseLaplace a β p):=by
  let q:=Complex.exp (-(β:ℂ)*(p:ℂ))
  have N:‖q‖<1:=by
    unfold q;rw [Complex.norm_exp]
    simp [Complex.mul_re]
    positivity
  have E:HasSum (fun n:ℕ=>laplaceMode a p*q^n) (laplaceMode a p*(1-q)⁻¹):=
    (hasSum_geometric_of_norm_lt_one N).mul_left (laplaceMode a p)
  simp only [thermal_shift,boseLaplace,div_eq_mul_inv]
  exact E
theorem abs_images_summable {a:ℂ}{β:ℝ}(A:0<a.re)(B:0<β):
    Summable (fun n:ℕ=>∫p in Ioi (0:ℝ),‖laplaceMode (shift a β n) p‖):=by
  simp_rw [absolute_laplace (shift_positive A B _),re_shift]
  let c:=min a.re β
  have cp:0<c:=lt_min A B
  have S0:Summable (fun n:ℕ=>(1:ℝ)/(n:ℝ)^2):=(Real.summable_one_div_nat_pow (p:=2)).mpr (by decide)
  have S:Summable (fun n:ℕ=>1/((n:ℝ)+1)^2):=by
    exact (S0.comp_injective Nat.succ_injective).congr (fun n=>by simp only [Function.comp_apply,Nat.cast_succ])
  have S':Summable (fun n:ℕ=>(1/c^2)*(1/((n:ℝ)+1)^2)):=S.mul_left (1/c^2)
  apply Summable.of_nonneg_of_le (fun n=>by positivity) _ S'
  intro n
  have E:c*((n:ℝ)+1)≤a.re+β*n:=by
    have h:c≤a.re:=min_le_left _ _
    have h':c≤β:=min_le_right _ _
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (Nat.cast_nonneg n)]
  have cp':0<c*((n:ℝ)+1):=by positivity
  have a':0<a.re+β*n:=by positivity
  have K:(c*((n:ℝ)+1))^2≤(a.re+β*n)^2:=by gcongr
  calc
    1/(a.re+β*n)^2≤1/(c*((n:ℝ)+1))^2:=one_div_le_one_div_of_le (by positivity) K
    _=_:=by simp only [mul_pow,one_div,mul_inv_rev];ring
theorem exact_bose_images {a:ℂ}{β:ℝ}(A:0<a.re)(B:0<β):
    HasSum (fun n:ℕ=>1/(shift a β n)^2) (∫p in Ioi (0:ℝ),boseLaplace a β p):=by
  have M:=hasSum_integral_of_summable_integral_norm
    (fun n=>laplace_integrable (shift_positive A B n)) (abs_images_summable A B)
  simp_rw [exact_laplace (shift_positive A B _)] at M
  have E:(∫p in Ioi (0:ℝ),∑' n:ℕ,laplaceMode (shift a β n) p)=
      ∫p in Ioi (0:ℝ),boseLaplace a β p:=
    setIntegral_congr_fun measurableSet_Ioi (fun p hp=>(thermal_image_sum B hp).tsum_eq)
  rwa [E] at M
#print axioms exact_bose_images
end AdS5CFT4.Gauge.Rindler
