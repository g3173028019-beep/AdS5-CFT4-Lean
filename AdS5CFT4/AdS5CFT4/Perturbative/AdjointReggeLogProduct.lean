import AdS5CFT4.Perturbative.AdjointReggeCircle

/-! The actual double-logarithmic remainder profile and its zero
angular harmonic, from the convergent two-dimensional mode sum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.AdjointRegge
open Real MeasureTheory
set_option maxHeartbeats 350000

theorem diskLog_cont {r:ℝ}(R:0≤r)(H:r<1):Continuous (diskLog r):=by
  unfold diskLog
  apply Continuous.log
  · unfold point;fun_prop
  · intro θ
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (point_ne_pole R H θ))

def logMajor(r:ℝ):ℝ:=∑'n,2*|coeff r n|

theorem actual_log_bound {r:ℝ}(R:0≤r)(H:r<1)(θ:ℝ):|diskLog r θ|≤logMajor r:=by
  have B(n:ℕ):‖2*mode r n θ‖≤2*|coeff r n|:=by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    exact mul_le_mul_of_nonneg_left (mode_bound r n θ) (by norm_num)
  have S:Summable (fun n=>2*|coeff r n|):=(coeff_abs R H).mul_left 2
  have A:Summable (fun n=>‖2*mode r n θ‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) B S
  rw [←(actual_log_fourier R H θ).tsum_eq,←Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm A).trans (A.tsum_le_tsum B S)

theorem actual_log_mode {r:ℝ}(R:0≤r)(H:r<1)(i:ℕ):
    avg (fun θ=>mode r i θ*diskLog r θ)=coeff r i^2:=by
  have B(n:ℕ)(θ:ℝ):|mode r i θ*(2*mode r n θ)|≤(2*|coeff r i|)*|coeff r n|:=by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    calc
      _ ≤ |coeff r i| *(2*|coeff r n|):=
        mul_le_mul (mode_bound r i θ)
          (mul_le_mul_of_nonneg_left (mode_bound r n θ) (by norm_num)) (by positivity) (abs_nonneg _)
      _ = _ := by ring
  have S:=avg_series (fun n θ=>mode r i θ*(2*mode r n θ))
    (fun θ=>mode r i θ*diskLog r θ) (fun n=>(2*|coeff r i|)*|coeff r n|)
    (fun n=>by unfold mode;fun_prop) B ((coeff_abs R H).mul_left _) 
    (fun θ=>(actual_log_fourier R H θ).mul_left (mode r i θ))
  have P(n:ℕ):avg (fun θ=>mode r i θ*(2*mode r n θ))=
      if i=n then coeff r i^2 else 0:=by
    have E:(fun θ=>mode r i θ*(2*mode r n θ))=
       fun θ=>2*(mode r i θ*mode r n θ):=by funext θ;ring
    rw [E,show avg (fun θ=>2*(mode r i θ*mode r n θ))=
      2*avg (fun θ=>mode r i θ*mode r n θ) by unfold avg;rw [integral_const_mul];ring,
      actual_mode_sq_period]
    split_ifs <;>ring
  simp_rw [P] at S
  rw [←S.tsum_eq,tsum_eq_single i]
  · simp
  · intro j J;simp [Ne.symm J]

theorem actual_square_mean {r:ℝ}(R:0≤r)(H:r<1):
    avg (fun θ=>diskLog r θ*diskLog r θ)=∑'n,2*coeff r n^2:=by
  have B(n:ℕ)(θ:ℝ):|(2*mode r n θ)*diskLog r θ|≤
      (2*|coeff r n|)*logMajor r:=by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mode_bound r n θ) (by norm_num))
      (actual_log_bound R H θ) (abs_nonneg _) (by positivity)
  have S:=avg_series (fun n θ=>(2*mode r n θ)*diskLog r θ)
    (fun θ=>diskLog r θ*diskLog r θ) (fun n=>(2*|coeff r n|)*logMajor r)
    (fun n=>(show Continuous (fun θ=>2*mode r n θ) by unfold mode;fun_prop).mul (diskLog_cont R H))
    B (((coeff_abs R H).mul_left 2).mul_right _) (fun θ=>(actual_log_fourier R H θ).mul_right (diskLog r θ))
  have P(n:ℕ):avg (fun θ=>(2*mode r n θ)*diskLog r θ)=2*coeff r n^2:=by
    have E:(fun θ=>(2*mode r n θ)*diskLog r θ)=fun θ=>2*(mode r n θ*diskLog r θ):=by
      funext θ;ring
    rw [E,show avg (fun θ=>2*(mode r n θ*diskLog r θ))=
      2*avg (fun θ=>mode r n θ*diskLog r θ) by unfold avg;rw [integral_const_mul];ring,actual_log_mode R H]
  simp_rw [P] at S
  exact S.tsum_eq.symm

def innerProfile(x θ:ℝ):ℝ:=diskLog (exp (-x)) θ
def logProduct(x θ:ℝ):ℝ:=innerProfile x θ*(innerProfile x θ+2*x)
def literalProduct(w:ℂ):ℝ:=Real.log (‖1+w‖^2)*Real.log (‖1+w⁻¹‖^2)

theorem actual_log_product {x:ℝ}(X:0<x)(θ:ℝ):
    literalProduct (point (exp (-x)) θ)=logProduct x θ:=by
  let r:=exp (-x)
  let w:=point r θ
  have R:0<r:=exp_pos _
  have H:r<1:=exp_lt_one_iff.mpr (neg_lt_zero.mpr X)
  have N:‖w‖=r:=by unfold w;rw [point_norm,abs_of_pos R]
  have W:w≠0:=norm_ne_zero_iff.mp (by rw [N];exact R.ne')
  have P:1+w≠0:=point_ne_pole R.le H θ
  have E:1+w⁻¹=(1+w)/w:=by field_simp;ring
  change Real.log (‖1+w‖^2)*Real.log (‖1+w⁻¹‖^2)=_
  rw [E,norm_div,Real.log_pow,Real.log_pow,Real.log_div (norm_ne_zero_iff.mpr P) (norm_ne_zero_iff.mpr W),N]
  have F:Real.log r= -x:=Real.log_exp _
  rw [F]
  unfold logProduct innerProfile diskLog
  change _=Real.log (‖1+w‖^2)*(Real.log (‖1+w‖^2)+2*x)
  rw [Real.log_pow];ring

theorem actual_product_mean {x:ℝ}(X:0<x):
    avg (logProduct x)=∑'n,2*coeff (exp (-x)) n^2:=by
  let r:=exp (-x)
  have R:0≤r:=(exp_pos _).le
  have H:r<1:=exp_lt_one_iff.mpr (neg_lt_zero.mpr X)
  have L:=circle_cont (diskLog_cont R H)
  have E:logProduct x=fun θ=>diskLog r θ*diskLog r θ+2*x*diskLog r θ:=by
    funext θ;unfold logProduct innerProfile r;ring
  rw [E]
  unfold avg
  have J:Integrable (fun θ=>diskLog r θ*diskLog r θ) circleMeasure:=circle_cont ((diskLog_cont R H).mul (diskLog_cont R H))
  rw [integral_add J (L.const_mul (2*x))]
  rw [integral_const_mul,mul_add,show 1/(2*π)*(2*x*∫θ,diskLog r θ ∂circleMeasure)=
      2*x*avg (diskLog r) by unfold avg;ring,actual_log_mean R H,mul_zero,add_zero]
  exact actual_square_mean R H

#print axioms actual_square_mean
#print axioms actual_log_product
#print axioms actual_product_mean
end AdS5CFT4.Perturbative.AdjointRegge
