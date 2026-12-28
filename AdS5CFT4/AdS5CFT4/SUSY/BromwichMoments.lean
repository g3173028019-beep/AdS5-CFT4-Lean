import AdS5CFT4.SUSY.BromwichLaplace

/-! # Actual Bromwich contour moments
The equality of the normalized Bromwich line measure with the real
Fourier measure is derived at time one; no residue or flat-space
correlator has been postulated. All moments of order at least two
are absolutely convergent. -/
open Real Set Filter MeasureTheory FourierTransform
open scoped FourierTransform Topology
noncomputable section
namespace AdS5CFT4.SUSY.FlatLimit
open BetaContour AdS4CFT3.MellinContactDoubleFourier

theorem f_cont (n:ℕ):Continuous (f (n+1)):=by
  have E:f (n+1)=(fun x:ℝ↦((max x 0:ℝ):ℂ)^(n+1)*Complex.exp (-(x:ℂ))):=by
    funext x;by_cases h:0<x
    · simp [f,mon,h,max_eq_left h.le]
    · simp [f,h,max_eq_right (le_of_not_gt h)]
  rw [E];fun_prop

theorem f_int (n:ℕ):Integrable (f n):=by
  change Integrable ((Ioi 0).indicator (mon 1 n));exact (integrable_indicator_iff measurableSet_Ioi).mpr (m_int (by norm_num) n)

theorem f_hat (n:ℕ)(t:ℝ):𝓕 (f n) t=(n.factorial:ℂ)/(rate t)^(n+1):=by
  rw [formula,←laplace,←integral_indicator measurableSet_Ioi];apply integral_congr_ae;filter_upwards with x
  by_cases h:0<x
  · rw [indicator_of_mem h];unfold f;rw [if_pos h];unfold mon phase rate freq
    rw [mul_left_comm,←Complex.exp_add];congr 2;push_cast;ring
  · rw [indicator_of_notMem h];simp [f,h]

def brom (n:ℕ)(t:ℝ):=Complex.exp (rate t)/(rate t)^n
def moment (n:ℕ):ℂ:=∫t,brom n t

theorem rate_square (t:ℝ):‖rate t‖^2=1+(2*π*t)^2:=by
  have H:=square_minus 1 t;simpa [rate] using H

theorem base_dom (n:ℕ)(t:ℝ):1/(‖rate t‖^(n+2))≤(1+(2*π*t)^2)⁻¹:=by
  have S:=rate_square t
  have O:1≤‖rate t‖:=by nlinarith only [S,sq_nonneg (2*π*t),norm_nonneg (rate t)]
  rw [←S,one_div];apply inv_anti₀ (by positivity) _
  rw [pow_add];exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ O)

theorem fhat_int (n:ℕ):Integrable (𝓕 (f (n+1))):=by
  have C:=VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ (f_int (n+1))
  apply ((integrable_inv_one_add_mul_sq (by positivity:2*π≠0)).const_mul (‖((n+1).factorial:ℂ)‖)).mono' C.aestronglyMeasurable
  filter_upwards with t
  change ‖𝓕 (f (n+1)) t‖≤‖((n+1).factorial:ℂ)‖*(1+(2*π*t)^2)⁻¹
  rw [f_hat,norm_div,norm_pow]
  rw [div_eq_mul_inv];apply mul_le_mul_of_nonneg_left _ (norm_nonneg _);simpa only [one_div] using base_dom n t

theorem bm_factor (n:ℕ)(t:ℝ):brom (n+2) t=
    (Complex.exp 1/((n+1).factorial:ℂ))*(phase t (-1)*𝓕 (f (n+1)) t):=by
  unfold brom;rw [f_hat]
  have E:Complex.exp (rate t)=Complex.exp 1*phase t (-1):=by
    unfold rate phase freq;rw [←Complex.exp_add];congr 1;push_cast;ring
  rw [E];field_simp [rate_nz]

theorem brom_int (n:ℕ):Integrable (brom (n+2)):=by
  let C:=Complex.exp 1/((n+1).factorial:ℂ)
  have I:Integrable (fun t:ℝ↦phase t (-1)*𝓕 (f (n+1)) t):=by
    apply (fhat_int n).norm.mono' (((Continuous.aestronglyMeasurable (by unfold phase;fun_prop:Continuous (fun t:ℝ↦phase t (-1)))).mul (fhat_int n).aestronglyMeasurable))
    filter_upwards with t;change ‖phase t (-1)*𝓕 (f (n+1)) t‖≤_;rw [norm_mul,phase_norm,one_mul]
  exact (I.const_mul C).congr (Eventually.of_forall (fun t↦(bm_factor n t).symm))

theorem bromwich (n:ℕ):moment (n+2)=1/((n+1).factorial:ℂ):=by
  have T:=congrFun ((f_cont n).fourierInv_fourier_eq (f_int (n+1)) (fhat_int n)) 1
  rw [Real.fourierInv_eq_fourier_neg,formula] at T
  unfold moment;simp_rw [bm_factor];rw [integral_const_mul,T]
  simp [f,mon];rw [show Complex.exp 1/((n+1).factorial:ℂ)*Complex.exp (-1)=
      (Complex.exp 1*Complex.exp (-1))/((n+1).factorial:ℂ) by ring,←Complex.exp_add];norm_num

#print axioms bromwich
#print axioms brom_int
end AdS5CFT4.SUSY.FlatLimit
