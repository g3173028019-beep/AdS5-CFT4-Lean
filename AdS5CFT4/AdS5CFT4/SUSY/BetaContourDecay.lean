import AdS5CFT4.SUSY.BetaContourProfile
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Absolute contour convergence from a shifted Euler profile
Shift both exponents once. The exact Gamma recurrence and the L¹
norm of the shifted positive Beta density give two inverse Fourier
powers, so that Fourier inversion and Fubini apply literally. -/
open Real Set MeasureTheory FourierTransform
open scoped FourierTransform
noncomputable section
namespace AdS5CFT4.SUSY.BetaContour

theorem shift {z w:ℂ}(hs:0<z.re)(ht:0<w.re):
    (z*w)*ratio z w=(z+w)*(z+w+1)*ratio (z+1) (w+1) := by
  have a:z≠0:=fun H↦by simp [H] at hs
  have b:w≠0:=fun H↦by simp [H] at ht
  have p:0<(z+w).re:=by simpa using add_pos hs ht
  have q:0<(z+w+1).re:=by simp only [Complex.add_re,Complex.one_re] at *;linarith only [p]
  have c:z+w≠0:=fun H↦by simp [H] at p
  have d:z+w+1≠0:=fun H↦by simp [H] at q
  unfold ratio
  rw [show z+1+(w+1)=(z+w+1)+1 by ring,Complex.Gamma_add_one _ d,Complex.Gamma_add_one _ c,
    Complex.Gamma_add_one _ a,Complex.Gamma_add_one _ b]
  field_simp [a,b,c,d,Complex.Gamma_ne_zero_of_re_pos p] <;> ring

theorem fourier_shift {a b:ℝ}(ha:0<a)(hb:0<b)(x:ℝ):
    (((a:ℂ)+freq x)*((b:ℂ)-freq x))*𝓕 (profile a b) x=
      (((a+b)*(a+b+1):ℝ):ℂ)*𝓕 (profile (a+1) (b+1)) x := by
  rw [transform ha hb,transform (by linarith:0<a+1) (by linarith:0<b+1),shift (by simpa [freq] using ha) (by simpa [freq] using hb)]
  push_cast
  rw [show (a:ℂ)+freq x+(b-freq x)=a+b by ring,show (a:ℂ)+freq x+1=a+1+freq x by ring,
    show (b:ℂ)-freq x+1=b+1-freq x by ring]

theorem square_plus (a x:ℝ):‖(a:ℂ)+freq x‖^2=a^2+(2*π*x)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply];simp [freq,Complex.add_re,Complex.add_im];ring
theorem square_minus (a x:ℝ):‖(a:ℂ)-freq x‖^2=a^2+(2*π*x)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply];simp [freq,Complex.sub_re,Complex.sub_im];ring

theorem int_transform {a b:ℝ}(ha:0<a)(hb:0<b):Integrable (𝓕 (profile a b)):=by
  let n:=min a b
  let c:ℝ:=(a+b)*(a+b+1)*(∫y,‖profile (a+1) (b+1) y‖)
  have n0:0<n:=lt_min ha hb
  have cont:Continuous (𝓕 (profile a b)):=VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ (ip ha hb)
  have k:2*π/n≠0:=by positivity
  apply ((integrable_inv_one_add_mul_sq k).const_mul (c/n^2)).mono' cont.aestronglyMeasurable
  filter_upwards with x
  have Z:=congrArg norm (fourier_shift ha hb x)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<(a+b)*(a+b+1) by positivity)] at Z
  have L:‖(a:ℂ)+freq x‖*‖(b:ℂ)-freq x‖*‖𝓕 (profile a b) x‖≤c:=by
    rw [Z,abs_of_pos (add_pos ha hb),abs_of_pos (show 0<a+b+1 by positivity)];unfold c;exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm (profile (a+1) (b+1)) x) (by positivity)
  let t:=n^2+(2*π*x)^2
  have tt:0<t:=by unfold t;positivity
  have P:sqrt t≤‖(a:ℂ)+freq x‖:=by
    apply (sqrt_le_iff).mpr ⟨norm_nonneg _,?_⟩;rw [square_plus];unfold t
    gcongr;exact min_le_left a b
  have Q:sqrt t≤‖(b:ℂ)-freq x‖:=by
    apply (sqrt_le_iff).mpr ⟨norm_nonneg _,?_⟩;rw [square_minus];unfold t
    gcongr;exact min_le_right a b
  have M:t≤‖(a:ℂ)+freq x‖*‖(b:ℂ)-freq x‖:=by
    simpa only [←sq,sq_sqrt tt.le] using mul_le_mul P Q (sqrt_nonneg t) (norm_nonneg _)
  have H:t*‖𝓕 (profile a b) x‖≤c:=(mul_le_mul_of_nonneg_right M (norm_nonneg _)).trans L
  calc ‖𝓕 (profile a b) x‖≤c/t:=(le_div_iff₀ tt).mpr (by linarith only [H])
       _=(c/n^2)*(1+(2*π/n*x)^2)⁻¹:=by unfold t;field_simp [n0.ne'] <;> ring

theorem double {a b:ℝ}(ha:0<a)(hb:0<b)(x:ℝ):𝓕 (𝓕 (profile a b)) x=profile b a x:=by
  have H:=congrFun ((cp a b).fourierInv_fourier_eq (ip ha hb) (int_transform ha hb)) (-x)
  rw [Real.fourierInv_eq_fourier_neg,neg_neg,flip] at H;exact H

#print axioms int_transform
end AdS5CFT4.SUSY.BetaContour
