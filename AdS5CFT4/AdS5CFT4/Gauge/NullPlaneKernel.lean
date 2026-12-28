import AdS5CFT4.Moduli.LLMGreenKernel
import AdS5CFT4.Gauge.NullPlaneNormalVariation
/-! The physical AdS5 null-plane Poisson kernel, independently
derived from the weighted normal Euler equation. Reuse only
the common real quadratic denominator and directional derivative
helpers from LLM; the present z⁴ numerator, cubed denominator,
and −3/z drift differ from the LLM z² kernel / −1/z drift. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullPlane
open Real AdS5CFT4.Moduli.LLM
def K (u v z:ℝ):ℝ:=2/π*(z^4/(den u v z)^3)
theorem kernel_pos {u v z:ℝ} (zp:0<z):0<K u v z:=by unfold K;positivity [den_pos u v zp]
def kernelD (u v z a b c:ℝ):ℝ:=2/π*(4*z^3*c/(den u v z)^3-3*z^4*dden u v z a b c/(den u v z)^4)
def kernelDD (u v z a b c:ℝ):ℝ:=2/π*(12*z^2*c^2/(den u v z)^3-
    24*z^3*c*dden u v z a b c/(den u v z)^4-3*z^4*ddens a b c/(den u v z)^4+
    12*z^4*(dden u v z a b c)^2/(den u v z)^5)
theorem kernel_first (u v z a b c t:ℝ) (zp:0<AdS5CFT4.Moduli.LLM.shift z c t):
    HasDerivAt (fun s=>K (AdS5CFT4.Moduli.LLM.shift u a s) (AdS5CFT4.Moduli.LLM.shift v b s)
      (AdS5CFT4.Moduli.LLM.shift z c s))
      (kernelD (AdS5CFT4.Moduli.LLM.shift u a t) (AdS5CFT4.Moduli.LLM.shift v b t)
        (AdS5CFT4.Moduli.LLM.shift z c t) a b c) t:=by
  have nz:den (AdS5CFT4.Moduli.LLM.shift u a t) (AdS5CFT4.Moduli.LLM.shift v b t) (AdS5CFT4.Moduli.LLM.shift z c t)≠0:=
    (den_pos _ _ zp).ne'
  have H:=((shiftJet z c t).fun_pow 4).fun_div ((denJet u v z a b c t).fun_pow 3) (pow_ne_zero _ nz)
  apply (H.const_mul (2/π)).congr_deriv
  unfold kernelD
  field_simp [nz] <;>ring
theorem kernel_second (u v z a b c t:ℝ) (zp:0<AdS5CFT4.Moduli.LLM.shift z c t):
    HasDerivAt (fun s=>kernelD (AdS5CFT4.Moduli.LLM.shift u a s) (AdS5CFT4.Moduli.LLM.shift v b s)
      (AdS5CFT4.Moduli.LLM.shift z c s) a b c)
      (kernelDD (AdS5CFT4.Moduli.LLM.shift u a t) (AdS5CFT4.Moduli.LLM.shift v b t)
        (AdS5CFT4.Moduli.LLM.shift z c t) a b c) t:=by
  have nz:den (AdS5CFT4.Moduli.LLM.shift u a t) (AdS5CFT4.Moduli.LLM.shift v b t) (AdS5CFT4.Moduli.LLM.shift z c t)≠0:=
    (den_pos _ _ zp).ne'
  have H:=denJet u v z a b c t
  have A:=(((shiftJet z c t).fun_pow 3).const_mul 4).mul_const c
  have B:=(((shiftJet z c t).fun_pow 4).const_mul 3).fun_mul (ddenJet u v z a b c t)
  apply (((A.fun_div (H.fun_pow 3) (pow_ne_zero _ nz)).fun_sub
      (B.fun_div (H.fun_pow 4) (pow_ne_zero _ nz))).const_mul (2/π)).congr_deriv
  unfold kernelDD
  field_simp [nz] <;>ring
theorem kernel_Euler {u v z:ℝ} (zp:0<z):
    Euler z (kernelD u v z 0 0 1) (kernelDD u v z 0 0 1) (kernelDD u v z 1 0 0) (kernelDD u v z 0 1 0)=0:=by
  unfold Euler kernelD kernelDD dden ddens
  field_simp [zp.ne',(den_pos u v zp).ne',pi_ne_zero]
  unfold den
  ring
theorem original_kernel_drift {u v z:ℝ} (zp:0<z):
    deriv (fun s=>flux (kernelD u v s 0 0 1) s) z+
      deriv (fun s=>flux (kernelD s v z 1 0 0) z) u+
      deriv (fun s=>flux (kernelD u s z 0 1 0) z) v=0:=by
  have A:HasDerivAt (fun s=>kernelD u v s 0 0 1) (kernelDD u v z 0 0 1) z:=by
    have H:=kernel_second u v 0 0 0 1 z (by simpa [AdS5CFT4.Moduli.LLM.shift] using zp)
    simpa [AdS5CFT4.Moduli.LLM.shift] using H
  have B:HasDerivAt (fun s=>kernelD s v z 1 0 0) (kernelDD u v z 1 0 0) u:=by
    have H:=kernel_second 0 v z 1 0 0 u (by simpa [AdS5CFT4.Moduli.LLM.shift] using zp)
    simpa [AdS5CFT4.Moduli.LLM.shift] using H
  have C:HasDerivAt (fun s=>kernelD u s z 0 1 0) (kernelDD u v z 0 1 0) v:=by
    have H:=kernel_second u 0 z 0 1 0 v (by simpa [AdS5CFT4.Moduli.LLM.shift] using zp)
    simpa [AdS5CFT4.Moduli.LLM.shift] using H
  rw [actual_weighted_divergence zp A B C,kernel_Euler zp,mul_zero]
#print axioms kernel_first
#print axioms kernel_second
#print axioms original_kernel_drift
end AdS5CFT4.Gauge.NullPlane

