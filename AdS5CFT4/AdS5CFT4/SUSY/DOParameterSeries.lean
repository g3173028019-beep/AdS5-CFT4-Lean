import AdS5CFT4.SUSY.DOParameterMajor
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
/-! The literal existing Gauss function is differentiable
in the exchanged-weight parameter on the regular positive
chamber s≥0, h>0. The checked coefficient derivative majorant
justifies differentiation of the ACTUAL infinite complex series
on each fixed separated unit disk. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Complex Blocks Filter Set
open scoped Topology

def gaussParameterDerivative(h s:ℝ)(z:ℂ):ℂ:=
  ∑'n:ℕ,(coeffParameterDerivative h s n:ℂ)*z^n

theorem actual_gauss_parameter_on(b h s:ℝ)(hb:0<b)(hs:0≤s)
    (H:h∈Ioo b (b+1)){z:ℂ}(Z:‖z‖<1):
    HasDerivAt (fun x=>(gauss (x+s:ℝ) (x+s:ℝ) (2*(x:ℂ))).sum z)
      (gaussParameterDerivative h s z) h:=by
  let M:=fun n:ℕ=>(2*(b+s+1)/b)*(coeff b (s+2) n*‖z‖^n)
  have SM:Summable M:=(actual_mixedGauss_real_summable hb (s+2) (norm_nonneg z) Z).mul_left _
  let f:=fun n:ℕ=>fun x:ℝ=>(coeff x s n:ℂ)*z^n
  let df:=fun n:ℕ=>fun x:ℝ=>(coeffParameterDerivative x s n:ℂ)*z^n
  have D:∀n x,x∈Ioo b (b+1)→HasDerivAt (f n) (df n x) x:=by
    intro n x hx
    exact ((actual_coeff_parameter_derivative x s (hb.trans hx.1) (by linarith [hx.1]) n).ofReal_comp).mul_const _
  have B:∀n x,x∈Ioo b (b+1)→‖df n x‖≤M n:=by
    intro n x hx
    unfold df M
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
    have Q:=mul_le_mul_of_nonneg_right (actual_coeff_derivative_major b x s hb hs hx.1.le hx.2.le n)
      (pow_nonneg (norm_nonneg z) n)
    convert Q using 1
    ring
  have SF:Summable (fun n=>f n h):=(actual_mixedGauss_sum (hb.trans H.1) s Z).summable
  have J:=hasDerivAt_tsum_of_isPreconnected (u:=M) (t:=Ioo b (b+1)) (g:=f) (g':=df)
    SM isOpen_Ioo (convex_Ioo b (b+1)).isPreconnected D B H SF H
  change HasDerivAt (fun x=>∑'n:ℕ,(coeff x s n:ℂ)*z^n) (gaussParameterDerivative h s z) h at J
  apply J.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds H] with x hx
  exact (actual_mixedGauss_sum (hb.trans hx.1) s Z).tsum_eq.symm

theorem actual_gauss_parameter_derivative(h s:ℝ)(hh:0<h)(hs:0≤s){z:ℂ}(Z:‖z‖<1):
    HasDerivAt (fun x=>(gauss (x+s:ℝ) (x+s:ℝ) (2*(x:ℂ))).sum z)
      (gaussParameterDerivative h s z) h:=by
  let r:=min (h/2) (1/2)
  let b:=h-r
  have rpos:0<r:=lt_min (by positivity) (by norm_num)
  have rhalf:r≤h/2:=min_le_left _ _
  have rone:r≤1/2:=min_le_right _ _
  have hb:0<b:=by dsimp [b];linarith
  have H:h∈Ioo b (b+1):=⟨by dsimp [b];linarith,by dsimp [b];linarith⟩
  exact actual_gauss_parameter_on b h s hb hs H Z

#print axioms actual_gauss_parameter_derivative
end AdS5CFT4.SUSY.MarginalSpin
