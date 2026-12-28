import AdS5CFT4.Moduli.BFScreenGeometry
import AdS5CFT4.SUSY.PositiveGaussKernels
/-! The exact zero spatial momentum solution of the thermal
20′ BF equation is the actual analytic Gauss series evaluated
at 1-z⁴, not a postulated solution of a reduced model. It has
unit regular horizon amplitude and a genuine radial flux jet.
The UV source branch is studied separately. -/
noncomputable section
namespace AdS5CFT4.Moduli.BFScreen
open Real Set Filter
open scoped Topology ENNReal
open AdS5CFT4.SUSY.Blocks AdS5CFT4.SUSY.PositiveBlock

def halfGauss:ScalarSeries:=gauss (1/2) (1/2) 1
def h0(x:ℝ):ℝ:=(halfGauss.sum (x:ℂ)).re
def h1(x:ℝ):ℝ:=((slope halfGauss).sum (x:ℂ)).re
def h2(x:ℝ):ℝ:=((slope (slope halfGauss)).sum (x:ℂ)).re
theorem half_regular:Regular (1:ℂ):=by
  intro n hn
  have E:=congrArg Complex.re hn
  simp at E
  linarith [show 0≤(n:ℝ) by positivity]

theorem half_radius:1≤halfGauss.radius:=gauss_radius _ _ _ half_regular
theorem half_jets{x:ℝ}(x1:|x|<1):
    HasDerivAt h0 (h1 x) x ∧ HasDerivAt h1 (h2 x) x:=by
  have R:‖(x:ℂ)‖ₑ<1:=by
    have H:‖(x:ℂ)‖<1:=by simpa [Complex.norm_real,Real.norm_eq_abs] using x1
    exact ENNReal.coe_lt_coe.mpr (show ‖(x:ℂ)‖₊<1 from H)
  have H:=R.trans_le half_radius
  exact ⟨(slope_deriv halfGauss H).real_of_complex,
    (slope_deriv (slope halfGauss) (H.trans_le (slope_radius halfGauss))).real_of_complex⟩

theorem half_ODE{x:ℝ}(x1:|x|<1):
    x*(1-x)*h2 x+(1-2*x)*h1 x-h0 x/4=0:=by
  have R:‖(x:ℂ)‖ₑ<1:=by
    have H:‖(x:ℂ)‖<1:=by simpa [Complex.norm_real,Real.norm_eq_abs] using x1
    exact ENNReal.coe_lt_coe.mpr (show ‖(x:ℂ)‖₊<1 from H)
  have E:=gauss_ode (1/2) (1/2) 1 half_regular R
  change (x:ℂ)*(1-x)*(slope (slope halfGauss)).sum (x:ℂ)+
    (1-((1/2:ℂ)+1/2+1)*(x:ℂ))*(slope halfGauss).sum (x:ℂ)-(1/2)*(1/2)*halfGauss.sum (x:ℂ)=0 at E
  rw [show (1/2:ℂ)+1/2+1=2 by norm_num,show (1/2:ℂ)*(1/2)=1/4 by norm_num] at E
  have H:=congrArg Complex.re E
  simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.div_re] at H
  unfold h0 h1 h2
  linarith only [H]

def horizonY(z:ℝ):ℝ:=h0 (1-z^4)
def horizonD(z:ℝ):ℝ:=-4*z^3*h1 (1-z^4)

theorem horizon_interval_disk{z:ℝ}(hz:z∈Ioc (0:ℝ) 1):|1-z^4|<1:=by
  have A:0<z^4:=pow_pos hz.1 _
  have B:z^4≤1:=pow_le_one₀ hz.1.le hz.2
  rw [abs_of_nonneg (sub_nonneg.mpr B)]
  linarith

theorem horizon_amplitude:horizonY 1=1:=by
  unfold horizonY h0
  norm_num [halfGauss,gauss_normalization]

theorem horizonY_jet{z:ℝ}(hz:|1-z^4|<1):HasDerivAt horizonY (horizonD z) z:=by
  have D:=((hasDerivAt_id' z).pow 4).const_sub 1
  have H:=((half_jets hz).1.comp z D)
  unfold horizonY horizonD
  convert H using 1
  · rfl
  · norm_num;ring

theorem horizonD_jet{z:ℝ}(hz:|1-z^4|<1):
    HasDerivAt horizonD (-12*z^2*h1 (1-z^4)+16*z^6*h2 (1-z^4)) z:=by
  have D:=((hasDerivAt_id' z).pow 4).const_sub 1
  have H:=((half_jets hz).2.comp z D)
  have J:=(((hasDerivAt_id' z).pow 3).const_mul (-4)).mul H
  unfold horizonD
  convert J using 1
  · funext t;simp only [Pi.pow_apply,Pi.mul_apply,Function.comp_apply] <;>ring
  · simp only [Pi.pow_apply,Pi.mul_apply];norm_num <;>ring

theorem actual_horizon_zero_momentum{z:ℝ}(hz:z∈Ioc (0:ℝ) 1):
    HasDerivAt (flux horizonY horizonD) (4*z^3*horizonY z) z:=by
  have Z:=hasDerivAt_id' z
  have F:=((Z.pow 4).const_sub 1)
  have H:=horizonD_jet (horizon_interval_disk hz)
  have D:=(Z.mul F).mul H
  have E:=half_ODE (horizon_interval_disk hz)
  unfold flux f
  apply D.congr_deriv
  simp only [Pi.pow_apply,Pi.mul_apply]
  unfold horizonD horizonY
  norm_num
  linear_combination 16*z^3*E

theorem horizon_flux_zero:flux horizonY horizonD 1=0:=by simp [flux,f]

/-- This is a physical regular solution on the entire exterior,
with the original derivative and transformed KG, including
a regular analytic extension through the horizon. -/
theorem horizon_regular_actual_KG{z:ℝ}(hz:z∈Ioo (0:ℝ) 1):
    deriv (fun t=>Gauge.AxionScreen.p t*coreJet horizonY horizonD t) z+
      4/z^5*core horizonY z=0:=by
  have D:=horizonY_jet (horizon_interval_disk ⟨hz.1,hz.2.le⟩)
  have E:=actual_horizon_zero_momentum (show z∈Ioc (0:ℝ) 1 from ⟨hz.1,hz.2.le⟩)
  have R:=(compact_BF_ODE (m:=0) hz.1 D E).mpr (by ring)
  simpa using R

#print axioms horizon_amplitude
#print axioms actual_horizon_zero_momentum
#print axioms horizon_regular_actual_KG
end AdS5CFT4.Moduli.BFScreen
