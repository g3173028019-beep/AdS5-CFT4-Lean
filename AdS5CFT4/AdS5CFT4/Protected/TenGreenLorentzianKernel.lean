import AdS5CFT4.Protected.ScalarKLRetardedPoisson
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-! Actual imaginary jump of the analytic inverse fourth-power chord
in the ten-dimensional massless Green kernel. The imaginary part
is the third derivative of a genuine approximate identity, rather
than an ordinary function delta. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Lorentzian
open Real Complex Filter MeasureTheory Set Function AdS5CFT4.Protected.ScalarKL
open scoped Topology Interval

def p0(e x:ℝ):ℝ:=poisson e x
def p1(e x:ℝ):ℝ:=(-2*e*x)/(x^2+e^2)^2
def p2(e x:ℝ):ℝ:=2*e*(3*x^2-e^2)/(x^2+e^2)^3
def p3(e x:ℝ):ℝ:=24*e*x*(e^2-x^2)/(x^2+e^2)^4

theorem denom_pos {e:ℝ}(he:0<e)(x:ℝ):0<x^2+e^2:=by positivity
lemma actual_q_jet(e x:ℝ):HasDerivAt (fun t:ℝ=>t^2+e^2) (2*x) x:=by
 convert ((hasDerivAt_id x).pow 2).add_const (e^2) using 1
 · funext t;simp only [Pi.pow_apply,id_eq]
 · simp only [id_eq];ring
lemma p0_jet {e:ℝ}(he:0<e)(x:ℝ):HasDerivAt (p0 e) (p1 e x) x:=by
 unfold p0 poisson p1
 convert (hasDerivAt_const x e).div (actual_q_jet e x) (denom_pos he x).ne' using 1 <;>ring
lemma p1_jet {e:ℝ}(he:0<e)(x:ℝ):HasDerivAt (p1 e) (p2 e x) x:=by
 unfold p1 p2
 convert ((hasDerivAt_id x).const_mul (-2*e)).div ((actual_q_jet e x).pow 2)
   (pow_ne_zero _ (denom_pos he x).ne') using 1
 · rfl
 · simp only [Pi.pow_apply,id_eq]
   field_simp [(denom_pos he x).ne'] <;>ring
lemma p2_jet {e:ℝ}(he:0<e)(x:ℝ):HasDerivAt (p2 e) (p3 e x) x:=by
 unfold p2 p3
 convert ((((hasDerivAt_id x).pow 2).const_mul 3).sub_const (e^2)).const_mul (2*e) |>.div
    ((actual_q_jet e x).pow 3) (pow_ne_zero _ (denom_pos he x).ne') using 1
 · rfl
 · simp only [Pi.pow_apply,id_eq]
   field_simp [(denom_pos he x).ne'] <;>ring

lemma p0_cont {e:ℝ}(he:0<e):Continuous (p0 e):=continuous_iff_continuousAt.mpr fun x=>(p0_jet he x).continuousAt
lemma p1_cont {e:ℝ}(he:0<e):Continuous (p1 e):=continuous_iff_continuousAt.mpr fun x=>(p1_jet he x).continuousAt
lemma p2_cont {e:ℝ}(he:0<e):Continuous (p2 e):=continuous_iff_continuousAt.mpr fun x=>(p2_jet he x).continuousAt
lemma p3_cont {e:ℝ}(he:0<e):Continuous (p3 e):=by
 unfold p3
 have A:Continuous (fun x:ℝ=>24*e*x*(e^2-x^2)):=by fun_prop
 have B:Continuous (fun x:ℝ=>(x^2+e^2)^4):=by fun_prop
 exact A.div B (fun x=>pow_ne_zero _ (denom_pos he x).ne')

def analytic(e q:ℝ):ℂ:=((q:ℂ)+(e:ℂ)*I)⁻¹^4

/-- Literal imaginary part, including the sign of the upper
half-plane continuation. -/
theorem imaginary_is_derivative(e q:ℝ):
 (analytic e q).im=p3 e q/6:=by
 unfold analytic p3
 simp only [pow_succ,pow_zero,one_mul,Complex.mul_im,Complex.mul_re,Complex.inv_re,Complex.inv_im,
   Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
   zero_mul,mul_zero,zero_add,add_zero,mul_one,sub_zero,Complex.normSq_apply]
 by_cases H:q^2+e^2=0
 · have E:e=0:=by nlinarith
   have Q:q=0:=by subst e;nlinarith
   simp [E,Q]
 · field_simp [H,show q*q+e*e≠0 by convert H using 1 <;>ring] <;>ring

#print axioms p2_jet
#print axioms imaginary_is_derivative
end AdS5CFT4.Protected.TenGreen.Lorentzian
