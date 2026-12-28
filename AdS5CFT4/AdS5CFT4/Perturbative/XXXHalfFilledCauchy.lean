import AdS4CFT3.MellinContactDoubleFourier
import AdS5CFT4.Perturbative.XXXCountingMass
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Fourier.Inversion
/-! # Actual real Cauchy convolution kernels of the logarithmic Bethe equation.
The transform is obtained by literal half-line exponential integration
followed by true Fourier inversion, avoiding a postulated contour
residue or transform table. Fourier convention is exp(−2π i xξ). -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.HalfFilled
open Real Complex MeasureTheory Set Filter
open scoped FourierTransform Topology
open AdS4CFT3.MellinContactDoubleFourier
set_option backward.isDefEq.respectTransparency false
def decay (a x:ℝ):ℂ:=((Real.exp (-2*π*a*|x|):ℝ):ℂ)
def cauchy (a x:ℝ):ℂ:=((a/(π*(a^2+x^2)):ℝ):ℂ)
theorem decay_cont (a:ℝ):Continuous (decay a):=by unfold decay;fun_prop
theorem cauchy_cont {a:ℝ} (A:0<a):Continuous (cauchy a):=by unfold cauchy;fun_prop (disch:=intro x;positivity)
def plusCoeff (a ξ:ℝ):ℂ:=((-2*π*a:ℝ):ℂ)-((2*π*ξ:ℝ):ℂ)*Complex.I
def minusCoeff (a ξ:ℝ):ℂ:=((2*π*a:ℝ):ℂ)-((2*π*ξ:ℝ):ℂ)*Complex.I
theorem plus_re_neg {a:ℝ} (A:0<a) (ξ:ℝ):(plusCoeff a ξ).re<0:=by unfold plusCoeff;simp;positivity
theorem minus_re_pos {a:ℝ} (A:0<a) (ξ:ℝ):0<(minusCoeff a ξ).re:=by unfold minusCoeff;simp;positivity
def transformed (a ξ x:ℝ):ℂ:=phase x ξ*decay a x
theorem actual_plus {a ξ x:ℝ} (X:0<x):transformed a ξ x=Complex.exp (plusCoeff a ξ*x):=by
  unfold transformed phase decay plusCoeff
  rw [Complex.ofReal_exp,←Complex.exp_add,abs_of_pos X]
  congr 1;push_cast;ring
theorem actual_minus {a ξ x:ℝ} (X:x≤0):transformed a ξ x=Complex.exp (minusCoeff a ξ*x):=by
  unfold transformed phase decay minusCoeff
  rw [Complex.ofReal_exp,←Complex.exp_add,abs_of_nonpos X]
  congr 1;push_cast;ring
theorem transformed_L1 {a:ℝ} (A:0<a) (ξ:ℝ):Integrable (transformed a ξ):=by
  have P:IntegrableOn (transformed a ξ) (Ioi (0:ℝ)):=
    (integrableOn_exp_mul_complex_Ioi (plus_re_neg A ξ) 0).congr_fun (fun x X=>(actual_plus X).symm) measurableSet_Ioi
  have M:IntegrableOn (transformed a ξ) (Iic (0:ℝ)):=
    (integrableOn_exp_mul_complex_Iic (minus_re_pos A ξ) 0).congr_fun (fun x X=>(actual_minus X).symm) measurableSet_Iic
  have U:Ioi (0:ℝ) ∪ Iic 0=univ:=by rw [←compl_Ioi,union_compl_self]
  have H:=P.union M
  rw [U,integrableOn_univ] at H
  exact H
theorem decay_L1 {a:ℝ} (A:0<a):Integrable (decay a):=by
  have E:transformed a 0=decay a:=by funext x;simp [transformed,phase]
  rw [←E];exact transformed_L1 A 0
theorem cauchy_L1 {a:ℝ} (A:0<a):Integrable (cauchy a):=by
  exact (AdS5CFT4.Perturbative.XXX.Counting.kernel_L1 A).ofReal
theorem decay_fourier {a:ℝ} (A:0<a) (ξ:ℝ):𝓕 (decay a) ξ=cauchy a ξ:=by
  rw [formula]
  change (∫x:ℝ,transformed a ξ x)=_
  rw [←integral_add_compl measurableSet_Ioi (transformed_L1 A ξ),compl_Ioi]
  have L:(∫x in Ioi (0:ℝ),transformed a ξ x)=∫x in Ioi (0:ℝ),Complex.exp (plusCoeff a ξ*x):=by
    apply setIntegral_congr_fun measurableSet_Ioi;intro x X;exact actual_plus X
  have R:(∫x in Iic (0:ℝ),transformed a ξ x)=∫x in Iic (0:ℝ),Complex.exp (minusCoeff a ξ*x):=by
    apply setIntegral_congr_fun measurableSet_Iic;intro x X;exact actual_minus X
  rw [L,R,integral_exp_mul_complex_Ioi (plus_re_neg A ξ),integral_exp_mul_complex_Iic (minus_re_pos A ξ)]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  have P:plusCoeff a ξ≠0:=by intro E;have H:=plus_re_neg A ξ;rw [E,Complex.zero_re] at H;exact (lt_irrefl _) H
  have M:minusCoeff a ξ≠0:=by intro E;have H:=minus_re_pos A ξ;rw [E,Complex.zero_re] at H;exact (lt_irrefl _) H
  unfold cauchy
  push_cast
  field_simp [P,M,Complex.ofReal_ne_zero.mpr (show a^2+ξ^2≠0 by positivity),Complex.ofReal_ne_zero.mpr pi_ne_zero]
  unfold plusCoeff minusCoeff
  push_cast
  ring_nf
  simp [Complex.I_sq]
  have D:(a:ℂ)^2+(ξ:ℂ)^2≠0:=by exact_mod_cast (show a^2+ξ^2≠0 by positivity)
  field_simp [D] <;>ring
theorem cauchy_fourier {a:ℝ} (A:0<a) (ξ:ℝ):𝓕 (cauchy a) ξ=decay a ξ:=by
  have E:𝓕 (decay a)=cauchy a:=funext (decay_fourier A)
  have F:Integrable (𝓕 (decay a)):=by rw [E];exact cauchy_L1 A
  have H:= (decay_cont a).fourierInv_fourier_eq (decay_L1 A) F
  rw [E] at H
  have K:=congrFun H (-ξ)
  rw [Real.fourierInv_eq_fourier_neg,neg_neg] at K
  simpa [decay,abs_neg] using K
theorem cauchy_mass {a:ℝ} (A:0<a):(∫x:ℝ,cauchy a x)=1:=by
  have E:=cauchy_fourier A 0
  rw [formula] at E
  simpa [phase,decay] using E
end AdS5CFT4.Perturbative.XXX.HalfFilled
#print axioms AdS5CFT4.Perturbative.XXX.HalfFilled.cauchy_fourier
