import AdS5CFT4.Perturbative.SphereKobaNielsenDerivative
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Analytic continuation from the independently integrated
real slice to the entire absolute-convergence tube, using
one-variable identity theorems successively. This is a theorem
about the literal convergent complex area integral, not an
assertion of convergent integrals at physical poles. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Sphere
open Real Complex MeasureTheory Set Filter
open scoped Topology

def strip(c:ℝ):Set ℂ:=Complex.re ⁻¹' Ioo 0 c
theorem strip_open(c:ℝ):IsOpen (strip c):=isOpen_Ioo.preimage Complex.continuous_re
theorem strip_convex(c:ℝ):Convex ℝ (strip c):=
  (convex_Ioo (𝕜:=ℝ) 0 c).linear_preimage Complex.reCLM.toLinearMap

theorem strip_identity(c:ℝ)(hc:0<c)(f g:ℂ→ℂ)
    (hf:AnalyticOnNhd ℂ f (strip c))(hg:AnalyticOnNhd ℂ g (strip c))
    (hreal:∀t:ℝ,0<t→t<c→f t=g t):EqOn f g (strip c):=by
  let t:=c/2
  have ht:0<t:=by unfold t;linarith
  have htc:t<c:=by unfold t;linarith
  have hcl:t∈closure (Ioo t c):=by
    rw [closure_Ioo htc.ne]
    exact ⟨le_rfl,htc.le⟩
  have J:=mem_closure_image (f:=fun x:ℝ=>(x:ℂ)) Complex.continuous_ofReal.continuousAt hcl
  have S:(fun x:ℝ=>(x:ℂ)) '' (Ioo t c)⊆ {z|f z=g z}\{(t:ℂ)}:=by
    rintro z ⟨x,hx,rfl⟩
    refine ⟨hreal x (ht.trans hx.1) hx.2,?_⟩
    simpa only [mem_singleton_iff,Complex.ofReal_inj] using hx.1.ne'
  have H:(t:ℂ)∈strip c:=by
    change ((t:ℂ).re∈Ioo 0 c)
    simpa using (show t∈Ioo 0 c from ⟨ht,htc⟩)
  exact hf.eqOn_of_preconnected_of_mem_closure hg (strip_convex c).isPreconnected H
    (closure_mono S J)

def den(a b:ℂ):ℂ:=Complex.Gamma (1-a)*Complex.Gamma (1-b)*Complex.Gamma (a+b)
def num(a b:ℂ):ℂ:=(π:ℂ)*Complex.Gamma a*Complex.Gamma b*Complex.Gamma (1-a-b)
def weighted(a b:ℂ):ℂ:=complexIntegral a b*den a b

theorem real_embed(a b:ℝ)(z:ℂ):complexKN a b z=(knKernel a b z:ℂ):=by
  unfold complexKN knKernel
  simp only [Complex.ofReal_mul,Complex.ofReal_cpow (sq_nonneg _),Complex.ofReal_sub,Complex.ofReal_one]

theorem weighted_real(a b:ℝ)(ha:0<a)(hb:0<b)(hs:a+b<1):weighted a b=num a b:=by
  have E:complexIntegral a b=(knIntegral a b:ℂ):=by
    unfold complexIntegral knIntegral
    simp_rw [real_embed,integral_complex_ofReal]
  unfold weighted den num
  rw [E,kn_gamma a b ha hb hs]
  simp only [←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_add,Complex.Gamma_ofReal,Complex.ofReal_mul,Complex.ofReal_div]
  have D:den a b≠0:=by
    unfold den
    apply mul_ne_zero
    · exact mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simp;linarith))
        (Complex.Gamma_ne_zero_of_re_pos (by simp;linarith))
    · exact Complex.Gamma_ne_zero_of_re_pos (by simp;linarith)
  have H:((Gamma (1-a):ℝ):ℂ)*((Gamma (1-b):ℝ):ℂ)*((Gamma (a+b):ℝ):ℂ)≠0:=by
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Gamma_pos_of_pos (by linarith)).ne')
      (Complex.ofReal_ne_zero.mpr (Gamma_pos_of_pos (by linarith)).ne'))
      (Complex.ofReal_ne_zero.mpr (Gamma_pos_of_pos (by positivity)).ne')
  exact div_mul_cancel₀ _ H

theorem gamma_diff(z:ℂ)(hz:0<z.re):DifferentiableAt ℂ Complex.Gamma z:=by
  apply Complex.differentiableAt_Gamma
  intro m h
  have H:=congrArg Complex.re h
  simp at H
  linarith [Nat.cast_nonneg (α:=ℝ) m]

theorem weighted_analytic(b:ℂ)(hb:0<b.re):AnalyticOnNhd ℂ (fun a=>weighted a b) (strip (1-b.re)):=by
  apply DifferentiableOn.analyticOnNhd _ (strip_open _)
  intro a ha
  have A:0<a.re ∧ a.re<1-b.re:=ha
  have D: DifferentiableAt ℂ (fun w=>complexIntegral w b) a:=
    (measured_complex_derivative a b A.1 hb (by linarith [A.2])).2.differentiableAt
  have G1:DifferentiableAt ℂ (fun w=>Complex.Gamma (1-w)) a:=
    (gamma_diff (1-a) (by simp;linarith [A.2])).comp a (by fun_prop)
  have G2:DifferentiableAt ℂ (fun w:ℂ=>Complex.Gamma (1-b)) a:=differentiableAt_const _
  have G3:DifferentiableAt ℂ (fun w=>Complex.Gamma (w+b)) a:=
    (gamma_diff (a+b) (by simp;linarith [A.1])).comp a (by fun_prop)
  exact (D.mul ((G1.mul G2).mul G3)).differentiableWithinAt

theorem num_analytic(b:ℂ)(hb:0<b.re):AnalyticOnNhd ℂ (fun a=>num a b) (strip (1-b.re)):=by
  apply DifferentiableOn.analyticOnNhd _ (strip_open _)
  intro a ha
  have A:0<a.re ∧ a.re<1-b.re:=ha
  have G1:DifferentiableAt ℂ Complex.Gamma a:=gamma_diff a A.1
  have G2:DifferentiableAt ℂ (fun w:ℂ=>Complex.Gamma b) a:=differentiableAt_const _
  have G3:DifferentiableAt ℂ (fun w=>Complex.Gamma (1-w-b)) a:=
    (gamma_diff (1-a-b) (by simp;linarith [A.2])).comp a (by fun_prop)
  exact (((differentiableAt_const (π:ℂ)).mul G1).mul G2 |>.mul G3).differentiableWithinAt

theorem weighted_first(a:ℂ)(b:ℝ)(ha:0<a.re)(hb:0<b)(hs:a.re+b<1):
    weighted a b=num a b:=by
  have H:0<(b:ℂ).re:=by simpa using hb
  have D:=strip_identity (1-b) (by linarith) (fun w=>weighted w b) (fun w=>num w b)
    (by simpa using weighted_analytic (b:ℂ) H) (by simpa using num_analytic (b:ℂ) H)
    (fun t ht htc=>weighted_real t b ht hb (by linarith))
  exact D (show a∈strip (1-b) from ⟨ha,by linarith⟩)

theorem complex_swap(a b:ℂ)(z:ℂ):complexKN a b (1-z)=complexKN b a z:=by
  unfold complexKN
  rw [norm_sub_rev (1:ℂ) z,show 1-z-1=-z by ring,norm_neg,mul_comm]

theorem integral_swap(a b:ℂ):complexIntegral a b=complexIntegral b a:=by
  unfold complexIntegral
  rw [←integral_sub_left_eq_self (complexKN a b) volume 1]
  simp_rw [complex_swap]

theorem weighted_swap(a b:ℂ):weighted a b=weighted b a:=by
  unfold weighted den
  rw [integral_swap a b]
  ring_nf

theorem num_swap(a b:ℂ):num a b=num b a:=by
  unfold num
  rw [show 1-a-b=1-b-a by ring]
  ring

theorem complex_beta(a b:ℂ)(ha:0<a.re)(hb:0<b.re)(hs:a.re+b.re<1):
    complexIntegral a b=num a b/den a b:=by
  have H:=strip_identity (1-a.re) (by linarith) (fun w=>weighted w a) (fun w=>num w a)
    (weighted_analytic a ha) (num_analytic a ha) (fun t ht htc=>by
      rw [weighted_swap,num_swap]
      exact weighted_first a t ha ht (by linarith))
  have E:=H (show b∈strip (1-a.re) from ⟨hb,by linarith⟩)
  change weighted b a=num b a at E
  rw [weighted_swap,num_swap] at E
  have D:den a b≠0:=by
    unfold den
    apply mul_ne_zero
    · exact mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simp;linarith))
        (Complex.Gamma_ne_zero_of_re_pos (by simp;linarith))
    · exact Complex.Gamma_ne_zero_of_re_pos (by simp;linarith)
  exact (eq_div_iff D).2 E
#print axioms strip_identity
#print axioms complex_beta
end AdS5CFT4.Perturbative.Sphere
