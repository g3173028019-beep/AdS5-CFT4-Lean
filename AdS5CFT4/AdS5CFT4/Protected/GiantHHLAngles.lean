import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
/-! # The D3 phase orbit and wrapped three-sphere are integrated separately
Hopf coordinates on S³ have density 2 sinχ cosχ dχ times two uniform
circles; the spectator circle is already integrated to one. In particular a
fixed classical φ is not a charge eigenstate. The following bilinear is
the complete degree-2 null harmonic, including its imaginary cross term. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL
open Real MeasureTheory intervalIntegral
open scoped Interval
def circular (f:ℝ→ℂ):ℂ:=(∫t in 0..(2*π),f t)/(2*(π:ℂ))
lemma quad {f:ℝ→ℝ}(hf:Continuous f)(h₁:(∫t in 0..(2*π),f t)=0)
 (h₂:(∫t in 0..(2*π),(f t)^2)=π)(a b d:ℂ):
 circular (fun t=>a*(f t:ℂ)^2+b*(f t:ℂ)+d)=a/2+d:=by
 have a₁:IntervalIntegrable (fun t=>a*(f t:ℂ)^2) volume 0 (2*π):=by apply Continuous.intervalIntegrable;fun_prop
 have a₂:IntervalIntegrable (fun t=>b*(f t:ℂ)) volume 0 (2*π):=by apply Continuous.intervalIntegrable;fun_prop
 rw [circular,intervalIntegral.integral_add (a₁.add a₂) intervalIntegrable_const,intervalIntegral.integral_add a₁ a₂,
   intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
 simp_rw [←Complex.ofReal_pow,intervalIntegral.integral_ofReal,h₁,h₂]
 simp [Algebra.smul_def] <;> push_cast <;> field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring
lemma cos_quad(a b d:ℂ):circular (fun t=>a*(cos t:ℂ)^2+b*(cos t:ℂ)+d)=a/2+d:=by
 apply quad continuous_cos
 · simp [integral_cos]
 · rw [integral_cos_sq];simp <;> ring
lemma sin_quad(a b d:ℂ):circular (fun t=>a*(sin t:ℂ)^2+b*(sin t:ℂ)+d)=a/2+d:=by
 apply quad continuous_sin
 · simp [integral_sin]
 · rw [integral_sin_sq];simp <;> ring
lemma phase_pair(a b c d:ℂ):circular (fun φ=>(a*(cos φ:ℂ)+b)*(c*(cos φ:ℂ)+d))=a*c/2+b*d:=by
 convert cos_quad (a*c) (a*d+b*c) (b*d) using 2;funext φ;ring
def hopf (f:ℝ→ℂ):ℂ:=∫χ in 0..(π/2),(2*sin χ*cos χ:ℝ)*f χ
lemma hopf_quad(a b:ℂ):hopf (fun χ=>a+b*(cos χ:ℂ)^2)=a+b/2:=by
 let F:=fun χ:ℝ=> -a*(cos χ:ℂ)^2-b*(cos χ:ℂ)^4/2
 have D(χ:ℝ):HasDerivAt F (((2*sin χ*cos χ:ℝ):ℂ)*(a+b*(cos χ:ℂ)^2)) χ:=by
   have dc:HasDerivAt (fun t:ℝ=>(cos t:ℂ)) (-(sin χ:ℂ)) χ:=by simpa using (hasDerivAt_cos χ).ofReal_comp
   convert (((dc.pow 2).const_mul (-a)).sub (((dc.pow 4).const_mul b).div_const 2)) using 1 <;> dsimp [F] <;> push_cast <;> ring
 rw [hopf,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun χ _ => D χ) (by apply Continuous.intervalIntegrable;fun_prop)]
 simp [F];ring
def orbit (f:ℝ→ℝ→ℝ→ℂ):ℂ:=hopf (fun χ=>circular (fun α=>circular (fun φ=>f φ χ α)))
def linearHarm(a b:ℂ)(φ χ α:ℝ):ℂ:=a*(cos φ:ℂ)+Complex.I*b*(cos χ:ℂ)*(sin α:ℂ)
theorem orbit_bilinear (a b c d:ℂ):orbit (fun φ χ α=>linearHarm a b φ χ α*linearHarm c d φ χ α)=a*c/2-b*d/4:=by
 unfold orbit linearHarm;simp_rw [phase_pair]
 have inner (χ:ℝ):circular (fun α=>a*c/2+(Complex.I*b*(cos χ:ℂ)*(sin α:ℂ))*(Complex.I*d*(cos χ:ℂ)*(sin α:ℂ)))=
   a*c/2+(-(b*d)/2)*(cos χ:ℂ)^2:=by
   have h:=sin_quad (-(b*d)*(cos χ:ℂ)^2) 0 (a*c/2)
   convert h using 1
   · congr 1;funext α;linear_combination (norm:=ring_nf) b*d*(cos χ:ℂ)^2*(sin α:ℂ)^2*Complex.I_sq
   · ring
 simp_rw [inner];rw [hopf_quad];ring
end AdS5CFT4.Protected.GiantHHL
#print axioms AdS5CFT4.Protected.GiantHHL.orbit_bilinear
