import AdS5CFT4.Perturbative.BPSTTransverseChart
import AdS5CFT4.Localization.IIBR4Heat
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Spectral inversion and transverse spreading at physical rapidity

In the radial principal series the H³ Plancherel factor is ν² dν/(2π²)
on the half-line. Inverting the actual propagated spherical modes yields
the normalized Gaussian of geodesic separation times ρ/sinhρ, not a purely
one-dimensional Gaussian. The time-domain generator and delta
normalization are checked separately. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge.H3
open Real Filter MeasureTheory Set
open scoped Topology
set_option linter.unusedSimpArgs false

def gaussian (t q:ℝ):=exp (-t*q^2)
def weight (t r:ℝ):=∫q:ℝ,q*sin (r*q)*gaussian t q

theorem sine_transform {t:ℝ} (T:0<t) (r:ℝ):
    Integrable (fun q=>q*sin (r*q)*gaussian t q) ∧ weight t r=r/(2*t)*sqrt (π/t)*exp (-r^2/(4*t)):=by
  let s:=fun q:ℝ=>sin (r*q)
  let c:=fun q:ℝ=>cos (r*q)
  let g:=gaussian t
  let dg:=fun q=>-2*t*(q*g q)
  let ds:=fun q=>r*c q
  have G:Integrable g:=integrable_exp_neg_mul_sq T
  have Q:Integrable (fun q=>q*g q):=integrable_mul_exp_neg_mul_sq T
  have A:∀q,s q ∈ Icc (-1:ℝ) 1:=fun q=>⟨neg_one_le_sin _,sin_le_one _⟩
  have B:∀q,c q ∈ Icc (-1:ℝ) 1:=fun q=>⟨neg_one_le_cos _,cos_le_one _⟩
  have bS (q:ℝ):‖s q‖≤1:=by rw [norm_eq_abs,abs_le];exact A q
  have bC (q:ℝ):‖c q‖≤1:=by rw [norm_eq_abs,abs_le];exact B q
  have C:Integrable (fun q=>c q*g q):=G.bdd_mul (c:=1) (by unfold c;fun_prop) (Eventually.of_forall bC)
  have I:Integrable (fun q=>s q*(q*g q)):=Q.bdd_mul (c:=1) (by unfold s;fun_prop) (Eventually.of_forall bS)
  have S:Integrable (s*g):=G.bdd_mul (f:=s) (c:=1) (show AEStronglyMeasurable s volume from (show Continuous s by unfold s;fun_prop).aestronglyMeasurable) (Eventually.of_forall bS)
  have IG:Integrable (s*dg):=by convert I.const_mul (-2*t) using 1;funext q;unfold dg;simp only [Pi.mul_apply];ring
  have IC:Integrable (ds*g):=by convert C.const_mul r using 1;funext q;unfold ds;simp only [Pi.mul_apply];ring
  have F (q:ℝ):HasDerivAt s (ds q) q:=by simpa [s,ds,c,mul_comm] using ((hasDerivAt_id q).const_mul r).sin
  have E (q:ℝ):HasDerivAt g (dg q) q:=by
    apply (((hasDerivAt_pow 2 q).const_mul (-t)).exp).congr_deriv
    simp [g,dg,gaussian];ring
  have U:=integral_mul_deriv_eq_deriv_mul_of_integrable (u:=s) (v:=g) (fun q _=>F q) (fun q _=>E q) IG IC S
  have W (q:ℝ):s q*dg q=(-2*t)*(q*sin (r*q)*gaussian t q):=by unfold s dg g;ring
  have J (q:ℝ):ds q*g q=r*(cos (r*q)*exp (-t*q^2)):=by unfold g gaussian ds c;ring
  simp_rw [W,J,integral_const_mul] at U
  rw [AdS5CFT4.Localization.IIBR4Heat.heat_transform T r] at U
  refine ⟨I.congr (Eventually.of_forall (fun q=>by unfold s g;ring)),?_⟩
  have Q':2*t*weight t r=r*(sqrt (π/t)*exp (-r^2/(4*t))):=by unfold weight;linarith only [U]
  rw [show r/(2*t)*sqrt (π/t)*exp (-r^2/(4*t))=(r*(sqrt (π/t)*exp (-r^2/(4*t))))/(2*t) by ring]
  exact (eq_div_iff (by positivity)).mpr (by rw [mul_comm];exact Q')

def spectralDensity (t r ν:ℝ):=ν^2*wave ν r*exp (-(1+ν^2)*t)/(4*π^2)
def heat (t r:ℝ):=exp (-t-r^2/(4*t)) * (r/sinh r) /(8*π*t*sqrt (π*t))

theorem spectral_heat {t r:ℝ} (T:0<t) (R:0<r):
    Integrable (spectralDensity t r) ∧ (∫ν:ℝ,spectralDensity t r ν)=heat t r:=by
  let a:=exp (-t)/(4*π^2*sinh r)
  have E:spectralDensity t r=fun ν=>a*(ν*sin (r*ν)*gaussian t ν):=by
    funext ν;unfold spectralDensity wave lift incoming a gaussian;by_cases V:ν=0
    · simp [V]
    · rw [if_neg V,show -(1+ν^2)*t= -t+ -t*ν^2 by ring,exp_add,mul_comm ν r]
      field_simp [pi_ne_zero,(sinh_pos_iff.mpr R).ne',V] <;>ring
  rw [E];refine ⟨(sine_transform T r).1.const_mul a,?_⟩
  rw [integral_const_mul,←weight,(sine_transform T r).2]
  unfold a heat;rw [sub_eq_add_neg,exp_add,sqrt_div pi_pos.le,sqrt_mul pi_pos.le]
  have S:=sq_sqrt pi_pos.le;have V:=sq_sqrt T.le
  field_simp [T.ne',pi_ne_zero,(sqrt_pos.mpr T).ne',(sqrt_pos.mpr pi_pos).ne',(sinh_pos_iff.mpr R).ne']
  ring_nf at *;nlinarith

end AdS5CFT4.Perturbative.Regge.H3
#print axioms AdS5CFT4.Perturbative.Regge.H3.spectral_heat
