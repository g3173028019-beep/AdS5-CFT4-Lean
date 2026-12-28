import AdS5CFT4.SUSY.DetectorDirichletThree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # Pull back the actual pair of world-sheet oscillator vertices
For the ground state of the three transverse AdS bosonic oscillators,
the flat-space contraction has weight |2 sin(σ/2)|^s, s=α′ k₁·k₂.
The period is computed for the full convergence domain s>−1 by a genuine
smooth chart over the open circle; the coincident vertex has measure zero. -/
open Real Set Filter MeasureTheory
noncomputable section
namespace AdS5CFT4.SUSY.ColliderCircle
open DetectorDirichlet BetaContour
def angle(u:ℝ):=2*arctan (exp (u/2))
def d(u:ℝ):=exp (u/2)/(1+exp u)
def period(s:ℝ):=(1/(2*π))*∫σ in (0:ℝ)..2*π,|2*sin (σ/2)|^s
def half(s:ℝ):=(1+s)/2
theorem monoAngle:StrictMono angle:=by
  intro a b h;unfold angle;gcongr;exact arctan_strictMono (exp_lt_exp.mpr (by linarith))
theorem image:range angle=Ioo 0 π:=by
  ext θ;constructor
  · rintro ⟨u,rfl⟩;exact ⟨mul_pos (by norm_num) (arctan_pos.mpr (exp_pos _)),by unfold angle;linarith only [arctan_lt_pi_div_two (exp (u/2))]⟩
  · intro h;refine ⟨2*log (tan (θ/2)),?_⟩;unfold angle
    rw [show 2*log (tan (θ/2))/2=log (tan (θ/2)) by ring,exp_log (tan_pos_of_pos_of_lt_pi_div_two (by linarith [h.1]) (by linarith [h.2])),arctan_tan (by linarith [h.1,pi_pos]) (by linarith [h.2])];ring
theorem halfexp(u:ℝ):exp (u/2)^2=exp u:=by rw [sq,←exp_add];congr 1;ring
theorem deriv_angle(u:ℝ):HasDerivAt angle (d u) u:=by
  have H:=(((hasDerivAt_arctan _).comp u ((Real.hasDerivAt_exp _).comp u ((hasDerivAt_id' u).div_const 2))).const_mul 2)
  apply H.congr_deriv;simp [halfexp,d];ring
theorem sin_chart(u:ℝ):sin (angle u)=2*d u:=by
  rw [angle,sin_two_mul,sin_arctan,cos_arctan,halfexp]
  have S:=sq_sqrt (by positivity : 0≤1+exp u)
  unfold d;field_simp [(sqrt_pos_of_pos (by positivity : 0<1+exp u)).ne'];linear_combination -2*exp (u/2)*S
theorem repres(u:ℝ):d u=exp (u/2-shift u):=by rw [exp_sub,E];rfl

theorem pull (s u:ℝ):d u*|2*sin (angle u)|^s=4^s*(profile (half s) (half s) u).re:=by
  have R:(profile (half s) (half s) u).re=exp ((1+s)*(u/2-shift u)):=by
    rw [profile,canon,show ((half s:ℝ):ℂ)*u-((half s:ℂ)+(half s:ℂ))*shift u=(((1+s)*(u/2-shift u):ℝ):ℂ) by unfold half;push_cast;ring,←Complex.ofReal_exp];rfl
  rw [sin_chart,show 2*(2*d u)=4*d u by ring,abs_of_pos (by unfold d;positivity : 0<4*d u),
    Real.mul_rpow (by norm_num) (by unfold d;positivity),repres,←Real.exp_mul,R]
  rw [show (1+s)*(u/2-shift u)=(u/2-shift u)+(u/2-shift u)*s by ring,exp_add];ring

theorem beta_circle {s:ℝ}(h:-1<s):period s=4^s/π*(Gamma (half s)*Gamma (half s)/Gamma (2*half s)):=by
  have A:0<half s:=by unfold half;linarith
  have H:=integral_image_eq_integral_deriv_smul_of_monotoneOn (s:=Set.univ) MeasurableSet.univ
    (fun x _↦(deriv_angle x).hasDerivWithinAt) (monoAngle.monotone.monotoneOn Set.univ) (fun x:ℝ↦|2*sin x|^s)
  rw [Set.image_univ,image,setIntegral_univ] at H
  simp only [smul_eq_mul] at H;simp_rw [pull] at H;rw [integral_const_mul,integral_re (ip A A),integral_profile A A] at H
  have I:(∫σ in (0:ℝ)..2*π,|2*sin (σ/2)|^s)=2*∫x in (0:ℝ)..π,|2*sin x|^s:=by
    rw [intervalIntegral.integral_comp_div (fun x:ℝ↦|2*sin x|^s) (by norm_num : (2:ℝ)≠0)];simp [smul_eq_mul]
  unfold period;rw [I,intervalIntegral.integral_of_le pi_pos.le,integral_Ioc_eq_integral_Ioo,H];push_cast;ring

theorem oscillators {s:ℝ}(h:-1<s):period s=Gamma (1+s)/(Gamma (1+s/2))^2:=by
  have A:0<half s:=by unfold half;linarith
  have B:0<1+s/2:=by linarith
  have G:=Gamma_mul_Gamma_add_half (half s)
  rw [show half s+1/2=1+s/2 by unfold half;ring,show 2*half s=1+s by unfold half;ring,
    show 1-(1+s)= -s by ring,rpow_neg (by norm_num : 0≤(2:ℝ))] at G
  rw [beta_circle h,show 2*half s=1+s by unfold half;ring]
  have F:(4:ℝ)^s=((2:ℝ)^s)^2:=by rw [show (4:ℝ)=2*2 by norm_num,mul_rpow (by norm_num) (by norm_num)];ring
  rw [F];have P:=rpow_pos_of_pos (by norm_num : (0:ℝ)<2) s
  have N:=Gamma_pos_of_pos (show 0<1+s by linarith)
  have E:2^s*(Gamma (half s)*Gamma (1+s/2))=Gamma (1+s)*sqrt π:=by rw [G];field_simp
  field_simp [(Gamma_pos_of_pos B).ne',N.ne',pi_ne_zero]
  nlinarith only [congrArg (fun x:ℝ↦x^2) E,sq_sqrt pi_pos.le]

#print axioms beta_circle
#print axioms oscillators
end AdS5CFT4.SUSY.ColliderCircle
