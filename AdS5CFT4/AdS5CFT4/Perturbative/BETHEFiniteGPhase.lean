import AdS5CFT4.Perturbative.BETHEFiniteGDressing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue
/-! # Actual real branch of the two-particle SU(2) Bethe–Yang equation.
The source Bethe equation uses e^{iLp} = (u(p)-u(q)+i)/(u(p)-u(q)-i)
times exp(2iθ). Here q=-p, u=(1/2)cot(p/2)√(1+16g²sin²(p/2)).
The regular branch below is valid for small positive and negative p, not
a logarithm with an unspecified winding number. ABA is the physical input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set Complex MagnonRep BES
set_option backward.isDefEq.respectTransparency false
def rapidity(g p:ℝ):ℝ:=energy g p*Real.cos (p/2)/(2*Real.sin (p/2))
def cotRecip(g p:ℝ):ℝ:=Real.sin (p/2)/(energy g p*Real.cos (p/2))
def bareAngle(g p:ℝ):ℝ:=2*Real.arctan (cotRecip g p)
def scatteringAngle(g p:ℝ):ℝ:=bareAngle g p+2*theta g p (-p)
theorem energy_even(g p:ℝ):energy g (-p)=energy g p:=by
  unfold energy
  rw [show -p/2= -(p/2) by ring,Real.sin_neg,neg_sq]
theorem rapidity_odd(g p:ℝ):rapidity g (-p)= -rapidity g p:=by
  unfold rapidity
  rw [energy_even,show -p/2= -(p/2) by ring,Real.cos_neg,Real.sin_neg]
  ring
theorem cos_small {p:ℝ}(P:|p|≤1):1/2≤Real.cos (p/2):=by
  have H:=abs_cos_sub_cos_le (p/2) 0
  rw [Real.cos_zero,sub_zero,abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)] at H
  linarith [(abs_le.mp H).1]
theorem bare_bound(g p:ℝ)(P:|p|≤1):|bareAngle g p|≤2*|p|:=by
  have K:0<energy g p*Real.cos (p/2):=mul_pos (energy_pos _ _) (by linarith [cos_small P])
  have D:1/2≤energy g p*Real.cos (p/2):=by
    have H:=energy_ge_one g p
    nlinarith [mul_nonneg (show 0≤energy g p-1 by linarith)
      (show 0≤Real.cos (p/2) by linarith [cos_small P]),cos_small P]
  unfold bareAngle cotRecip
  rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.abs_arctan_le_abs.trans
  rw [abs_div,abs_of_pos K,div_le_iff₀ K]
  have E:=Real.abs_sin_le_abs (x:=p/2)
  rw [abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)] at E
  exact E.trans (by nlinarith [mul_nonneg (abs_nonneg p) (show 0≤energy g p*Real.cos (p/2)-1/2 by linarith)])
theorem bare_cont(g:ℝ):ContinuousOn (bareAngle g) (Icc (-1) 1):=by
  have E:Continuous (energy g):=by unfold energy;fun_prop
  have D:Continuous (fun p:ℝ=>energy g p*Real.cos (p/2)):=E.mul (by fun_prop)
  have Q:ContinuousOn (cotRecip g) (Icc (-1) 1):=by
    unfold cotRecip
    exact (show Continuous (fun p:ℝ=>Real.sin (p/2)) by fun_prop).continuousOn.div D.continuousOn
      (fun p hp=>mul_ne_zero (energy_pos g p).ne' (by linarith [cos_small (abs_le.mpr hp)]))
  unfold bareAngle
  exact (Real.continuous_arctan.comp_continuousOn Q).const_mul 2
def radius(G:ℝ):ℝ:=1/(2*(G+1))
def bound(G:ℝ):ℝ:=2+512*G^4*zeta 2
theorem radius_pos {G:ℝ}(H:0≤G):0<radius G:=by unfold radius;positivity
theorem radius_le_one {G:ℝ}(H:0≤G):radius G≤1:=by
  unfold radius
  rw [div_le_iff₀ (by positivity:0<2*(G+1))]
  linarith
theorem bound_pos(G:ℝ):0<bound G:=by unfold bound;positivity [(zetaPos (s:=2) (by decide)).le]
theorem total_cont(g G:ℝ)(H:|g|≤G):ContinuousOn (scatteringAngle g) (Icc (-radius G) (radius G)):=by
  have Q:=radius_le_one ((abs_nonneg _).trans H)
  have B:ContinuousOn (bareAngle g) (Icc (-radius G) (radius G)):=(bare_cont g).mono
    (fun p hp=>⟨by linarith [hp.1],by linarith [hp.2]⟩)
  exact B.add ((pairPhase_contOn g G H).const_mul 2)
theorem total_bound(g G p:ℝ)(H:|g|≤G)(P:|p|≤radius G):
    |scatteringAngle g p|≤bound G*|p|:=by
  have Q:|p|≤1:=P.trans (radius_le_one ((abs_nonneg _).trans H))
  have Z:0≤zeta 2:=(zetaPos (by decide)).le
  have U:p^2≤|p|:=by rw [←sq_abs p];nlinarith [mul_nonneg (abs_nonneg p) (show 0≤1-|p| by linarith)]
  unfold scatteringAngle bound
  calc
    _≤|bareAngle g p|+|2*theta g p (-p)|:=abs_add_le _ _
    _≤2*|p|+2*(256*G^4*zeta 2*p^2):=by
      rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
      exact add_le_add (bare_bound g p Q)
        (mul_le_mul_of_nonneg_left (uniform_small_pair g G p H P) (by norm_num))
    _≤(2+512*G^4*zeta 2)*|p|:=by
      have K:=mul_le_mul_of_nonneg_left U (show 0≤512*G^4*zeta 2 by positivity)
      linarith
theorem zero_angle(g:ℝ):scatteringAngle g 0=0:=by
  simp [scatteringAngle,bareAngle,cotRecip,theta_diagonal]
/-- Regular exact rational phase, using an explicit tangent half-angle. -/
theorem physical_rational_phase(t:ℝ):
    phase (2*Real.arctan t)=(1+Complex.I*(t:ℂ))/(1-Complex.I*(t:ℂ)):=by
  let a:=Real.arctan t
  have D:(1:ℂ)-Complex.I*(t:ℂ)≠0:=by intro H;have E:=congrArg Complex.re H;simp at E
  have C:Real.cos a≠0:=(Real.cos_arctan_pos t).ne'
  have E:Real.sin a=t*Real.cos a:=by
    have H:Real.sin a/Real.cos a=t:=by rw [←Real.tan_eq_sin_div_cos];exact Real.tan_arctan _
    exact (div_eq_iff C).mp H
  have F:Real.cos a^2+Real.sin a^2=1:=Real.cos_sq_add_sin_sq _
  rw [eq_div_iff D]
  change phase (2*a)*(1-Complex.I*(t:ℂ))=_
  unfold phase
  rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_two_mul,Real.sin_two_mul]
  apply Complex.ext
  · simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,zero_sub,sub_zero]
    nlinarith [congrArg (fun x:ℝ=>2*Real.sin a*x) E,F]
  · simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,zero_sub,sub_zero]
    nlinarith [congrArg (fun x:ℝ=>2*Real.cos a*x) E,F]
theorem bare_phase_actual(g p:ℝ)(P:0<p)(Q:p≤1):
    phase (bareAngle g p)=
      (((rapidity g p-rapidity g (-p):ℝ):ℂ)+Complex.I)/
      (((rapidity g p-rapidity g (-p):ℝ):ℂ)-Complex.I):=by
  have S:0<Real.sin (p/2):=Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])
  have C:0<energy g p*Real.cos (p/2):=mul_pos (energy_pos _ _) (by linarith [cos_small (by rwa [abs_of_pos P])])
  have U:rapidity g p-rapidity g (-p)=energy g p*Real.cos (p/2)/Real.sin (p/2):=by
    rw [rapidity_odd];unfold rapidity;ring
  have T:cotRecip g p*(rapidity g p-rapidity g (-p))=1:=by
    rw [U];unfold cotRecip;field_simp [S.ne',C.ne'] <;> exact div_self C.ne'
  have M:0<rapidity g p-rapidity g (-p):=by rw [U];positivity
  rw [bareAngle,physical_rational_phase]
  let u:ℝ:=rapidity g p-rapidity g (-p)
  have V:(u:ℂ)-Complex.I≠0:=by intro H;have E:=congrArg Complex.im H;simp at E
  have W:1-Complex.I*(cotRecip g p:ℂ)≠0:=by intro H;have E:=congrArg Complex.re H;simp at E
  change _=((u:ℂ)+Complex.I)/((u:ℂ)-Complex.I)
  have X:((cotRecip g p:ℂ)*(u:ℂ))=1:=by exact_mod_cast T
  apply (div_eq_div_iff W V).2
  linear_combination (2*Complex.I)*X
end AdS5CFT4.Perturbative.BetheFiniteG
#print axioms AdS5CFT4.Perturbative.BetheFiniteG.total_bound
#print axioms AdS5CFT4.Perturbative.BetheFiniteG.bare_phase_actual
