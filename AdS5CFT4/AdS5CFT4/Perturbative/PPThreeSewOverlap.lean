import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! Kinematic three-string sewing on the actual unit parent
world-sheet circle. Daughter one has interval [0,y], daughter
two [y,1], normalized by their own lengths. The overlap is a
genuine integral of the original parent and daughter Fourier
modes, with the resonance handled without a divided zero.
This is the kinematic coordinate overlap, not the full
mass-dependent interacting light-cone SFT vertex. -/
noncomputable section
namespace AdS5CFT4.Perturbative.PPThreeSew
open Real Complex Set MeasureTheory
open scoped Interval

def phase(t:ℝ):ℂ:=Complex.exp ((2*π*t:ℝ)*Complex.I)
def mode(n:ℤ)(s:ℝ):ℂ:=phase ((n:ℝ)*s)
def segmentMode(a L:ℝ)(m:ℤ)(s:ℝ):ℂ:=
  ((1/sqrt L:ℝ):ℂ)*mode m ((s-a)/L)
def overlap(a L:ℝ)(n m:ℤ):ℂ:=
  ∫s in a..a+L,star (mode n s)*segmentMode a L m s

theorem phase_add(s t:ℝ):phase (s+t)=phase s*phase t:=by
  unfold phase;rw [←Complex.exp_add];push_cast;congr 1;ring

theorem phase_neg(t:ℝ):star (phase t)=phase (-t):=by
  unfold phase
  rw [Complex.star_def,←Complex.exp_conj]
  simp [Complex.conj_I, map_ofNat]

theorem phase_norm(t:ℝ):‖phase t‖=1:=by
  unfold phase
  rw [Complex.norm_exp]
  simp

theorem mode_norm(n:ℤ)(s:ℝ):‖mode n s‖=1:=phase_norm _

theorem phase_unit(t:ℝ):phase t*phase (-t)=1:=by
  rw [←phase_add,add_neg_cancel]
  simp [phase]

theorem phase_local_period(r:ℝ):
    (∫t in (0:ℝ)..1,phase (r*t))=
      phase (r/2)*((sinc (π*r):ℝ):ℂ):=by
  by_cases R:r=0
  · subst r;simp [phase,sinc_zero]
  let k:=π*r
  have K:k ≠ 0:=mul_ne_zero pi_ne_zero R
  have H:=intervalIntegral.integral_comp_mul_add (a:=0) (b:=1)
    (f:=fun x:ℝ=>Complex.exp ((x:ℂ)*Complex.I))
    (c:=2*k) (mul_ne_zero (by norm_num) K) (-k)
  have E:(∫t in (0:ℝ)..1,Complex.exp (((2*k*t-k:ℝ):ℂ)*Complex.I))=
      ((sinc k:ℝ):ℂ):=by
    rw [show (2*k)*(0:ℝ)+ -k= -k by ring,show (2*k)*1+ -k=k by ring,
      integral_exp_mul_I_eq_sinc] at H
    rw [Complex.real_smul] at H
    convert H using 1
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr K]
  have W(t:ℝ):phase (r*t)=phase (r/2)*Complex.exp (((2*k*t-k:ℝ):ℂ)*Complex.I):=by
    unfold phase k
    rw [←Complex.exp_add]
    push_cast;congr 1;ring
  simp_rw [W]
  rw [intervalIntegral.integral_const_mul,E]

theorem segment_rescale {a L:ℝ}(P:0< L)(n m:ℤ):
    overlap a L n m=((sqrt L:ℝ):ℂ)*phase (-(n:ℝ)*a)*
      (∫t in (0:ℝ)..1,phase (((m:ℝ)-(n:ℝ)*L)*t)):=by
  let F:ℝ→ℂ:=fun s=>star (mode n s)*segmentMode a L m s
  have H:=intervalIntegral.smul_integral_comp_add_mul (a:=0) (b:=1) F L a
  rw [show a+L*(0:ℝ)=a by ring,show a+L*1=a+L by ring] at H
  have W(t:ℝ):F (a+L*t)=((1/sqrt L:ℝ):ℂ)*phase (-(n:ℝ)*a)*
      phase (((m:ℝ)-(n:ℝ)*L)*t):=by
    unfold F mode segmentMode
    rw [phase_neg,show (a+L*t-a)/L=t by field_simp [P.ne'];ring]
    rw [show -((n:ℝ)*(a+L*t))= -(n:ℝ)*a+(-(n:ℝ)*L*t) by ring,phase_add]
    unfold mode
    rw [show ((m:ℝ)-(n:ℝ)*L)*t= -(n:ℝ)*L*t+(m:ℝ)*t by ring,phase_add]
    ring
  unfold overlap
  rw [←H]
  simp_rw [W]
  rw [intervalIntegral.integral_const_mul,Complex.real_smul]
  have S:((L:ℝ):ℂ)*((1/sqrt L:ℝ):ℂ)=((sqrt L:ℝ):ℂ):=by
    norm_cast
    rw [←mul_div_assoc,mul_one]
    exact (div_eq_iff (sqrt_pos_of_pos P).ne').mpr (by rw [←sq,Real.sq_sqrt P.le])
  rw [←mul_assoc,←mul_assoc,S]

theorem actual_overlap {a L:ℝ}(P:0< L)(n m:ℤ):
    overlap a L n m=((sqrt L:ℝ):ℂ)*phase (-(n:ℝ)*a)*
      (phase (((m:ℝ)-(n:ℝ)*L)/2)*((sinc (π*((m:ℝ)-(n:ℝ)*L)):ℝ):ℂ)):=by
  rw [segment_rescale P,phase_local_period]

theorem actual_overlap_norm_sq {a L:ℝ}(P:0< L)(n m:ℤ):
    ‖overlap a L n m‖^2=L*(sinc (π*((m:ℝ)-(n:ℝ)*L)))^2:=by
  rw [actual_overlap P,norm_mul,norm_mul,norm_mul,phase_norm,phase_norm,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),mul_one,one_mul,mul_pow,sq_sqrt P.le,sq_abs]

theorem resonance_norm {a L:ℝ}(P:0< L)(n m:ℤ)(E:(m:ℝ)=(n:ℝ)*L):
    ‖overlap a L n m‖^2=L:=by
  rw [actual_overlap_norm_sq P,E,sub_self,mul_zero,sinc_zero,one_pow,mul_one]

theorem norm_same_daughter_pair {a L:ℝ}(P:0< L)(n m:ℤ):
    ‖overlap a L n m * star (overlap a L n m)‖=
      L*(sinc (π*((m:ℝ)-(n:ℝ)*L)))^2:=by
  rw [norm_mul,norm_star,←sq,actual_overlap_norm_sq P]

#print axioms phase_local_period
#print axioms actual_overlap
#print axioms actual_overlap_norm_sq
end AdS5CFT4.Perturbative.PPThreeSew
