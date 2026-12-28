import AdS5CFT4.SUSY.LorentzInversionTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! Caron-Huot arXiv:1703.00278, equal external weights,
eqs (4.2), (4.6), (4.7). The real convergent identity
kernel with h=β/2 and 0<d<1 is normalized by the source κ.
The Gamma reflection identity exactly cancels the two
endpoint Γ(1-d) factors against sin²πd. The Gamma expression
at integer d is kept separate from any bare real integral
there. -/
noncomputable section
namespace AdS5CFT4.SUSY.LorentzInversion
open Real MeasureTheory Set Filter
open scoped Topology

def kappa(k:ℕ):ℝ:=
 (Gamma (height k))^4/(2*π^2*Gamma (2*height k-1)*Gamma (2*height k))
def normalizedKernel(k:ℕ)(d z:ℝ):ℝ:=
 (2*(sin (π*d))^2*kappa k)*rawKernel k d z
def closedCoef(k:ℕ)(d:ℝ):ℝ:=
 (Gamma (height k))^2*Gamma (alpha k d)/
 (Gamma (2*height k-1)*Gamma (height k+beta d)*(Gamma d)^2)

lemma reflection_cancel{d:ℝ}(hd:0<d)(h1:d<1):
 (sin (π*d))^2*(Gamma (1-d))^2=π^2/(Gamma d)^2:=by
 have S:0<sin (π*d):=sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hd)
  (by nlinarith only [Real.pi_pos,h1,mul_pos Real.pi_pos (sub_pos.mpr h1)])
 have G:Gamma d≠0:=(Gamma_pos_of_pos hd).ne'
 apply (eq_div_iff (pow_ne_zero 2 G)).mpr
 calc
  _=(sin (π*d)*(Gamma d*Gamma (1-d)))^2:=by ring
  _=_:=by rw [Gamma_mul_Gamma_one_sub d];field_simp [S.ne']

theorem actual_inversion_gamma(k:ℕ){d:ℝ}(hd:0<d)(h1:d<1):
 (∫z in Ioo (0:ℝ) 1,normalizedKernel k d z)=closedCoef k d:=by
 have hp:=height_pos k
 have hp2:0<2*height k:=by positivity
 have hm:0<2*height k-1:=by unfold height;linarith [show (0:ℝ)≤(k:ℝ) by positivity]
 have hb:=beta_pos_domain h1
 have ha:=alpha_pos k hd
 have hpb:0<height k+beta d:=by positivity
 have G:Gamma d≠0:=(Gamma_pos_of_pos hd).ne'
 have M:(sin (π*d))^2*(Gamma (beta d))^2=π^2/(Gamma d)^2:=reflection_cancel hd h1
 unfold normalizedKernel
 rw [integral_const_mul,actual_raw_integral k hd h1,gauss_mass_gamma k ha hb (ab_sum k d)]
 unfold kappa closedCoef
 calc
  _=((sin (π*d))^2*(Gamma (beta d))^2) *
      ((Gamma (height k))^2*Gamma (alpha k d)/
      (π^2*Gamma (2*height k-1)*Gamma (height k+beta d))):=by
      field_simp [pi_ne_zero,(Gamma_pos_of_pos hp).ne',(Gamma_pos_of_pos hp2).ne',
        (Gamma_pos_of_pos hm).ne',(Gamma_pos_of_pos hpb).ne'] <;>ring
  _=_:=by
    rw [M]
    field_simp [pi_ne_zero,G,(Gamma_pos_of_pos hm).ne',(Gamma_pos_of_pos hpb).ne'] <;>ring

theorem normalized_integrable(k:ℕ){d:ℝ}(hd:0<d)(h1:d<1):
 IntegrableOn (normalizedKernel k d) (Ioo (0:ℝ) 1):=
 (raw_integrable k hd h1).const_mul _

/-- For every physical h≥2 the bare pointwise sin-weighted
kernel at d=2 is identically zero; this is not the endpoint
distribution defined by the Lorentzian contour. -/
theorem integer_bare_kernel_zero(k:ℕ)(z:ℝ):normalizedKernel k 2 z=0:=by
 unfold normalizedKernel
 simp [mul_comm π (2:ℝ),Real.sin_two_pi]
theorem integer_bare_integral_zero(k:ℕ):
 (∫z in Ioo (0:ℝ) 1,normalizedKernel k 2 z)=0:=by
 simp [integer_bare_kernel_zero]

/-- The source Gamma readout, evaluated at integer external
dimension, yields the usual nonzero factorial expression.
Here k=h−1=l+1 for the physical lowest-twist tower. -/
theorem closed_at_two(k:ℕ)(hk:0<k):closedCoef k 2=
 ((k.factorial:ℝ)^2*((k+1).factorial:ℝ))/
 (((2*k).factorial:ℝ)*((k-1).factorial:ℝ)):=by
 unfold closedCoef
 have A:alpha k 2=((k+1:ℕ):ℝ)+1:=by unfold alpha height;push_cast;ring
 have B:height k+beta 2=((k-1:ℕ):ℝ)+1:=by unfold height beta;rw [Nat.cast_sub (by omega)];push_cast;ring
 have C:2*height k-1=((2*k:ℕ):ℝ)+1:=by unfold height;push_cast;ring
 rw [A,B,C,show height k=(k:ℝ)+1 from rfl,
  Real.Gamma_nat_eq_factorial,Real.Gamma_nat_eq_factorial,
  Real.Gamma_nat_eq_factorial,Real.Gamma_nat_eq_factorial,
  show Gamma 2=1 by norm_num]
 ring

theorem closed_at_two_positive(k:ℕ)(hk:0<k):0<closedCoef k 2:=by
 rw [closed_at_two k hk]
 positivity

#print axioms reflection_cancel
#print axioms actual_inversion_gamma
#print axioms normalized_integrable
#print axioms integer_bare_integral_zero
#print axioms closed_at_two
#print axioms closed_at_two_positive
end AdS5CFT4.SUSY.LorentzInversion
