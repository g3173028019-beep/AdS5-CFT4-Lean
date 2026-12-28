import AdS5CFT4.Gauge.GlobalBreathingCubicResonance
/-! Contrast with the absent cubic resonance: the selected DIRECT
quartic potential coupling 0+2↔1+1 of the actual Δ8 breathing
scalar is nonzero. The fourth derivative of the original
fixed-flux potential and the physical radial integral are
independently measured. Gravitational and cubic-exchange
contributions at the same perturbative order are not included;
nothing about the full nonlinear secular coefficient is inferred. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalBreathing
open Real Polynomial Finset MeasureTheory
open AdS5CFT4.Moduli.GlobalKG
open AdS5CFT4.Moduli.VolumeWarp
open AdS4CFT3.GlobalSpectrum (coeff_succ coeff_zero)
open AdS5CFT4.Protected.Witten.Contact (beta_integral)
open scoped Polynomial Interval BigOperators

theorem actual_fourth_jet(L:ℝ):
    HasDerivAt (deriv (deriv (deriv (phiPotential L)))) (Vd L 4 0) 0:=by
  rw [show deriv (phiPotential L)=Vd L 1 from funext (fun t=>(first_jet L t).deriv),
      show deriv (Vd L 1)=Vd L 2 from funext (fun t=>(Vd_jet L t 1).deriv),
      show deriv (Vd L 2)=Vd L 3 from funext (fun t=>(Vd_jet L t 2).deriv)]
  exact Vd_jet L 0 3

theorem actual_quartic_coefficient {L:ℝ}(hl:0<L):Vd L 4 0=1664/(5*L^2):=by
  have cs:=canonicalScale_pos
  have h4:canonicalScale^4=(80/3:ℝ)^2:=by
    rw [show canonicalScale^4=(canonicalScale^2)^2 by ring,canonicalScale_sq]
  unfold Vd a b
  simp only [mul_zero,exp_zero,mul_one]
  field_simp [hl.ne',cs.ne']
  nlinarith [h4]

theorem p0(x:ℝ):(poly 8 0 0).eval x=1:=by
  have D:(poly 8 0 0).natDegree<1:=by rw [degree_actual (by norm_num)];norm_num
  rw [eval_eq_sum_range' D]
  norm_num [mode_coeff,coeff_zero]
theorem p1(x:ℝ):(poly 8 0 1).eval x=1-9*x/2:=by
  have D:(poly 8 0 1).natDegree<2:=by rw [degree_actual (by norm_num)];norm_num
  rw [eval_eq_sum_range' D]
  norm_num [Finset.sum_range_succ,mode_coeff,coeff_succ,coeff_zero]
  ring
theorem p2(x:ℝ):(poly 8 0 2).eval x=1-10*x+55*x^2/3:=by
  have D:(poly 8 0 2).natDegree<3:=by rw [degree_actual (by norm_num)];norm_num
  rw [eval_eq_sum_range' D]
  norm_num [Finset.sum_range_succ,mode_coeff,coeff_succ,coeff_zero]
  ring

def quarticPoly(x:ℝ):ℝ:=(1-10*x+55*x^2/3)*(1-9*x/2)^2
def betaMoment(j:ℕ):ℝ:=∫x in (0:ℝ)..1,x^(j+1)*(1-x)^13
theorem actual_beta_moment(j:ℕ):
    betaMoment j=((j+1).factorial:ℝ)*((13:ℕ).factorial:ℝ)/( (j+15).factorial:ℝ):=by
  have J:=beta_integral (u:=((j+1:ℕ):ℝ)+1) (v:=(13:ℝ)+1) (by positivity) (by norm_num)
  have E:((j+1:ℕ):ℝ)+1+(13+1)=(j+15:ℕ)+1:=by push_cast;ring
  rw [E] at J
  rw [Real.Gamma_nat_eq_factorial (j+1),Real.Gamma_nat_eq_factorial (j+15)] at J
  rw [show ((j+1:ℕ):ℝ)+1-1=((j+1:ℕ):ℝ) by ring] at J
  unfold betaMoment
  norm_num [Real.rpow_natCast,Real.Gamma_nat_eq_factorial] at J ⊢
  have C:((j:ℝ)+1)=((j+1:ℕ):ℝ):=by push_cast;ring
  rw [C] at J
  simp only [Real.rpow_natCast] at J
  exact J

def coef4 :Fin 5→ℝ:=![1,-19,1543/12,-735/2,1485/4]
theorem polynomial_moments:
    (∫x in (0:ℝ)..1,x*(1-x)^13*quarticPoly x)=41/62016:=by
  have E:(fun x:ℝ=>x*(1-x)^13*quarticPoly x)=
      fun x=>∑j:Fin 5,coef4 j*(x^(j.val+1)*(1-x)^13):=by
    funext x
    norm_num [Fin.sum_univ_succ,coef4,quarticPoly]
    ring
  rw [E,intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
    change (∑j:Fin 5,coef4 j*betaMoment j.val)=_
    simp_rw [actual_beta_moment]
    norm_num [Fin.sum_univ_succ,coef4,Nat.factorial]
  · intro j hj
    exact (((continuous_pow (j.val+1)).mul ((continuous_const.sub continuous_id).pow 13)).const_mul (coef4 j)).intervalIntegrable _ _

def quarticOverlap(L:ℝ):ℝ:=
  ∫x in (0:ℝ)..1,AdS5CFT4.Moduli.GlobalKG.volume L x*mode 8 0 0 x*mode 8 0 2 x*(mode 8 0 1 x)^2

theorem actual_quartic_overlap(L:ℝ):quarticOverlap L=(L^5/2)*(41/62016):=by
  rw [←polynomial_moments]
  unfold quarticOverlap
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  simp_rw [mode8,p0,p1,p2]
  unfold AdS5CFT4.Moduli.GlobalKG.volume quarticPoly
  field_simp [(sub_pos.mpr hx.2).ne'] <;>ring

theorem actual_quartic_resonance:omega 8 0 0+omega 8 0 2=omega 8 0 1+omega 8 0 1:=by
  norm_num [omega]

theorem actual_contact_nonzero {L:ℝ}(hl:0<L):
    -(Vd L 4 0)*quarticOverlap L= -(533/4845)*L^3 ∧
      -(Vd L 4 0)*quarticOverlap L≠0:=by
  rw [actual_quartic_coefficient hl,actual_quartic_overlap]
  constructor
  · field_simp [hl.ne'];ring
  · exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (by norm_num) (by positivity))) (by positivity)

#print axioms actual_fourth_jet
#print axioms actual_quartic_coefficient
#print axioms polynomial_moments
#print axioms actual_quartic_overlap
#print axioms actual_contact_nonzero
end AdS5CFT4.Gauge.GlobalBreathing
