import AdS5CFT4.Moduli.DyonAngularShiftedMoment
/-! Actual spatial integral of each positive parameter slice. -/
noncomputable section
namespace AdS5CFT4.Moduli.DyonAngular
open Real MeasureTheory Set Filter Finset
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.Contact
open scoped BigOperators
def mixed(d t:ℝ)(x:V):ℝ:=
  rho x*mixedDen (dist x (0:V)^2) (dist x (axis d)^2) (3/2) (3/2) t
def pair(d:ℝ)(x:V):ℝ:=
  rho x*((dist x (0:V)^2)^(-(3/2:ℝ))*(dist x (axis d)^2)^(-(3/2:ℝ)))

theorem beta3half:beta (3/2) (3/2)=π/8:=by
  unfold beta
  rw [gamma3half,show (3/2:ℝ)+3/2=3 by norm_num]
  norm_num [Gamma_nat_eq_factorial]
  nlinarith [sq_sqrt pi_pos.le]

theorem actual_spatial_mix {d t:ℝ}(dp:0<d)(tp:0<t):
    (∫x:V,mixed d t x)=π^2/(2*d)*ray 1 1 t:=by
  let M:=shiftMass t d
  have Mp:0<M:=shift_pos tp dp
  have S(x:V):mixed d t x=(t^(1/2:ℝ)*(1+t)^(-(3:ℝ)))*
      (rho x*(dist x (Contact.center t (0:V) (axis d))^2+M)^(-(3:ℝ))) :=by
    unfold mixed mixedDen
    have E:=square tp (0:ℝ) x (0:V) (axis d)
    simp only [zero_pow (by decide:2≠0),zero_add] at E
    rw [axial_distance dp.le] at E
    rw [E,show (3/2:ℝ)+3/2=3 by norm_num,mul_rpow (by positivity)
      (by change 0≤dist x _^2+M;positivity)]
    norm_num
    ring
  simp_rw [S]
  rw [integral_const_mul,shifted_rho_moment Mp t d]
  have J:=shift_scale tp dp (1/2) (3/2) 2 3 (by norm_num)
  rw [show (3/2:ℝ)-1=1/2 by norm_num,show -2*(1/2:ℝ)= -1 by norm_num,
    show (3/2:ℝ)-1/2-1=0 by norm_num] at J
  change t^(1/2:ℝ)*(1+t)^(-(3:ℝ))*M^(-(1/2:ℝ))=
    d^(-1:ℝ)*(t^(0:ℝ)*(1+t)^(-2:ℝ)) at J
  have JM:M^(-(1/2:ℝ))=(sqrt M)⁻¹:=by rw [rpow_neg Mp.le,←sqrt_eq_rpow]
  rw [JM,rpow_zero,one_mul,rpow_neg_one] at J
  unfold ray
  rw [show (1:ℝ)-1=0 by norm_num,show (1:ℝ)+1=2 by norm_num,rpow_zero,one_mul]
  calc
    _=(π^2/2)*(t^(1/2:ℝ)*(1+t)^(-(3:ℝ))*(sqrt M)⁻¹):=by ring
    _=_:=by rw [J];ring

theorem exact_pair_parameter {d:ℝ}(dp:0<d)(x:V)(h0:x≠0)(hd:x≠axis d):
    (∫t,mixed d t x ∂rayMeasure)=pair d x*beta (3/2) (3/2):=by
  unfold mixed pair
  rw [integral_const_mul,feynman (sq_pos_of_pos (dist_pos.mpr h0))
    (sq_pos_of_pos (dist_pos.mpr hd)) (by norm_num:0<(3/2:ℝ)) (by norm_num:0<(3/2:ℝ))]
  ring

#print axioms actual_spatial_mix
#print axioms exact_pair_parameter

end AdS5CFT4.Moduli.DyonAngular
