import AdS5CFT4.Perturbative.BMNFreeGapDictionary

/-! Selected physical same-daughter two-distinct-impurity
kinematic readout, Huang hep-th/0205311 Eq.(14),(23).
The denominator form is recovered from the genuine sinc
overlap (including integer phase); at resonance the true
integral, not that quotient, remains defined. -/
noncomputable section
namespace AdS5CFT4.Perturbative.PPThreeSew
open Real Set Filter
open scoped Topology

theorem actual_Huang14 {y:ℝ}(Y:0 < y)(n m:ℤ)(D:(m:ℝ)≠(n:ℝ)*y):
    ‖overlap 0 y n m‖^2=y*sin (π*(n:ℝ)*y)^2/(π^2*((n:ℝ)*y-(m:ℝ))^2):=by
  have P:π*((m:ℝ)-(n:ℝ)*y)≠0:=mul_ne_zero pi_ne_zero (sub_ne_zero.mpr D)
  have S:sin (π*(m:ℝ))=0:=by rw [mul_comm];exact sin_int_mul_pi m
  have C:(cos (π*(m:ℝ)))^2=1:=by
    have E:=sin_sq_add_cos_sq (π*(m:ℝ))
    rw [S,zero_pow (by decide:2≠0),zero_add] at E
    exact E
  have E:sin (π*((m:ℝ)-(n:ℝ)*y))^2=sin (π*(n:ℝ)*y)^2:=by
    rw [show π*((m:ℝ)-(n:ℝ)*y)=π*(m:ℝ)-π*(n:ℝ)*y by ring,sin_sub,S,zero_mul,zero_sub,
      neg_sq,mul_pow,C,one_mul]
  rw [actual_overlap_norm_sq Y,sinc_of_ne_zero P,div_pow,E,mul_div_assoc,mul_pow]
  rw [show ((m:ℝ)-(n:ℝ)*y)^2=((n:ℝ)*y-(m:ℝ))^2 by ring]

#print axioms actual_Huang14
end AdS5CFT4.Perturbative.PPThreeSew
