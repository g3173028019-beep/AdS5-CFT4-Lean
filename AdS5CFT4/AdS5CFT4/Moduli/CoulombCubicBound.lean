import AdS5CFT4.Moduli.CoulombCubicPotential
/-! Exact stability constraint on the original cubic scalar
coefficient on every affine field path around the actual Coulomb
vacuum. A nonzero off-diagonal interaction cannot make the
original quartic commutator potential negative. The discriminant
saturation characterizes a second nonzero commuting point on a
path with positive quadratic and quartic coefficients. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombInteraction
open Finset Matrix
open scoped BigOperators
def quarticRaw {N:ℕ}(g:ℝ)(Y:Scalars N):ℝ:=
    (4*g^2)⁻¹*∑I:Fin 6,∑J:Fin 6,frobeniusSq (bracket (Y I) (Y J))
theorem quartic_nonneg {N:ℕ}(g:ℝ)(Y:Scalars N):0≤quarticRaw g Y:=by
  unfold quarticRaw
  exact mul_nonneg (by positivity) (sum_nonneg (fun I _=>sum_nonneg (fun J _=>frobeniusSq_nonneg _)))
theorem residual_nonneg {N:ℕ}(g:ℝ)(x:Positions N)(Y:Scalars N)(t:ℝ):
    0≤residualCoefficient g x Y t:=by
  unfold residualCoefficient
  exact mul_nonneg (by positivity) (sum_nonneg (fun I _=>sum_nonneg (fun J _=>frobeniusSq_nonneg _)))
theorem exact_cubic_bound {N:ℕ}(g:ℝ)(x:Positions N)(Y:Scalars N):
    (cubicCoefficient g x Y)^2≤4*quadraticCoefficient g x Y*quarticRaw g Y:=by
  let Q:=quadraticCoefficient g x Y
  let C:=cubicCoefficient g x Y
  let P:=quarticRaw g Y
  have hp:0≤P:=quartic_nonneg g Y
  have H(t:ℝ):0≤Q+t*C+t^2*P:=by
    have h:=residual_nonneg g x Y t
    rw [original_cubic_if_residual] at h
    exact h
  change C^2≤4*Q*P
  rcases eq_or_lt_of_le hp with h0|hP
  · have z:C=0:=by
      by_contra h
      have H0:=H (-(Q+1)/C)
      rw [←h0,mul_zero,add_zero] at H0
      have E:Q+(-(Q+1)/C)*C= -1:=by field_simp [h];ring
      rw [E] at H0
      norm_num at H0
    rw [←h0,z];norm_num
  · have H0:=mul_nonneg (show 0≤4*P by positivity) (H (-C/(2*P)))
    have E:4*P*(Q+(-C/(2*P))*C+(-C/(2*P))^2*P)=4*Q*P-C^2:=by field_simp [hP.ne'];ring
    rw [E] at H0
    linarith
theorem residual_complete_square {N:ℕ}(g:ℝ)(x:Positions N)(Y:Scalars N)(t:ℝ):
    4*quarticRaw g Y*residualCoefficient g x Y t=
      (2*quarticRaw g Y*t+cubicCoefficient g x Y)^2+
      (4*quadraticCoefficient g x Y*quarticRaw g Y-(cubicCoefficient g x Y)^2):=by
  rw [original_cubic_if_residual];unfold quarticRaw;ring
theorem second_commuting_point_iff {N:ℕ}{g:ℝ}(hg:g≠0)(x:Positions N){Y:Scalars N}(hY:HermitianScalars Y)
    (hQ:0<quadraticCoefficient g x Y)(hP:0<quarticRaw g Y):
    (∃t:ℝ,t≠0∧∀I J,Commute (shiftedScalars x Y t I) (shiftedScalars x Y t J))↔
      (cubicCoefficient g x Y)^2=4*quadraticCoefficient g x Y*quarticRaw g Y:=by
  let Q:=quadraticCoefficient g x Y
  let C:=cubicCoefficient g x Y
  let P:=quarticRaw g Y
  have B:C^2≤4*Q*P:=exact_cubic_bound g x Y
  constructor
  · rintro ⟨t,tn,ht⟩
    have V:scalarPotential g (shiftedScalars x Y t)=0:=(scalarPotential_zero_iff hg (shiftedScalars_hermitian x hY t)).mpr ht
    rw [scalarPotential_shift_exact g x hY] at V
    have R:= (mul_eq_zero.mp V).resolve_left (pow_ne_zero 2 tn)
    have F:=residual_complete_square g x Y t
    rw [R,mul_zero] at F
    change 0=(2*P*t+C)^2+(4*Q*P-C^2) at F
    linarith [sq_nonneg (2*P*t+C)]
  · intro h
    change C^2=4*Q*P at h
    have Cn:C≠0:=by
      intro z;rw [z] at h;norm_num at h
      exact (show P≠0 from hP.ne') (h.resolve_left (show Q≠0 from hQ.ne'))
    let t:ℝ:= -C/(2*P)
    have tn:t≠0:=div_ne_zero (neg_ne_zero.mpr Cn) (mul_ne_zero (by norm_num) hP.ne')
    refine ⟨t,tn,(scalarPotential_zero_iff hg (shiftedScalars_hermitian x hY t)).mp ?_⟩
    have E:2*P*t+C=0:=by dsimp [t];field_simp [show P≠0 from hP.ne'] <;>ring
    have F:=residual_complete_square g x Y t
    change 4*P*residualCoefficient g x Y t=(2*P*t+C)^2+(4*Q*P-C^2) at F
    rw [E,h] at F
    simp at F
    have R:residualCoefficient g x Y t=0:=F.resolve_left (show P≠0 from hP.ne')
    rw [scalarPotential_shift_exact g x hY,R,mul_zero]
#print axioms exact_cubic_bound
#print axioms second_commuting_point_iff
end AdS5CFT4.Moduli.CoulombInteraction
