import AdS5CFT4.Gauge.FLRWNullExpansionEF
/-! A concrete check of the tentative apparent horizon at vanishing
FG lapse (arXiv:0905.2763v3 §3.2). In a genuinely expanding linear
flat-FLRW slicing, the vanishing-lapse homogeneous three-orbits
have F(r)=−v²<0. All properly cross-normalized radial null-normal
pairs in the regular original EF metric have strictly positive
expansion product there. Coordinate-time null velocities vanish
under the limiting radial and clock differential formulas because
the FG chart degenerates, not because a normalized expansion is
zero. No classification of other foliations, horizons, or surfaces
is asserted, nor is equilibrium thermodynamics contradicted. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Real

def linearCandidateZ(μ a v:ℝ):ℝ:=sqrt (4*a^2/sqrt (v^4+4*μ))

theorem actual_linear_lapse_candidate {μ a v:ℝ}(mp:0<μ)(ap:0<a):
    0<linearCandidateZ μ a v ∧
    0<scaleSq μ a v (linearCandidateZ μ a v) ∧
    blackLapse μ a v 0 (linearCandidateZ μ a v)=0 ∧
    blackRadialJet μ a v (linearCandidateZ μ a v)=0 ∧
    staticLapse μ (blackRadius μ a v (linearCandidateZ μ a v))= -v^2:=by
  let q:=sqrt (v^4+4*μ)
  have qp:0<q:=sqrt_pos.mpr (by positivity)
  have qsq:q^2=v^4+4*μ:=sq_sqrt (by positivity)
  have big:v^2<q:=by
    by_contra! h
    have K:=mul_nonneg (sub_nonneg.mpr h) (show 0≤v^2+q by positivity)
    nlinarith only [K,qsq,mp]
  let z:=linearCandidateZ μ a v
  have zp:0<z:=sqrt_pos.mpr (by change 0<4*a^2/q;positivity)
  have zsq:z^2=4*a^2/q:=sq_sqrt (by positivity)
  have Cz:quarticCoeff μ a v*z^4=a^2:=by
    rw [show z^4=(z^2)^2 by ring,zsq]
    unfold quarticCoeff
    field_simp [ap.ne',qp.ne']
    rw [qsq]
    ring
  have pos:0<scaleSq μ a v z:=by
    unfold scaleSq
    rw [zsq,Cz]
    have K:0<1-v^2/q:=sub_pos.mpr ((div_lt_one qp).mpr big)
    convert mul_pos (show 0<2*a^2 by positivity) K using 1 <;>ring
  have B:blackNumerator μ a v 0 z=0:=by
    unfold blackNumerator
    simp only [mul_zero,zero_div,sub_zero,zero_sub,neg_mul]
    rw [show quarticCoeff μ a v/a*z^4=(quarticCoeff μ a v*z^4)/a by ring,Cz]
    field_simp [ap.ne'] <;> ring
  have J:blackRadialJet μ a v z=0:=by
    simp [blackRadialJet,Cz]
  have N:blackLapse μ a v 0 z=0:=by simp [blackLapse,B]
  have E:=radial_square_identity ap.ne' zp.ne' pos
  rw [J,zero_pow (by norm_num)] at E
  have fn:staticLapse μ (blackRadius μ a v z)= -v^2:=by
    apply (eq_neg_iff_add_eq_zero).mpr
    exact (div_eq_zero_iff.mp E.symm).resolve_right (pow_ne_zero _ zp.ne')
  exact ⟨zp,pos,N,J,fn⟩

theorem actual_candidate_radius_positive {μ a v:ℝ}(mp:0<μ)(ap:0<a):
    0<blackRadius μ a v (linearCandidateZ μ a v):=by
  obtain ⟨zp,pos,_⟩:=actual_linear_lapse_candidate (v:=v) mp ap
  exact div_pos (blackScale_pos pos) zp

theorem actual_candidate_normalized_not_marginal {μ a v L:ℝ}
    (mp:0<μ)(ap:0<a)(vn:v≠0)(lp:0<L)
    {kv kr lv lr:ℝ}
    (kk:efRadialDot L (blackRadius μ a v (linearCandidateZ μ a v))
      (staticLapse μ (blackRadius μ a v (linearCandidateZ μ a v))) kv kr kv kr=0)
    (ll:efRadialDot L (blackRadius μ a v (linearCandidateZ μ a v))
      (staticLapse μ (blackRadius μ a v (linearCandidateZ μ a v))) lv lr lv lr=0)
    (kl:efRadialDot L (blackRadius μ a v (linearCandidateZ μ a v))
      (staticLapse μ (blackRadius μ a v (linearCandidateZ μ a v))) kv kr lv lr= -2):
    0<normalizedExpansion L (staticLapse μ (blackRadius μ a v (linearCandidateZ μ a v)))
      (blackRadius μ a v (linearCandidateZ μ a v)) kr *
      normalizedExpansion L (staticLapse μ (blackRadius μ a v (linearCandidateZ μ a v)))
      (blackRadius μ a v (linearCandidateZ μ a v)) lr:=by
  obtain ⟨_,_,_,_,fn⟩:=actual_linear_lapse_candidate (v:=v) mp ap
  have rp:=actual_candidate_radius_positive (v:=v) mp ap
  rw [actual_normalized_expansion_product lp rp kk ll kl,fn]
  rw [show -9*(-v^2)=9*v^2 by ring]
  exact div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero vn)) (by positivity)

theorem actual_candidate_zero_clock_tangents {μ a v:ℝ}
    (mp:0<μ)(ap:0<a)(vn:v≠0)(σ:ℝ):
    let z:=linearCandidateZ μ a v
    v*blackLapse μ a v 0 z/z+σ*blackLapse μ a v 0 z*blackRadialJet μ a v z=0 ∧
    clockT μ a v 0 z+σ*blackLapse μ a v 0 z*clockZ μ a v z=0:=by
  obtain ⟨_,_,N,J,_⟩:=actual_linear_lapse_candidate (v:=v) mp ap
  simp [N,J,clockT]
#print axioms actual_linear_lapse_candidate
#print axioms actual_candidate_radius_positive
#print axioms actual_candidate_normalized_not_marginal
#print axioms actual_candidate_zero_clock_tangents
end AdS5CFT4.Gauge.FLRW
