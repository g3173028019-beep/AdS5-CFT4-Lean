import AdS5CFT4.Moduli.CoulombVectorVertices
/-! Actual original-vector Fourier cubic and two-photon contact.
All three plane waves use true derivatives on the original continuum
chart. The complex-linear photon extension was independently tied
to the real-field action; no seagull or Pauli coefficient is fitted
to the subsequent Ward check. -/
noncomputable section
namespace AdS5CFT4.Moduli.ScalarPhoton
open Gauge LandauW Complex Real Finset
open scoped BigOperators

def wavePair(p u q v:V4):ℝ:=∑μ:Space,∑ν:Space,eta μ*eta ν*waveTensor p u μ ν*waveTensor q v μ ν

theorem actual_wedge_contraction(p u q v:V4):
    wavePair p u q v=2*(mdot p q*mdot u v-mdot p v*mdot u q):=by
  unfold wavePair mdot waveTensor lower eta
  simp [Fin.sum_univ_four]
  ring

theorem eval_aWedge_mode(p u q v:V4)(μ ν:Space):
    ev 0 (aWedge (vectorMode p u) (vectorMode q v) μ ν)=(waveTensor u v μ ν:ℂ):=by
  unfold aWedge waveTensor
  rw [map_sub,map_mul,map_mul,mode_vector_value,mode_vector_value,mode_vector_value,mode_vector_value]
  push_cast;ring

theorem eval_barWedge_mode(p u q v:V4)(μ ν:Space):
    ev 0 (aWedge (vectorMode p u) (barred (vectorMode q v)) μ ν)=(waveTensor u v μ ν:ℂ):=by
  unfold aWedge barred waveTensor
  simp only [map_sub,map_mul,mode_vector_value,eval_star,Complex.star_def,Complex.conj_ofReal]
  push_cast;ring

theorem eval_linearCurl_mode(e:ℝ)(p u q v:V4)(μ ν:Space):
    ev 0 (linearCurl e (vectorMode p u) (vectorMode q v) μ ν)=
      Complex.I*(e:ℂ)*(waveTensor u v μ ν:ℂ):=by
  rw [linearCurl,map_mul,eval_aWedge_mode]
  rfl

theorem eval_cross_pair_mode(p u q v:V4)(μ ν:Space):
    ev 0 (vectorCross (vectorMode p u) (vectorMode q v) μ ν)= -(waveTensor u v μ ν:ℂ):=by
  unfold vectorCross waveTensor
  simp only [map_sub,map_mul,mode_vector_value,eval_star,Complex.star_def,Complex.conj_ofReal]
  push_cast;ring

theorem eval_tensorSum(F:Space→Space→Smooth):
    ev 0 (tensorSum F)=∑μ:Space,∑ν:Space,(eta μ:ℂ)*(eta ν:ℂ)*ev 0 (F μ ν):=by
  simp [tensorSum,map_sum,map_mul,actual_weight_eval]

/-- The literal cubic is the sum of minimal-curl and Pauli terms, in
actual Fourier modes of an incoming p and outgoing p' vector and
photon k. The independent geometric tensor contraction is an
unambiguous expression for the full vertex. -/
theorem actual_vector_cubic_wedge(e:ℝ)(p p' k u v ε:V4):
    ev 0 (analyticVectorThree e (vectorMode k ε) (vectorMode p u) (vectorMode p' v))=
      ((-(e/2)*(wavePair ε u p' v+wavePair p u ε v)+
        e/2*wavePair k ε u v:ℝ):ℂ):=by
  unfold analyticVectorThree halfSmooth pauliThree
  simp only [map_add,map_mul,map_neg,map_sub,eval_const,eval_tensorSum,eval_linearCurl_mode,
    actual_plain_mode_curl,eval_star,eval_cross_pair_mode,eval_barWedge_mode,fullCharge,halfCharge]
  change _=_
  simp only [show ∀μ ν,ev 0 (photonF (vectorMode k ε) μ ν)=
      Complex.I*(waveTensor k ε μ ν:ℂ) from actual_plain_mode_curl k ε,
    eval_const,star_mul,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
  unfold wavePair
  simp [Fin.sum_univ_four]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

def vectorCurrent(p p' k u v ε:V4):ℝ:=
    (mdot p ε+mdot p' ε)*mdot u v+
    (-mdot p' u-mdot k u)*mdot v ε+
    (mdot k v-mdot p v)*mdot u ε

theorem actual_vector_three_point(e:ℝ)(p p' k u v ε:V4):
    ev 0 (analyticVectorThree e (vectorMode k ε) (vectorMode p u) (vectorMode p' v))=
      ((-e*vectorCurrent p p' k u v ε:ℝ):ℂ):=by
  rw [actual_vector_cubic_wedge,actual_wedge_contraction,actual_wedge_contraction,actual_wedge_contraction]
  congr 1
  unfold vectorCurrent
  rw [dot_symm ε p',dot_symm ε v,dot_symm ε u,dot_symm u p']
  ring

theorem actual_vector_four_wedge(e:ℝ)(p p' k k' u v ε ξ:V4):
    ev 0 (analyticVectorFour e (vectorMode k ε) (vectorMode k' ξ) (vectorMode p u) (vectorMode p' v))=
      ((-e^2/2*(wavePair ε u ξ v+wavePair ξ u ε v):ℝ):ℂ):=by
  unfold analyticVectorFour wavePair
  simp only [map_mul,map_neg,map_add,eval_const,eval_tensorSum,eval_aWedge_mode,eval_barWedge_mode]
  simp [Fin.sum_univ_four]
  push_cast;ring

theorem actual_vector_seagull(e:ℝ)(p p' k k' u v ε ξ:V4):
    ev 0 (analyticVectorFour e (vectorMode k ε) (vectorMode k' ξ) (vectorMode p u) (vectorMode p' v))=
      ((-e^2*(2*mdot ε ξ*mdot u v-mdot ε v*mdot u ξ-mdot ξ v*mdot u ε):ℝ):ℂ):=by
  rw [actual_vector_four_wedge,actual_wedge_contraction,actual_wedge_contraction]
  congr 1
  rw [dot_symm ξ ε]
  ring

/-- Genuine cubic Ward identity: longitudinal photon contraction
gives the difference of the two actual Proca inverse kinetic
operators. On-shell physical external W vectors it vanishes,
using the independently derived transversality kernel. -/
theorem true_vector_Ward_operator(M:ℝ)(p p' u v:V4):
    vectorCurrent p p' (p'-p) u v (p'-p)=
      mdot v (inverseKinetic M p' u-inverseKinetic M p u):=by
  unfold vectorCurrent inverseKinetic
  simp only [dot_sub_right,dot_sub_left,dot_smul_right]
  rw [dot_symm p p',dot_symm u p',dot_symm u p,dot_symm v p',dot_symm v p,dot_symm v u]
  ring

theorem physical_vector_Ward {M:ℝ}(Mp:0<M){p p' u v:V4}
    (mp:mdot p p= -M^2)(mp':mdot p' p'= -M^2)
    (pu:mdot p u=0)(p'v:mdot p' v=0):
    vectorCurrent p p' (p'-p) u v (p'-p)=0:=by
  rw [true_vector_Ward_operator,dot_sub_right,(actual_on_shell_kernel Mp mp u).mpr pu,dot_zero_right]
  unfold inverseKinetic
  rw [dot_sub_right,dot_smul_right,dot_smul_right,mp',dot_symm v p',p'v]
  ring

#print axioms actual_vector_three_point
#print axioms actual_vector_seagull
#print axioms true_vector_Ward_operator
#print axioms physical_vector_Ward
end AdS5CFT4.Moduli.ScalarPhoton
