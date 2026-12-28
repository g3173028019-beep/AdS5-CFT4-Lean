import AdS5CFT4.SUSY.BRRLightconeBoundaryWeight
/-! Upper as well as lower physical BRR edge order: on 0<x≤1/2 the
literal logarithmic numerator has F'''≤16x, giving L≤(8/3)x⁴.
Both inequalities are genuine finite-neighborhood estimates. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveCrossing
open Real Set Filter PositiveLightcone
open scoped Topology

lemma actual_nonneg_from_half_deriv(f f':ℝ→ℝ)
    (D:∀t<1,HasDerivAt f (f' t) t)(P:∀t∈Icc (0:ℝ) (1/2),0≤f' t)(Z:f 0=0)
    (x:ℝ)(X:x∈Icc (0:ℝ) (1/2)):0≤f x:=by
  have M:MonotoneOn f (Icc 0 x):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht
      exact (D t (ht.2.trans_lt (X.2.trans_lt (by norm_num)))).continuousAt.continuousWithinAt
    · intro t ht
      exact (D t ((interior_subset ht).2.trans_lt (X.2.trans_lt (by norm_num)))).differentiableAt.differentiableWithinAt
    · intro t ht
      have H:t∈Icc 0 x:=interior_subset ht
      rw [(D t (H.2.trans_lt (X.2.trans_lt (by norm_num)))).deriv]
      exact P t ⟨H.1,H.2.trans X.2⟩
  simpa [Z] using M ⟨le_rfl,X.1⟩ ⟨X.1,le_rfl⟩ X.1

theorem actual_edgeNumerator_upper(x:ℝ)(X:x∈Icc (0:ℝ) (1/2)):edgeNumerator x≤(2/3)*x^4:=by
  have P3 (y:ℝ)(Y:y∈Icc (0:ℝ) (1/2)):0≤16*y-edgeJet3 y:=by
    unfold edgeJet3
    have A:0<(1-y)^2:=sq_pos_of_pos (by linarith [Y.2])
    have B:(1/4:ℝ)≤(1-y)^2:=by nlinarith [Y.1,Y.2]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ A).mpr
    have Q:=mul_le_mul_of_nonneg_left B (show 0≤16*y by positivity [Y.1])
    nlinarith only [Q]
  have D2(y:ℝ)(Y:y<1):HasDerivAt (fun t=>8*t^2-edgeJet2 t) (16*y-edgeJet3 y) y:=by
    convert (((hasDerivAt_id y).pow 2).const_mul (8:ℝ)).sub (actual_edgeJet2 y Y) using 1
    · funext t;simp only [Pi.sub_apply,Pi.pow_apply,id_eq]
    · norm_num [id_eq];ring
  have P2:=actual_nonneg_from_half_deriv _ _ D2 P3 (by norm_num [edgeJet2])
  have D1(y:ℝ)(Y:y<1):HasDerivAt (fun t=>(8/3)*t^3-edgeJet1 t) (8*y^2-edgeJet2 y) y:=by
    convert (((hasDerivAt_id y).pow 3).const_mul (8/3:ℝ)).sub (actual_edgeJet1 y Y) using 1
    · funext t;simp only [Pi.sub_apply,Pi.pow_apply,id_eq]
    · norm_num [id_eq];ring
  have P1:=actual_nonneg_from_half_deriv _ _ D1 P2 (by norm_num [edgeJet1])
  have D0(y:ℝ)(Y:y<1):HasDerivAt (fun t=>(2/3)*t^4-edgeNumerator t) ((8/3)*y^3-edgeJet1 y) y:=by
    convert (((hasDerivAt_id y).pow 4).const_mul (2/3:ℝ)).sub (actual_edgeJet0 y Y) using 1
    · funext t;simp only [Pi.sub_apply,Pi.pow_apply,id_eq]
    · norm_num [id_eq];ring
  exact sub_nonneg.mp (actual_nonneg_from_half_deriv _ _ D0 P1 (by norm_num [edgeNumerator]) x X)

theorem actual_long_boundary_upper(x:ℝ)(X:x∈UnitOpen)(B:x≤1/2):longBoundary x≤(8/3)*x^4:=by
  rw [actual_edgeNumerator x X]
  have A:=actual_edgeNumerator_upper x ⟨X.1.le,B⟩
  have C:(1/4:ℝ)≤(1-x)^2:=by nlinarith [X.1,B]
  have E:0<(1-x)^2:=sq_pos_of_pos (by linarith [X.2])
  apply (div_le_iff₀ E).mpr
  have Q:=mul_le_mul_of_nonneg_left C (show 0≤(8/3:ℝ)*x^4 by positivity)
  nlinarith only [A,Q]

#print axioms actual_edgeNumerator_upper
#print axioms actual_long_boundary_upper
end AdS5CFT4.SUSY.PositiveCrossing
