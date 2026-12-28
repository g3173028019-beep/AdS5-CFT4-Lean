import AdS5CFT4.Perturbative.SL2GeneralFiniteLog

/-! True global real physical rapidity ordering of the selected momentum
coordinate, independent of the weak-g Bethe branch and wrapping. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.Finite
open Real BetheFiniteG

theorem momentum_slope(t:ℝ):HasDerivAt momentum (-4/(1+(2*t)^2)) t:=by
  unfold momentum
  convert (((((hasDerivAt_id t).const_mul 2).arctan).const_mul 2).const_sub π) using 1
  · funext y;simp [mul_comm]
  · simp only [id_eq];ring

theorem physicalU_strict_mono(g:ℝ):StrictMono (physicalU g):=by
  have F:physicalU g=rapidity g ∘ momentum:=by
    funext t
    exact (actualU g t).symm
  apply strictMono_of_deriv_pos
  intro t
  have S:0<Real.sin (momentum t/2):=by rw [(halfTrig t).2];exact Real.cos_arctan_pos _
  have D:=(rapidity_jet g (momentum t) S.ne').comp t (momentum_slope t)
  rw [F,D.deriv]
  exact mul_pos_of_neg_of_neg (uSlope_negative _ _ S.ne') (div_neg_of_neg_of_pos (by norm_num) (by positivity))

#print axioms physicalU_strict_mono
end AdS5CFT4.Perturbative.SL2.Finite
