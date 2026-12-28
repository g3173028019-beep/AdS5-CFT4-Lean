import AdS5CFT4.Perturbative.BassoSlopeVariance

/-! Exact finite-coupling small-spin Basso slope, conditional on
the already derived selected physical small-spin Bethe/QSC
input. Its actual response to lam is a strictly positive
variance of the same convergent Bessel series. This is not a
claim about monotonicity of every integer-spin eigenvalue. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Basso
open Real Set Filter
open AdS5CFT4.Localization.WilsonChiralBessel AdS5CFT4.Localization.ChiralEdgeLimit
open scoped Topology

-- Literal already established Basso ratio, I_J(L)=edgeI J(L²/4).
-- Keep this physical expression directly on the common Bessel object;
-- do not recompile its unrelated cold contour derivation.
def slopeRatio(J:ℕ)(L:ℝ):ℝ:=L*edgeI (J+1) (L^2/4)/edgeI J (L^2/4)
def slopeLambda(J:ℕ)(lam:ℝ):ℝ:=slopeRatio J (Real.sqrt lam)/(J:ℝ)

theorem bessel_ratio_as_mean(J:ℕ){L:ℝ}(P:0<L):slopeRatio J L=2*countMean J (L^2/4):=by
  unfold slopeRatio edgeI countMean
  rw [show L^2/4=(L/2)^2 by ring,Real.sqrt_sq (by positivity : 0≤L/2),pow_succ]
  have N:thick J ((L/2)^2)≠0:=(thick_pos J (sq_nonneg _)).ne'
  have X:L/2≠0:=by positivity
  field_simp [N,pow_ne_zero J X]
  <;> ring

theorem slope_mean(J:ℕ){lam:ℝ}(P:0<lam):
    slopeLambda J lam=2*countMean J (lam/4)/(J:ℝ):=by
  unfold slopeLambda
  rw [bessel_ratio_as_mean J (Real.sqrt_pos.2 P),Real.sq_sqrt P.le]

theorem actual_basso_response {J:ℕ}(J0:0<J){lam:ℝ}(P:0<lam):
    HasDerivAt (slopeLambda J) (2*countVar J (lam/4)/((J:ℝ)*lam)) lam:=by
  have U:0<lam/4:=by positivity
  have T:HasDerivAt (countMean J) (countVar J (lam/4)/(lam/4)) (lam/4):=actual_mean_response J U
  have D:=T.comp lam ((hasDerivAt_id' lam).div_const (4:ℝ))
  have E:= (D.const_mul (2:ℝ)).div_const (J:ℝ)
  have F:HasDerivAt (fun x:ℝ=>2*countMean J (x/4)/(J:ℝ))
      (2*countVar J (lam/4)/((J:ℝ)*lam)) lam:=by
    convert E using 1
    · rfl
    · field_simp [P.ne',show (J:ℝ)≠0 by exact_mod_cast J0.ne']
      <;> ring
  exact F.congr_of_eventuallyEq (by filter_upwards [lt_mem_nhds P] with x X using slope_mean J X)

theorem actual_positive_slope_derivative{J:ℕ}(J0:0<J){lam:ℝ}(P:0<lam):
    0<deriv (slopeLambda J) lam:=by
  rw [(actual_basso_response J0 P).deriv]
  exact div_pos (mul_pos (by norm_num) (countVar_pos J (by positivity))) (by positivity)

theorem actual_strict_slope{J:ℕ}(J0:0<J):StrictMonoOn (slopeLambda J) (Ioi (0:ℝ)):=by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun lam P=>(actual_basso_response J0 P).continuousAt.continuousWithinAt
  · intro lam P
    rw [interior_Ioi] at P
    exact actual_positive_slope_derivative J0 P

#print axioms actual_basso_response
#print axioms actual_strict_slope
end AdS5CFT4.Perturbative.Basso
