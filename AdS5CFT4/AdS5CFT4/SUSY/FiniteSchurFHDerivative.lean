import AdS5CFT4.SUSY.FiniteSchurFHOverlap
/-! Actual finite Hermitian energy derivative from the continuity
of the normalized state and the first matrix derivative. The
physical expression is a genuine measured diagonal transition,
not an assumed derivative of the eigenvector. -/
noncomputable section
open BigOperators Matrix Filter
open scoped Topology
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

theorem actual_FH_from_cont_state(H:ℝ→HMat I)(E:ℝ→ℝ)(v:ℝ→Option I→ℂ)(t₀:ℝ)(D:HMat I)
    (h:(H t₀).IsHermitian)
    (he:∀t,H t *ᵥ v t=(E t:ℂ) • v t)(hn:normVecSq (v t₀)=1)
    (cv:ContinuousAt v t₀)(dH:∀i j,HasDerivAt (fun t=>H t i j) (D i j) t₀):
    HasDerivAt (fun t=>(E t:ℂ)) (mixedRead (v t₀) D (v t₀)) t₀:=by
  have V(j:Option I):Tendsto (fun t=>v t j) (𝓝[≠] t₀) (𝓝 (v t₀ j)):=
    ((continuous_apply j).continuousAt.comp cv).mono_left nhdsWithin_le_nhds
  have S(i j:Option I):Tendsto (fun t=>matrixSlope H t₀ t i j) (𝓝[≠] t₀) (𝓝 (D i j)):=by
    simpa only [matrixSlope_entry] using (dH i j).tendsto_slope
  have N:Tendsto (fun t=>mixedRead (v t₀) (matrixSlope H t₀ t) (v t))
      (𝓝[≠] t₀) (𝓝 (mixedRead (v t₀) D (v t₀))) := by
    unfold mixedRead overlap Matrix.mulVec dotProduct
    apply tendsto_finsetSum
    intro i _
    simp only [Pi.star_apply]
    apply tendsto_const_nhds.mul
    apply tendsto_finsetSum
    intro j _
    exact (S i j).mul (V j)
  have B:Tendsto (fun t=>overlap (v t₀) (v t)) (𝓝[≠] t₀) (𝓝 (overlap (v t₀) (v t₀))) := by
    unfold overlap dotProduct
    apply tendsto_finsetSum
    intro i _
    exact tendsto_const_nhds.mul (V i)
  rw [overlap_self_normalized _ hn] at B
  have nz:(1:ℂ)≠0:=one_ne_zero
  have R:=N.div B nz
  rw [div_one] at R
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply R.congr'
  filter_upwards [B.eventually_ne nz] with t ht
  change mixedRead (v t₀) (matrixSlope H t₀ t) (v t)/overlap (v t₀) (v t)=_
  rw [actual_FH_slope H E v t₀ t h (he t₀) (he t),
    mul_div_cancel_right₀ _ ht]

theorem actual_real_FH_from_cont_state(H:ℝ→HMat I)(E:ℝ→ℝ)(v:ℝ→Option I→ℂ)(t₀:ℝ)(D:HMat I)
    (h:(H t₀).IsHermitian)
    (he:∀t,H t *ᵥ v t=(E t:ℂ) • v t)(hn:normVecSq (v t₀)=1)
    (cv:ContinuousAt v t₀)(dH:∀i j,HasDerivAt (fun t=>H t i j) (D i j) t₀):
    HasDerivAt E (mixedRead (v t₀) D (v t₀)).re t₀:=by
  have T:=actual_FH_from_cont_state H E v t₀ D h he hn cv dH
  apply hasDerivAt_iff_tendsto_slope.mpr
  have Q:=Complex.continuous_re.continuousAt.tendsto.comp T.tendsto_slope
  apply Q.congr
  intro t
  change (slope (fun t=>(E t:ℂ)) t₀ t).re=slope E t₀ t
  rw [slope_def_module,slope_def_module,Complex.real_smul,←Complex.ofReal_sub,←Complex.ofReal_mul,Complex.ofReal_re]
  rfl

#print axioms actual_FH_from_cont_state
#print axioms actual_real_FH_from_cont_state
end AdS5CFT4.SUSY.FiniteSchur
