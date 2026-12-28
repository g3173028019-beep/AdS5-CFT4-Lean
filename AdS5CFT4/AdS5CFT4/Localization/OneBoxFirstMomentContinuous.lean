import AdS5CFT4.Localization.OneBoxFirstMoment
/-! Collision continuity of the paired first moment uses a single fixed
Cauchy envelope in each bounded Cartan neighbourhood. -/
noncomputable section
open MeasureTheory Filter Finset Set
open scoped Topology
namespace AdS5CFT4.Localization.OneBox

theorem folded_cartan_continuous{N:ℕ}(x:ℝ):Continuous (fun a:Fin N→ℝ↦foldedMoment a x):=
  continuous_const.mul ((cartan_continuous x).sub (cartan_continuous (-x)))

theorem moment_bound_local{N:ℕ}(a:Fin N→ℝ)(M x:ℝ)(A:∀i,|a i|≤M)(M0:0≤M):
    momentBound a x≤(N:ℝ)*8*M*(1+M^2)*(1+x^2)⁻¹:=by
  unfold momentBound
  calc
    _≤∑_i:Fin N,8*M*(1+M^2)*(1+x^2)⁻¹:=by
      apply sum_le_sum
      intro i _
      have L:=shifted_lorentz_bound (a i) x M (A i)
      have R:=shifted_lorentz_bound (-a i) x M (by simpa using A i)
      rw [sub_neg_eq_add] at R
      have B:0≤(1+(x-a i)^2)⁻¹+(1+(x+a i)^2)⁻¹:=by positivity
      have C:0≤(1+x^2)⁻¹:=by positivity
      have E:=mul_le_mul (show 2* |a i|≤2*M by linarith [A i]) (add_le_add L R) B (by positivity : 0≤2*M)
      linarith
    _=_:=by simp;ring

theorem first_moment_continuous{N:ℕ}:Continuous (firstMoment (N:=N)):=by
  apply continuous_iff_continuousAt.mpr
  intro a
  let M:ℝ:=‖a‖+1
  have M0:0≤M:=by dsimp [M];positivity
  have U:∀ᶠb:Fin N→ℝ in 𝓝 a,∀i:Fin N,|b i|≤M:=by
    have T:∀ᶠb:Fin N→ℝ in 𝓝 a,‖b‖<M:=
      (continuous_norm.tendsto a).eventually_lt_const (by dsimp [M];linarith)
    exact T.mono (fun b B i↦(norm_le_pi_norm b i).trans B.le)
  unfold firstMoment
  apply continuousAt_of_dominated (bound:=fun x:ℝ↦(N:ℝ)*8*M*(1+M^2)*(1+x^2)⁻¹)
  · exact Eventually.of_forall (fun b↦(folded_continuous b).aestronglyMeasurable)
  · filter_upwards [U] with b B
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
    exact (moment_bound b x (mem_Ioi.mp X).le).trans (moment_bound_local b M x B M0)
  · exact (integrable_inv_one_add_sq.const_mul _).integrableOn
  · exact Eventually.of_forall (fun x↦(folded_cartan_continuous x).continuousAt)

#print axioms first_moment_continuous
end AdS5CFT4.Localization.OneBox
