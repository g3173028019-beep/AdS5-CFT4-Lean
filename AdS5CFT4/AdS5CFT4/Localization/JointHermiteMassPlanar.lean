import AdS5CFT4.Localization.JointHermiteGapContinuousLimit
import AdS5CFT4.Localization.JointHermiteGapModes
import Mathlib.Analysis.Normed.Group.FunctionSeries
/-! # Actual planar perturbative integrated correlator at fixed coupling
The true original finite-rank Weyl mass/coupling response with
all ordered pairs (diagonal zero) converges in 't Hooft scaling
to an independent genuine double semicircle integral, without
a finite-order weak expansion or unverified moment interchange.
The physical localization/Hessian identification is external as
in the earlier full integrated response; no instanton claim.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.JointHermite
open MassKernel MassLaplacianKernel
theorem term_continuous(j:ℕ):Continuous (term j):=by
  let A:=fun x:ℝ↦3*p j^3*x^2*(p j^2-x^2)
  let D:=fun x:ℝ↦(p j^2+x^2)^4
  have P:=p_pos j
  have B:Continuous A:=by unfold A;fun_prop
  have C:Continuous D:=by unfold D;fun_prop
  have N:∀x:ℝ,D x≠0:=by intro x;unfold D;positivity
  exact B.div₀ C N

theorem J_continuousOn(R:ℝ)(R0:0 ≤ R):ContinuousOn J (Icc (-R) R):=by
  rw [show J=fun x:ℝ↦∑'j,term j x from funext (fun x↦(as_sum x).tsum_eq.symm)]
  apply continuousOn_tsum (fun j↦(term_continuous j).continuousOn)
    ((sum_moment (by decide:1 < 3)).mul_left (3*R^2))
  intro j x hx
  rw [Real.norm_eq_abs]
  apply (DGWThreeGap.term_abs j x).trans
  have B:|x|≤R:=abs_le.2 hx
  have H:x^2≤R^2:=by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) B 2
  have P:=p_pos j
  calc
    _≤3*R^2/(p j)^3:=by gcongr
    _=_:=by ring
theorem J_continuous:Continuous J:=by
  rw [continuous_iff_continuousAt]
  intro x
  let R:=|x| + 1
  have R0:0 ≤ R:=by unfold R;positivity
  have B:x∈Ioo (-R) R:=by unfold R;constructor <;> linarith [le_abs_self x,neg_abs_le x]
  have N:Icc (-R) R∈𝓝 x:=Icc_mem_nhds B.1 B.2
  exact ((J_continuousOn R R0) x ⟨B.1.le,B.2.le⟩).continuousAt N

theorem measuredJ_observed(n:ℕ)(s:ℝ):
    measuredJ n s=observed n (fun p↦J (s*(p.1-p.2))):=by
  unfold measuredJ observed
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x↦by
    change (∑i:Fin (n+2),∑j:Fin (n+2),J (s*(x i-x j)))=
      ∑i:Fin (n+2),∑l:Fin (n+1),(fun p:ℝ×ℝ↦J (s*(p.1-p.2))) (x i,x (i.succAbove l))
    rw [ordered_observation n (fun p↦J (s*(p.1-p.2))) x]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases H:i=j
    · subst j;simp [DGWThreeGap.J_zero]
    · simp [H])
theorem measuredJ_planar(n:ℕ)(u:ℝ):
    measuredJ n (u*scale (n+2))/(n+2:ℝ)^2=gapAverage (n+2) (fun z↦J (u*z)):=by
  let N:=n+2
  let g:=fun z:ℝ↦J (u*z)
  have P:0 ≤ MassKernel.moment 3:=tsum_nonneg (fun j↦by have H:=p_pos j;positivity)
  let C:=3*u^2*MassKernel.moment 3
  have C0:0 ≤ C:=by unfold C;positivity
  have D:∀z:ℝ,|g z|≤C*(1+z^2):=by
    intro z
    calc |g z|≤C*z^2:=by unfold g C;convert DGWThreeGap.J_abs (u*z) using 1 <;>ring
         _≤_:=by nlinarith
  have F:=scaled_gap_test N g (J_continuous.measurable.comp (measurable_const.mul measurable_id)) C0 D
  rw [measuredJ_observed]
  have E:(fun p:ℝ×ℝ↦J (u*scale N*(p.1-p.2)))=(fun p↦g (scaledGap N p)):=by
    funext p
    unfold g scaledGap
    rw [mul_assoc]
  change observed n (fun p↦J (u*scale N*(p.1-p.2)))/(n+2:ℝ)^2=_
  rw [E,actual_joint_observed n _ F]
  unfold gapAverage
  push_cast
  rfl
theorem true_planar_mass(u:ℝ):
    Tendsto (fun n:ℕ↦measuredJ n (u*scale (n+2))/(n+2:ℝ)^2) atTop
      (𝓝 (PlanarGap.average (fun z↦J (u*z)))):=by
  simp_rw [measuredJ_planar]
  have P:0 ≤ MassKernel.moment 3:=tsum_nonneg (fun j↦by have H:=p_pos j;positivity)
  let C:=3*u^2*MassKernel.moment 3
  have C0:0 ≤ C:=by unfold C;positivity
  apply gap_continuous_limit (fun z↦J (u*z)) (J_continuous.comp (by fun_prop)) C0
  intro z
  calc |J (u*z)|≤C*z^2:=by unfold C;convert DGWThreeGap.J_abs (u*z) using 1 <;>ring
       _≤_:=by nlinarith
#print axioms J_continuous
#print axioms measuredJ_planar
#print axioms true_planar_mass
end AdS5CFT4.Localization.JointHermite
