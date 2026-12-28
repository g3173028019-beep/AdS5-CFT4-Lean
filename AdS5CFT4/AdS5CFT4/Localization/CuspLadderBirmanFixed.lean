import AdS5CFT4.Localization.CuspLadderBirmanEigen
/-! Actual positive Fredholm fixed point for every positive coupling
mass c: the continuous operator-norm curve is 1 at a=0 and bounded
above by 1, so it intersects 2a/c. At that positive inverse length,
the compact symmetric norm eigenvector has a strictly positive
continuous representative satisfying the true integral equation. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace AdS5CFT4.Localization.LadderBirman
variable (μ:Measure ℝ) [IsProbabilityMeasure μ]

def mismatch(c a:ℝ):ℝ:=‖operator μ a‖-2*a/c

theorem norm_crossing(c:ℝ)(C:0<c):∃a:ℝ,0<a ∧ a≤c/2 ∧ ‖operator μ a‖=2*a/c:=by
  have U:Continuous (mismatch μ c):=by
    unfold mismatch
    exact (operator_cont μ).norm.sub ((continuous_id.const_mul 2).div_const c)
  have A:mismatch μ c 0=1:=by simp [mismatch,zero_operator_norm]
  have B:mismatch μ c c≤ -1:=by
    unfold mismatch
    have P:2*c/c=2:=by field_simp
    rw [P]
    linarith [operator_norm μ c]
  obtain ⟨a,J,E⟩:=intermediate_value_Icc' C.le U.continuousOn
    (show (0:ℝ)∈Icc (mismatch μ c c) (mismatch μ c 0) from ⟨by linarith,by linarith⟩)
  have P:0<a:=by
    by_contra! W
    have F:a=0:=le_antisymm W J.1
    rw [F,A] at E
    norm_num at E
  have D:‖operator μ a‖=2*a/c:=by unfold mismatch at E;linarith
  have R:2*a/c≤1:=D.symm.trans_le (operator_norm μ a)
  exact ⟨a,P,by linarith [(div_le_iff₀ C).1 R],D⟩

lemma action_strict_pos(a:ℝ)(f:Hilbert μ)(Z:f≠0)(P:∀ᵐx ∂μ,0≤f x)(x:ℝ):
    0<action μ a f x:=by
  rw [actual_action]
  have H:∀ᵐy ∂μ,0≤kernel a x y*f y:=P.mono (fun y Y=>mul_nonneg (kernel_pos a x y).le Y)
  apply (integral_pos_iff_support_of_nonneg_ae H (action_integrable μ a x f)).2
  have E:Function.support (fun y=>kernel a x y*f y)=Function.support f:=by
    ext y
    simp [Function.support,(kernel_pos a x y).ne']
  rw [E]
  apply pos_iff_ne_zero.mpr
  intro N
  exact Z (Lp.eq_zero_iff_ae_eq_zero.mpr ((μ.measure_support_eq_zero_iff).1 N))

def fixedRepresentative(c a:ℝ)(f:Hilbert μ)(x:ℝ):ℝ:=c/(2*a)*action μ a f x

lemma fixed_rep_ae(c a:ℝ)(C:0<c)(A:0<a)(f:Hilbert μ)
    (E:operator μ a f=(2*a/c) • f):
    fixedRepresentative μ c a f=ᵐ[μ]f:=by
  have H:=operator_ae μ a f
  rw [E] at H
  filter_upwards [H,Lp.coeFn_smul (2*a/c) f] with x X Y
  unfold fixedRepresentative
  rw [←X,Y]
  change c/(2*a)*(2*a/c*f x)=f x
  field_simp [C.ne',A.ne']

theorem positive_integral_solution(c:ℝ)(C:0<c):
    ∃a M:ℝ,0<a ∧ a≤c/2 ∧ ‖operator μ a‖=2*a/c ∧ 0<M ∧ ∃F:ℝ→ℝ,Continuous F ∧
      (∀x,0<F x ∧ F x≤M) ∧
      (∀x,F x=c/(2*a)*∫y,kernel a x y*F y ∂μ):=by
  rcases norm_crossing μ c C with ⟨a,A,B,E⟩
  have N:0<‖operator μ a‖:=by rw [E];positivity
  rcases positive_norm_eigenvector μ a A N with ⟨f,Z,P,H⟩
  rw [E] at H
  let F:=fixedRepresentative μ c a f
  let M:=c/(2*a)*‖f‖
  have L:0<M:=mul_pos (by positivity) (norm_pos_iff.mpr Z)
  refine ⟨a,M,A,B,E,L,F,?_,?_,?_⟩
  · exact (action_cont μ a f).const_mul _
  · intro x
    have P0:=action_strict_pos μ a f Z P x
    refine ⟨mul_pos (by positivity) P0,?_⟩
    change c/(2*a)*action μ a f x≤M
    have Q:action μ a f x≤‖f‖:=(le_abs_self _).trans (action_bound μ a f x)
    exact mul_le_mul_of_nonneg_left Q (by positivity)
  · intro x
    unfold F fixedRepresentative
    rw [actual_action]
    congr 1
    apply integral_congr_ae
    filter_upwards [fixed_rep_ae μ c a C A f H] with y Y
    change kernel a x y*f y=kernel a x y*fixedRepresentative μ c a f y
    rw [Y]

#print axioms norm_crossing
#print axioms positive_integral_solution
end AdS5CFT4.Localization.LadderBirman
