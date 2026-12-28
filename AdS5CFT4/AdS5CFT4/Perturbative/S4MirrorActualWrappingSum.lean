import AdS5CFT4.Perturbative.S4MirrorActualUpperResidues
import AdS5CFT4.Perturbative.S4MirrorDynSeries
import AdS5CFT4.Perturbative.S4MirrorOneActualUpper
import AdS5CFT4.Perturbative.S4MirrorUniformTower
/-! Close the actual S=4 twist-two leading wrapping mirror sum. For
Q≥2 the literal partial-fraction real-axis integration is proved;
Q=1 uses the independently constructed filled-kernel pole expansion,
also matching the historically integrated exceptional case. Sum the truly
absolutely convergent original integrals, using the independently
verified ordered dynamical cancellation and actual kinematic tower.
The leading mirror transfer and physical factor in the cited source
are inputs, not an independent derivation of the full TBA. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Real Filter Finset MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false
def originalRead(n:ℕ):ℂ:=(∫q:ℝ,rawKernel (n+1) q)/(2*(Real.pi:ℂ))

theorem originalRow(n:ℕ):originalRead n= -a3 ((n:ℂ)+1)+Complex.I*allDyn n:=by
  by_cases N:n=0
  · subst n
    norm_num [originalRead,allDyn]
    rw [actual_one_upper_period]
    have P:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
    field_simp [P]
    ring_nf
    rw [Complex.I_sq]
    ring
  · unfold originalRead allDyn
    rw [if_neg N,actual_upper_period (by omega:1<n+1)]
    push_cast
    have P:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
    field_simp [P]
    ring_nf
    rw [Complex.I_sq]
    ring

theorem originalRead_summable:Summable originalRead:=
  mirror_tower_summable.div_const _
theorem literal_original_sum:HasSum originalRead (-((centralTotal:ℝ):ℂ)):=by
  have A:=originalRead_summable.hasSum.tendsto_sum_nat
  have C:=Complex.hasSum_ofReal.mpr actual_central_sum
  have AA(n:ℕ):a3 ((n:ℂ)+1)=(centralReal (TwistTwo.pos n):ℂ):=by
    have P:0<TwistTwo.pos n:=by unfold TwistTwo.pos;positivity
    have E:=central_cast P
    unfold TwistTwo.pos at E
    push_cast at E
    exact E
  have B:Tendsto (fun k:ℕ=>∑n∈range k,originalRead n) atTop
      (𝓝 (-((centralTotal:ℝ):ℂ))):=by
    simp_rw [originalRow,AA,sum_add_distrib,Finset.sum_neg_distrib,←mul_sum]
    have D:=C.tendsto_sum_nat.neg.add (all_dynamical_cancel.const_mul Complex.I)
    simpa only [mul_zero,add_zero] using D
  have E:=tendsto_nhds_unique A B
  rw [←E]
  exact originalRead_summable.hasSum

/-- The actual first wrapping correction of the specified spin-four
state, with g^8 factored out. The source supplies its mirror coupling
normalization -64 H_4^2; all Q integrals and their summation are actual. -/
theorem actual_full_wrapping:HasSum
    (fun n:ℕ=> -64*(TwistTwo.H 4:ℂ)^2*originalRead n) (kinWrap:ℂ):=by
  have H:=literal_original_sum.mul_left (-64*(TwistTwo.H 4:ℂ)^2)
  have E:(-64*(TwistTwo.H 4:ℂ)^2)*(-((centralTotal:ℝ):ℂ))=(kinWrap:ℂ):=by
    have Z:64*(TwistTwo.H 4)^2*centralTotal=kinWrap:=by
      rw [gauge_H4]
      unfold centralTotal kinWrap
      ring
    have T:=congrArg Complex.ofReal Z
    push_cast at T
    simpa only [neg_mul,neg_neg,mul_neg,neg_mul_neg] using T
  rw [E] at H
  exact H
end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.literal_original_sum
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.actual_full_wrapping
