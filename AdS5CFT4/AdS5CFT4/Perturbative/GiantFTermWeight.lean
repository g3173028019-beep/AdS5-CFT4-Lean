import AdS5CFT4.Perturbative.GiantFTermChart

/-! Actual smooth saddle amplitude. The pole of the limiting unit-circle
approximation at x=X+ is excluded by a positive neighborhood of q=0.
At p=π, s=1, this neighborhood does not exist; the source explicitly
warns against applying its saddle expansion there. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantFTerm
open Complex Filter Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def weight(c s q:ℝ):ℝ:=(1-q/R q*c)*(tracePair q c s).re

theorem x_at_zero:x 0=I:=by norm_num [x,R]
theorem no_saddle_pole(c s:ℝ)(S:s<1):x 0≠X c s:=by
  rw [x_at_zero]
  intro E
  have T:=congrArg Complex.im E
  simp [X] at T
  linarith

theorem center_trace(c s:ℝ)(H:c^2+s^2=1)(S:s<1):
    tracePair 0 c s=(8*(1-c)/(1-s):ℝ):=by
  rw [actual_graded_trace,actual_amp_simplified 0 c s H (no_saddle_pole c s S),x_at_zero]
  have E:2*(X c s-1)*(I+1)/(I-X c s)=((2*(c+s-1)/(1-s):ℝ):ℂ):=by
    have D:normSq (I-X c s)=2*(1-s):=by simp [X,normSq_apply];nlinarith
    have D':normSq (1-(s:ℂ))=(1-s)^2:=by simp [normSq_apply];ring
    apply Complex.ext
    · simp only [X] at D
      simp [X,Complex.div_re,D,D']
      have N:1-s≠0:=by linarith
      have V:c^2+(1-s)^2=2*(1-s):=by nlinarith
      have V':c*c+(1-s)*(1-s)=2*(1-s):=by nlinarith
      field_simp [N]
      linear_combination -H
    · simp only [X] at D
      simp [X,Complex.div_im,D]
      field_simp [show 1-s≠0 by linarith]
      linear_combination -H
  rw [E,←Complex.ofReal_pow]
  apply congrArg Complex.ofReal
  have N:1-s≠0:=by linarith
  field_simp [N]
  linear_combination 4*H

theorem center_weight(c s:ℝ)(H:c^2+s^2=1)(S:s<1):
    weight c s 0=8*(1-c)/(1-s):=by
  unfold weight
  rw [center_trace c s H S]
  simp only [zero_div,zero_mul,sub_zero,one_mul,ofReal_re]

theorem continuous_chart:Continuous x:=by
  unfold x R
  exact (continuous_ofReal.comp continuous_id |>.add continuous_const).div
    (continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))))
    (fun q=>R_nonzero q)

theorem continuousAt_weight(c s:ℝ)(S:s<1):ContinuousAt (weight c s) 0:=by
  have H:ContinuousAt x 0:=continuous_chart.continuousAt
  have A:ContinuousAt (fun q=>a1 q c s) 0:=by
    unfold a1
    exact (continuousAt_const.mul (H.sub continuousAt_const)).div
      (H.sub continuousAt_const) (sub_ne_zero.mpr (no_saddle_pole c s S))
  have B:ContinuousAt (fun q=>tracePair q c s) 0:=by
    simp_rw [actual_graded_trace]
    fun_prop
  unfold weight
  have C:ContinuousAt (fun q:ℝ=>q/R q) 0:=by
    unfold R
    apply continuousAt_id.div
    · fun_prop
    · norm_num
  exact (continuousAt_const.sub (C.mul continuousAt_const)).mul
    (Complex.continuous_re.continuousAt.comp B)

theorem measurable_weight(c s:ℝ):Measurable (weight c s):=by
  unfold weight
  simp_rw [actual_graded_trace,a1,x,R]
  fun_prop

theorem safe_window(c s:ℝ)(S:s<1):
    ∃r:ℝ,0<r ∧ ∀q:ℝ, |q|≤r →
      x q≠X c s ∧ |weight c s q|≤|weight c s 0|+1:=by
  have A:∀ᶠ q in 𝓝 (0:ℝ), x q≠X c s:=
    (continuous_chart.continuousAt.eventually (isOpen_ne.mem_nhds (no_saddle_pole c s S)))
  have D:=continuousAt_weight c s S
  have B:∀ᶠ q in 𝓝 (0:ℝ), |weight c s q| < |weight c s 0| + 1:=
    (D.abs.eventually_lt continuousAt_const (by linarith))
  rw [Metric.eventually_nhds_iff] at A B
  obtain ⟨a,A0,A⟩:=A
  obtain ⟨b,B0,B⟩:=B
  refine ⟨min a b/2,by positivity,?_⟩
  intro q Q
  have E:dist q 0=|q|:=by simp [Real.dist_eq]
  constructor
  · apply A
    rw [E]
    have T:=min_le_left a b
    linarith
  · apply le_of_lt
    apply B
    rw [E]
    have T:=min_le_right a b
    linarith

#print axioms center_trace
#print axioms safe_window
end AdS5CFT4.Perturbative.GiantFTerm
