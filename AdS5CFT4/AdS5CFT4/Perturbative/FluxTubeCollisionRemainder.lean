import AdS5CFT4.Perturbative.FluxTubeCollisionEdges

/-! Actual logarithmic collision plateau: the true mixed complex
Euler density is an interval step plus two integrable edge errors.
The subtracted integral has a finite limit by two genuine dominated
convergence applications; in particular canceling the logarithm is
also sufficient for boundedness of the source wave. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube.Collision
open Real MeasureTheory Filter Set
open scoped Topology

def core(a b:ℂ)(L y:ℝ):ℂ:=edge b (-y)*edge a (y-L)
def win(L y:ℝ):ℂ:=(Icc 0 L).indicator (fun _:ℝ=>(1:ℂ)) y
def leftPart(a b:ℂ)(L y:ℝ):ℂ:=error b (-y)*edge a (y-L)
def rightPart(a:ℂ)(L y:ℝ):ℂ:=step (-y)*error a (y-L)
def rightShift(a:ℂ)(L t:ℝ):ℂ:=step (-(t+L))*error a t

theorem step_norm(y:ℝ):‖step y‖≤1:=by unfold step;split <;>simp

theorem actual_partition(a b:ℂ)(L y:ℝ):
    core a b L y=win L y+leftPart a b L y+rightPart a L y:=by
  have E:step (-y)*step (y-L)=win L y:=by
    unfold step win
    simp only [neg_nonpos,sub_nonpos]
    by_cases P:0≤y <;>by_cases Q:y≤L <;>simp [P,Q,Set.mem_Icc]
  rw [←E]
  unfold core leftPart rightPart error
  ring

theorem win_L1(L:ℝ):Integrable (win L):=by
  unfold win
  exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by rw [Real.volume_Icc];exact ENNReal.ofReal_ne_top))

theorem win_period {L:ℝ}(H:0≤L):(∫y:ℝ,win L y)=(L:ℂ):=by
  unfold win
  rw [integral_indicator measurableSet_Icc,setIntegral_const]
  simp [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal H,Complex.real_smul]

theorem reflected_error_L1 {b:ℂ}(B:0<b.re):Integrable (fun y:ℝ=>error b (-y)):=by
  simpa only [neg_one_mul] using (integrable_comp_mul_left_iff (error b)
    (show (-1:ℝ)≠0 by norm_num)).mpr (actual_error_L1 B)

theorem leftPart_meas(a b:ℂ)(L:ℝ):Measurable (leftPart a b L):=
  ((error_meas b).comp (by fun_prop)).mul ((edge_meas a).comp (by fun_prop))
theorem rightPart_meas(a:ℂ)(L:ℝ):Measurable (rightPart a L):=
  (step_meas.comp (by fun_prop)).mul ((error_meas a).comp (by fun_prop))
theorem rightShift_meas(a:ℂ)(L:ℝ):Measurable (rightShift a L):=
  (step_meas.comp (by fun_prop)).mul (error_meas a)

theorem leftPart_L1 {a b:ℂ}(A:0<a.re)(B:0<b.re)(L:ℝ):Integrable (leftPart a b L):=by
  apply (reflected_error_L1 B).norm.mono' (leftPart_meas a b L).aestronglyMeasurable
  filter_upwards with y
  unfold leftPart;rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (edge_bound A.le _)

theorem rightPart_L1 {a:ℂ}(A:0<a.re)(L:ℝ):Integrable (rightPart a L):=by
  have I:Integrable (fun y:ℝ=>error a (y-L)):=(actual_error_L1 A).comp_sub_right L
  apply I.norm.mono' (rightPart_meas a L).aestronglyMeasurable
  filter_upwards with y
  unfold rightPart;rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (step_norm _)

theorem rightShift_L1 {a:ℂ}(A:0<a.re)(L:ℝ):Integrable (rightShift a L):=by
  apply (actual_error_L1 A).norm.mono' (rightShift_meas a L).aestronglyMeasurable
  filter_upwards with y
  unfold rightShift;rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (step_norm _)

theorem actual_core_L1 {a b:ℂ}(A:0<a.re)(B:0<b.re)(L:ℝ):Integrable (core a b L):=by
  apply (((win_L1 L).add (leftPart_L1 A B L)).add (rightPart_L1 A L)).congr
  filter_upwards with y
  exact (actual_partition a b L y).symm

theorem right_translation(a:ℂ)(L:ℝ):
    (∫y:ℝ,rightPart a L y)=∫t:ℝ,rightShift a L t:=by
  have E:(fun y:ℝ=>rightShift a L (y-L))=rightPart a L:=by
    funext y;unfold rightShift rightPart
    rw [sub_add_cancel]
  rw [←E,integral_sub_right_eq_self]

theorem actual_left_limit {a b:ℂ}(A:0<a.re)(B:0<b.re):
    Tendsto (fun L:ℝ=>∫y:ℝ,leftPart a b L y) atTop (𝓝 (∫y:ℝ,error b (-y))):=by
  refine tendsto_integral_filter_of_dominated_convergence (fun y:ℝ=>‖error b (-y)‖)
    (Eventually.of_forall (fun L=>(leftPart_meas a b L).aestronglyMeasurable)) ?_
    (reflected_error_L1 B).norm ?_
  · filter_upwards with L
    filter_upwards with y
    unfold leftPart;rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (edge_bound A.le _)
  · filter_upwards with y
    simpa only [leftPart,mul_one] using (edge_left_limit a y).const_mul (error b (-y))

theorem actual_right_limit {a:ℂ}(A:0<a.re):
    Tendsto (fun L:ℝ=>∫y:ℝ,rightShift a L y) atTop (𝓝 (∫y:ℝ,error a y)):=by
  refine tendsto_integral_filter_of_dominated_convergence (fun y:ℝ=>‖error a y‖)
    (Eventually.of_forall (fun L=>(rightShift_meas a L).aestronglyMeasurable)) ?_
    (actual_error_L1 A).norm ?_
  · filter_upwards with L
    filter_upwards with y
    unfold rightShift;rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (step_norm _)
  · filter_upwards with y
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (-y)] with L H
    unfold rightShift step
    rw [if_pos (by linarith : -(y+L)≤0),one_mul]

def finiteRemainder(a b:ℂ):ℂ:=(∫y:ℝ,error b (-y))+(∫t:ℝ,error a t)

theorem actual_subtracted_limit {a b:ℂ}(A:0<a.re)(B:0<b.re):
    Tendsto (fun L:ℝ=>(∫y:ℝ,core a b L y)-(L:ℂ)) atTop (𝓝 (finiteRemainder a b)):=by
  have T:=(actual_left_limit A B).add (actual_right_limit A)
  apply T.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with L H
  simp_rw [actual_partition]
  have E:=integral_add ((win_L1 L).add (leftPart_L1 A B L)) (rightPart_L1 A L)
  simp only [Pi.add_apply] at E
  rw [E,integral_add (win_L1 L) (leftPart_L1 A B L),win_period H,right_translation]
  ring

#print axioms actual_core_L1
#print axioms actual_subtracted_limit
end AdS5CFT4.Perturbative.FluxTube.Collision
