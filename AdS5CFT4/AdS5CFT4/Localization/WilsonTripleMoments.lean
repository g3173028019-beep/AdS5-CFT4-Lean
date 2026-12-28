import AdS5CFT4.Localization.WilsonTripleTest
/-! Actual original three trace moment, with all coincidences
separated by genuine ordered marked-color enumeration. Every
same-pair and all-distinct contribution has its true normalized
Weyl measure. -/
noncomputable section
open Real MeasureTheory Finset
namespace AdS5CFT4.Localization.WilsonTriple
open JointHermite JointHermite3 HermiteKernel

def twoRead(n:ℕ)(t u:ℝ):ℝ:=JointHermite.observed n (b t u)
def threeRead(n:ℕ)(t u v:ℝ):ℝ:=observed3 n (c t u v)

lemma add_exp(t u x:ℝ):e (t+u) x=e t x*e u x:=by unfold e;rw [add_mul,exp_add]
theorem split2(n:ℕ)(t u:ℝ)(x:cartan (n+2)):
    rawTrace (n+2) t x*rawTrace (n+2) u x=rawTrace (n+2) (t+u) x+
      ∑i:Fin (n+2),∑j:Fin (n+1),b t u (x i,x (i.succAbove j)):=by
  unfold rawTrace b
  rw [sum_mul]
  simp_rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succAbove _ i,add_exp]
theorem pair_times_trace(n:ℕ)(t u v:ℝ)(x:cartan (n+3)):
    (∑i:Fin (n+3),∑j:Fin (n+2),b t u (x i,x (mark2 i j)))*rawTrace (n+3) v x=
      (∑i:Fin (n+3),∑j:Fin (n+2),b (t+v) u (x i,x (mark2 i j)))+
      (∑i:Fin (n+3),∑j:Fin (n+2),b t (u+v) (x i,x (mark2 i j)))+
      (∑i:Fin (n+3),∑j:Fin (n+2),∑k:Fin (n+1),c t u v (marked i j k x)):=by
  unfold rawTrace
  rw [sum_mul]
  simp_rw [sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_sum,Fin.sum_univ_succAbove _ i,Fin.sum_univ_succAbove _ j]
  unfold b c marked
  simp only [mark2,mark3,add_exp,←mul_sum]
  ring
theorem split3(n:ℕ)(t u v:ℝ)(x:cartan (n+3)):
    rawTrace (n+3) t x*rawTrace (n+3) u x*rawTrace (n+3) v x=
      rawTrace (n+3) (t+u+v) x+
      (∑i:Fin (n+3),∑j:Fin (n+2),b (t+u) v (x i,x (mark2 i j)))+
      (∑i:Fin (n+3),∑j:Fin (n+2),b (t+v) u (x i,x (mark2 i j)))+
      (∑i:Fin (n+3),∑j:Fin (n+2),b t (u+v) (x i,x (mark2 i j)))+
      (∑i:Fin (n+3),∑j:Fin (n+2),∑k:Fin (n+1),c t u v (marked i j k x)):=by
  rw [split2 (n+1),add_mul,split2 (n+1)]
  have H:=pair_times_trace n t u v x
  simp only [mark2] at H ⊢
  rw [H]
  ring

theorem mixed2_read(n:ℕ)(t u:ℝ):
    mixed2 (n+2) t u=mean (n+2) (t+u)+twoRead n t u:=by
  unfold mixed2 mean twoRead avg JointHermite.observed
  simp_rw [split2 n t u]
  rw [integral_add (trace_int n _) (two_marks_int n t u),add_div]
theorem mixed3_read(n:ℕ)(t u v:ℝ):
    mixed3 (n+3) t u v=mean (n+3) (t+u+v)+
      twoRead (n+1) (t+u) v+twoRead (n+1) (t+v) u+twoRead (n+1) t (u+v)+threeRead n t u v:=by
  unfold mixed3 mean twoRead threeRead avg observed3 JointHermite.observed
  simp_rw [split3 n t u v]
  simp only [mark2]
  let μ:=weylMeasure (n+3)
  let F0:=rawTrace (n+3) (t+u+v)
  let F1:=fun x:cartan (n+3)↦∑i:Fin (n+3),∑j:Fin (n+2),b (t+u) v (x i,x (i.succAbove j))
  let F2:=fun x:cartan (n+3)↦∑i:Fin (n+3),∑j:Fin (n+2),b (t+v) u (x i,x (i.succAbove j))
  let F3:=fun x:cartan (n+3)↦∑i:Fin (n+3),∑j:Fin (n+2),b t (u+v) (x i,x (i.succAbove j))
  let F4:=fun x:cartan (n+3)↦∑i:Fin (n+3),∑j:Fin (n+2),∑k:Fin (n+1),c t u v (marked i j k x)
  have I0:Integrable F0 μ:=trace_int (n+1) _
  have I1:Integrable F1 μ:=two_marks_int (n+1) _ _
  have I2:Integrable F2 μ:=two_marks_int (n+1) _ _
  have I3:Integrable F3 μ:=two_marks_int (n+1) _ _
  have I4:Integrable F4 μ:=three_marks_int n _ _ _
  change (∫x,(F0+F1+F2+F3+F4) x ∂μ)/partition (n+3)=
    (∫x,F0 x ∂μ)/partition (n+3)+(∫x,F1 x ∂μ)/partition (n+3)+
    (∫x,F2 x ∂μ)/partition (n+3)+(∫x,F3 x ∂μ)/partition (n+3)+(∫x,F4 x ∂μ)/partition (n+3)
  rw [integral_add' (((I0.add I1).add I2).add I3) I4,
    integral_add' ((I0.add I1).add I2) I3,integral_add' (I0.add I1) I2,integral_add' I0 I1]
  ring

theorem actual_pair_read(n:ℕ)(t u:ℝ):
    twoRead n t u=∫p:ℝ×ℝ,b t u p*pairKernel (n+2) p.1 p.2 ∂plane:=
  actual_joint_observed n _ (b_admissible _ _ _)
theorem actual_triple_read(n:ℕ)(t u v:ℝ):
    threeRead n t u v=∫p:tripleR,c t u v p*tripleKernel (n+3) p ∂tripleMeasure:=
  actual_joint3 n _ (c_admissible _ _ _ _)
#print axioms mixed3_read
#print axioms actual_triple_read
end AdS5CFT4.Localization.WilsonTriple
