import AdS5CFT4.Protected.SplitHarmonicJets
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Actual differentiation under the finite S⁴ polar integral.
The two weighted coordinate derivatives are uniformly bounded
on a compact (u,t) rectangle wholly inside the positive
hyperbolic denominator patch, yielding genuine integral jets. -/
noncomputable section
namespace AdS5CFT4.Protected.SplitH
open Real Complex Set Filter MeasureTheory
open scoped Topology

def angleMeasure:Measure ℝ:=volume.restrict (Ioo (-1) 1)
instance : IsFiniteMeasure angleMeasure where
  measure_univ_lt_top:=by
    rw [angleMeasure,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
lemma angle_AE:∀ᵐ t:ℝ ∂angleMeasure,t∈Ioo (-1) 1:=ae_restrict_mem measurableSet_Ioo
lemma tnorm(t:ℝ)(ht:t∈Icc (-1) 1):‖t‖≤1:=by
  rw [Real.norm_eq_abs,abs_le];exact ht

def rect(u:ℝ):Set (ℝ×ℝ):=Icc (u-1) (u+1)×ˢ Icc (-1) 1
lemma rect_compact(u:ℝ):IsCompact (rect u):=isCompact_Icc.prod isCompact_Icc
lemma rect_mem(u x t:ℝ)(hx:x∈Metric.ball u 1)(ht:t∈Ioo (-1) 1):(x,t)∈rect u:=by
  have H:=Metric.mem_ball.mp hx
  rw [Real.dist_eq,abs_lt] at H
  exact ⟨⟨by linarith [H.1],by linarith [H.2]⟩,⟨ht.1.le,ht.2.le⟩⟩
lemma rect_self(u t:ℝ)(ht:t∈Ioo (-1) 1):(u,t)∈rect u:=
  rect_mem u u t (Metric.mem_ball_self zero_lt_one) ht

lemma angular_cont_rect(ν u:ℝ):ContinuousOn (fun p:ℝ×ℝ=>angular ν p.1 p.2) (rect u):=by
  have HD:Continuous (fun p:ℝ×ℝ=>D p.1 p.2):=by unfold D;fun_prop
  have HL:ContinuousOn (fun p:ℝ×ℝ=>Real.log (D p.1 p.2)) (rect u):=
    Real.continuousOn_log.comp HD.continuousOn (fun p hp=>(D_pos p.1 p.2 (tnorm p.2 hp.2)).ne')
  unfold angular
  exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn HL))
lemma ratio_cont_rect(u:ℝ):ContinuousOn (fun p:ℝ×ℝ=>ratio p.1 p.2) (rect u):=by
  have A:Continuous (fun p:ℝ×ℝ=>B p.1 p.2):=by unfold B;fun_prop
  have C:Continuous (fun p:ℝ×ℝ=>D p.1 p.2):=by unfold D;fun_prop
  unfold ratio
  exact A.continuousOn.div C.continuousOn (fun p hp=>(D_pos p.1 p.2 (tnorm p.2 hp.2)).ne')
lemma prime_cont_rect(ν u:ℝ):ContinuousOn (fun p:ℝ×ℝ=>angPrime ν p.1 p.2) (rect u):=
  (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (ratio_cont_rect u))).mul (angular_cont_rect ν u)
lemma second_cont_rect(ν u:ℝ):ContinuousOn (fun p:ℝ×ℝ=>angSecond ν p.1 p.2) (rect u):=by
  exact (continuousOn_const.mul ((continuousOn_const.mul
    ((Complex.continuous_ofReal.comp_continuousOn (ratio_cont_rect u)).pow 2)).sub continuousOn_const)).mul
    (angular_cont_rect ν u)
def angularWeight(t:ℝ):ℂ:=((1-t^2:ℝ):ℂ)
def F0(ν u t:ℝ):ℂ:=angularWeight t*angular ν u t
def F1(ν u t:ℝ):ℂ:=angularWeight t*angPrime ν u t
def F2(ν u t:ℝ):ℂ:=angularWeight t*angSecond ν u t
lemma weight_cont:Continuous (fun p:ℝ×ℝ=>angularWeight p.2):=by unfold angularWeight;fun_prop
lemma F0_cont(ν u:ℝ):ContinuousOn (fun p:ℝ×ℝ=>F0 ν p.1 p.2) (rect u):=
  weight_cont.continuousOn.mul (angular_cont_rect ν u)
lemma F1_cont(ν u:ℝ):ContinuousOn (fun p:ℝ×ℝ=>F1 ν p.1 p.2) (rect u):=
  weight_cont.continuousOn.mul (prime_cont_rect ν u)
lemma F2_cont(ν u:ℝ):ContinuousOn (fun p:ℝ×ℝ=>F2 ν p.1 p.2) (rect u):=
  weight_cont.continuousOn.mul (second_cont_rect ν u)
lemma F0_meas(ν u:ℝ):Measurable (F0 ν u):=by unfold F0 angularWeight angular D;fun_prop
lemma F1_meas(ν u:ℝ):Measurable (F1 ν u):=by unfold F1 angularWeight angPrime angular ratio D B;fun_prop
lemma F2_meas(ν u:ℝ):Measurable (F2 ν u):=by unfold F2 angularWeight angSecond angular ratio D B;fun_prop
lemma compact_angle_L1(F:ℝ→ℝ→ℂ)(u:ℝ)(HF:ContinuousOn (fun p:ℝ×ℝ=>F p.1 p.2) (rect u))
    (HM:Measurable (F u)):Integrable (F u) angleMeasure:=by
  obtain ⟨C,H⟩:=(rect_compact u).exists_bound_of_continuousOn HF
  apply (integrable_const C).mono' HM.aestronglyMeasurable
  filter_upwards [angle_AE] with t ht
  exact H (u,t) (rect_self u t ht)
lemma compact_deriv(F G:ℝ→ℝ→ℂ)(u:ℝ)
    (HF:ContinuousOn (fun p:ℝ×ℝ=>F p.1 p.2) (rect u))
    (HG:ContinuousOn (fun p:ℝ×ℝ=>G p.1 p.2) (rect u))
    (FM:∀x,Measurable (F x))(GM:Measurable (G u))
    (Hder:∀ x t, t∈Ioo (-1) 1→HasDerivAt (fun y=>F y t) (G x t) x):
    HasDerivAt (fun x=>∫t,F x t ∂angleMeasure) (∫t,G u t ∂angleMeasure) u:=by
  obtain ⟨C,H⟩:=(rect_compact u).exists_bound_of_continuousOn HG
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=Metric.ball u 1) (bound:=fun _=>C)
    (Metric.ball_mem_nhds u zero_lt_one)
    (Eventually.of_forall fun x=>(FM x).aestronglyMeasurable)
    (compact_angle_L1 F u HF (FM u)) GM.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [angle_AE] with t ht
    intro x hx
    exact H (x,t) (rect_mem u x t hx ht)
  · filter_upwards [angle_AE] with t ht
    intro x _
    exact Hder x t ht
def mean0(ν u:ℝ):ℂ:=∫t,F0 ν u t ∂angleMeasure
def mean1(ν u:ℝ):ℂ:=∫t,F1 ν u t ∂angleMeasure
def mean2(ν u:ℝ):ℂ:=∫t,F2 ν u t ∂angleMeasure
theorem mean_prime(ν u:ℝ):HasDerivAt (mean0 ν) (mean1 ν u) u:=
  compact_deriv (F0 ν) (F1 ν) u (F0_cont ν u) (F1_cont ν u) (F0_meas ν)
    (F1_meas ν u) (fun x t ht=>(angular_prime ν x t (tnorm t ⟨ht.1.le,ht.2.le⟩)).const_mul _)
theorem mean_second(ν u:ℝ):HasDerivAt (mean1 ν) (mean2 ν u) u:=
  compact_deriv (F1 ν) (F2 ν) u (F1_cont ν u) (F2_cont ν u) (F1_meas ν)
    (F2_meas ν u) (fun x t ht=>(angular_second ν x t (tnorm t ⟨ht.1.le,ht.2.le⟩)).const_mul _)
#print axioms compact_deriv
#print axioms mean_prime
#print axioms mean_second
end AdS5CFT4.Protected.SplitH
