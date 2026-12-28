import AdS5CFT4.Localization.MassWilsonHermiteTest
import AdS5CFT4.Localization.JointHermiteTripleKernel
/-! # Exact actual two- and three-body observations of the mixed source
The physical repeated-mark terms and the distinct-third-mark terms
are separated in the literal finite trace sums. Both are evaluated
using the true Hermite marginals, at arbitrary rank and coupling.
-/
noncomputable section
open MeasureTheory Finset Real
namespace AdS5CFT4.Localization.MassWilson
open JointHermite JointHermite3 MassAction MassHessian

theorem curvature_zero:MassKernel.kernel 0=0:=by simp [MassKernel.kernel,MassKernel.curvature]

theorem insert_pair(n:ℕ)(s:ℝ)(x:cartan (n+2)):
    MassAction.insert s x=∑j:Fin (n+2),∑k:Fin (n+1),pairReadout s (x j,x (j.succAbove k)):=by
  unfold MassAction.insert gap pairReadout
  apply sum_congr rfl
  intro j _
  rw [Fin.sum_univ_succAbove _ j]
  simp [curvature_zero]

theorem pair_insert_mean(n:ℕ)(s:ℝ):
    response (n+2) s=∫p:ℝ×ℝ,pairReadout s p*pairKernel (n+2) p.1 p.2 ∂stdGaussian.prod stdGaussian:=by
  have E:response (n+2) s=JointHermite.observed n (pairReadout s):=by
    unfold response JointHermite.observed
    simp_rw [insert_pair]
  rw [E,actual_joint_observed n _ (pair_admissible _ s)]

theorem all_trace_pair(n:ℕ)(s t:ℝ)(x:cartan (n+3)):
    traceCircle false t x*MassAction.insert s x=
      ((∑j:Fin (n+3),∑k:Fin (n+2),pairMixed s t (x j,x (j.succAbove k)))+
        (∑j:Fin (n+3),∑k:Fin (n+2),∑l:Fin (n+1),tripleMixed s t (marked j k l x)))/(n+3:ℝ):=by
  rw [insert_pair (n+1)]
  unfold traceCircle oneBody
  simp only [Bool.false_eq_true,ite_false,Nat.cast_add,Nat.cast_ofNat]
  rw [div_mul_eq_mul_div]
  congr 1
  rw [mul_sum]
  simp_rw [mul_sum]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro k _
  unfold pairMixed tripleMixed marked
  rw [Fin.sum_univ_succAbove _ j,Fin.sum_univ_succAbove _ k]
  change (exp (t*x j)+(exp (t*x (mark2 j k))+
      ∑l:Fin (n+1),exp (t*x (mark3 j k l))))*pairReadout s (x j,x (mark2 j k))=_
  rw [add_mul,add_mul,sum_mul]
  have E:∀l:Fin (n+1),exp (t*x (mark3 j k l))*pairReadout s (x j,x (mark2 j k))=
       pairReadout s (x j,x (mark2 j k))*exp (t*x (mark3 j k l)):=fun _↦mul_comm _ _
  simp_rw [E]
  simp only [mark2]
  ring

theorem mixed_pair_triple_mean(n:ℕ)(s t:ℝ):
    (∫x:cartan (n+3),traceCircle false t x*MassAction.insert s x ∂weylMeasure (n+3))/partition (n+3)=
      ((∫p:ℝ×ℝ,pairMixed s t p*pairKernel (n+3) p.1 p.2 ∂stdGaussian.prod stdGaussian)+
        (∫p:tripleR,tripleMixed s t p*tripleKernel (n+3) p ∂tripleMeasure))/(n+3:ℝ):=by
  have A:Integrable (fun x:cartan (n+3)↦∑j:Fin (n+3),∑k:Fin (n+2),
    pairMixed s t (x j,x (j.succAbove k))) (weylMeasure (n+3)):=
    integrable_finsetSum _ (fun j _↦integrable_finsetSum _ (fun k _↦marked_integrable (n+1) _
      (pair_mixed_admissible _ s t) j k))
  have B:Integrable (fun x:cartan (n+3)↦∑j:Fin (n+3),∑k:Fin (n+2),∑l:Fin (n+1),
    tripleMixed s t (marked j k l x)) (weylMeasure (n+3)):=
    integrable_finsetSum _ (fun j _↦integrable_finsetSum _ (fun k _↦integrable_finsetSum _ (fun l _↦
      marked_int3 n _ (triple_mixed_admissible _ s t) j k l)))
  simp_rw [all_trace_pair]
  rw [integral_div,integral_add A B]
  have E:((∫x:cartan (n+3),∑j:Fin (n+3),∑k:Fin (n+2),pairMixed s t (x j,x (j.succAbove k)) ∂weylMeasure (n+3))+
      (∫x:cartan (n+3),∑j:Fin (n+3),∑k:Fin (n+2),∑l:Fin (n+1),tripleMixed s t (marked j k l x) ∂weylMeasure (n+3)))/(n+3:ℝ)/partition (n+3)=
      (JointHermite.observed (n+1) (pairMixed s t)+observed3 n (tripleMixed s t))/(n+3:ℝ):=by
    unfold JointHermite.observed observed3
    ring
  rw [E,actual_joint_observed (n+1) _ (pair_mixed_admissible _ s t),actual_joint3 n _ (triple_mixed_admissible _ s t)]

def circleMean(N:ℕ)(t:ℝ):ℝ:=
  (∫x:cartan N,traceCircle false t x ∂weylMeasure N)/partition N

theorem circleMean_pos{N:ℕ}(N0:0<N)(t:ℝ):0<circleMean N t:=by
  unfold circleMean
  apply div_pos
  · simpa only [weightedZ_zero,circleTest] using weightedZ_positive0 (circleTest N0 false t) 0
  · exact partition_pos N

theorem actual_mixed_projection(n:ℕ)(s t:ℝ):
    circleMixed (N:=n+3) (by omega) true s t=
      ((∫p:ℝ×ℝ,pairMixed s t p*pairKernel (n+3) p.1 p.2 ∂stdGaussian.prod stdGaussian)+
        (∫p:tripleR,tripleMixed s t p*tripleKernel (n+3) p ∂tripleMeasure))/((n+3:ℝ)*circleMean (n+3) t)-
      (∫p:ℝ×ℝ,pairReadout s p*pairKernel (n+3) p.1 p.2 ∂stdGaussian.prod stdGaussian):=by
  rw [circle_center_independent,actual_circle_mixed,pair_insert_mean (n+1)]
  have A:(∫x:cartan (n+3),traceCircle false t x ∂weylMeasure (n+3))≠0:=by
    have H:=weightedZ_positive0 (circleTest (N:=n+3) (by omega) false t) s
    rw [weightedZ_zero] at H
    exact H.ne'
  have B:partition (n+3)≠0:=(partition_pos _).ne'
  rw [show (∫x:cartan (n+3),traceCircle false t x*MassAction.insert s x ∂weylMeasure (n+3))/
    (∫x:cartan (n+3),traceCircle false t x ∂weylMeasure (n+3))=
      ((∫x:cartan (n+3),traceCircle false t x*MassAction.insert s x ∂weylMeasure (n+3))/partition (n+3))/
      ((∫x:cartan (n+3),traceCircle false t x ∂weylMeasure (n+3))/partition (n+3)) by
        field_simp [A,B]]
  change ((∫x:cartan (n+3),traceCircle false t x*MassAction.insert s x ∂weylMeasure (n+3))/partition (n+3))/
      circleMean (n+3) t - _ = _
  rw [mixed_pair_triple_mean]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms actual_mixed_projection
end AdS5CFT4.Localization.MassWilson
