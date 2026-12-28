import AdS5CFT4.Moduli.LLMMixedSection
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Local unit S³ coordinates used for the ambient curvature readout:
the positive graph (√(1−|u|²),u₁,u₂,u₃) in Euclidean ℝ⁴, with
metric components obtained from its actual tangent vectors. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Mixed
open Finset Real
def cap(q:Fin 3→ℝ):ℝ:=1-∑k,q k^2
def north(q:Fin 3→ℝ):Fin 4→ℝ:=Fin.cons (sqrt (cap q)) q
def sphereChart(q:Fin 3→ℝ)(i j:Fin 3):ℝ:=delta i j+q i*q j/cap q
def nvel(q:Fin 3→ℝ)(i:Fin 3):Fin 4→ℝ:=Fin.cons (-q i/sqrt (cap q)) (fun j↦delta j i)
theorem on_unit(q:Fin 3→ℝ)(hq:0≤cap q):∑k,(north q k)^2=1:=by
  rw [Fin.sum_univ_succ];simp only [north,Fin.cons_zero,Fin.cons_succ];rw [sq_sqrt hq];unfold cap;ring
theorem cap_vel (q:Fin 3→ℝ)(i:Fin 3):
    HasDerivAt (fun t:ℝ↦cap (Function.update q i (q i+t))) (-2*q i) 0 :=by
  have d(j:Fin 3):HasDerivAt (fun t:ℝ↦Function.update q i (q i+t) j) (delta j i) 0:=by
    by_cases h:j=i
    · subst j;simp only [Function.update_self,delta,ite_true];exact (hasDerivAt_id (0:ℝ)).const_add _
    · simp only [Function.update_of_ne h,delta,if_neg h];exact hasDerivAt_const _ _
  have total:=HasDerivAt.fun_sum (u:=Finset.univ) (fun j _↦(d j).fun_pow 2)
  apply ((hasDerivAt_const 0 (1:ℝ)).sub total).congr_deriv
  simp [delta,Finset.sum_ite_eq',mul_ite]
theorem genuine_north_velocity {q:Fin 3→ℝ}(hq:0<cap q)(i:Fin 3)(j:Fin 4):
    HasDerivAt (fun t:ℝ↦north (Function.update q i (q i+t)) j) (nvel q i j) 0:=by
  refine Fin.cases ?_ (fun k↦?_) j
  · simp only [north,nvel,Fin.cons_zero]
    apply ((cap_vel q i).sqrt (by simpa using hq.ne')).congr_deriv
    simp only [add_zero,Function.update_eq_self];ring
  · simp only [north,nvel,Fin.cons_succ]
    by_cases h:k=i
    · subst k;simp [delta];exact (hasDerivAt_id (0:ℝ)).const_add _
    · simp [Function.update_of_ne h,delta,h];exact hasDerivAt_const _ _
theorem genuine_chart_metric {q:Fin 3→ℝ}(hq:0<cap q)(i j:Fin 3):
    ∑k,nvel q i k*nvel q j k=sphereChart q i j:=by
  rw [Fin.sum_univ_succ];simp only [nvel,Fin.cons_zero,Fin.cons_succ,sphereChart]
  have sum:(∑k,delta k i*delta k j)=delta i j:=by simp [delta,eq_comm]
  rw [sum,div_mul_div_comm,←sq,Real.sq_sqrt hq.le];ring
theorem sphere_normal(i j:Fin 3):sphereChart 0 i j=delta i j:=by simp [sphereChart]
#print axioms genuine_north_velocity
#print axioms genuine_chart_metric
end AdS5CFT4.Moduli.LLM.Mixed
