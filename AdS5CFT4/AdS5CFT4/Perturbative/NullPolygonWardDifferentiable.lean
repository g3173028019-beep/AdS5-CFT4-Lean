import AdS5CFT4.Perturbative.NullPolygonWardPentagon
import Mathlib.Analysis.Calculus.Deriv.Prod
/-! Local functional uniqueness in the independent five-log
coordinate chart: an actual differentiable homogeneous
remainder (difference of two Ward solutions) has zero Fréchet
derivative at a nondegenerate pentagon, by true path chain rule
and the preceding rank theorem. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullPolygonWard
open Real Finset
open scoped Topology

abbrev LogFive:=Fin 5→ℝ

def fiveDil(x:Fin 5→Vec)(t:ℝ):Fin 5→Vec:=fun i=>dilPath (x i) t

theorem logFive_path_jet(b:Vec)(x:Fin 5→Vec)(N:∀i,dist2 (x i) (x (i+2))≠0):
    HasDerivAt (fun t=>fiveLog (vertexPath b x t)) (fiveWeight b x) 0:=
  hasDerivAt_pi.mpr (log_five_jet b x N)

theorem logFive_dil_jet(x:Fin 5→Vec)(N:∀i,dist2 (x i) (x (i+2))≠0):
    HasDerivAt (fun t=>fiveLog (fiveDil x t)) (fun _=>2) 0:=
  hasDerivAt_pi.mpr (fun i=>dil_log _ _ (N i))

theorem functional_read(d:LogFive→L[ℝ]ℝ)(v:LogFive):
    d v=∑ i,v i*d (Pi.single i 1):=by
  have E:v=∑ i,v i • Pi.single i (1:ℝ):=by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ N
      simp [Pi.single_eq_of_ne N.symm]
    · simp
  calc
    d v=d (∑ i,v i • Pi.single i (1:ℝ)):=congrArg d E
    _=_:=by simp [map_sum,smul_eq_mul]

theorem zero_log_derivative(x:Fin 5→Vec)(A:AffineIndependent ℝ x)
    (N:∀i,dist2 (x i) (x (i+2))≠0)
    (R:LogFive→ℝ)(d:LogFive→L[ℝ]ℝ)(H:HasFDerivAt R d (fiveLog x))
    (K:∀b:Vec,HasDerivAt (fun t=>R (fiveLog (vertexPath b x t))) 0 0)
    (D:HasDerivAt (fun t=>R (fiveLog (fiveDil x t))) 0 0):d=0:=by
  let c:LogFive:=fun i=>d (Pi.single i 1)
  have P(b:Vec):fiveLog (vertexPath b x 0)=fiveLog x:=by
    funext i;simp [fiveLog,vertexPath,path_zero]
  have Q:fiveLog (fiveDil x 0)=fiveLog x:=by
    funext i
    unfold fiveLog fiveDil
    rw [dil_dist]
    norm_num
  have W(b:Vec):d (fiveWeight b x)=0:=by
    have T:HasFDerivAt R d (fiveLog (vertexPath b x 0)):=by rw [P];exact H
    exact (T.comp_hasDerivAt 0 (logFive_path_jet b x N)).unique (K b)
  have U:d (fun _=>2)=0:=by
    have T:HasFDerivAt R d (fiveLog (fiveDil x 0)):=by rw [Q];exact H
    exact (T.comp_hasDerivAt 0 (logFive_dil_jet x N)).unique D
  have S:∑ i,c i=0:=by
    rw [functional_read] at U
    change ∑ i,2*c i=0 at U
    rw [←mul_sum] at U
    exact (mul_eq_zero.mp U).resolve_left (by norm_num)
  have Corr (b:Vec):∑i,c i*fiveWeight b x i=0:=by
    have T:=W b
    rw [functional_read] at T
    simpa [c,mul_comm] using T
  have Z:=five_homogeneous x c A S Corr
  ext v
  rw [functional_read]
  change ∑ i,v i*c i=0
  simp [Z]

#print axioms zero_log_derivative
end AdS5CFT4.Perturbative.NullPolygonWard
