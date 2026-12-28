import AdS5CFT4.SUSY.BoundaryFreeScalarStress
/-! Free Maxwell absolute boundary condition in Feynman gauge:
A_tangent Neumann, A_n Dirichlet, F_nt=0. Source 1709.07431
Eq.(34)--(35), correct canonical power from scalar Green.
Actual magnetic curl covariance is computed from original
two tangential derivatives, not an assumed stress coefficient.
Gauge-invariant separated stress; Gaussian ghost-decoupling input. -/
noncomputable section
open Real BigOperators Matrix
namespace AdS5CFT4.SUSY.BoundaryFree
def eps(i j k:Fin 3):ℝ:=
 if (i=0∧j=1∧k=2)∨(i=1∧j=2∧k=0)∨(i=2∧j=0∧k=1) then 1 else
 if (i=0∧j=2∧k=1)∨(i=1∧j=0∧k=2)∨(i=2∧j=1∧k=0) then -1 else 0
def Bcov(q:Fin 3→ℝ)(i j:Fin 3):ℝ:=
 ∑a:Fin 3,∑b:Fin 3,∑c:Fin 3,eps i a c*eps j b c*(-gHess q a b)
theorem actual_curl_cov(q:Fin 3→ℝ)(i j:Fin 3):
 Bcov q i j=(if i=j then -∑k:Fin 3,gHess q k k else 0)+gHess q i j:=by
 fin_cases i <;>fin_cases j <;>
  simp [Bcov,eps,Fin.sum_univ_three,gHess] <;>ring
def maxwellStress(B:Fin 3→ℝ):ℝ:=
 -(∑i:Fin 3,∑j:Fin 3,(∑k:Fin 3,eps i j k*B k)^2)/4
theorem actual_B_stress(B:Fin 3→ℝ):maxwellStress B= -tangentSquare B/2:=by
 simp [maxwellStress,tangentSquare,eps,Fin.sum_univ_three]
 ring
def wickD_Maxwell(q:Fin 3→ℝ):ℝ:=1/2*∑i:Fin 3,∑j:Fin 3,(Bcov q i j)^2
theorem actual_maxwell_displacement {r:ℝ}(h:0<r):
 wickD_Maxwell (axis r)=6/(π^4*r^8):=by
 unfold wickD_Maxwell
 simp_rw [actual_curl_cov,actual_lap_trace _ (by rw [axis_norm];exact pow_ne_zero _ h.ne')]
 simp [gHess,gLap,norm3,axis,Fin.sum_univ_three,c4]
 field_simp [h.ne',Real.pi_ne_zero] <;>ring
#print axioms actual_curl_cov
#print axioms actual_B_stress
#print axioms actual_maxwell_displacement
end AdS5CFT4.SUSY.BoundaryFree
