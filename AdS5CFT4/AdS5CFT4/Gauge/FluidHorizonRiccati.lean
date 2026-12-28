import AdS5CFT4.Gauge.FluidHorizonRaised
import Mathlib.LinearAlgebra.Matrix.Trace
/-! Actual screen Jacobi map and optical Riccati identity. The standard
geometric Jacobi equation J″=κJ′−R_ell J for Lie-propagated screen
separations of a twist-free null geodesic congruence is the local
geometric input (with nonaffine generator κ). Derive B′, its trace
and quadratic contraction by actual differentiating arbitrary
matrix fields and their inverse, rather than assuming Raychaudhuri. -/
noncomputable section
namespace AdS5CFT4.Gauge.FluidHorizon
open Matrix
open scoped BigOperators
abbrev Mat:=Matrix Sp Sp ℝ
def MatJet(F:ℝ→Mat)(D:Mat)(t:ℝ):Prop:=∀i j,HasDerivAt (fun s=>F s i j) (D i j) t
theorem actual_product_jet {F G:ℝ→Mat}{D E:Mat}{t:ℝ}(H:MatJet F D t)(I:MatJet G E t):
    MatJet (fun s=>F s*G s) (D*G t+F t*E) t:=by
  intro i j
  have Q:=HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>(H i k).fun_mul (I k j))
  simp only [Matrix.mul_apply,Matrix.add_apply,←Finset.sum_add_distrib]
  exact Q
theorem actual_inverse_jet {J K:ℝ→Mat}{D E:Mat}{t:ℝ}(H:MatJet J D t)(I:MatJet K E t)
    (invR:∀s,J s*K s=1)(invL:K t*J t=1):
    E= -(K t*D*K t):=by
  have P:=actual_product_jet H I
  have Z:D*K t+J t*E=0:=by
    ext i j
    have Z:=P i j
    simp_rw [invR] at Z
    have X:=Z.deriv
    rw [deriv_const] at X
    exact X.symm
  have X:J t*E= -(D*K t):=by
    exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using Z)
  calc
    E=K t*(J t*E):=by rw [←mul_assoc,invL,one_mul]
    _=-(K t*D*K t):=by rw [X,mul_neg,←mul_assoc]
def opticalMap(Jdot K:ℝ→Mat)(t:ℝ):Mat:=Jdot t*K t
theorem actual_Riccati {J Jdot K:ℝ→Mat}{DD E R:Mat}{t κ:ℝ}
    (H:MatJet J (Jdot t) t)(I:MatJet K E t)(P:MatJet Jdot DD t)
    (invR:∀s,J s*K s=1)(invL:K t*J t=1)
    (Jacobi:DD=κ • Jdot t-R*J t):
    MatJet (opticalMap Jdot K) (κ •opticalMap Jdot K t-opticalMap Jdot K t*opticalMap Jdot K t-R) t:=by
  have V:=actual_product_jet P I
  have E0:=actual_inverse_jet H I invR invL
  rw [E0,Jacobi] at V
  unfold opticalMap
  convert V using 2
  rw [sub_mul,smul_mul,Matrix.mul_assoc R,invR,mul_one,mul_neg,sub_eq_add_neg]
  noncomm_ring
theorem actual_trace_jet {F:ℝ→Mat}{D:Mat}{t:ℝ}(H:MatJet F D t):
    HasDerivAt (fun s=>(F s).trace) D.trace t:=by
  exact HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>H i i)
theorem actual_Raychaudhuri {J Jdot K:ℝ→Mat}{DD E R:Mat}{t κ:ℝ}
    (H:MatJet J (Jdot t) t)(I:MatJet K E t)(P:MatJet Jdot DD t)
    (invR:∀s,J s*K s=1)(invL:K t*J t=1)
    (Jacobi:DD=κ • Jdot t-R*J t):
    HasDerivAt (fun s=>(opticalMap Jdot K s).trace)
      (κ*(opticalMap Jdot K t).trace-(opticalMap Jdot K t*opticalMap Jdot K t).trace-R.trace) t:=by
  have Q:=actual_trace_jet (actual_Riccati H I P invR invL Jacobi)
  simpa [trace_sub,trace_smul] using Q
def normSq(M:Ax→Sp→ℝ):ℝ:=∑i:Sp,∑j:Sp,(shear M i j)^2
def shearMatrix(M:Ax→Sp→ℝ):Mat:=fun i j=>shear M i j
theorem actual_trace_quadratic(M:Ax→Sp→ℝ):
    (shearMatrix M*shearMatrix M).trace=normSq M:=by
  unfold normSq
  simp_rw [Matrix.trace,Matrix.diag,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [shearMatrix,shearMatrix,actual_shear_sym M j i,pow_two]
#print axioms actual_Raychaudhuri
#print axioms actual_trace_quadratic
end AdS5CFT4.Gauge.FluidHorizon
