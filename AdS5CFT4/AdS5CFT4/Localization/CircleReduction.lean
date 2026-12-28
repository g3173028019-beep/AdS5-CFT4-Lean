import Mathlib
/-! # Periodic 4d→3d Abelian zero-mode action
The supersymmetric **spatial periodic** circle, not thermal or
antiperiodic/R-twisted compactification. The zero-mode restriction
is independent of the circle coordinate. In a charge-one Abelian
Maxwell convention the coefficient is -F²/(4e4²), so the usual
fundamental-trace gYM² is 2 e4². All coupling parameters below
denote squared positive couplings. We compute actual Lorentz
component contractions of F4 including its F_i3=∂_i A3 entries
and the six real scalar gradients. The θ-density is the genuine
coefficient of F∧F on the oriented four-coordinate frame. No
quantum Kaluza–Klein integration is assumed.
-/
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Interval
namespace AdS5CFT4.Localization.CircleReduction
abbrev V3:=Fin 3→ℝ
abbrev V4:=Fin 4→ℝ
def eta3(i:Fin 3):ℝ:=if i=0 then -1 else 1
def eta4(i:Fin 4):ℝ:=if i=0 then -1 else 1
def norm3(v:V3):ℝ:=∑i:Fin 3,eta3 i*(v i)^2
def norm4(v:V4):ℝ:=∑i:Fin 4,eta4 i*(v i)^2
def dot3(b p:V3):ℝ:=∑i:Fin 3,b i*p i
def metricDual(v:V3):V3:=fun i↦eta3 i*v i
theorem norm3_explicit(v:V3):norm3 v= -(v 0)^2+(v 1)^2+(v 2)^2:=by
  simp [norm3,eta3,Fin.sum_univ_succ];ring
theorem dot3_explicit(b p:V3):dot3 b p=b 0*p 0+b 1*p 1+b 2*p 2:=by
  simp [dot3,Fin.sum_univ_succ];ring
theorem metric_involution(v:V3):metricDual (metricDual v)=v:=by
  funext i;fin_cases i <;>simp [metricDual,eta3]
theorem metric_norm(v:V3):norm3 (metricDual v)=norm3 v:=by
  simp [norm3_explicit,metricDual,eta3]
theorem metric_pair(v:V3):dot3 (metricDual v) v=norm3 v:=by
  simp [dot3_explicit,norm3_explicit,metricDual,eta3];ring

/-- b^0=F12, b^1=−F02, b^2=F01; p_i=F_i3=∂_i A3. -/
def F4(b p:V3):Matrix (Fin 4) (Fin 4) ℝ:=
 !![0,b 2,-b 1,p 0;
   -b 2,0,b 0,p 1;
   b 1,-b 0,0,p 2;
   -p 0,-p 1,-p 2,0]
def contract4(F:Matrix (Fin 4) (Fin 4) ℝ):ℝ:=
  ∑i:Fin 4,∑j:Fin 4,eta4 i*eta4 j*(F i j)^2
theorem actual_antisym(b p:V3)(i j:Fin 4):F4 b p i j= -F4 b p j i:=by
  fin_cases i <;>fin_cases j <;>simp [F4]
theorem actual_Fsquare(b p:V3):contract4 (F4 b p)= -2*norm3 b+2*norm3 p:=by
  simp [contract4,F4,eta4,norm3_explicit,Fin.sum_univ_succ];ring
/-- The oriented wedge of the actual 2-form with itself. Only disjoint
index pairs contribute, with the six permutations fixed by orientation. -/
def wedge4(F:Matrix (Fin 4) (Fin 4) ℝ):ℝ:=
  F 0 1*F 2 3-F 0 2*F 1 3+F 0 3*F 1 2+
  F 1 2*F 0 3-F 1 3*F 0 2+F 2 3*F 0 1
theorem actual_wedge(b p:V3):wedge4 (F4 b p)=2*dot3 b p:=by
  simp [wedge4,F4,dot3_explicit];ring
def liftGrad(v:V3):V4:=![v 0,v 1,v 2,0]
theorem actual_lift_grad(v:V3):norm4 (liftGrad v)=norm3 v:=by
  simp [norm4,liftGrad,eta4,norm3_explicit,Fin.sum_univ_succ];ring
def gradients:=Fin 6→V3
def scalar3(u:gradients):ℝ:=∑I:Fin 6,norm3 (u I)
def scalar4(u:gradients):ℝ:=∑I:Fin 6,norm4 (liftGrad (u I))
theorem actual_scalar_reduction(u:gradients):scalar4 u=scalar3 u:=by simp [scalar4,scalar3,actual_lift_grad]
def lag4(e4 θ:ℝ)(b p:V3)(u:gradients):ℝ:=
  -contract4 (F4 b p)/(4*e4)-scalar4 u/(2*e4)+θ/(8*Real.pi^2)*wedge4 (F4 b p)
def reducedCoupling(e4 L:ℝ):ℝ:=e4/L
def lag3(e3 L θ:ℝ)(b p:V3)(u:gradients):ℝ:=
  (norm3 b-norm3 p-scalar3 u)/(2*e3)+L*θ/(4*Real.pi^2)*dot3 b p
def integrateCircle(e4 θ L:ℝ)(b p:V3)(u:gradients):ℝ:=
  ∫_ in (0:ℝ)..L,lag4 e4 θ b p u
/-- Actual integral of all zero modes. p belongs to the genuine A3
gradient, so its Wilson period is fixed separately rather than
assumed noncompact. -/
theorem actual_periodic_action{e4 L:ℝ}(L0:0<L)(e0:0<e4)(θ:ℝ)(b p:V3)(u:gradients):
    integrateCircle e4 θ L b p u=lag3 (reducedCoupling e4 L) L θ b p u:=by
  unfold integrateCircle lag4 lag3 reducedCoupling
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,actual_Fsquare,actual_wedge,actual_scalar_reduction]
  simp [dot3_explicit]
  field_simp [e0.ne',L0.ne',Real.pi_ne_zero]
  <;>ring

/-- Same action but in the normalized angular holonomy variable
ϕ=L A3. It has its own coefficient 1/(2e3 L²); topological
coupling is exactly θ/(4π²) b·dϕ. -/
def angularLag3(e3 L θ:ℝ)(b w:V3)(u:gradients):ℝ:=
  (norm3 b-scalar3 u)/(2*e3)-norm3 w/(2*e3*L^2)+θ/(4*Real.pi^2)*dot3 b w
theorem scaled_norm(s:ℝ)(v:V3):norm3 (fun i↦s*v i)=s^2*norm3 v:=by
  simp [norm3_explicit];ring
theorem actual_angular_action{e4 L:ℝ}(L0:0<L)(e0:0<e4)(θ:ℝ)(b p:V3)(u:gradients):
    integrateCircle e4 θ L b p u=angularLag3 (reducedCoupling e4 L) L θ b (fun i↦L*p i) u:=by
  rw [actual_periodic_action L0 e0]
  unfold lag3 angularLag3 reducedCoupling
  rw [scaled_norm]
  simp [dot3_explicit]
  field_simp [e0.ne',L0.ne',Real.pi_ne_zero]
  <;>ring

def gYM2(e4:ℝ):ℝ:=2*e4
theorem trace_convention(e4 L:ℝ):gYM2 (reducedCoupling e4 L)=gYM2 e4/L:=by unfold gYM2 reducedCoupling;ring

#print axioms actual_Fsquare
#print axioms actual_wedge
#print axioms actual_scalar_reduction
#print axioms actual_angular_action
end AdS5CFT4.Localization.CircleReduction
