import AdS5CFT4.Localization.CircleReduction
/-! # Actual periodic Maxwell T² → 2d rank-one zero modes
Coordinates (t,z,s_2,s_3) with s_i of period 1, oriented in that order.
The positive torus metric H=(a,b;b,c) has area A>0, A²=det H.
Its zero-mode Wilson variables φ_i=A_i are actual angle-valued
holonomies, not noncompact scalars. The θ term is metric-independent;
the true oriented F∧F determines its sign on the two Wilson scalars.
-/
open Real Matrix Finset MeasureTheory
open scoped Interval
noncomputable section
namespace AdS5CFT4.Localization.TorusReduction
abbrev V2:=Fin 2→ℝ
abbrev M2:=Matrix (Fin 2) (Fin 2) ℝ
abbrev M4:=Matrix (Fin 4) (Fin 4) ℝ

def quad(a b c:ℝ)(v:V2):ℝ:=a*(v 0)^2+2*b*v 0*v 1+c*(v 1)^2
def skew(u v:V2):ℝ:=u 0*v 1-u 1*v 0

def torusMetric(a b c:ℝ):M2:=!![a,b;b,c]
def torusInverse(a b c A:ℝ):M2:=!![c/A^2,-b/A^2;-b/A^2,a/A^2]

theorem det_torus(a b c:ℝ):(torusMetric a b c).det=a*c-b^2:=by
  rw [Matrix.det_fin_two];simp [torusMetric];ring

theorem actual_inverse(a b c A:ℝ)(H:0<A)(D:a*c-b^2=A^2):
    torusMetric a b c*torusInverse a b c A=1:=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [torusMetric,torusInverse,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two] <;>
    field_simp [H.ne'] <;> nlinarith [D]

theorem actual_area(a b c A:ℝ)(H:0<A)(D:a*c-b^2=A^2):sqrt ((torusMetric a b c).det)=A:=by
  rw [det_torus,D,sqrt_sq H.le]

def metricInverse4(a b c A:ℝ):M4:=
  !![-1,0,0,0;0,1,0,0;0,0,c/A^2,-b/A^2;0,0,-b/A^2,a/A^2]

/-- Literal zero-mode field strength, including free external F01=e. -/
def field(e:ℝ)(u v:V2):M4:=
  !![0,e,u 0,u 1;-e,0,v 0,v 1;-u 0,-v 0,0,0;-u 1,-v 1,0,0]

def contract(a b c A:ℝ)(F:M4):ℝ:=
  ∑i:Fin 4,∑j:Fin 4,∑k:Fin 4,∑l:Fin 4,
    metricInverse4 a b c A i k*metricInverse4 a b c A j l*F i j*F k l

theorem actual_Fsquare(a b c A e:ℝ)(u v:V2):
    contract a b c A (field e u v)= -2*e^2-
      2*quad (c/A^2) (-b/A^2) (a/A^2) u+2*quad (c/A^2) (-b/A^2) (a/A^2) v:=by
  simp [contract,metricInverse4,field,quad,Fin.sum_univ_succ];ring

theorem actual_wedge(e:ℝ)(u v:V2):CircleReduction.wedge4 (field e u v)= -2*skew u v:=by
  simp [CircleReduction.wedge4,field,skew];ring

def liftGrad(v:V2):CircleReduction.V4:=![v 0,v 1,0,0]
def scalarContract4(a b c A:ℝ)(w:Fin 6→V2):ℝ:=
  ∑I:Fin 6,∑i:Fin 4,∑j:Fin 4,metricInverse4 a b c A i j*liftGrad (w I) i*liftGrad (w I) j

theorem actual_six_scalar(a b c A:ℝ)(w:Fin 6→V2):
    scalarContract4 a b c A w=∑I:Fin 6,(-(w I 0)^2+(w I 1)^2):=by
  unfold scalarContract4
  apply sum_congr rfl
  intro I _
  simp [metricInverse4,liftGrad,Fin.sum_univ_succ];ring

/-- Coordinate Lagrangian density already includes sqrt(-g)=A.
The topological term has no metric volume multiplier. -/
def lag4(a b c A e4 θ e:ℝ)(u v:V2)(w:Fin 6→V2):ℝ:=
  A*(-contract a b c A (field e u v)/(4*e4)-scalarContract4 a b c A w/(2*e4))+
    θ/(8*π^2)*CircleReduction.wedge4 (field e u v)

def torusIntegral(a b c A e4 θ e:ℝ)(u v:V2)(w:Fin 6→V2):ℝ:=
  ∫_ in (0:ℝ)..1,∫_ in (0:ℝ)..1,lag4 a b c A e4 θ e u v w

def tauY(e4:ℝ):ℝ:=2*π/e4
def tauX(θ:ℝ):ℝ:=θ/(2*π)
/-- Dimensionless 2d target metric g=y K with K=A H^(−1),
and B_23=−x from the specified 4d orientation. -/
def targetLag(a b c A e4 θ:ℝ)(u v:V2):ℝ:=
  (tauY e4*(quad (c/A) (-b/A) (a/A) u-quad (c/A) (-b/A) (a/A) v)
    -2*tauX θ*skew u v)/(4*π)

theorem actual_zero_mode_action(a b c A e4 θ e:ℝ)(H:0<A)(E:0<e4)(u v:V2)(w:Fin 6→V2):
    torusIntegral a b c A e4 θ e u v w=
    A*e^2/(2*e4)-A*(∑I:Fin 6,(-(w I 0)^2+(w I 1)^2))/(2*e4)+
      targetLag a b c A e4 θ u v:=by
  unfold torusIntegral lag4
  rw [intervalIntegral.integral_const,sub_zero,one_smul,intervalIntegral.integral_const,sub_zero,one_smul,
    actual_Fsquare,actual_six_scalar,actual_wedge]
  unfold targetLag tauY tauX
  simp only [quad]
  field_simp [H.ne',E.ne',Real.pi_ne_zero] <;> ring

theorem target_shape_det(a b c A:ℝ)(H:0<A)(D:a*c-b^2=A^2):
    (c/A)*(a/A)-(-b/A)^2=1:=by
  field_simp [H.ne'];nlinarith [D]

#print axioms actual_inverse
#print axioms actual_Fsquare
#print axioms actual_zero_mode_action
end AdS5CFT4.Localization.TorusReduction
