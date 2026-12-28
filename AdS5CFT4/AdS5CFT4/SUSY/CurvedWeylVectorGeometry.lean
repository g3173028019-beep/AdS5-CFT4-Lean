import AdS5CFT4.SUSY.CurvedWeylCurvature
/-! Actual curved contravariant Euler-transgression currents.
Their tensors are constructed from the original connection,
scalar Hessian, Ricci and true inverse metric at arbitrary
points; normal-coordinate evaluation includes the background
Einstein term which is absent from the flat calculation. -/
noncomputable section
open Matrix Real BigOperators
namespace AdS5CFT4.SUSY.CurvedWeyl
open AdS5CFT4.Moduli.CoulombDilaton AdS5CFT4.Gauge.IIBLinear
local notation "M" => Matrix Ix Ix ℝ
abbrev TensorField:=Vec→M
def traceCov(g:Metric)(x:Vec)(A:M):ℝ:=∑i:Ix,∑j:Ix,(g x)⁻¹ i j*A i j
def covHess(g:Metric)(T:Scalar4)(x:Vec):M:=fun i j=>
 T.h x i j-∑k:Ix,actualGamma g x k i j*T.d x k
def gradSq(g:Metric)(T:Scalar4)(x:Vec):ℝ:=
 ∑i:Ix,∑j:Ix,(g x)⁻¹ i j*T.d x i*T.d x j
def raise2(g:Metric)(x:Vec)(A:M):M:=(g x)⁻¹*A*(g x)⁻¹
def EinsteinUp(g:Metric)(x:Vec):M:=
 raise2 g x (Matrix.of (ric g x)-(traceCov g x (Matrix.of (ric g x))/2) • g x)
def HessDiffUp(g:Metric)(T:Scalar4)(x:Vec):M:=
 raise2 g x (covHess g T x)-traceCov g x (covHess g T x) • (g x)⁻¹
def GradNormUp(g:Metric)(T:Scalar4)(x:Vec):M:=gradSq g T x • (g x)⁻¹
def vecCurrent(F:TensorField)(T:Scalar4)(x:Vec):Vec:=fun i=>∑j:Ix,F x i j*T.d x j
def div0(V:Vec→Vec)(x:Vec):ℝ:=∑i:Ix,deriv (fun s=>V (shift x i s) i) 0
def covDiv(g:Metric)(V:Vec→Vec)(x:Vec):ℝ:=
 div0 V x+∑i:Ix,∑j:Ix,actualGamma g x i i j*V x j
lemma normal_gamma_zero(g:Metric)(x:Vec)(normal:metricPart g x=0)(k i j:Ix):
 actualGamma g x k i j=0:=by simp [actualGamma,normal,gamma_zero]
lemma normal_inv(g:Metric)(x:Vec)(base:g x=η):(g x)⁻¹=η:=by rw [base,eta_inverse]
lemma normal_covHess(g:Metric)(T:Scalar4)(x:Vec)(normal:metricPart g x=0):
 covHess g T x=T.h x:=by
 apply Matrix.ext
 intro i j
 simp [covHess,normal_gamma_zero g x normal]
lemma normal_traceCov(g:Metric)(x:Vec)(base:g x=η)(A:M):
 traceCov g x A=box A:=by
 unfold traceCov box
 rw [normal_inv g x base]
 apply Finset.sum_congr rfl
 intro i _
 rw [Finset.sum_eq_single i]
 · simp [η]
 · intro j _ hn;simp [η,Ne.symm hn]
 · simp
lemma normal_gradSq(g:Metric)(T:Scalar4)(x:Vec)(base:g x=η):
 gradSq g T x=minkNorm (T.d x):=by
 unfold gradSq minkNorm
 rw [normal_inv g x base]
 apply Finset.sum_congr rfl
 intro i _
 rw [Finset.sum_eq_single i]
 · simp [η,pow_two,mul_assoc]
 · intro j _ hn;simp [η,Ne.symm hn]
 · simp
lemma normal_raise2(g:Metric)(x:Vec)(base:g x=η)(A:M)(i j:Ix):
 raise2 g x A i j=sign i*sign j*A i j:=by
 unfold raise2
 rw [normal_inv g x base,η,Matrix.mul_diagonal,Matrix.diagonal_mul]
 ring
theorem actual_EinsteinUp(g:Metric)(x:Vec)(base:g x=η)(i j:Ix):
 EinsteinUp g x i j=sign i*sign j*(ric g x i j-flat i j*box (Matrix.of (ric g x))/2):=by
 unfold EinsteinUp
 rw [normal_raise2 g x base,normal_traceCov g x base,base]
 simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,←flat_eq]
 ring
theorem actual_HessDiffUp(g:Metric)(T:Scalar4)(x:Vec)(normal:metricPart g x=0)
 (base:g x=η)(i j:Ix):
 HessDiffUp g T x i j=sign i*sign j*T.h x i j-box (T.h x)*flat i j:=by
 unfold HessDiffUp
 rw [normal_covHess g T x normal,normal_traceCov g x base,normal_inv g x base]
 simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,normal_raise2 g x base,←flat_eq]
theorem actual_GradNormUp(g:Metric)(T:Scalar4)(x:Vec)(base:g x=η)(i j:Ix):
 GradNormUp g T x i j=minkNorm (T.d x)*flat i j:=by
 simp [GradNormUp,normal_gradSq g T x base,normal_inv g x base,←flat_eq]
theorem actual_normal_div(g:Metric)(V:Vec→Vec)(x:Vec)(normal:metricPart g x=0):
 covDiv g V x=div0 V x:=by simp [covDiv,normal_gamma_zero g x normal]
#print axioms actual_EinsteinUp
#print axioms actual_HessDiffUp
#print axioms actual_GradNormUp
#print axioms actual_normal_div
end AdS5CFT4.SUSY.CurvedWeyl
