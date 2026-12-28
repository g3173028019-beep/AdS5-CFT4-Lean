import AdS5CFT4.SUSY.PWMMFuzzyVector
import AdS5CFT4.SUSY.N4ScalarHeatHessian
/-! Exact magnetic potential expansion of the original YM action and
trace-adjointness of the genuine spin-1 magnetic curl, proving the
physical Hessian operator on perturbations, not merely a square root. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PWMM
open AdS5CFT4.Gauge
variable {k:ℕ}
def vecPair(a b:XYZ k):ℂ:=∑i:Fin 3,(a i*b i).trace
lemma L_trace_skew(i:Fin 3)(A B:CMat k):
 (L k i A*B).trace= -(A*L k i B).trace:=
 ScalarHeat.dB_trace_skew (J k) i A B
theorem curl_self_adjoint(a b:XYZ k):
 vecPair (curl k a) b=vecPair a (curl k b):=by
 simp only [vecPair,curl,Fin.sum_univ_three,cyc₁,cyc₂]
 norm_num
 simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,sub_mul,mul_sub,Matrix.trace_sub,
   smul_eq_mul,L_trace_skew]
 ring
lemma linearB_trace_adjoint(a b:XYZ k):vecPair (linearB k a) b=vecPair a (linearB k b):=by
 unfold linearB
 have E:vecPair (a+curl k a) b=vecPair a b+vecPair (curl k a) b:=by
  simp [vecPair,add_mul,Matrix.trace_add,Finset.sum_add_distrib]
 have F:vecPair a (b+curl k b)=vecPair a b+vecPair a (curl k b):=by
  simp [vecPair,mul_add,Matrix.trace_add,Finset.sum_add_distrib]
 rw [E,F,curl_self_adjoint]
theorem actual_hessian_operator(R:ℝ)(k:ℕ)(a:XYZ k):
 magneticHessianForm R k a=(α R)^2/2*vecPair a (linearHessian k a):=by
 unfold magneticHessianForm
 have E:vecPair (linearB k a) (linearB k a)=∑i:Fin 3,trSq (linearB k a i):=rfl
 rw [←E,linearB_trace_adjoint];rfl
def Q(k:ℕ)(a:XYZ k):XYZ k:=fun i=>(-Complex.I) • bracket (a (cyc₁ i)) (a (cyc₂ i))
def magneticPotential(R:ℝ)(k:ℕ)(a:XYZ k):ℂ:=(∑i:Fin 3,trSq (magnetic R a i))/2
theorem exact_magnetic_energy(R:ℝ)(k:ℕ)(a:XYZ k)(t:ℂ):
 magneticPotential R k (vacuum R k+t • a)=
 t^2*magneticHessianForm R k a+
 t^3*α R*vecPair (linearB k a) (Q k a)+t^4/2*vecPair (Q k a) (Q k a):=by
 have E:∀i:Fin 3,magnetic R (vacuum R k+t • a) i=
   (t*α R) • linearB k a i+(t^2) • Q k a i:=by
  intro i
  rw [actual_magnetic_jet]
  simp [Q,smul_smul,mul_comm]
 unfold magneticPotential magneticHessianForm vecPair
 simp_rw [E,trSq_add,trSq_smul,smul_mul_smul,Matrix.trace_smul,smul_eq_mul,
   Finset.sum_add_distrib,←Finset.mul_sum,trSq]
 ring
#print axioms curl_self_adjoint
#print axioms actual_hessian_operator
#print axioms exact_magnetic_energy
end AdS5CFT4.SUSY.PWMM
