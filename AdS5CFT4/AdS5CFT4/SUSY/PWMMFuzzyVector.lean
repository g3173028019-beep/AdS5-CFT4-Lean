import AdS5CFT4.SUSY.PWMMFuzzyScalar
/-! Actual 3-vector fluctuations about the flat fuzzy PWMM connection.
The quadratic Hessian is the square of the derived linear magnetic map,
not an independent spin-coupling ansatz. The orbital generators use
the actual finite-colour commutators in the original matrices. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PWMM
open AdS4CFT3.OneLoop.Frame AdS5CFT4.Gauge
open Localization.N1StarFuzzyAlgebra
variable {k:ℕ}
def L(k:ℕ)(i:Fin 3):Mat k→ₗ[ℂ]Mat k:=ad (J k i)
def curl(k:ℕ)(a:XYZ k):XYZ k:=fun i=>
 Complex.I • (L k (cyc₁ i) (a (cyc₂ i))-L k (cyc₂ i) (a (cyc₁ i)))
def linearB(k:ℕ)(a:XYZ k):XYZ k:=a+curl k a
lemma br_add(A B C D:CMat k):
 bracket (A+B) (C+D)=bracket A C+bracket A D+bracket B C+bracket B D:=by
 unfold bracket;noncomm_ring
/-- Exact finite perturbation, including the nonlinear quadratic term
of the original magnetic curvature. -/
theorem actual_magnetic_jet(R:ℝ)(k:ℕ)(a:XYZ k)(t:ℂ)(i:Fin 3):
 magnetic R (vacuum R k+t • a) i=
 (t*α R) • linearB k a i+((-Complex.I)*t^2) • bracket (a (cyc₁ i)) (a (cyc₂ i)):=by
 rw [magnetic_read]
 simp only [Pi.add_apply,Pi.smul_apply,vacuum,br_add,br_smul,true_J_comm,linearB,curl,L,smul_add,smul_sub,smul_smul]
 have E:bracket (a (cyc₁ i)) (J k (cyc₂ i))= -ad (J k (cyc₂ i)) (a (cyc₁ i)):=by
  change bracket _ _= -bracket _ _
  exact bracket_skew_pw _ _
 rw [E,smul_neg]
 have A:∀u v:CMat k,ad u v=bracket u v:=fun _ _=>rfl
 simp only [A]
 change _=_
 have sq:Complex.I*Complex.I=(-1:ℂ):=Complex.I_mul_I
 -- the t^0 terms cancel by the previously established flat commutator
 have h:α R * -α R + -Complex.I * (-α R * -α R*Complex.I)=0:=by
  calc _= -(α R)^2 - Complex.I*Complex.I*(α R)^2:=by ring
       _=0:=by rw [sq];ring
 calc
  _ = (α R * -α R + -Complex.I * (-α R * -α R*Complex.I)) • J k i +
      ((t*α R) • (a i+Complex.I • (bracket (J k (cyc₁ i)) (a (cyc₂ i))-bracket (J k (cyc₂ i)) (a (cyc₁ i))))+
       ((-Complex.I)*t^2) • bracket (a (cyc₁ i)) (a (cyc₂ i))):=by module
  _ = _:=by rw [h,zero_smul,zero_add];module
def magneticHessianForm(R:ℝ)(k:ℕ)(a:XYZ k):ℂ:=
 (α R)^2/2*(∑i:Fin 3,trSq (linearB k a i))
def linearEnergy(R:ℝ)(k:ℕ)(a:XYZ k)(t:ℂ):ℂ:=
 (∑i:Fin 3,trSq ((t*α R) • linearB k a i))/2
theorem actual_hessian_form(R:ℝ)(k:ℕ)(a:XYZ k)(t:ℂ):
 linearEnergy R k a t=t^2*magneticHessianForm R k a:=by
 unfold linearEnergy magneticHessianForm
 simp_rw [trSq_smul,←Finset.mul_sum]
 ring
def linearHessian(k:ℕ)(a:XYZ k):XYZ k:=linearB k (linearB k a)
lemma curl_add(k:ℕ)(a b:XYZ k):curl k (a+b)=curl k a+curl k b:=by
 funext i
 simp [curl,map_add,sub_eq_add_neg,smul_add] <;>module
lemma curl_smul(k:ℕ)(s:ℂ)(a:XYZ k):curl k (s • a)=s • curl k a:=by
 funext i
 simp [curl,map_smul,smul_sub,smul_smul,mul_comm]
lemma linearB_add(k:ℕ)(a b:XYZ k):linearB k (a+b)=linearB k a+linearB k b:=by
 unfold linearB;rw [curl_add];abel
lemma linearB_smul(k:ℕ)(s:ℂ)(a:XYZ k):linearB k (s • a)=s • linearB k a:=by
 unfold linearB;rw [curl_smul,smul_add]
theorem hessian_eigen(k:ℕ)(a:XYZ k)(s:ℂ)(h:curl k a=s • a):
 linearHessian k a=(1+s)^2 • a:=by
 have E:linearB k a=(1+s) • a:=by rw [linearB,h,add_smul,one_smul]
 rw [linearHessian,E,linearB_smul,E,smul_smul,pow_two]
#print axioms actual_magnetic_jet
#print axioms actual_hessian_form
#print axioms hessian_eigen
end AdS5CFT4.SUSY.PWMM
