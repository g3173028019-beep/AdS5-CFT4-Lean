import Mathlib
import Mathlib.Analysis.Normed.Ring.InfiniteProd
/-! # Genuine Jacobi theta₀ q-products for the decorated 4d index
Use the actual convergent q-Pochhammer products of 2306.05463 G.3.
The elementary shift follows by separating the zeroth factor, including
at zeros; the Cardy limit is a product dominated-convergence theorem,
not an assertion that a formally written infinite product tends to 1.
The independent Jacobi S transformation is handled separately.
-/
open Complex Filter Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectIndexTheta
def poch(q z:ℂ):ℂ:=∏' n:ℕ,(1-z*q^n)
def theta(q z:ℂ):ℂ:=poch q z*poch q (q/z)
theorem summable_norm {q:ℂ}(Q:‖q‖ < 1)(z:ℂ):Summable (fun n:ℕ ↦‖z*q^n‖):=by
  simp_rw [norm_mul,norm_pow]
  exact (summable_geometric_of_lt_one (norm_nonneg q) Q).mul_left ‖z‖
theorem multipliable {q:ℂ}(Q:‖q‖ < 1)(z:ℂ):Multipliable (fun n:ℕ ↦1-z*q^n):=
  multipliable_one_sub_of_summable (summable_norm Q z)
theorem product {q:ℂ}(Q:‖q‖ < 1)(z:ℂ):
    theta q z=∏' n:ℕ,(1-z*q^n)*(1-(q/z)*q^n):=by
  unfold theta poch
  exact ((multipliable Q z).tprod_mul (multipliable Q (q/z))).symm
theorem split {q:ℂ}(Q:‖q‖ < 1)(z:ℂ):poch q z=(1-z)*poch q (z*q):=by
  have T:(fun n:ℕ ↦1-z*q^(n+1))=(fun n:ℕ ↦1-(z*q)*q^n):=by
    funext n;rw [pow_succ',←mul_assoc]
  have M:Multipliable (fun n:ℕ ↦1-z*q^(n+1)):=by rw [T];exact multipliable Q (z*q)
  have E:=tprod_eq_zero_mul' (f:=fun n:ℕ ↦1-z*q^n) M
  unfold poch
  calc (∏' n:ℕ,(1-z*q^n))=(1-z*q^0)*(∏' n:ℕ,(1-z*q^(n+1))):=E
       _=(1-z)*(∏' n:ℕ,(1-(z*q)*q^n)):=by rw [T,pow_zero,mul_one]
theorem theta_reflect {q z:ℂ}(Q:q≠0)(Z:z≠0):theta q (q/z)=theta q z:=by
  unfold theta
  rw [show q/(q/z)=z by field_simp [Q,Z]]
  ring
theorem quasi {q z:ℂ}(Q:‖q‖ < 1)(q0:q≠0)(Z:z≠0):
    theta q z= -z*theta q (q*z):=by
  have E:q/(q*z)=1/z:=by field_simp [q0,Z]
  unfold theta
  rw [E,split Q z,split Q (1/z)]
  have F:(1/z)*q=q/z:=by ring
  rw [F,mul_comm z q]
  field_simp [Z] <;>ring
def exp2(z:ℂ):ℂ:=Complex.exp (2*(Real.pi:ℂ)*Complex.I*z)
def physical(σ u:ℂ):ℂ:=theta (exp2 σ) (exp2 u)
theorem exp2_ne(z:ℂ):exp2 z≠0:=Complex.exp_ne_zero _
theorem exp2_add(x y:ℂ):exp2 (x+y)=exp2 x*exp2 y:=by
  unfold exp2
  rw [mul_add,Complex.exp_add]
theorem exp2_neg(x:ℂ):exp2 (-x)=(exp2 x)⁻¹:=by unfold exp2;rw [mul_neg,Complex.exp_neg]
theorem exp2_sub(x y:ℂ):exp2 (x-y)=exp2 x/exp2 y:=by rw [sub_eq_add_neg,exp2_add,exp2_neg,div_eq_mul_inv]
theorem exp2_norm(x:ℂ):‖exp2 x‖=Real.exp (-2*Real.pi*x.im):=by
  rw [exp2,Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im] <;>ring
theorem period_one(σ u:ℂ):physical σ (u+1)=physical σ u:=by
  unfold physical
  rw [exp2_add,show exp2 1=1 by unfold exp2;rw [mul_one];exact Complex.exp_two_pi_mul_I,mul_one]
theorem period_tau {σ:ℂ}(P:0 < σ.im)(u:ℂ):
    physical σ u= -exp2 u*physical σ (u+σ):=by
  unfold physical
  rw [exp2_add,mul_comm (exp2 u) (exp2 σ)]
  apply quasi _ (exp2_ne σ) (exp2_ne u)
  rw [exp2_norm,Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos,mul_pos Real.pi_pos P]
#print axioms product
#print axioms quasi
#print axioms period_tau
end AdS5CFT4.Localization.DefectIndexTheta
