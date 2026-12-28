import AdS5CFT4.Localization.CommutingGasScaling
import Mathlib.Analysis.InnerProductSpace.Calculus
/-! # Exact Gaussian eigenstate of the supplied weighted Hamiltonian
For the effective six-commuting-matrix quantum mechanics,
calculate the literal coordinate derivatives in the weighted
Schrödinger operator H=−(2J)⁻¹Σ∂ᵢ(J∂ᵢ)+S/2.
Homogeneity of the actual orbit measure implies its Euler
derivative. Thus the chosen Gaussian is an exact eigenstate
on the collision-free chart, with the same radial shape p.
We do not claim a self-adjoint full Hamiltonian domain or proof
that this truncation is the exact interacting SYM ground state.
-/
open Real Finset MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace AdS5CFT4.Localization.CommutingGasHamiltonian
open CommutingOrbitGram CommutingGasMeasure CommutingGasScaling

abbrev Idx(n:ℕ):=Fin n×Fin 6
def axis{n:ℕ}(i:Idx n):V n:=EuclideanSpace.single i 1
def move{n:ℕ}(x:V n)(i:Idx n)(t:ℝ):V n:=x+t•axis i
def coordDeriv{n:ℕ}(f:V n→ℝ)(x:V n)(i:Idx n):ℝ:=deriv (fun t ↦f (move x i t)) 0
def psi{n:ℕ}(x:V n):ℝ:=exp (-(S x)/2)

theorem move0{n:ℕ}(x:V n)(i:Idx n):move x i 0=x:=by simp [move]
theorem move_coord{n:ℕ}(x:V n)(i:Idx n)(t:ℝ):move x i t i=x i+t:=by
  simp [move,axis,PiLp.add_apply,PiLp.smul_apply,EuclideanSpace.single,PiLp.single_apply]
theorem moveS{n:ℕ}(x:V n)(i:Idx n)(t:ℝ):S (move x i t)=S x+2*t*x i+t^2:=by
  unfold S move axis
  rw [norm_add_sq_real,inner_smul_right,norm_smul,EuclideanSpace.inner_single_right]
  simp [EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs,sq_abs] <;>ring
theorem psi_jet{n:ℕ}(x:V n)(i:Idx n):HasDerivAt (fun t ↦psi (move x i t)) (-x i*psi x) 0:=by
  have H:(fun t:ℝ ↦psi (move x i t))=(fun t ↦exp (-(S x+2*t*x i+t^2)/2)):=by
    funext t;unfold psi;rw [moveS]
  rw [H]
  have D:=((((hasDerivAt_id (0:ℝ)).const_mul (2*x i)).const_add (S x)).add (hasDerivAt_pow 2 0)).neg.div_const 2
  convert D.exp using 1
  · funext t;simp only [id_eq,Pi.neg_apply,Pi.add_apply];congr 1 <;>ring
  · unfold psi;simp;ring
theorem actual_partial{n:ℕ}(x:V n)(i:Idx n):coordDeriv psi x i= -x i*psi x:=(psi_jet x i).deriv

theorem jac_diff{n:ℕ}:Differentiable ℝ (jacobian (n:=n)):=by
  unfold jacobian
  have S(p:Pair n):Differentiable ℝ (fun x:V n ↦∑j:Fin 6,(x (hi p,j)-x (lo p,j))^2):=by
    have H(i:Idx n):Differentiable ℝ (fun x:V n ↦x i):=(EuclideanSpace.proj i : V n→L[ℝ]ℝ).differentiable
    have D(j:Fin 6):Differentiable ℝ (fun x:V n ↦(x (hi p,j)-x (lo p,j))^2):=
      ((H (hi p,j)).sub (H (lo p,j))).pow 2
    have E(s:Finset (Fin 6)):Differentiable ℝ (fun x:V n ↦∑j∈s,(x (hi p,j)-x (lo p,j))^2):=by
      induction s using Finset.induction_on with
      | empty=>simp
      | insert j s h IH=>simp_rw [sum_insert h];exact (D j).add IH
    exact E univ
  have P(s:Finset (Pair n)):Differentiable ℝ (fun x:V n ↦∏p∈s,∑j:Fin 6,(x (hi p,j)-x (lo p,j))^2):=by
    induction s using Finset.induction_on with
    | empty=>simp
    | insert p s h IH=>simp_rw [prod_insert h];exact (S p).mul IH
  exact P univ
theorem move_jet{n:ℕ}(x:V n)(i:Idx n):HasDerivAt (move x i) (axis i) 0:=by
  unfold move
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const (axis i)).const_add x
theorem jac_jet{n:ℕ}(x:V n)(i:Idx n):
    HasDerivAt (fun t ↦jacobian (move x i t)) (fderiv ℝ jacobian x (axis i)) 0:=by
  have D:HasFDerivAt jacobian (fderiv ℝ jacobian x) (move x i 0):=by
    rw [move0];exact (jac_diff x).hasFDerivAt
  exact D.comp_hasDerivAt 0 (move_jet x i)
theorem actual_jac_partial{n:ℕ}(x:V n)(i:Idx n):coordDeriv jacobian x i=fderiv ℝ jacobian x (axis i):=(jac_jet x i).deriv
theorem axes_sum{n:ℕ}(x:V n):(∑i:Idx n,x i•axis i)=x:=by
  simpa [axis,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using ((EuclideanSpace.basisFun (Idx n) ℝ).toBasis.sum_repr x)
theorem euler{n:ℕ}(x:V n):(∑i:Idx n,x i*coordDeriv jacobian x i)=2*(count n:ℝ)*jacobian x:=by
  have D:HasDerivAt (fun t:ℝ ↦t•x) x 1:=by simpa using (hasDerivAt_id (1:ℝ)).smul_const x
  have J:HasFDerivAt jacobian (fderiv ℝ jacobian x) ((1:ℝ)•x):=by rw [one_smul];exact (jac_diff x).hasFDerivAt
  have H:=J.comp_hasDerivAt 1 D
  have E:(fun t:ℝ ↦jacobian (t•x))=(fun t:ℝ ↦t^(2*count n)*jacobian x):=funext (fun t ↦jac_scale t x)
  simp only [Function.comp_def] at H
  rw [E] at H
  have P:=((hasDerivAt_pow (2*count n) (1:ℝ)).mul_const (jacobian x))
  have U:=H.unique P
  simp only [one_pow,mul_one,Nat.cast_mul,Nat.cast_ofNat] at U
  simp_rw [actual_jac_partial]
  have W:(∑i:Idx n,x i*fderiv ℝ jacobian x (axis i))=fderiv ℝ jacobian x (∑i:Idx n,x i•axis i):=by
    rw [map_sum];apply sum_congr rfl;intro i _
    rw [map_smul,smul_eq_mul]
  rw [W,axes_sum,U]

def divergence{n:ℕ}(f:V n→ℝ)(x:V n)(i:Idx n):ℝ:=
  deriv (fun t ↦jacobian (move x i t)*coordDeriv f (move x i t) i) 0
def hamiltonian{n:ℕ}(f:V n→ℝ)(x:V n):ℝ:=
  -(∑i:Idx n,divergence f x i)/(2*jacobian x)+S x/2*f x

theorem weighted_jet{n:ℕ}(x:V n)(i:Idx n):
    divergence psi x i=coordDeriv jacobian x i*(-x i*psi x)+jacobian x*((x i)^2-1)*psi x:=by
  have H:HasDerivAt (fun t ↦move x i t i) 1 0:=by
    simp_rw [move_coord]
    simpa using (hasDerivAt_id (0:ℝ)).const_add (x i)
  have P:HasDerivAt (fun t ↦coordDeriv psi (move x i t) i) (((x i)^2-1)*psi x) 0:=by
    simp_rw [actual_partial]
    have D:=H.neg.mul (psi_jet x i)
    apply D.congr_deriv
    simp only [Pi.neg_apply,move0];ring
  have D:HasDerivAt (fun t ↦jacobian (move x i t)) (coordDeriv jacobian x i) 0:=by
    rw [actual_jac_partial];exact jac_jet x i
  have H2:HasDerivAt (fun t ↦jacobian (move x i t)*coordDeriv psi (move x i t) i)
    (coordDeriv jacobian x i*coordDeriv psi (move x i 0) i+jacobian (move x i 0)*((x i)^2-1)*psi x) 0:=by
    convert D.mul P using 1 <;>ring
  unfold divergence
  rw [H2.deriv,move0,actual_partial]
theorem exact_eigenstate{n:ℕ}(x:V n)(J:jacobian x≠0):
    hamiltonian psi x=shape n*psi x:=by
  unfold hamiltonian
  simp_rw [weighted_jet]
  have E:(∑i:Idx n,(coordDeriv jacobian x i*(-x i*psi x)+jacobian x*((x i)^2-1)*psi x))=
      -psi x*(2*(count n:ℝ)*jacobian x)+jacobian x*psi x*(S x-6*n):=by
    rw [sum_add_distrib]
    have H(i:Idx n):coordDeriv jacobian x i*(-x i*psi x)= -psi x*(x i*coordDeriv jacobian x i):=by ring
    have K(i:Idx n):jacobian x*((x i)^2-1)*psi x=jacobian x*psi x*((x i)^2-1):=by ring
    simp_rw [H,K,←mul_sum,euler,sum_sub_distrib,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
    have F:(∑i:Idx n,(x i)^2)=S x:=by unfold S;rw [EuclideanSpace.norm_sq_eq];simp [Real.norm_eq_abs,sq_abs]
    rw [F];push_cast;ring
  rw [E]
  unfold shape;push_cast
  field_simp [J] <;>ring

#print axioms euler
#print axioms exact_eigenstate
end AdS5CFT4.Localization.CommutingGasHamiltonian
