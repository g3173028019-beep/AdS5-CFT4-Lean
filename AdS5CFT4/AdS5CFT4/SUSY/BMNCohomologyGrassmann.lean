import AdS5CFT4.SUSY.SchurAdS5Gamma
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
/-! Selected interacting letter-based BMN truncation of the 4d
SU(2) 1/16-BPS complex, Choi–Kim–Lee–Lee–Park arXiv:2304.10155
Eq.3.14. Three complex scalar adjoints φ^m, three true odd adjoints
ψ_m, one even field strength f. Use the paper's rescaled Q convention
Qφ=0, Qψ_m=ε_mnp φ^n×φ^p/2, Qf=Σ φ^m×ψ_m.
The graded exterior scalar coefficients are an actual polynomial
coordinate ring over ℂ, not bosonic substitutes for fermions.
This is not exact nonperturbative QFT cohomology. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.BMNCohomology
abbrev I:=Fin 3
abbrev Label:=I×I
abbrev R:=MvPolynomial Label ℂ
abbrev Odd:=Label→R
abbrev E:=ExteriorAlgebra R Odd
def eps(a b c:I):ℤ:=
 if (a=0∧b=1∧c=2)∨(a=1∧b=2∧c=0)∨(a=2∧b=0∧c=1) then 1 else
 if (a=0∧b=2∧c=1)∨(a=2∧b=1∧c=0)∨(a=1∧b=0∧c=2) then -1 else 0
/-- Actual anti-Hermitian su(2) generator normalization. -/
def color(a:I):Bispinor:=(-Complex.I/2) • SchurKK.sig a
theorem actual_su2(a b:I):color a*color b-color b*color a=∑c:I,(eps a b c:ℂ) • color c:=by
 fin_cases a <;>fin_cases b <;>ext i j <;>fin_cases i <;>fin_cases j <;>
 norm_num [color,eps,SchurKK.sig,pauli,Matrix.mul_apply,Fin.sum_univ_two,
  Fin.sum_univ_three,Matrix.smul_apply,Matrix.sub_apply,Matrix.add_apply,Complex.I_mul_I] <;>
 ring_nf <;>rw [show Complex.I^3= -Complex.I by rw [pow_succ,Complex.I_sq,neg_one_mul]] <;>ring
def phi(m c:I):R:=MvPolynomial.X (m,c)
def basis(j:Label):Odd:=Pi.single j 1
def psi(m c:I):E:=ExteriorAlgebra.ι R (basis (m,c))
def cross(a b:I→R)(c:I):R:=∑j:I,∑k:I,(eps c j k:R)*a j*b k
def qval(m c:I):R:=cross (phi (m+1)) (phi (m+2)) c
theorem physical_qpsi(m c:I):
 qval m c=(1/2:ℂ) • (∑n:I,∑p:I,(eps m n p:R)*cross (phi n) (phi p) c):=by
 have H:(2:ℂ) • qval m c=∑n:I,∑p:I,(eps m n p:R)*cross (phi n) (phi p) c:=by
  rw [two_smul]
  fin_cases m <;>fin_cases c <;>
   norm_num [qval,cross,eps,Fin.sum_univ_three] <;>ring
 rw [←H,smul_smul]
 norm_num
def qcov:Module.Dual R Odd where
 toFun v:=∑j:Label,qval j.1 j.2*v j
 map_add' u v:=by simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
 map_smul' a v:=by
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [RingHom.id_apply]
  ring
def fvec(c:I):Odd:=fun j=>∑a:I,(eps c a j.2:R)*phi j.1 a
def Koszul:E→ₗ[R]E:=CliffordAlgebra.contractLeft qcov
def wedge(c:I):E→ₗ[R]E where
 toFun e:=ExteriorAlgebra.ι R (fvec c)*e
 map_add' a b:=mul_add _ _ _
 map_smul' r e:=mul_smul_comm _ _ _
lemma qcov_basis(m c:I):qcov (basis (m,c))=qval m c:=by
 simp [qcov,basis,Pi.single_apply,mul_ite]
theorem Koszul_psi(m c:I):Koszul (psi m c)=algebraMap R E (qval m c):=by
 rw [Koszul,psi,CliffordAlgebra.contractLeft_ι,qcov_basis]
theorem Koszul_coeff(p:R):Koszul (algebraMap R E p)=0:=CliffordAlgebra.contractLeft_algebraMap _ _ _
theorem Koszul_square(e:E):Koszul (Koszul e)=0:=CliffordAlgebra.contractLeft_contractLeft _ _
theorem Koszul_odd_product(m c:I)(e:E):
 Koszul (psi m c*e)=qval m c • e-psi m c*Koszul e:=by
 rw [Koszul,psi,CliffordAlgebra.contractLeft_ι_mul,qcov_basis]
lemma wedge_wedge(c d:I)(e:E):wedge c (wedge d e)+wedge d (wedge c e)=0:=by
 change ExteriorAlgebra.ι R (fvec c)*(ExteriorAlgebra.ι R (fvec d)*e)+
   ExteriorAlgebra.ι R (fvec d)*(ExteriorAlgebra.ι R (fvec c)*e)=0
 rw [←mul_assoc,←mul_assoc,←add_mul,ExteriorAlgebra.ι_add_mul_swap,zero_mul]
lemma wedge_anti(c d:I)(e:E):wedge c (wedge d e)= -wedge d (wedge c e):=
 eq_neg_of_add_eq_zero_left (wedge_wedge c d e)
lemma wedge_square(c:I)(e:E):wedge c (wedge c e)=0:=by
 change ExteriorAlgebra.ι R (fvec c)*(ExteriorAlgebra.ι R (fvec c)*e)=0
 rw [←mul_assoc,ExteriorAlgebra.ι_sq_zero,zero_mul]
/-- The bosonic Jacobi contraction of the actual letter values. -/
theorem genuine_jacobi(c:I):qcov (fvec c)=0:=by
 fin_cases c <;>
 norm_num [qcov,fvec,qval,cross,eps,Fintype.sum_prod_type,Fin.sum_univ_three] <;>ring
theorem mixed_anticomm(c:I)(e:E):Koszul (wedge c e)= -wedge c (Koszul e):=by
 change CliffordAlgebra.contractLeft qcov (ExteriorAlgebra.ι R (fvec c)*e)=_
 rw [CliffordAlgebra.contractLeft_ι_mul,genuine_jacobi,zero_smul,zero_sub]
 rfl
/-- Actual ψ-linear Q f coefficient with adjoint-color cross product. -/
theorem physical_qf(c:I):wedge c 1=∑m:I,∑a:I,∑b:I,
 ((eps c a b:R)*phi m a) • psi m b:=by
 change ExteriorAlgebra.ι R (fvec c)*1=_
 rw [mul_one]
 -- expand the genuine vector in the nine coordinate generators
 simp_rw [psi,←map_smul,←map_sum]
 congr 1
 funext j
 rcases j with ⟨n,d⟩
 simp [fvec,basis,Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,
  ite_mul,mul_ite,Fintype.sum_prod_type,Prod.mk.injEq]
 fin_cases n <;>fin_cases d <;>norm_num [Fin.sum_univ_three]
#print axioms actual_su2
#print axioms physical_qpsi
#print axioms Koszul_square
#print axioms genuine_jacobi
#print axioms mixed_anticomm
#print axioms physical_qf
end AdS5CFT4.SUSY.BMNCohomology
