import AdS5CFT4.Moduli.CoulombRegulatedOperators
/-! Literal square of the Euclideanized ten-generator Clifford operator.
This algebra is valid for arbitrary matrices representing derivative
operators. A finite mode projection of the resulting second-order
operators is separate; projection need not commute with squaring. -/
noncomputable section
open Matrix BigOperators AdS5CFT4.SUSY.IIBSpin
open scoped Kronecker
namespace AdS5CFT4.Moduli.RegulatedW
variable {κ:Type*}[Fintype κ][DecidableEq κ]
def dirac(D:I10→Mode κ):Matrix (S32×κ) (S32×κ) ℂ:=∑i,euGamma i ⊗ₖ D i
def diracPair(D:I10→Mode κ):Matrix (S32×κ) (S32×κ) ℂ:=spinKernel fullPair (fun i j=>D i*D j)
def diracReverse(D:I10→Mode κ):Matrix (S32×κ) (S32×κ) ℂ:=spinKernel (fun i j=>fullPair j i) (fun i j=>D i*D j)
def curvOf(D:I10→Mode κ):Curv κ:=fun i j=>D i*D j-D j*D i
lemma dirac_mul(D:I10→Mode κ):dirac D*dirac D=diracPair D:=by
 unfold dirac diracPair spinKernel fullPair
 simp only [Matrix.sum_mul,Matrix.mul_sum,←Matrix.mul_kronecker_mul]
 rw [Finset.sum_comm]
lemma gamma_pair_sum(i j:I10):fullPair i j+fullPair j i=if i=j then (2:ℂ) • (1:M32) else 0:=by
 by_cases h:i=j
 · subst j;simp [fullPair,eu_sq,two_smul]
 · rw [if_neg h]
   change euGamma i*euGamma j+euGamma j*euGamma i=0
   rw [eu_anti h,neg_add_cancel]
lemma kron_additive_sum(A:M32)(D:I10→Mode κ):
 (∑i,A ⊗ₖ D i)=A ⊗ₖ (∑i,D i):=by
 apply Matrix.ext;intro p q
 simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.mul_sum]
lemma kron_subtract(A:M32)(B C:Mode κ):
 A ⊗ₖ (B-C)=A ⊗ₖ B-A ⊗ₖ C:=by
 apply Matrix.ext;intro p q
 simp only [Matrix.kroneckerMap_apply,Matrix.sub_apply,mul_sub]
lemma kron_negative(A:M32)(B:Mode κ):
 A ⊗ₖ (-B)= -(A ⊗ₖ B):=by
 apply Matrix.ext;intro p q
 simp only [Matrix.kroneckerMap_apply,Matrix.neg_apply,mul_neg]
lemma both_dirac_orders(D:I10→Mode κ):
 diracPair D+diracReverse D=(2:ℂ) • ((1:M32) ⊗ₖ (∑i,D i*D i)):=by
 unfold diracPair diracReverse spinKernel
 simp only [←Finset.sum_add_distrib,←Matrix.add_kronecker,gamma_pair_sum]
 have E(i j:I10):((if i=j then (2:ℂ) • (1:M32) else 0) ⊗ₖ (D i*D j))=
   if j=i then (2:ℂ) • ((1:M32) ⊗ₖ (D i*D i)) else 0:=by
  by_cases h:i=j
  · subst j;rw [if_pos rfl,if_pos rfl,Matrix.smul_kronecker]
  · simp [h,Ne.symm h]
 simp only [E,Finset.sum_ite_eq',Finset.mem_univ,if_true,←Finset.smul_sum,kron_additive_sum]
lemma actual_spin_curv(D:I10→Mode κ):
 spinKernel fullPair (curvOf D)=diracPair D-diracReverse D:=by
 unfold spinKernel curvOf diracPair diracReverse
 simp only [kron_subtract,Finset.sum_sub_distrib]
 have E:(∑i,∑j,fullPair i j ⊗ₖ (D j*D i))=∑i,∑j,fullPair j i ⊗ₖ (D i*D j):=Finset.sum_comm
 rw [E]
 rfl
theorem actual_dirac_squared(D:I10→Mode κ):
 -(dirac D*dirac D)=((1:M32) ⊗ₖ (-(∑i,D i*D i)))-
   (1/2:ℂ) • spinKernel fullPair (curvOf D):=by
 rw [dirac_mul,kron_negative,actual_spin_curv]
 have H:=both_dirac_orders D
 have E:diracReverse D=(2:ℂ) • ((1:M32) ⊗ₖ (∑i,D i*D i))-diracPair D:=by rw [←H];abel
 rw [E]
 module
#print axioms actual_dirac_squared
end AdS5CFT4.Moduli.RegulatedW
