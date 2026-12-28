import AdS5CFT4.SUSY.OnShell
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! Rank-one odd cell of the half-BPS analytic-superspace propagator.
The analytic-superspace form g=Ber(X)⁻¹, and the protected superfield
two/three-point ansatz, are independent SCFT inputs (Heslop–Howe
hep-th/0107212). Here the Schur complement, inverse determinant,
nilpotent expansion and coefficient read are actual exterior-algebra
identities with independent odd generators, not commuting placeholders.
This selected odd rank-one cell is suitable for the (1,1) superdescendant;
it is not all of analytic superspace. -/
noncomputable section
namespace AdS5CFT4.Protected.Analytic
open Matrix AdS5CFT4.SUSY
abbrev Odd:=RVector
abbrev G:=Multiplet
abbrev M:=Matrix (Fin 2) (Fin 2) ℂ
abbrev GM:=Matrix (Fin 2) (Fin 2) G
abbrev A:=algebraMap ℂ G
def pair(η ξ:Odd):G:=ExteriorAlgebra.ι ℂ η*ExteriorAlgebra.ι ℂ ξ
lemma anti(η ξ:Odd):ExteriorAlgebra.ι ℂ ξ*ExteriorAlgebra.ι ℂ η= -(ExteriorAlgebra.ι ℂ η*ExteriorAlgebra.ι ℂ ξ):=
 (eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R:=ℂ) ξ η))
lemma pair_square(η ξ:Odd):pair η ξ*pair η ξ=0:=by
 unfold pair
 rw [show (ExteriorAlgebra.ι ℂ η*ExteriorAlgebra.ι ℂ ξ)*(ExteriorAlgebra.ι ℂ η*ExteriorAlgebra.ι ℂ ξ)=
  ExteriorAlgebra.ι ℂ η*((ExteriorAlgebra.ι ℂ ξ*ExteriorAlgebra.ι ℂ η)*ExteriorAlgebra.ι ℂ ξ) by simp only [mul_assoc],
  anti η ξ]
 simp only [neg_mul,mul_neg,←mul_assoc,ExteriorAlgebra.ι_sq_zero,zero_mul,neg_zero]
lemma unit_power(n:ℕ)(c:ℂ)(η ξ:Odd):
 (1+c • pair η ξ)^n=1+((n:ℂ)*c) • pair η ξ:=by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw [pow_succ,ih]
   simp only [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,pair_square,smul_zero,add_zero]
   rw [add_assoc,←add_smul]
   congr 2;push_cast;ring
def evenMap(x:M):GM:=x.map A
def oddMatrix(η:Odd):GM:=Matrix.single 0 0 (ExteriorAlgebra.ι ℂ η)
def schur(x y:M)(η ξ:Odd):GM:=evenMap x-oddMatrix η*evenMap y⁻¹*oddMatrix ξ
def det2(X:GM):G:=X 0 0*X 1 1-X 0 1*X 1 0
theorem schur_entries(x y:M)(η ξ:Odd)(i j:Fin 2):
 schur x y η ξ i j=A (x i j)-
   (if i=0 ∧ j=0 then (y⁻¹ 0 0) • pair η ξ else 0):=by
 fin_cases i<;>fin_cases j<;>simp [schur,evenMap,oddMatrix,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single_apply,pair,Algebra.algebraMap_eq_smul_one,mul_smul_comm,smul_mul_assoc]
theorem determinant(x y:M)(η ξ:Odd):
 det2 (schur x y η ξ)=A x.det-(x 1 1*y⁻¹ 0 0) • pair η ξ:=by
 unfold det2
 norm_num [schur_entries]
 rw [sub_mul,←map_mul,←map_mul,Matrix.det_fin_two,map_sub]
 have e:pair η ξ*A (x 1 1)=(x 1 1) • pair η ξ:=by rw [Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one]
 rw [smul_mul_assoc,e,smul_smul,mul_comm (y⁻¹ 0 0)]
 abel
def rate(x y:M):ℂ:=x 1 1*y⁻¹ 0 0/x.det
def g0(x y:M):ℂ:=y.det/x.det
def normalized(x y:M)(η ξ:Odd):G:=1+rate x y • pair η ξ
def superprop(x y:M)(η ξ:Odd):G:=g0 x y • normalized x y η ξ
/-- Actual inverse of the Schur determinant times det(y) on each
non-singular body patch. Both multiplication orders are checked. -/
private lemma inverse_pair (d c b:ℂ)(h:d≠0)(η ξ:Odd):
 let w:=pair η ξ
 let f:=(d • (1:G)-c • w)
 let g:=(b/d) • (1+(c/d) • w)
 f*g=b • 1 ∧ g*f=b • 1:=by
 dsimp only
 have e:d*(b/d)=b:=by field_simp
 have e':(b/d)*d=b:=by field_simp
 have f:d*((b/d)*(c/d))=c*(b/d):=by field_simp <;>ring
 have f':((b/d)*(c/d))*d=(b/d)*c:=by field_simp <;>ring
 have f₁:d*(b/d)*(c/d)=c*(b/d):=by field_simp <;>ring
 have f₂:(b/d)*d*(c/d)=(b/d)*c:=by field_simp <;>ring
 constructor <;>
   simp only [smul_add,smul_sub,sub_mul,mul_sub,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,mul_one,pair_square,smul_zero,add_zero,sub_zero,e,e',f,f',f₁,f₂]
 <;> try (rw [smul_sub,smul_smul,smul_smul,e'])

 · rw [sub_add_cancel]
 · rw [add_sub_cancel_right]
theorem actual_inverse(x y:M)(h:x.det≠0)(η ξ:Odd):
 det2 (schur x y η ξ)*superprop x y η ξ=A y.det ∧
 superprop x y η ξ*det2 (schur x y η ξ)=A y.det:=by
 rw [determinant]
 unfold superprop normalized rate g0
 simp only [Algebra.algebraMap_eq_smul_one]
 exact inverse_pair x.det (x 1 1*y⁻¹ 0 0) y.det h η ξ
theorem three_normalized(m n:ℕ)(x₁ y₁ x₂ y₂:M)(η ξ:Odd):
 normalized x₁ y₁ η ξ^m*normalized x₂ y₂ η ξ^n=
 1+((m:ℂ)*rate x₁ y₁+(n:ℂ)*rate x₂ y₂) • pair η ξ:=by
 unfold normalized
 rw [unit_power,unit_power]
 simp only [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,pair_square,smul_zero,add_zero]
 rw [add_assoc,←add_smul]
def read(i j:Fin 4)(F:G):G:=SUSY.insert (rCovector j) (SUSY.insert (rCovector i) F)
lemma pair_coeff(i j:Fin 4)(η ξ:Odd):
 read i j (pair η ξ)=(η i*ξ j-ξ i*η j) • (1:G):=by
 unfold read pair SUSY.insert
 rw [CliffordAlgebra.contractLeft_ι_mul,CliffordAlgebra.contractLeft_ι,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,map_sub,map_smul,map_smul]
 rw [CliffordAlgebra.contractLeft_ι,CliffordAlgebra.contractLeft_ι,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
 simp [rCovector,smul_smul,sub_smul]
lemma read_unit(i j:Fin 4)(c:ℂ):
 read i j (1+c • pair (rBasis i) (rBasis j))=(if i=j then 0 else c) • (1:G):=by
 unfold read
 simp only [map_add,map_smul]
 have Z:SUSY.insert (rCovector i) (1:G)=0:=CliffordAlgebra.contractLeft_one _ _
 rw [Z,map_zero,zero_add,←read,pair_coeff]
 by_cases e:i=j
 · subst j;simp [rBasis]
 · simp [rBasis,e,Ne.symm e]
theorem actual_raw_three(m n:ℕ)(x₁ y₁ x₂ y₂:M):
 read 0 1 (normalized x₁ y₁ (rBasis 0) (rBasis 1)^m*
  normalized x₂ y₂ (rBasis 0) (rBasis 1)^n)=
 ((m:ℂ)*rate x₁ y₁+(n:ℂ)*rate x₂ y₂) • (1:G):=by
 rw [three_normalized,read_unit];simp
lemma read_general(i j:Fin 4)(c:ℂ)(η ξ:Odd):
 read i j (1+c • pair η ξ)=(c*(η i*ξ j-ξ i*η j)) • (1:G):=by
 unfold read
 simp only [map_add,map_smul]
 have Z:SUSY.insert (rCovector i) (1:G)=0:=CliffordAlgebra.contractLeft_one _ _
 rw [Z,map_zero,zero_add,←read,pair_coeff,smul_smul]
/-- All four endpoint Grassmann contraction, along this rank-one odd cell,
is exactly zero for the raw/raw two-point pair: both factors occur
only through the same two Grassmann differences. -/
theorem actual_raw_raw_zero(p:ℕ)(x y:M):
 SUSY.insert (rCovector 3) (SUSY.insert (rCovector 2)
   (read 0 1 (normalized x y (rBasis 0-rBasis 2) (rBasis 1-rBasis 3)^p)))=0:=by
 unfold normalized
 rw [unit_power,read_general,map_smul,map_smul]
 have Z:SUSY.insert (rCovector 2) (1:G)=0:=CliffordAlgebra.contractLeft_one _ _
 rw [Z,map_zero,smul_zero]
end AdS5CFT4.Protected.Analytic
#print axioms AdS5CFT4.Protected.Analytic.actual_inverse
#print axioms AdS5CFT4.Protected.Analytic.actual_raw_three
