import AdS5CFT4.SUSY.DefectSO5TensorProjectors
import AdS5CFT4.SUSY.DefectLineFree
import AdS5CFT4.SUSY.DefectLineLongSign
/-! Read the displacement four-point harmonics from actual SO(5)
projectors and complex bilinear contractions, with literal cross-ratios.
The sign of B[2,0] here arises from that source's harmonic convention. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.DefectLine.SO5Tensor
abbrev Y:=Fin 5→ℂ
def outer(a b:Y):V:=fun i j=>a i*b j
def dot(a b:Y):ℂ:=∑i,a i*b i
def pair (X Z:V):ℂ:=∑i,∑j,X i j*Z i j
lemma pair_add(X Z W:V):pair (X+Z) W=pair X W+pair Z W:=by
 simp only [pair,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
lemma pair_sub(X Z W:V):pair (X-Z) W=pair X W-pair Z W:=by
 simp only [pair,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]
lemma pair_smul(c:ℂ) (X Z:V):pair (c • X) Z=c*pair X Z:=by
 simp only [pair,Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
lemma outer_transpose(a b:Y):(outer a b)ᵀ=outer b a:=by
 ext i j
 simp [outer,mul_comm]
lemma trace_outer(a b:Y):(outer a b).trace=dot a b:=rfl
lemma pair_one(a b:Y):pair (1:V) (outer a b)=dot a b:=by
 unfold pair dot outer
 simp [Matrix.one_apply,ite_mul]
lemma pair_outer(a b c d:Y):pair (outer a b) (outer c d)=dot a c*dot b d:=by
 unfold pair outer dot
 simp only [Finset.sum_mul,Finset.mul_sum]
 conv_rhs => rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro i hi
 apply Finset.sum_congr rfl
 intro j hj
 ring

def P0(a b c d:Y):ℂ:=pair (sing (outer a b)) (outer c d)
def P20(a b c d:Y):ℂ:=pair (anti (outer a b)) (outer c d)
def P02(a b c d:Y):ℂ:=pair (sym (outer a b)) (outer c d)
theorem true_P0(a b c d:Y):P0 a b c d=dot a b*dot c d/5:=by
 rw [P0,sing,pair_smul,trace_outer,pair_one];ring
theorem true_P20(a b c d:Y):P20 a b c d=(dot a c*dot b d-dot a d*dot b c)/2:=by
 rw [P20,anti,pair_smul,pair_sub,outer_transpose,pair_outer,pair_outer];ring
theorem true_P02(a b c d:Y):P02 a b c d=(dot a c*dot b d+dot a d*dot b c)/2-dot a b*dot c d/5:=by
 rw [P02,sym,pair_sub,pair_smul,pair_add,outer_transpose,pair_outer,pair_outer]
 change _-P0 a b c d=_
 rw [true_P0];ring
theorem contraction_decomposition(a b c d:Y):
 P0 a b c d+P20 a b c d+P02 a b c d=dot a c*dot b d:=by
 rw [true_P0,true_P20,true_P02];ring
lemma pol_dot(B:Pol) (i j:Fin 4):dot (B i) (B j)=yy B i j:=rfl
/-- Eq.A.3 of 1806.01862, with its actual SO(5) tensor projectors.
In particular its antisymmetric harmonic has the conventional -2 factor. -/
theorem harmonic_P0(B:Pol) (h01:yy B 0 1≠0) (h23:yy B 2 3≠0):
 5*P0 (B 0) (B 1) (B 2) (B 3)/(yy B 0 1*yy B 2 3)=1:=by
 rw [true_P0]
 simp only [pol_dot]
 field_simp [h01,h23]
 <;>ring
theorem harmonics(B:Pol) (z w:ℂ)
 (hz:z≠0) (hw:w≠0)
 (h01:yy B 0 1≠0) (h23:yy B 2 3≠0)
 (h02:yy B 0 2≠0) (h13:yy B 1 3≠0)
 (hu:polX B=z*w) (hv:polY B=(1-z)*(1-w)):
 (-2)*P20 (B 0) (B 1) (B 2) (B 3)/(yy B 0 1*yy B 2 3)=SignAudit.B20 z⁻¹ w⁻¹ ∧
 P02 (B 0) (B 1) (B 2) (B 3)/(yy B 0 1*yy B 2 3)=SignAudit.B02 z⁻¹ w⁻¹:=by
 have U:yy B 0 1*yy B 2 3=z*w*(yy B 0 2*yy B 1 3):=by
  unfold polX at hu
  exact (div_eq_iff (mul_ne_zero h02 h13)).mp hu
 have W:yy B 0 3*yy B 1 2=(1-z)*(1-w)*(yy B 0 2*yy B 1 3):=by
  unfold polY at hv
  exact (div_eq_iff (mul_ne_zero h02 h13)).mp hv
 rw [true_P20,true_P02]
 simp only [pol_dot]
 rw [U,W]
 unfold SignAudit.B20 SignAudit.B02
 constructor <;> field_simp [hz,hw,h02,h13] <;> ring
#print axioms true_P0
#print axioms true_P20
#print axioms true_P02
#print axioms harmonics
end AdS5CFT4.SUSY.DefectLine.SO5Tensor
