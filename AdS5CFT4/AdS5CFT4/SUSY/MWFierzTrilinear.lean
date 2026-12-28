import AdS5CFT4.SUSY.MWFierzIdentity
import AdS5CFT4.SUSY.ClassicalSYMBilinear

/-! The key trilinear matrix version of the verified MW identity.
Extend from the exact chiral basis coefficients by honest complex
linearity, avoiding four nested 16-component expansions. This is
the Fierz rearrangement needed in the classical gauge-fermion
supercharge anticommutator. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWFierz
open IIBSpin ClassicalSYM
abbrev CV:=S16→ℂ
def readMat(i:I10):M16:=fun a b=>read i a b
def cbil(i:I10)(u v:CV):ℂ:=u ⬝ᵥ (readMat i*ᵥ v)
lemma cbil_symm(i:I10)(u v:CV):cbil i u v=cbil i v u:=by
 have H:(readMat i)ᵀ=readMat i:=by
  ext a b
  have E:=congrArg (fun M:M32=>M (.inl a) (.inl b)) (single_symm i)
  exact E
 unfold cbil
 have E:=Matrix.dotProduct_transpose_mulVec (readMat i) u v
 rwa [H] at E
lemma cbil_add(i:I10)(u v w:CV):cbil i (u+v) w=cbil i u w+cbil i v w:=by simp [cbil,add_dotProduct]
lemma cbil_smul(i:I10)(c:ℂ)(u v:CV):cbil i (c • u) v=c*cbil i u v:=by simp [cbil,smul_dotProduct,smul_eq_mul]

def tri(u v w:CV):CV:=∑i:I10,sig10 i •
 (cbil i v w • (readMat i*ᵥ u)+cbil i u w • (readMat i*ᵥ v)+cbil i u v • (readMat i*ᵥ w))
lemma tri_swap12(u v w:CV):tri u v w=tri v u w:=by
 unfold tri
 apply Finset.sum_congr rfl;intro i _
 rw [cbil_symm i v u]
 apply congrArg (fun x:CV=>sig10 i • x)
 exact congrArg (fun x:CV=>x+cbil i u v • (readMat i*ᵥ w)) (add_comm _ _)
lemma tri_swap23(u v w:CV):tri u v w=tri u w v:=by
 unfold tri
 apply Finset.sum_congr rfl;intro i _
 rw [cbil_symm i w v]
 apply congrArg (fun x:CV=>sig10 i • x)
 exact add_right_comm _ _ _
def triMap(v w:CV):CV→ₗ[ℂ]CV where
 toFun u:=tri u v w
 map_add':=by
  intro a b
  unfold tri
  simp only [Matrix.mulVec_add,cbil_add,smul_add,add_smul,Finset.sum_add_distrib]
  abel
 map_smul':=by
  intro c a
  unfold tri
  simp only [Matrix.mulVec_smul,cbil_smul,smul_smul,Finset.smul_sum,smul_add,RingHom.id_apply]
  simp only [mul_comm,mul_left_comm,mul_assoc]
def unit(a:S16):CV:=Pi.single a 1
lemma unit_sum(u:CV):∑a:S16,u a • unit a=u:=by
 funext b
 rw [Finset.sum_apply]
 simp [unit,Pi.single_apply,ite_smul]
lemma action_unit(i:I10)(b:S16):readMat i*ᵥ unit b=fun a=>read i a b:=by
 funext a
 simp [readMat,Matrix.mulVec,dotProduct,unit,Pi.single_apply,mul_ite]
lemma bil_unit(i:I10)(b c:S16):cbil i (unit b) (unit c)=read i b c:=by
 rw [cbil,action_unit]
 simp [dotProduct,unit,Pi.single_apply,ite_mul]
theorem tri_unit(b c d:S16):tri (unit b) (unit c) (unit d)=0:=by
 funext a
 unfold tri
 simp only [Finset.sum_apply,Pi.smul_apply,Pi.add_apply,bil_unit,action_unit,smul_eq_mul,Pi.zero_apply]
 calc
  _=∑i:I10,sig10 i*(read i a b*read i c d+read i a c*read i b d+read i a d*read i b c):=by
   apply Finset.sum_congr rfl;intro i hi;ring
  _=0:=actual_component_Fierz a b c d
lemma tri_unit2(u:CV)(c d:S16):tri u (unit c) (unit d)=0:=by
 change triMap (unit c) (unit d) u=0
 rw [←unit_sum u,map_sum]
 simp only [map_smul,show ∀b:S16,triMap (unit c) (unit d) (unit b)=0 from fun b=>tri_unit b c d,smul_zero,Finset.sum_const_zero]
lemma tri_unit1(u v:CV)(d:S16):tri u v (unit d)=0:=by
 rw [tri_swap12]
 change triMap u (unit d) v=0
 rw [←unit_sum v,map_sum]
 simp only [map_smul,show ∀b:S16,triMap u (unit d) (unit b)=0 from fun b=>by change tri (unit b) u (unit d)=0;rw [tri_swap12,tri_unit2],smul_zero,Finset.sum_const_zero]
theorem actual_chiral_trilinear(u v w:CV):tri u v w=0:=by
 rw [tri_swap23,tri_swap12]
 change triMap u v w=0
 rw [←unit_sum w,map_sum]
 simp only [map_smul,show ∀b:S16,triMap u v (unit b)=0 from fun b=>by change tri (unit b) u v=0;rw [tri_swap12,tri_swap23,tri_unit1],smul_zero,Finset.sum_const_zero]

#print axioms tri_unit
#print axioms actual_chiral_trilinear
end AdS5CFT4.SUSY.MWFierz
