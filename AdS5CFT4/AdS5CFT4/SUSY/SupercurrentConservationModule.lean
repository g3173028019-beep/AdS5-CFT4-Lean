import AdS5CFT4.SUSY.SupercurrentConservationBianchi
/-! Bianchi contraction with genuinely module-valued curvature
traces, including exterior-algebra matrix traces. The scalar
Clifford entries are read by an arbitrary complex linear map;
no commutativity of the physical coefficient algebra is needed. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
open IIBSpin MWBianchi
variable {W:Type*}[AddCommGroup W][Module ℂ W]
def modRead(L:M32→ₗ[ℂ] ℂ)(T:Jet W):W:=
 ∑i:I10,∑j:I10,∑k:I10,L (g10 i*g10 j*g10 k) • T i j k
def modDiv(L:M32→ₗ[ℂ] ℂ)(T:Jet W):W:=
 ∑i:I10,∑k:I10,(sig10 i*L (g10 k)) • T i i k
lemma modMetricDiag(L:M32→ₗ[ℂ] ℂ)(T:Jet W)(diag:∀i j,T i j j=0):
 (∑i:I10,∑j:I10,∑k:I10,(metric j k*L (g10 i)) • T i j k)=0:=by
 unfold metric
 simp only [ite_mul,zero_mul,ite_smul,zero_smul]
 simp [diag]
lemma modMetricDiv(L:M32→ₗ[ℂ] ℂ)(T:Jet W):
 (∑i:I10,∑j:I10,∑k:I10,(metric i j*L (g10 k)) • T i j k)=modDiv L T:=by
 unfold metric modDiv
 simp only [ite_mul,zero_mul,ite_smul,zero_smul]
 apply Finset.sum_congr rfl;intro i _
 rw [Finset.sum_comm]
 simp
lemma modMetricSwap(L:M32→ₗ[ℂ] ℂ)(T:Jet W)(sk:∀i j k,T i k j= -T i j k):
 (∑i:I10,∑j:I10,∑k:I10,(metric i k*L (g10 j)) • T i j k)= -modDiv L T:=by
 rw [←modMetricDiv L T,←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl;intro i _
 rw [Finset.sum_comm,←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl;intro j _
 rw [←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl;intro k _
 rw [sk,smul_neg]

lemma modCyclic(L:M32→ₗ[ℂ] ℂ)(T:Jet W)(cyc:∀i j k,T i j k+T j k i+T k i j=0):
 (∑i:I10,∑j:I10,∑k:I10,L (g10 i*g10 j*g10 k+g10 k*g10 i*g10 j+g10 j*g10 k*g10 i) • T i j k)=0:=by
 simp only [map_add,add_smul,Finset.sum_add_distrib]
 have A:(∑i:I10,∑j:I10,∑k:I10,L (g10 k*g10 i*g10 j) • T i j k)=
     ∑i:I10,∑j:I10,∑k:I10,L (g10 i*g10 j*g10 k) • T j k i:=by
  exact sum_rotate2 (fun i j k:I10=>L (g10 i*g10 j*g10 k) • T j k i)
 have B:(∑i:I10,∑j:I10,∑k:I10,L (g10 j*g10 k*g10 i) • T i j k)=
     ∑i:I10,∑j:I10,∑k:I10,L (g10 i*g10 j*g10 k) • T k i j:=by
  exact sum_rotate (fun i j k:I10=>L (g10 i*g10 j*g10 k) • T k i j)
 rw [A,B]
 simp_rw [←Finset.sum_add_distrib,←smul_add,cyc,smul_zero]
 simp
theorem module_bianchi(L:M32→ₗ[ℂ] ℂ)(T:Jet W)
 (sk:∀i j k,T i k j= -T i j k)(diag:∀i j,T i j j=0)
 (cyc:∀i j k,T i j k+T j k i+T k i j=0):
 modRead L T=(2:ℂ) • modDiv L T:=by
 have H:=modCyclic L T cyc
 simp_rw [cyclic_gamma,map_add,map_sub,map_smul,smul_eq_mul,add_smul,sub_smul,
   Finset.sum_add_distrib,Finset.sum_sub_distrib] at H
 have E:(∑i:I10,∑j:I10,∑k:I10,(3*L (g10 i*g10 j*g10 k)) • T i j k)=(3:ℂ) • modRead L T:=by
  unfold modRead
  simp only [Finset.smul_sum,smul_smul]
 have A:(∑i:I10,∑j:I10,∑k:I10,(2*metric j k*L (g10 i)) • T i j k)=0:=by
  rw [show (∑i:I10,∑j:I10,∑k:I10,(2*metric j k*L (g10 i)) • T i j k)=
    (2:ℂ) • (∑i:I10,∑j:I10,∑k:I10,(metric j k*L (g10 i)) • T i j k) by
     simp only [Finset.smul_sum,smul_smul,mul_assoc],modMetricDiag L T diag,smul_zero]
 have B:(∑i:I10,∑j:I10,∑k:I10,(2*metric i j*L (g10 k)) • T i j k)=(2:ℂ) • modDiv L T:=by
  rw [←modMetricDiv L T];simp only [Finset.smul_sum,smul_smul,mul_assoc]
 have C:(∑i:I10,∑j:I10,∑k:I10,(4*metric i k*L (g10 j)) • T i j k)=(4:ℂ) • (-modDiv L T):=by
  rw [←modMetricSwap L T sk];simp only [Finset.smul_sum,smul_smul,mul_assoc]
 rw [E,A,sub_zero,B,C] at H
 have F:(3:ℂ) • (modRead L T-(2:ℂ) • modDiv L T)=0:=by
  calc
   _=(3:ℂ) • modRead L T-(2:ℂ) • modDiv L T+(4:ℂ) • (-modDiv L T):=by module
   _=0:=H
 exact sub_eq_zero.mp ((smul_eq_zero.mp F).resolve_left (by norm_num))

theorem module_right_bianchi(L:M32→ₗ[ℂ] ℂ)(T:Jet W)
 (sk:∀i j k,T i k j= -T i j k)(diag:∀i j,T i j j=0)
 (cyc:∀i j k,T i j k+T j k i+T k i j=0):
 (∑i:I10,∑j:I10,∑k:I10,L (g10 j*g10 k*g10 i) • T i j k)=(-2:ℂ) • modDiv L T:=by
 conv_lhs =>
  enter [2,i,2,j,2,k]
  rw [left_cycle i j k,metric_symm j i,metric_symm k i]
 simp only [map_add,map_sub,map_smul,smul_eq_mul,add_smul,sub_smul,
  Finset.sum_add_distrib,Finset.sum_sub_distrib]
 have B:(∑i:I10,∑j:I10,∑k:I10,(2*metric i j*L (g10 k)) • T i j k)=(2:ℂ) • modDiv L T:=by
  rw [←modMetricDiv L T];simp only [Finset.smul_sum,smul_smul,mul_assoc]
 have C:(∑i:I10,∑j:I10,∑k:I10,(2*metric i k*L (g10 j)) • T i j k)=(2:ℂ) • (-modDiv L T):=by
  rw [←modMetricSwap L T sk];simp only [Finset.smul_sum,smul_smul,mul_assoc]
 rw [B,C]
 change modRead L T-(2:ℂ) • modDiv L T+(2:ℂ) • (-modDiv L T)=_
 rw [module_bianchi L T sk diag cyc]
 module
#print axioms module_bianchi
#print axioms module_right_bianchi
end AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
