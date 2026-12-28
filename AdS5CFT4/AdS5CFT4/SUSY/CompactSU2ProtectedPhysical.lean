import AdS5CFT4.SUSY.CompactSU2ProtectedTower

/-! Both rank-two protected radial families are genuine
nonzero trace-centered Gauss singlets, checked on the
actual creator/annihilator polynomial packet. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

lemma scalarVac_G(i j:Fin 2):G i j scalarVac=0:=by
  simp [G,GB,GF,scalarVac,BA_noZ,FA_noZ,DerivativeFermion.A_vac,LinearMap.sum_apply,
    Module.End.mul_apply,LinearMap.sub_apply,LinearMap.add_apply]

lemma scalarVac_ZB:ZB 2 scalarVac=0:=by simp [ZB,scalarVac,BA_noZ,LinearMap.sum_apply]
lemma scalarVac_ZF:ZF 2 scalarVac=0:=by simp [ZF,scalarVac,FA_noZ,DerivativeFermion.A_vac,LinearMap.sum_apply]

lemma Uvac_ZB:ZB 2 Uvac=0:=by
  rw [Uvac_expand]
  simp only [ZB,Fin.sum_univ_two,LinearMap.add_apply,map_add,map_sub,map_smul,
    BA_oneZ,Prod.mk.injEq]
  norm_num <;>module

lemma Uvac_ZF:ZF 2 Uvac=0:=by
  unfold ZF
  rw [Fin.sum_univ_two,LinearMap.add_apply,FA_Uvac,FA_Uvac]
  norm_num
  module

lemma BA_Uvac(i j:Fin 2):
    BA (i,j) Uvac=noZ (X 2 j i)-(if i=j then (1/2:ℂ) • (noZ (X 2 0 0)+noZ (X 2 1 1)) else 0):=by
  rw [Uvac_expand]
  fin_cases i <;>fin_cases j <;>
    norm_num [w,map_add,map_sub,map_smul,BA_oneZ,Prod.mk.injEq,noZ_sub] <;>module

lemma Uvac_G(i j:Fin 2):G i j Uvac=0:=by
  unfold G GB GF
  simp only [LinearMap.sum_apply,LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,
    BA_Uvac,FA_Uvac,map_sub,map_add,map_smul,Fin.sum_univ_two]
  have J(p:Color 2)(a b:Fin 2):FC p (oneZ a b 1)=oneZ a b (X 2 p.1 p.2):=by
    rw [FC_oneZ,mul_one,←X_read]
  fin_cases i <;>fin_cases j <;>norm_num [BC_noZ,J] <;>module

theorem actual_scalarTower_physical(k:ℕ):
    (∀a b:Fin 2,G a b (scalarTower k)=0)∧ZB 2 (scalarTower k)=0∧ZF 2 (scalarTower k)=0:=by
  induction k with
  | zero=>simpa [scalarTower] using And.intro scalarVac_G (And.intro scalarVac_ZB scalarVac_ZF)
  | succ k ih=>rw [scalarTower_succ];exact R_preserves ih.1 ih.2.1 ih.2.2

theorem actual_oddProtected_physical(k:ℕ):
    (∀a b:Fin 2,G a b (oddProtected k)=0)∧ZB 2 (oddProtected k)=0∧ZF 2 (oddProtected k)=0:=by
  induction k with
  | zero=>simpa [oddProtected,Uvac] using And.intro Uvac_G (And.intro Uvac_ZB Uvac_ZF)
  | succ k ih=>rw [oddProtected_succ];exact R_preserves ih.1 ih.2.1 ih.2.2

lemma eval_scalarVac:evalAt zTest scalarVac=1:=by simp [scalarVac,noZ,eval_single,eval_char_zero]
lemma eval_Uvac:evalAt zTest Uvac=X 2 1 0+X 2 0 1:=by
  rw [Uvac_expand]
  simp [map_add,map_sub,map_smul,eval_oneZ,zTest]

lemma Uvac_eval_nonzero:evalAt zTest Uvac≠0:=by
  intro H
  rw [eval_Uvac] at H
  have J:=congrArg (DerivativeFermion.A (mode (0,1))) H
  rw [map_add,map_zero,A_X,A_X] at J
  norm_num at J

lemma eval_scalarTower(k:ℕ):evalAt zTest (scalarTower k)=(2:ℂ)^k • (1:F 2):=by
  induction k with
  | zero=>simp [scalarTower,eval_scalarVac]
  | succ k ih=>rw [scalarTower_succ,eval_R,ih,smul_smul,pow_succ']

lemma eval_oddProtected(k:ℕ):evalAt zTest (oddProtected k)=(2:ℂ)^k • evalAt zTest Uvac:=by
  induction k with
  | zero=>simp [oddProtected,Uvac]
  | succ k ih=>rw [oddProtected_succ,eval_R,ih,smul_smul,pow_succ']

theorem actual_scalarTower_nonzero(k:ℕ):scalarTower k≠0:=by
  intro H
  have J:=eval_scalarTower k
  rw [H,map_zero] at J
  exact smul_ne_zero (pow_ne_zero k (by norm_num : (2:ℂ)≠0)) one_ne_zero J.symm

theorem actual_oddProtected_nonzero(k:ℕ):oddProtected k≠0:=by
  intro H
  have J:=eval_oddProtected k
  rw [H,map_zero] at J
  exact smul_ne_zero (pow_ne_zero k (by norm_num : (2:ℂ)≠0)) Uvac_eval_nonzero J.symm

#print axioms actual_scalarTower_physical
#print axioms actual_oddProtected_physical
#print axioms actual_scalarTower_nonzero
#print axioms actual_oddProtected_nonzero
end AdS5CFT4.SUSY.CompactMixed
