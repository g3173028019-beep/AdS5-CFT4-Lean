import AdS5CFT4.SUSY.CompactSU2RadialNonzero
import AdS5CFT4.SUSY.CompactSU2RadialPhysical

/-! Actual pure scalar and one-fermion protected radial
families in the same measured rank-two compact sector
as the already verified two nonprotected towers. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def scalarVac:Mix 2:=noZ 1
def scalarTower(k:ℕ):Mix 2:=(R^k) scalarVac

def U:Op 2:=(∑i:Fin 2,∑j:Fin 2,BC (i,j)*FC (j,i))-(1/2:ℂ) • (TB 2*TF 2)
def oddProtected(k:ℕ):Mix 2:=(R^k) (U scalarVac)

lemma scalarTower_succ(k:ℕ):scalarTower (k+1)=R (scalarTower k):=by rw [scalarTower,pow_succ'];rfl
lemma oddProtected_succ(k:ℕ):oddProtected (k+1)=R (oddProtected k):=by rw [oddProtected,pow_succ'];rfl

lemma FA_scalarTower(p:Color 2)(k:ℕ):FA p (scalarTower k)=0:=by
  induction k with
  | zero=>simp [scalarTower,scalarVac,FA_noZ,DerivativeFermion.A_vac]
  | succ k ih=>
    rw [scalarTower_succ]
    have h:=LinearMap.congr_fun (comm_zero.mp (FA_R p)) (scalarTower k)
    change FA p (R (scalarTower k))=R (FA p (scalarTower k)) at h
    rw [h,ih,map_zero]

theorem actual_scalar_protected(k:ℕ):H 2 (scalarTower k)=0:=by
  apply (actual_kernel (by decide:0<2) _).2
  constructor
  · intro i j
    unfold Bminus
    simp only [LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    have H:=LinearMap.congr_fun (cross_BAFA (i,l) (l,j)) (scalarTower k)
    change BA (i,l) (FA (l,j) (scalarTower k))=FA (l,j) (BA (i,l) (scalarTower k)) at H
    rw [←H,FA_scalarTower,FA_scalarTower,map_zero,map_zero,sub_self]
  · intro i j
    simp [Fminus,LinearMap.sum_apply,Module.End.mul_apply,FA_scalarTower]

def Uvac:Mix 2:=U scalarVac

lemma Uvac_expand:Uvac=oneZ 0 1 (X 2 1 0)+oneZ 1 0 (X 2 0 1)+
    (1/2:ℂ) • (oneZ 0 0 w-oneZ 1 1 w):=by
  unfold Uvac U scalarVac TB TF w
  simp only [Fin.sum_univ_two,LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,
    LinearMap.smul_apply,map_add,FC_noZ,BC_noZ,mul_one,←X_read,map_sub]
  module

lemma FA_Uvac(i j:Fin 2):
    FA (i,j) Uvac=oneZ j i 1-(if i=j then (1/2:ℂ) • (oneZ 0 0 1+oneZ 1 1 1) else 0):=by
  rw [Uvac_expand]
  fin_cases i <;>fin_cases j <;>
    norm_num [w,FA_oneZ,A_X,map_add,map_sub,map_smul,oneZ_sub] <;>module

lemma Bminus_Uvac(i j:Fin 2):Bminus i j Uvac=0:=by
  unfold Bminus
  simp only [LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply]
  have J(p q:Color 2)(v:Mix 2):FA p (BA q v)=BA q (FA p v):=
    (LinearMap.congr_fun (cross_BAFA q p) v).symm
  simp only [J,FA_Uvac,map_sub,map_add,map_smul,Fin.sum_univ_two]
  fin_cases i <;>fin_cases j <;>norm_num [BA_oneZ,Prod.mk.injEq] <;>module

lemma Fminus_Uvac(i j:Fin 2):Fminus i j Uvac=0:=by
  unfold Fminus
  simp only [LinearMap.sum_apply,Module.End.mul_apply,FA_Uvac,map_sub,map_add,map_smul]
  have J(p:Color 2)(a b:Fin 2):FA p (oneZ a b 1)=0:=by
    rw [FA_oneZ,DerivativeFermion.A_vac,map_zero]
  fin_cases i <;>fin_cases j <;>norm_num [Fin.sum_univ_two,J]

lemma D_Uvac(i j:Fin 2):D i j Uvac=0:=by
  unfold D
  simp only [LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply,FA_Uvac,map_sub,map_add,map_smul]
  simp only [←BC_noZ,Fin.sum_univ_two]
  have J(p q:Color 2)(v:Mix 2):BC p (BC q v)=BC q (BC p v):=
    LinearMap.congr_fun (BC_commute p q) v
  fin_cases i <;>fin_cases j <;>
    norm_num [J (0,0) (0,1),J (0,0) (1,0),J (0,0) (1,1),
      J (0,1) (1,0),J (0,1) (1,1),J (1,0) (1,1)] <;>module

lemma D_oddProtected(i j:Fin 2)(k:ℕ):D i j (oddProtected k)=0:=by
  induction k with
  | zero=>simpa [oddProtected,Uvac] using D_Uvac i j
  | succ k ih=>
    rw [oddProtected_succ]
    have h:=LinearMap.congr_fun (comm_zero.mp (D_R i j)) (oddProtected k)
    change D i j (R (oddProtected k))=R (D i j (oddProtected k)) at h
    rw [h,ih,map_zero]

lemma Bminus_oddProtected(i j:Fin 2)(k:ℕ):Bminus i j (oddProtected k)=0:=by
  induction k with
  | zero=>simpa [oddProtected,Uvac] using Bminus_Uvac i j
  | succ k ih=>
    rw [oddProtected_succ]
    have h:=LinearMap.congr_fun (Bminus_R i j) (oddProtected k)
    change Bminus i j (R (oddProtected k))-R (Bminus i j (oddProtected k))=
      (2:ℂ) • D i j (oddProtected k) at h
    simpa [ih,D_oddProtected i j k] using h

lemma Fminus_oddProtected(i j:Fin 2)(k:ℕ):Fminus i j (oddProtected k)=0:=by
  induction k with
  | zero=>simpa [oddProtected,Uvac] using Fminus_Uvac i j
  | succ k ih=>
    rw [oddProtected_succ]
    have h:=LinearMap.congr_fun (comm_zero.mp (Fminus_R i j)) (oddProtected k)
    change Fminus i j (R (oddProtected k))=R (Fminus i j (oddProtected k)) at h
    rw [h,ih,map_zero]

theorem actual_odd_protected(k:ℕ):H 2 (oddProtected k)=0:=
  (actual_kernel (by decide:0<2) _).2 ⟨fun i j=>Bminus_oddProtected i j k,fun i j=>Fminus_oddProtected i j k⟩

#print axioms actual_scalar_protected
#print axioms actual_odd_protected
end AdS5CFT4.SUSY.CompactMixed
