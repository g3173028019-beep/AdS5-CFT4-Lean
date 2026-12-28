import AdS5CFT4.SUSY.CompactSU2ProtectedTower

/-! Actual mixed finite-color occupation-charge
generator obtained from original CCR/CAR, not
assigned separately to selected trace eigenstates.
Use 4 times boson count plus fermion count, which
distinguishes every rank-two physical bidegree. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def NB(N:ℕ):Op N:=∑p:Color N,BC p*BA p
def NF(N:ℕ):Op N:=∑p:Color N,FC p*FA p
def occupation:Op 2:=(4:ℂ) • NB 2+NF 2

lemma NBterm_BC{N:ℕ}(p q:Color N):
    comm (BC p*BA p) (BC q)=δ p q • BC p:=by
  rw [comm_mulL,BCBA_comm,comm_zero.mpr (BC_commute p q)]
  apply LinearMap.ext
  intro x
  simp [Module.End.mul_apply,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.zero_apply,map_smul]

lemma NBterm_FC{N:ℕ}(p q:Color N):comm (BC p*BA p) (FC q)=0:=by
  rw [comm_mulL,comm_zero.mpr (cross_BAFC p q),comm_zero.mpr (cross_BCFC p q)]
  apply LinearMap.ext
  intro x
  simp [Module.End.mul_apply,LinearMap.add_apply,LinearMap.zero_apply]

lemma NFterm_BC{N:ℕ}(p q:Color N):comm (FC p*FA p) (BC q)=0:=by
  rw [comm_mulL,comm_zero.mpr (cross_CA q p).symm,comm_zero.mpr (cross_BCFC q p).symm]
  apply LinearMap.ext
  intro x
  simp [Module.End.mul_apply,LinearMap.add_apply,LinearMap.zero_apply]

lemma NFterm_FC{N:ℕ}(p q:Color N):
    comm (FC p*FA p) (FC q)=δ p q • FC p:=by
  apply LinearMap.ext
  intro x
  have H:=LinearMap.congr_fun (FAFC_anti p q) x
  change FA p (FC q x)+FC q (FA p x)=δ p q • x at H
  have J:=LinearMap.congr_fun (FC_anti p q) (FA p x)
  change FC p (FC q (FA p x))+FC q (FC p (FA p x))=0 at J
  change FC p (FA p (FC q x))-FC q (FC p (FA p x))=δ p q • FC p x
  rw [show FA p (FC q x)=δ p q • x-FC q (FA p x) by rw [←H];abel,
      map_sub,map_smul]
  rw [show FC q (FC p (FA p x))= -(FC p (FC q (FA p x))) by exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using J)]
  abel

lemma actual_NB_BC{N:ℕ}(p:Color N):comm (NB N) (BC p)=BC p:=by
  unfold NB
  rw [comm_sumL]
  simp only [NBterm_BC]
  simp [δ,ite_smul,Finset.sum_ite_eq']

lemma actual_NB_FC{N:ℕ}(p:Color N):comm (NB N) (FC p)=0:=by
  unfold NB
  simp only [comm_sumL,NBterm_FC,Finset.sum_const_zero]

lemma actual_NF_BC{N:ℕ}(p:Color N):comm (NF N) (BC p)=0:=by
  unfold NF
  simp only [comm_sumL,NFterm_BC,Finset.sum_const_zero]

lemma actual_NF_FC{N:ℕ}(p:Color N):comm (NF N) (FC p)=FC p:=by
  unfold NF
  rw [comm_sumL]
  simp only [NFterm_FC]
  simp [δ,ite_smul,Finset.sum_ite_eq']

theorem actual_occupation_BC(p:Color 2):comm occupation (BC p)=(4:ℂ) • BC p:=by
  unfold occupation
  simp only [comm_addL,comm_smulL,actual_NB_BC,actual_NF_BC]
  apply LinearMap.ext;intro x;simp

theorem actual_occupation_FC(p:Color 2):comm occupation (FC p)=FC p:=by
  unfold occupation
  simp only [comm_addL,comm_smulL,actual_NB_FC,actual_NF_FC]
  apply LinearMap.ext;intro x;simp

lemma actual_occupation_vac:occupation scalarVac=0:=by
  simp [occupation,NB,NF,scalarVac,LinearMap.sum_apply,Module.End.mul_apply,
    BA_noZ,FA_noZ,DerivativeFermion.A_vac]

#print axioms actual_occupation_BC
#print axioms actual_occupation_FC
#print axioms actual_occupation_vac
end AdS5CFT4.SUSY.CompactMixed
