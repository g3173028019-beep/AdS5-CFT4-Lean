import AdS5CFT4.Perturbative.XXXABAOffShell
import AdS5CFT4.Perturbative.XXXABAVacuum

/-! Genuine off-shell vector action on the all-Z pseudovacuum and
on-shell cancellation of each unwanted vector. For arbitrary finite
distinct roots the measured transfer eigenvalue satisfies the compact
XXX Baxter TQ relation. Nonzero Bethe vectors are a separate issue;
the first-site one-magnon nonzero witness is checked in ABAVacuum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.ABA
open Matrix Finset

def vacEigen(c:Bool)(n:ℕ)(u:ℂ):ℂ:=if c then u^n else (u+1)^n
def betheVec(n:ℕ)(s:Finset ℂ):Row n→ℂ:=bProd n s*ᵥvacuumVec n
def wantedCoeff(c:Bool)(n:ℕ)(u:ℂ)(s:Finset ℂ):ℂ:=fProd c u s*vacEigen c n u
def badCoeff(c:Bool)(n:ℕ)(u:ℂ)(s:Finset ℂ)(v:ℂ):ℂ:=
    gc c u v*fProd c v (s.erase v)*vacEigen c n v
def badVec(n:ℕ)(u:ℂ)(s:Finset ℂ)(v:ℂ):Row n→ℂ:=
    bOp u n*ᵥbetheVec n (s.erase v)
def eigenValue(n:ℕ)(u:ℂ)(s:Finset ℂ):ℂ:=
    wantedCoeff false n u s+wantedCoeff true n u s
def BetheEq(n:ℕ)(s:Finset ℂ):Prop:=
    ∀v∈s, fProd false v (s.erase v)*vacEigen false n v=
          fProd true v (s.erase v)*vacEigen true n v

theorem actual_diag_vacuum(c:Bool)(n:ℕ)(u:ℂ):
    diagOp c u n*ᵥvacuumVec n=vacEigen c n u • vacuumVec n:=by
  cases c
  · exact actual_A_vacuum u n
  · exact actual_D_vacuum u n

theorem actual_wanted_action(c:Bool)(n:ℕ)(u:ℂ)(s:Finset ℂ):
    wanted c n u s*ᵥvacuumVec n=wantedCoeff c n u s • betheVec n s:=by
  unfold wanted wantedCoeff betheVec
  rw [Matrix.smul_mulVec,←Matrix.mulVec_mulVec,actual_diag_vacuum,Matrix.mulVec_smul,smul_smul]

theorem actual_bad_action(c:Bool)(n:ℕ)(u:ℂ)(s:Finset ℂ)(v:ℂ):
    offTerm c n u s v*ᵥvacuumVec n=badCoeff c n u s v • badVec n u s v:=by
  unfold offTerm badCoeff badVec betheVec
  rw [Matrix.smul_mulVec,←Matrix.mulVec_mulVec,actual_diag_vacuum,Matrix.mulVec_smul,
      smul_smul,←Matrix.mulVec_mulVec]

theorem actual_diag_vector(c:Bool)(n:ℕ)(u:ℂ)(s:Finset ℂ)(U:u∉s):
    diagOp c u n*ᵥbetheVec n s=
      wantedCoeff c n u s • betheVec n s+∑v∈s,badCoeff c n u s v • badVec n u s v:=by
  unfold betheVec at *
  rw [Matrix.mulVec_mulVec,actual_diag_offshell c n s u U,Matrix.add_mulVec]
  change wanted c n u s*ᵥvacuumVec n+unwanted c n u s*ᵥvacuumVec n=_
  rw [actual_wanted_action]
  unfold unwanted
  rw [Matrix.sum_mulVec]
  simp_rw [actual_bad_action]
  rfl

theorem actual_bad_cancel(n:ℕ)(s:Finset ℂ)(H:BetheEq n s)(u v:ℂ)(V:v∈s):
    badCoeff false n u s v+badCoeff true n u s v=0:=by
  have E:=H v V
  unfold badCoeff gc gPlus σ
  simp
  linear_combination ((u-v)⁻¹)*E

theorem actual_on_shell(n:ℕ)(s:Finset ℂ)(H:BetheEq n s)(u:ℂ)(U:u∉s):
    transfer u n*ᵥbetheVec n s=eigenValue n u s • betheVec n s:=by
  rw [actual_transfer_trace,Matrix.add_mulVec]
  change diagOp false u n*ᵥbetheVec n s+diagOp true u n*ᵥbetheVec n s=_
  rw [actual_diag_vector false n u s U,actual_diag_vector true n u s U]
  have E:(∑v∈s,badCoeff false n u s v • badVec n u s v)+
      (∑v∈s,badCoeff true n u s v • badVec n u s v)=0:=by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro v V
    rw [←add_smul,actual_bad_cancel n s H u v V,zero_smul]
  unfold eigenValue
  rw [add_smul]
  calc
    _=wantedCoeff false n u s • betheVec n s+wantedCoeff true n u s • betheVec n s+
      ((∑v∈s,badCoeff false n u s v • badVec n u s v)+(∑v∈s,badCoeff true n u s v • badVec n u s v)):=by abel
    _=_:=by rw [E,add_zero]

def baxterQ(s:Finset ℂ)(u:ℂ):ℂ:=∏ v∈s,(u-v)

theorem actual_Q_shift(c:Bool)(s:Finset ℂ)(u:ℂ)(U:u∉s):
    baxterQ s u*fProd c u s=baxterQ s (u+σ c):=by
  unfold baxterQ fProd
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v V
  have N:u-v≠0:=sub_ne_zero.mpr (fun E=>U (E.symm ▸ V))
  unfold fc fPlus
  field_simp [N]
  <;>ring

theorem actual_Baxter_eigen(n:ℕ)(s:Finset ℂ)(u:ℂ)(U:u∉s):
    baxterQ s u*eigenValue n u s=(u+1)^n*baxterQ s (u-1)+u^n*baxterQ s (u+1):=by
  unfold eigenValue wantedCoeff
  rw [mul_add,←mul_assoc,←mul_assoc,actual_Q_shift false s u U,actual_Q_shift true s u U]
  simp [vacEigen,σ,sub_eq_add_neg,mul_comm]

theorem actual_Baxter_TQ(n:ℕ)(s:Finset ℂ)(H:BetheEq n s)(u:ℂ)(U:u∉s):
    baxterQ s u • (transfer u n*ᵥbetheVec n s)=
      ((u+1)^n*baxterQ s (u-1)+u^n*baxterQ s (u+1)) • betheVec n s:=by
  rw [actual_on_shell n s H u U,smul_smul,actual_Baxter_eigen n s u U]

#print axioms actual_diag_vector
#print axioms actual_on_shell
#print axioms actual_Baxter_TQ
end AdS5CFT4.Perturbative.XXX.ABA
