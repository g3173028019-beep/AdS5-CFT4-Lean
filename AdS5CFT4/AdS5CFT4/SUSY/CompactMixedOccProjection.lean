import AdS5CFT4.SUSY.CompactMixedFRelations
import AdS5CFT4.SUSY.CompactFlavorPairAlgebra
/-! Actual bosonic-coordinate packet projections commute with both
true occupation counts. The fermion count is positive in the
original factorial/exterior Gram. No assumed trace-word independence. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def occCount{N:ℕ}(t:Occ N):ℕ:=∑p:Color N,t p

lemma NB_on_single{N:ℕ}(t:Occ N)(u:F N):
    NB N (Finsupp.single t u)=(occCount t:ℂ) • Finsupp.single t u:=by
  have H(p:Color N):BC p (BA p (Finsupp.single t u))=(t p:ℂ) • Finsupp.single t u:=by
    rw [BA_single,map_smul,BC_single]
    by_cases h:t p=0
    · simp [h]
    · rw [up_dn p t (Nat.pos_of_ne_zero h)]
  unfold NB occCount
  simp only [LinearMap.sum_apply,Module.End.mul_apply,H,Nat.cast_sum,Finset.sum_smul]

lemma NF_on_single{N:ℕ}(t:Occ N)(u:F N):
    NF N (Finsupp.single t u)=Finsupp.single t
      (∑p:Color N,DerivativeFermion.C (mode p) (DerivativeFermion.A (mode p) u)):=by
  unfold NF
  simp only [LinearMap.sum_apply,Module.End.mul_apply,FA_single,FC_single]
  change (∑p:Color N,(Finsupp.lsingle t: F N→ₗ[ℂ]Mix N) (DerivativeFermion.C (mode p) (DerivativeFermion.A (mode p) u))) =
    (Finsupp.lsingle t: F N→ₗ[ℂ]Mix N) (∑p:Color N,DerivativeFermion.C (mode p) (DerivativeFermion.A (mode p) u))
  rw [map_sum]

def occProject{N:ℕ}(t:Occ N):Op N:=(Finsupp.lsingle t).comp (Finsupp.lapply t)
lemma occProject_apply{N:ℕ}(t:Occ N)(v:Mix N):
    occProject t v=Finsupp.single t (v t):=rfl
lemma project_single{N:ℕ}(t s:Occ N)(u:F N):
    occProject t (Finsupp.single s u)=if s=t then Finsupp.single t u else 0:=by
  rw [occProject_apply]
  by_cases h:s=t
  · subst s;simp
  · rw [Finsupp.single_eq_of_ne (Ne.symm h),if_neg h,Finsupp.single_zero]

lemma packet_diagonal_project{N:ℕ}(A:Op N)
    (h:∀s:Occ N,∀u:F N,∃w:F N,A (Finsupp.single s u)=Finsupp.single s w)
    (t:Occ N):occProject t*A=A*occProject t:=by
  apply Finsupp.lhom_ext
  intro s u
  change occProject t (A (Finsupp.single s u))=A (occProject t (Finsupp.single s u))
  obtain ⟨w,hw⟩:=h s u
  rw [hw,project_single,project_single]
  by_cases he:s=t
  · subst s;simp [hw]
  · simp [he]

theorem NB_project_comm{N:ℕ}(t:Occ N):occProject t*NB N=NB N*occProject t:=by
  apply packet_diagonal_project _ _ t
  intro s u
  refine ⟨(occCount s:ℂ) • u,?_⟩
  rw [NB_on_single]
  change (occCount s:ℂ) • (Finsupp.lsingle s: F N→ₗ[ℂ]Mix N) u =
    (Finsupp.lsingle s: F N→ₗ[ℂ]Mix N) ((occCount s:ℂ) • u)
  rw [map_smul]

theorem NF_project_comm{N:ℕ}(t:Occ N):occProject t*NF N=NF N*occProject t:=by
  apply packet_diagonal_project _ _ t
  intro s u
  exact ⟨_,NF_on_single s u⟩

theorem length_project_comm{N:ℕ}(t:Occ N):occProject t*flavorLength N=flavorLength N*occProject t:=by
  unfold flavorLength
  rw [mul_add,add_mul,NB_project_comm,NF_project_comm]

theorem actual_NF_nonnegative{N:ℕ}(v:Mix N):0≤(gram (NF N v) v).re:=by
  unfold NF
  rw [LinearMap.sum_apply,gram_sum_left,Complex.re_sum]
  apply Finset.sum_nonneg
  intro p hp
  change 0≤(gram (FC p (FA p v)) v).re
  rw [FC_adjoint p (FA p v) v]
  exact gram_nonneg _

#print axioms NB_on_single
#print axioms NF_on_single
#print axioms length_project_comm
#print axioms actual_NF_nonnegative
end AdS5CFT4.SUSY.CompactMixed
