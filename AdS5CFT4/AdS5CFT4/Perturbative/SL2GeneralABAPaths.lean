import AdS5CFT4.Perturbative.SL2GeneralABALocal
import Mathlib.Algebra.BigOperators.Fin

/-! Actual finite auxiliary path contraction of the full noncompact
Lax monodromy C(u), acting on genuine occupation monomials of the
tensor product of site polynomial modules. Local weights are literal
polynomial coefficients from the preceding measured Lax action. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.GeneralABA
open Complex Finset

def pathWeight {L:ℕ}(u:ℂ)(r s:Fin L→ℕ)(a:Fin (L+1)→Fin 2):ℂ:=
  if a 0=1 ∧ a (Fin.last L)=0 then
    ∏j:Fin L,localWeight u (a j.castSucc) (a j.succ) (r j) (s j)
  else 0

def monWeight {L:ℕ}(u:ℂ)(r s:Fin L→ℕ):ℂ:=
    ∑a:Fin (L+1)→Fin 2,pathWeight u r s a

theorem path_nonzero_data {L:ℕ}{u:ℂ}{r s:Fin L→ℕ}{a:Fin (L+1)→Fin 2}
    (H:pathWeight u r s a≠0):
    a 0=1 ∧ a (Fin.last L)=0 ∧
    ∀j:Fin L,localWeight u (a j.castSucc) (a j.succ) (r j) (s j)≠0:=by
  by_cases P:a 0=1 ∧ a (Fin.last L)=0
  · refine ⟨P.1,P.2,?_⟩
    intro j J
    apply H
    unfold pathWeight
    rw [if_pos P]
    exact Finset.prod_eq_zero (mem_univ j) J
  · exact False.elim (H (by simp [pathWeight,P]))

theorem mon_nonzero_path {L:ℕ}{u:ℂ}{r s:Fin L→ℕ}(H:monWeight u r s≠0):
    ∃a:Fin (L+1)→Fin 2,pathWeight u r s a≠0:=by
  by_contra! N
  exact H (by unfold monWeight;simp_rw [N,Finset.sum_const_zero])

theorem mon_site_bound {L:ℕ}{u:ℂ}{r s:Fin L→ℕ}(H:monWeight u r s≠0)(j:Fin L):
    s j≤r j+1:=by
  obtain ⟨a,A⟩:=mon_nonzero_path H
  have D:=weight_delta ((path_nonzero_data A).2.2 j)
  have P:((a j.castSucc).val:ℤ)≤1:=by exact_mod_cast (show (a j.castSucc).val≤1 by omega)
  have Q:0≤((a j.succ).val:ℤ):=by positivity
  omega

theorem actual_degree_raise {L:ℕ}{u:ℂ}{r s:Fin L→ℕ}(H:monWeight u r s≠0):
    (∑j,s j)=(∑j,r j)+1:=by
  obtain ⟨a,A⟩:=mon_nonzero_path H
  obtain ⟨A0,A1,A2⟩:=path_nonzero_data A
  let f:Fin (L+1)→ℤ:=fun j=>(a j).val
  have D:∑j:Fin L,((s j:ℤ)-(r j:ℤ))=∑j:Fin L,(f j.castSucc-f j.succ):=
    sum_congr rfl fun j _=>weight_delta (A2 j)
  have P:=Fin.sum_univ_castSucc f
  have Q:=Fin.sum_univ_succ f
  have E:f 0=1:=by simp [f,A0]
  have F:f (Fin.last L)=0:=by simp [f,A1]
  simp only [sum_sub_distrib] at D
  have V:(∑j:Fin L,(s j:ℤ))=(∑j:Fin L,(r j:ℤ))+1:=by linarith
  exact_mod_cast V

def concentrated {L:ℕ}(m:ℕ)(j:Fin (L+1)):ℕ:=if j=0 then m else 0

theorem concentrated_degree(L m:ℕ):∑j:Fin (L+1),concentrated m j=m:=by
  simp [concentrated]

theorem only_endpoint_input {L m:ℕ}{u:ℂ}{r:Fin (L+1)→ℕ}
    (R:(∑j,r j)=m)(H:monWeight u r (concentrated (L:=L) (m+1))≠0):r=concentrated m:=by
  have A:=mon_site_bound H (0:Fin (L+1))
  have B:r 0≤m:=by rw [←R];exact single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ _)
  simp [concentrated] at A
  have C:r 0=m:=by omega
  have T:(∑j:Fin L,r j.succ)=0:=by
    rw [Fin.sum_univ_succ,C] at R
    omega
  funext j
  refine Fin.cases ?_ (fun i=>?_) j
  · simp [C,concentrated]
  · have D:r i.succ≤∑j:Fin L,r j.succ:=single_le_sum (f:=fun j:Fin L=>r j.succ) (fun _ _=>Nat.zero_le _) (mem_univ i)
    rw [T] at D
    simpa [concentrated] using (Nat.eq_zero_of_le_zero D)

#print axioms actual_degree_raise
#print axioms only_endpoint_input
end AdS5CFT4.Perturbative.SL2.GeneralABA
