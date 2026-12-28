import AdS5CFT4.Perturbative.SL2GeneralABAPaths

/-! For a monodromy C(u) that puts the entire additional derivative on
the first site, exactly one auxiliary path survives. Every other
site really is a vacuum diagonal. This is a coefficient in the
original Lax path contraction, not a norm or completeness assumption. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.GeneralABA
open Complex Finset

def endpointPath {L:ℕ}(j:Fin (L+2)):Fin 2:=if j=0 then 1 else 0

theorem endpoint_only_path {L m:ℕ}{u:ℂ}{a:Fin (L+2)→Fin 2}
    (H:pathWeight u (concentrated (L:=L) m) (concentrated (m+1)) a≠0):
    a=endpointPath:=by
  obtain ⟨A0,A1,A2⟩:=path_nonzero_data H
  funext j
  induction j using Fin.induction with
  | zero=>simpa [endpointPath] using A0
  | succ i IH=>
    have D:=weight_delta (A2 i)
    have J:i.succ≠0:=Fin.succ_ne_zero _
    have K:(endpointPath (i.succ)).val=0:=by simp [endpointPath,J]
    apply Fin.ext
    rw [K]
    by_cases B:i=0
    · subst i
      have C:(a (0:Fin (L+1)).castSucc).val=1:=by simpa [endpointPath] using congrArg Fin.val IH
      simp only [concentrated,if_true] at D
      omega
    · have C:(a i.castSucc).val=0:=by
        have E:i.castSucc≠0:=Fin.castSucc_ne_zero_iff.mpr B
        simpa [endpointPath,E] using congrArg Fin.val IH
      simp [concentrated,B,C] at D
      omega

theorem endpointPath_weight(L m:ℕ)(u:ℂ):
    pathWeight u (concentrated (L:=L) m) (concentrated (m+1)) endpointPath=
      I*((m:ℂ)+1)*(u+I/2)^L:=by
  have P:endpointPath (Fin.last (L+1))=0:=by
    have E:Fin.last (L+1)≠0:=by intro H;have Z:=congrArg (fun j:Fin (L+2)=>j.val) H;change L+1=0 at Z;omega
    simp [endpointPath,E]
  unfold pathWeight
  rw [if_pos ⟨by simp [endpointPath],P⟩,Fin.prod_univ_succ]
  have H(j:Fin L):localWeight u (endpointPath j.succ.castSucc) (endpointPath j.succ.succ)
      (concentrated m j.succ) (concentrated (m+1) j.succ)=u+I/2:=by
    have E:j.succ.castSucc≠0:=Fin.castSucc_ne_zero_iff.mpr (Fin.succ_ne_zero _)
    have F:j.succ.succ≠0:=Fin.succ_ne_zero _
    rw [show endpointPath j.succ.castSucc=0 by simp [endpointPath,E],
      show endpointPath j.succ.succ=0 by simp [endpointPath,F],
      show concentrated m j.succ=0 by simp [concentrated],
      show concentrated (m+1) j.succ=0 by simp [concentrated],weight00]
    norm_num <;>ring
  simp_rw [H]
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simp [endpointPath,concentrated,weight10]

theorem endpoint_monWeight(L m:ℕ)(u:ℂ):
    monWeight u (concentrated (L:=L) m) (concentrated (m+1))=I*((m:ℂ)+1)*(u+I/2)^L:=by
  classical
  unfold monWeight
  rw [sum_eq_single endpointPath]
  · exact endpointPath_weight L m u
  · intro b _ N
    by_contra H
    exact N (endpoint_only_path H)
  · simp

#print axioms endpoint_monWeight
end AdS5CFT4.Perturbative.SL2.GeneralABA
