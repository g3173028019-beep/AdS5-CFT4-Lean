import AdS5CFT4.Perturbative.DefectTwoMagnonGeom

/-! Exact finite-color restructuring of the measured cyclic
MPS overlap, using the actual finite site trace and all
ordered matrix edges; no transfer formula assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectTwoMagnon
open Finset Complex
open AdS5CFT4.Perturbative.BMN.TwoLoop (modeF)
open AdS5CFT4.Localization.RankJumpNahm (t)

theorem edgeWeight_symm(k:ℕ)(i j:Fin k):edgeWeight k i j=edgeWeight k j i:=by
  unfold edgeWeight
  by_cases H:j.val=i.val+1
  · have N:¬i.val=j.val+1:=by omega
    simp only [if_pos H,if_neg N]
  · by_cases N:i.val=j.val+1
    · simp only [if_neg H,if_pos N]
    · simp only [if_neg H,if_neg N]

theorem edgeWeight_zero_diag(k:ℕ)(i:Fin k):edgeWeight k i i=0:=by simp [edgeWeight]

theorem distinct_cartan(k:ℕ)(i j:Fin k)(I:i≠j):t k i≠t k j:=by
  intro H
  unfold t at H
  apply I
  apply Fin.ext
  exact_mod_cast (show (i:ℝ)=(j:ℝ) by linarith)

def edgeResponse(k:ℕ)(u:ℝ)(i j:Fin k):ℝ:=
  edgeWeight k i j*(t k i-t k j)/pairedDen u (t k i) (t k j)

theorem response_antisymm(k:ℕ)(u:ℝ)(i j:Fin k):
    edgeResponse k u j i= -edgeResponse k u i j:=by
  unfold edgeResponse pairedDen
  rw [edgeWeight_symm k j i,show (t k j-t k i)^2=(t k i-t k j)^2 by ring,
    show t k j+t k i=t k i+t k j by ring,show t k j-t k i= -(t k i-t k j) by ring]
  ring

theorem gap_sum_reorder(k J:ℕ)(z:ℂ)(Z:z≠0)(P:z^(J+1)=1):
    overlap k J z=((J:ℂ)+2)/2*∑i:Fin k,∑j:Fin k,(edgeWeight k i j:ℂ)*
      gapGeom J z (t k i) (t k j):=by
  rw [finite_color_readout k J z Z P]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  unfold gapGeom
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  ring

theorem actual_edge_response(k J:ℕ)(u:ℝ)(U:u≠0)(P:zRap u^(J+1)=1):
    overlap k J (zRap u)=((J:ℂ)+2)*(u:ℂ)*((u:ℂ)-I/2)*
      ∑i:Fin k,∑j:Fin k,(edgeResponse k u i j:ℂ)*((t k i:ℂ)^(J+1)-(t k j:ℂ)^(J+1)):=by
  have Z:zRap u≠0:=by
    intro H
    have E:=rapidity_mod u
    rw [H,normSq_zero] at E
    norm_num at E
  rw [gap_sum_reorder k J _ Z P]
  rw [show ((J:ℂ)+2)*(u:ℂ)*((u:ℂ)-I/2)=((J:ℂ)+2)/2*(2*(u:ℂ)*((u:ℂ)-I/2)) by ring, mul_assoc]
  congr 1
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases E:i=j
  · subst j
    simp [edgeResponse,edgeWeight_zero_diag]
  · rw [rapidity_gap_geom J u U P _ _ (distinct_cartan k i j E)]
    unfold edgeResponse
    push_cast
    ring

theorem row_reduce(k J:ℕ)(u:ℝ):
    (∑i:Fin k,∑j:Fin k,(edgeResponse k u i j:ℂ)*((t k i:ℂ)^(J+1)-(t k j:ℂ)^(J+1)))=
      2*∑i:Fin k,(t k i:ℂ)^(J+1)*(∑j:Fin k,(edgeResponse k u i j:ℂ)):=by
  have E:(∑i:Fin k,∑j:Fin k,(edgeResponse k u i j:ℂ)*(t k j:ℂ)^(J+1))=
      -(∑i:Fin k,∑j:Fin k,(edgeResponse k u i j:ℂ)*(t k i:ℂ)^(J+1)):=by
    rw [sum_comm]
    calc _=∑i:Fin k,∑j:Fin k,-((edgeResponse k u i j:ℂ)*(t k i:ℂ)^(J+1)):=by
           apply sum_congr rfl
           intro i _
           apply sum_congr rfl
           intro j _
           rw [response_antisymm k u i j,ofReal_neg,neg_mul]
         _=_:=by simp_rw [sum_neg_distrib]
  simp_rw [mul_sub,sum_sub_distrib]
  rw [E,sub_neg_eq_add,←two_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

#print axioms actual_edge_response
#print axioms row_reduce
end AdS5CFT4.Perturbative.DefectTwoMagnon
