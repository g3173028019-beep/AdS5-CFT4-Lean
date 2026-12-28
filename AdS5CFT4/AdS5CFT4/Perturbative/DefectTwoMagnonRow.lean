import AdS5CFT4.Perturbative.DefectTwoMagnonEdgeSum

/-! Actual two contiguous Nahm neighbors, with missing
endpoints forced by the real finite SU2 matrix weights.
The identity combines both directions without dividing by
individual Cartan eigenvalues, including the middle zero. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectTwoMagnon
open Finset Complex
open AdS5CFT4.Localization.RankJumpNahm (t)

def midWeight(k:ℕ)(u x:ℝ):ℝ:=(((k:ℝ)^2/4-x^2)/4)/(u^2+x^2)

theorem row_atom(k:ℕ)(u:ℝ)(i j:Fin k):
    edgeResponse k u i j=
      (if j.val=i.val+1 then midWeight k u (t k i-1/2) else 0)-
      (if i.val=j.val+1 then midWeight k u (t k i+1/2) else 0):=by
  unfold edgeResponse edgeWeight midWeight pairedDen
  by_cases H:j.val=i.val+1
  · have N:¬i.val=j.val+1:=by omega
    have C:(j:ℝ)=(i:ℝ)+1:=by exact_mod_cast H
    have T:t k j=t k i-1:=by unfold t;rw [C];ring
    simp only [if_pos H,if_neg N,sub_zero]
    rw [T,C]
    have F:(i:ℝ)+1=(k:ℝ)/2-(t k i-1/2):=by unfold t;ring
    rw [F]
    have E:t k i-(t k i-1)=1:=by ring
    have D:(t k i+(t k i-1))^2/4=(t k i-1/2)^2:=by ring
    rw [E,D,one_pow,mul_one,mul_one]
    congr 1
    ring
  · by_cases N:i.val=j.val+1
    · have C:(i:ℝ)=(j:ℝ)+1:=by exact_mod_cast N
      have T:t k j=t k i+1:=by unfold t;rw [C];ring
      simp only [if_neg H,if_pos N,zero_sub]
      rw [T]
      have F:(i:ℝ)=(k:ℝ)/2-(t k i+1/2):=by unfold t;ring
      rw [F]
      have E:t k i-(t k i+1)= -1:=by ring
      have D:(t k i+(t k i+1))^2/4=(t k i+1/2)^2:=by ring
      rw [E,D,show (-1:ℝ)^2=1 by norm_num]
      ring
    · simp [H,N]

theorem sum_down(k:ℕ)(u:ℝ)(i:Fin k):
    (∑j:Fin k,if j.val=i.val+1 then midWeight k u (t k i-1/2) else 0)=midWeight k u (t k i-1/2):=by
  by_cases H:i.val+1<k
  · let j0:Fin k:=⟨i.val+1,H⟩
    have E:(∑j:Fin k,if j.val=i.val+1 then midWeight k u (t k i-1/2) else 0)=
      ∑j:Fin k,if j=j0 then midWeight k u (t k i-1/2) else 0:=by
      apply sum_congr rfl
      intro j _
      have K:(j.val=i.val+1)↔j=j0:=by
        constructor
        · intro J;exact Fin.ext J
        · intro J;rw [J]
      simp only [K]
    rw [E];simp
  · have K:i.val+1=k:=by have:=i.isLt;omega
    have A:t k i-1/2= -(k:ℝ)/2:=by
      have C:(i:ℝ)+1=(k:ℝ):=by exact_mod_cast K
      unfold t
      linarith
    have Z:midWeight k u (t k i-1/2)=0:=by rw [A];unfold midWeight;rw [show (k:ℝ)^2/4-(-(k:ℝ)/2)^2=0 by ring];simp
    simp only [Z,ite_self,sum_const_zero]

theorem sum_up(k:ℕ)(u:ℝ)(i:Fin k):
    (∑j:Fin k,if i.val=j.val+1 then midWeight k u (t k i+1/2) else 0)=midWeight k u (t k i+1/2):=by
  by_cases H:0 < i.val
  · let j0:Fin k:=⟨i.val-1,by have:=i.isLt;omega⟩
    have E:(∑j:Fin k,if i.val=j.val+1 then midWeight k u (t k i+1/2) else 0)=
      ∑j:Fin k,if j=j0 then midWeight k u (t k i+1/2) else 0:=by
      apply sum_congr rfl
      intro j _
      have K:(i.val=j.val+1)↔j=j0:=by
        constructor
        · intro J;apply Fin.ext;change j.val=i.val-1;omega
        · intro J;rw [J];change i.val=(i.val-1)+1;omega
      simp only [K]
    rw [E];simp
  · have K:i.val=0:=by omega
    have A:t k i+1/2=(k:ℝ)/2:=by
      unfold t
      change ((k:ℝ)-1)/2-(i.val:ℝ)+1/2=(k:ℝ)/2
      rw [K,Nat.cast_zero]
      ring
    have Z:midWeight k u (t k i+1/2)=0:=by rw [A];unfold midWeight;rw [show (k:ℝ)^2/4-((k:ℝ)/2)^2=0 by ring];simp
    simp only [Z,ite_self,sum_const_zero]

def transferDen(u x:ℝ):ℝ:=(u^2+(x-1/2)^2)*(u^2+(x+1/2)^2)

theorem mid_diff(k:ℕ)(u x:ℝ)(U:u≠0):
    midWeight k u (x-1/2)-midWeight k u (x+1/2)=
      (u^2+(k:ℝ)^2/4)*x/(2*transferDen u x):=by
  unfold midWeight transferDen
  have P:0<u^2+(x-1/2)^2:=add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero U) (sq_nonneg _)
  have Q:0<u^2+(x+1/2)^2:=add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero U) (sq_nonneg _)
  field_simp [P.ne',Q.ne']
  <;> ring

theorem actual_row_sum(k:ℕ)(u:ℝ)(U:u≠0)(i:Fin k):
    (∑j:Fin k,edgeResponse k u i j)= (u^2+(k:ℝ)^2/4)*(t k i)/(2*transferDen u (t k i)):=by
  simp_rw [row_atom k u i,sum_sub_distrib,sum_down,sum_up]
  exact mid_diff k u (t k i) U

#print axioms row_atom
#print axioms actual_row_sum
end AdS5CFT4.Perturbative.DefectTwoMagnon
