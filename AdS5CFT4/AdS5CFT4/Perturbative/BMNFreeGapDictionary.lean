import AdS5CFT4.Perturbative.BMNFreeCutLimit
import AdS5CFT4.Perturbative.BMNFreeVacuumBlock
import Mathlib.Data.Fin.Rev

/-! Physical finite BMN cut phases of the vacuum block.
Use literal sums over the independently counted possible Z
block starts in each of the two impurity gaps. The parent
conjugate mode has the actual parent gap length (k+J₂ or
k); the child has gap k. Integer momentum periodicity turns
the first-gap phase into the reversed triangular endpoint
sum. The exact finite endpoint multiplicity is retained.
This connects the kinematic string overlap to the measured
vacuum-block color-cut family; the all-compatible-cut
identification for a specified physical finite word is kept
separate from this phase geometry. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNFreeSplit
open Real Complex Finset Filter
open AdS5CFT4.Perturbative.PPThreeSew
open scoped Topology

def physicalStep(n m:ℤ)(J₁ J₂:ℕ):ℝ:=(m:ℝ)/J₁-(n:ℝ)/(J₁+J₂)

def physicalGapFamily(n m:ℤ)(J₁ J₂:ℕ):ℂ:=
  ∑k:Fin (J₁+1),
    ((∑_s ∈ secondStarts J₁ k.val J₂,phase (physicalStep n m J₁ J₂*k.val))+
     (∑_s ∈ firstStarts J₁ k.val J₂,
        phase ((m:ℝ)*(k.val:ℝ)/J₁-(n:ℝ)*((k.val:ℝ)+J₂)/(J₁+J₂))))

theorem phase_int(i:ℤ):phase (i:ℝ)=1:=by
  unfold phase
  rw [←Complex.exp_int_mul_two_pi_mul_I i]
  push_cast
  congr 1;ring

theorem detached_phase(n m:ℤ){J₁ J₂:ℕ}(A:0 < J₁):
    phase (-(n:ℝ)*(J₂:ℝ)/(J₁+J₂))=phase (-physicalStep n m J₁ J₂*J₁):=by
  have P:(J₁:ℝ)≠0:=by exact_mod_cast A.ne'
  have Q:(J₁:ℝ)+J₂≠0:=by positivity
  rw [show -(n:ℝ)*(J₂:ℝ)/(J₁+J₂) =
      -physicalStep n m J₁ J₂*J₁+((m-n:ℤ):ℝ) by
        unfold physicalStep
        push_cast
        field_simp [P,Q] <;>ring,phase_add,phase_int,mul_one]

theorem reversed_triangle(J:ℕ)(t:ℝ):
    (∑l:Fin (J+1),((J+1-l.val:ℕ):ℂ)*phase (-t*l.val))=
      ∑l:Fin (J+1),((l.val+1:ℕ):ℂ)*phase (t*l.val-t*J):=by
  calc
    _=(∑l:Fin (J+1),((J+1-(Fin.revPerm l).val:ℕ):ℂ)*phase (-t*(Fin.revPerm l).val)):=
      (Equiv.sum_comp (Fin.revPerm:Equiv.Perm (Fin (J+1))) _).symm
    _=_:=by
      apply sum_congr rfl
      intro l _
      have H:(Fin.revPerm l).val=J-l.val:=by simp [Fin.revPerm,Fin.rev]
      have E:l.val≤ J:=by omega
      rw [H,show J+1-(J-l.val)=l.val+1 by omega,Nat.cast_sub E]
      congr 2;ring

theorem actual_weighted_gap_family(n m:ℤ){J₁ J₂:ℕ}(A:0 < J₁)(B:0 < J₂):
    physicalGapFamily n m J₁ J₂=cutPair (J₁+1) (physicalStep n m J₁ J₂):=by
  unfold physicalGapFamily
  rw [weighted_actual_cuts,reversed_triangle,sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro k _
    rw [sum_const,nsmul_eq_mul,second_starts_count (by omega:k.val≤ J₁) B,
      show J₁-k.val+1=J₁+1-k.val by omega]
  · apply sum_congr rfl
    intro k _
    rw [sum_const,nsmul_eq_mul,first_starts_count (by omega:k.val≤ J₁)]
    have E:(m:ℝ)*(k.val:ℝ)/J₁-(n:ℝ)*((k.val:ℝ)+J₂)/(J₁+J₂)=
        physicalStep n m J₁ J₂*k.val+(-(n:ℝ)*(J₂:ℝ)/(J₁+J₂)):=by
      unfold physicalStep
      ring
    rw [E,phase_add,detached_phase n m A,←phase_add]
    congr 2;ring

theorem actual_cut_family_ratio(n m:ℤ){J₁ J₂:ℕ}(A:0 < J₁)(B:0 < J₂):
    ((J₂:ℂ)*physicalGapFamily n m J₁ J₂/((J₁:ℂ)*(J₂:ℂ)*(J₁+J₂))).re=
      freeCutRatio (J₁+J₂) J₁ (physicalStep n m J₁ J₂):=by
  rw [actual_weighted_gap_family n m A B]
  have P:(J₁:ℂ)≠0:=by exact_mod_cast A.ne'
  have Q:(J₂:ℂ)≠0:=by exact_mod_cast B.ne'
  have S:(J₁:ℂ)+J₂≠0:=by
    exact_mod_cast (show J₁+J₂≠0 by omega)
  have E:((J₂:ℂ)*cutPair (J₁+1) (physicalStep n m J₁ J₂)/((J₁:ℂ)*J₂*(J₁+J₂)))=
      cutPair (J₁+1) (physicalStep n m J₁ J₂)/((((J₁:ℝ)+J₂)*(J₁:ℝ):ℝ):ℂ):=by
    push_cast
    field_simp [P,Q,S] <;>ring
  rw [E,Complex.div_ofReal_re]
  unfold freeCutRatio
  push_cast
  rfl

#print axioms actual_weighted_gap_family
#print axioms actual_cut_family_ratio
end AdS5CFT4.Perturbative.BMNFreeSplit
