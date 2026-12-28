import AdS5CFT4.SUSY.CompactSU2LadderSeeds
/-! True lowering coefficients and recursive factorial Gram on the
actual selected rank-two one-loop trace eigenfamilies. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def ladderCoeff(s:Fin 4)(k:ℕ):ℝ:=(k+1:ℝ)*(4*(k:ℝ)+4*(seedBosons s:ℝ)+6)

lemma actual_LR_read(s:Fin 4)(k:ℕ):
    L (R (physicalFamily s k))=R (L (physicalFamily s k))+
      (4*((seedBosons s:ℂ)+2*(k:ℂ))+6) • physicalFamily s k:=by
  have H:=LinearMap.congr_fun actual_L_R (physicalFamily s k)
  change L (R (physicalFamily s k))-R (L (physicalFamily s k))=
    (4:ℂ) • NB 2 (physicalFamily s k)-(2:ℂ) • TB 2 (ZB 2 (physicalFamily s k))+
       (6:ℂ) • physicalFamily s k at H
  rw [actual_family_center,map_zero,smul_zero,sub_zero,actual_family_NB,smul_smul,
    ←add_smul,sub_eq_iff_eq_add] at H
  exact H.trans (add_comm _ _)

theorem actual_family_lower(s:Fin 4)(k:ℕ):
    L (physicalFamily s (k+1))=(ladderCoeff s k:ℂ) • physicalFamily s k:=by
  induction k with
  | zero=>
    rw [←R_family,actual_LR_read,actual_L_seed,map_zero,zero_add]
    simp [ladderCoeff]
  | succ k ih=>
    rw [←R_family,actual_LR_read,ih,map_smul,R_family,←add_smul]
    congr 1
    push_cast
    simp only [ladderCoeff]
    push_cast
    ring

def familyNormSq(s:Fin 4)(k:ℕ):ℝ:=(gram (physicalFamily s k) (physicalFamily s k)).re
theorem actual_family_norm_pos(s:Fin 4)(k:ℕ):0<familyNormSq s k:=
  gram_positive _ (actual_family_nonzero s k)

theorem actual_family_norm_step(s:Fin 4)(k:ℕ):
    familyNormSq s (k+1)=ladderCoeff s k*familyNormSq s k:=by
  unfold familyNormSq
  conv_lhs => rw [←R_family]
  rw [actual_L_adjoint (physicalFamily s k) (R (physicalFamily s k)),R_family,
    actual_family_lower,gram_smul_right,Complex.mul_re]
  simp

def ladderFactor(s:Fin 4)(k:ℕ):ℝ:=∏j∈Finset.range k,ladderCoeff s j
theorem actual_family_norm(s:Fin 4)(k:ℕ):
    familyNormSq s k=ladderFactor s k*familyNormSq s 0:=by
  induction k with
  | zero=>simp [ladderFactor]
  | succ k ih=>
    rw [actual_family_norm_step,ih]
    unfold ladderFactor
    rw [Finset.prod_range_succ]
    ring

#print axioms actual_family_lower
#print axioms actual_family_norm_step
#print axioms actual_family_norm
end AdS5CFT4.SUSY.CompactMixed
