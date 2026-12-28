import AdS5CFT4.SUSY.CompactSU2LadderDynamics
import Mathlib.Analysis.SpecificLimits.Normed
/-! Exact convergent Bose-style sum of the true finite-color normalized
insertion weights, not a postulated infinite multiplet index. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed

def weightSeries(s:Fin 4)(x:ℝ):ℝ:=
  ((4*(seedBosons s:ℝ)+6)*(1-x)+8*x)/(6*(1-x)^3)

theorem actual_insertion_weight_series(s:Fin 4){x:ℝ}(h:‖x‖<1):
    HasSum (fun k:ℕ=>ladderCoeff s k/6*x^k) (weightSeries s x):=by
  have H0:=hasSum_geometric_of_norm_lt_one h
  have H1:=hasSum_coe_mul_geometric_of_norm_lt_one h
  have H2:=hasSum_sq_mul_geometric_of_norm_lt_one h
  have H:=((H2.mul_left (4/6:ℝ)).add
      (H1.mul_left ((4*(seedBosons s:ℝ)+10)/6))).add
      (H0.mul_left ((4*(seedBosons s:ℝ)+6)/6))
  have hx:1-x≠0:=by
    intro hn
    have he:x=1:=by linarith
    simp [he] at h
  convert H using 1
  · funext k
    unfold ladderCoeff
    ring
  · unfold weightSeries
    field_simp [hx]
    ring

theorem actual_one_loop_affine(lam:ℝ)(s:Fin 4)(k:ℕ):
    oneLoopEnergy lam s k=oneLoopEnergy lam s 0+(k:ℝ)*gap lam s:=by
  unfold oneLoopEnergy classicalEnergy energy gap
  split <;>simp [*] <;>ring

lemma gap_pos {lam:ℝ}(hl:0≤lam)(s:Fin 4):0<gap lam s:=by
  unfold gap
  split
  · norm_num
  · positivity

def thermalRatio(lam β:ℝ)(s:Fin 4):ℝ:=Real.exp (-β*gap lam s)
def lowestBoltzmann(lam β:ℝ)(s:Fin 4):ℝ:=Real.exp (-β*oneLoopEnergy lam s 0)

lemma thermalRatio_pos(lam β:ℝ)(s:Fin 4):0<thermalRatio lam β s:=Real.exp_pos _
lemma thermalRatio_lt_one{lam β:ℝ}(hl:0≤lam)(hb:0<β)(s:Fin 4):thermalRatio lam β s<1:=by
  unfold thermalRatio
  rw [Real.exp_lt_one_iff]
  nlinarith only [gap_pos hl s,hb,mul_pos hb (gap_pos hl s)]

lemma thermalRatio_norm{lam β:ℝ}(hl:0≤lam)(hb:0<β)(s:Fin 4):‖thermalRatio lam β s‖<1:=by
  rw [Real.norm_eq_abs,abs_of_pos (thermalRatio_pos _ _ _)]
  exact thermalRatio_lt_one hl hb s

theorem actual_family_boltzmann(lam β:ℝ)(s:Fin 4)(k:ℕ):
    Real.exp (-β*oneLoopEnergy lam s k)=lowestBoltzmann lam β s*thermalRatio lam β s^k:=by
  rw [actual_one_loop_affine]
  unfold lowestBoltzmann thermalRatio
  rw [←Real.exp_nat_mul,←Real.exp_add]
  congr 1
  ring

theorem actual_family_thermal_partition{lam β:ℝ}(hl:0≤lam)(hb:0<β)(s:Fin 4):
    HasSum (fun k:ℕ=>Real.exp (-β*oneLoopEnergy lam s k))
      (lowestBoltzmann lam β s/(1-thermalRatio lam β s)):=by
  have H:=(hasSum_geometric_of_norm_lt_one (thermalRatio_norm hl hb s)).mul_left
      (lowestBoltzmann lam β s)
  simpa only [actual_family_boltzmann,div_eq_mul_inv] using H

#print axioms actual_insertion_weight_series
#print axioms actual_family_boltzmann
#print axioms actual_family_thermal_partition
end AdS5CFT4.SUSY.CompactMixed
