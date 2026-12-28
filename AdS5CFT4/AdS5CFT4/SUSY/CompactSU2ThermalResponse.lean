import AdS5CFT4.SUSY.CompactSU2ThermalSeries
/-! Actual thermal partition and Euclidean insertion spectral response
in the complete selected rank-two one-loop/SMT trace model. This is
an exact model trace for λ≥0, β>0, not a uniformly valid perturbative
approximation to the entire finite-coupling N=4 thermal ensemble. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed

def traceZ(lam β:ℝ):ℝ:=
  ∑s:Fin 4,∑'k:ℕ,Real.exp (-β*oneLoopEnergy lam s k)
def familyZ(lam β:ℝ)(s:Fin 4):ℝ:=
  lowestBoltzmann lam β s/(1-thermalRatio lam β s)

theorem actual_trace_partition{lam β:ℝ}(hl:0≤lam)(hb:0<β):
    traceZ lam β=∑s:Fin 4,familyZ lam β s:=by
  unfold traceZ familyZ
  apply Finset.sum_congr rfl
  intro s _
  exact (actual_family_thermal_partition hl hb s).tsum_eq

theorem traceZ_pos{lam β:ℝ}(hl:0≤lam)(hb:0<β):0<traceZ lam β:=by
  rw [actual_trace_partition hl hb]
  apply Finset.sum_pos
  · intro s hs
    exact div_pos (Real.exp_pos _) (sub_pos.mpr (thermalRatio_lt_one hl hb s))
  · simp

def responseWeight(lam β:ℝ)(s:Fin 4):ℝ:=
  lowestBoltzmann lam β s*weightSeries s (thermalRatio lam β s)

theorem actual_family_thermal_response{lam β:ℝ}(hl:0≤lam)(hb:0<β)(t:ℝ)(s:Fin 4):
    HasSum (fun k:ℕ=>Real.exp (-β*oneLoopEnergy lam s k)*
      (gram (unitInsert (unitFamily s k)) (propagatedInsert lam t s k)).re)
      (responseWeight lam β s*Real.exp (-t*gap lam s)):=by
  have H:=(actual_insertion_weight_series s (thermalRatio_norm hl hb s)).mul_left
    (lowestBoltzmann lam β s*Real.exp (-t*gap lam s))
  convert H using 1
  · funext k
    rw [actual_family_boltzmann,actual_insertion_radial]
    ring
  · unfold responseWeight
    ring

def thermalInsertion(lam β t:ℝ):ℝ:=
  (∑s:Fin 4,∑'k:ℕ,Real.exp (-β*oneLoopEnergy lam s k)*
      (gram (unitInsert (unitFamily s k)) (propagatedInsert lam t s k)).re)/traceZ lam β

theorem actual_thermal_insert{lam β:ℝ}(hl:0≤lam)(hb:0<β)(t:ℝ):
    thermalInsertion lam β t=
      (∑s:Fin 4,responseWeight lam β s*Real.exp (-t*gap lam s))/traceZ lam β:=by
  unfold thermalInsertion
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  exact (actual_family_thermal_response hl hb t s).tsum_eq

def protectedWeight(lam β:ℝ):ℝ:=responseWeight lam β 0+responseWeight lam β 1
def longWeight(lam β:ℝ):ℝ:=responseWeight lam β 2+responseWeight lam β 3

/-- Two exact transition frequencies (coincident at λ=0). Each
coefficient is the summed measured OPE strength in its own tower. -/
theorem actual_thermal_two_gaps{lam β:ℝ}(hl:0≤lam)(hb:0<β)(t:ℝ):
    thermalInsertion lam β t=
      (protectedWeight lam β*Real.exp (-2*t)+
        longWeight lam β*Real.exp (-t*(2+lam/(2*Real.pi^2))))/traceZ lam β:=by
  rw [actual_thermal_insert hl hb]
  unfold protectedWeight longWeight gap
  rw [Fin.sum_univ_four]
  norm_num
  rw [show -(t*2)= -(2*t) by ring]
  ring

lemma actual_responseWeight_pos{lam β:ℝ}(hl:0≤lam)(hb:0<β)(s:Fin 4):
    0<responseWeight lam β s:=by
  have hp:=thermalRatio_pos lam β s
  have ht:=thermalRatio_lt_one hl hb s
  have hx:0<1-thermalRatio lam β s:=sub_pos.mpr ht
  unfold responseWeight weightSeries lowestBoltzmann
  positivity

theorem actual_two_line_strengths{lam β:ℝ}(hl:0≤lam)(hb:0<β):
    0<protectedWeight lam β ∧ 0<longWeight lam β:=by
  exact ⟨add_pos (actual_responseWeight_pos hl hb 0) (actual_responseWeight_pos hl hb 1),
    add_pos (actual_responseWeight_pos hl hb 2) (actual_responseWeight_pos hl hb 3)⟩

#print axioms actual_trace_partition
#print axioms actual_thermal_two_gaps
#print axioms actual_two_line_strengths
end AdS5CFT4.SUSY.CompactMixed
