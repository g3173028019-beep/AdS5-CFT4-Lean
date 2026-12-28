import AdS5CFT4.SUSY.StressDilatinoThreeQ
/-! Unit norm in the actual tensor Bargmann metric, not a
prescribed normalization on an assumed spinor multiplet. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct

def dilScale:ℂ:=((Real.sqrt 6:ℝ):ℂ)⁻¹
def normalizedDilatino:DoubleFock:=dilScale • dilatinoQ3
lemma dil_scale_norm:Complex.normSq dilScale=1/6:=by
  rw [dilScale,Complex.normSq_inv,Complex.normSq_ofReal,←pow_two,Real.sq_sqrt (by norm_num)]
  norm_num
theorem normalized_dilatino_packet:
    normalizedDilatino=packet dilSlot (fun i=>(dilScale*dilPhase)*dilCoeff i):=by
  rw [normalizedDilatino,actual_dilatino_packet,smul_smul]
  unfold packet
  simp only [smul_sum,smul_smul]
theorem normalized_dilatino_norm:(doubleGram normalizedDilatino normalizedDilatino).re=1:=by
  rw [normalized_dilatino_packet,packet_norm _ dil_slot_inj]
  simp only [Complex.normSq_mul,dil_scale_norm,dil_phase_norm,mul_one,dil_weight]
  norm_num [Fin.sum_univ_four,dilCoeff,Complex.normSq_apply]
theorem normalized_dilatino_nonzero:normalizedDilatino≠0:=by
  intro H
  have E:=normalized_dilatino_norm
  rw [H] at E
  simp [doubleGram] at E
#print axioms normalized_dilatino_norm
#print axioms normalized_dilatino_nonzero
end AdS5CFT4.SUSY.Singleton.Stress
