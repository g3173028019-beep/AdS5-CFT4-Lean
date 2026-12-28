import AdS5CFT4.SUSY.StressDilatinoNormalized
import AdS5CFT4.SUSY.DoubleQAdjointCasimir
/-! Actual finite SU(N) gauge invariant highest dilatino state.
Use the original independently measured traceless adjoint color
tensor and the genuine graded cyclic constraint of two sites. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct
open IndexDifferential

lemma dil_swap_even_odd(i j k:Fin 2):
    gradedSwap (field i j ⊗ₜ[ℂ] dilLetter k)=dilLetter k ⊗ₜ[ℂ] field i j:=by
  rw [gradedSwap_eigen false true _ _ (by simpa [paritySign] using field_even i j)
    (by exact (dilLetter_odd k).trans (neg_one_smul ℂ _).symm)]
  simp [swapSign]
lemma dil_swap_odd_even(i j k:Fin 2):
    gradedSwap (dilLetter k ⊗ₜ[ℂ] field i j)=field i j ⊗ₜ[ℂ] dilLetter k:=by
  rw [gradedSwap_eigen true false _ _ (by exact (dilLetter_odd k).trans (neg_one_smul ℂ _).symm)
    (by simpa [paritySign] using field_even i j)]
  simp [swapSign]
theorem dilatino_cyclic:gradedSwap dilatinoQ3=dilatinoQ3:=by
  rw [actual_dilatino_Q3]
  simp only [map_smul,map_sub,map_add,dil_swap_even_odd,dil_swap_odd_even]
  congr 1
  abel

lemma dilLetter_legal(i:Fin 2):central (dilLetter i)=0:=by
  rw [dilLetter,central_read]
  rw [(charge_zero_iff _ _).mpr (by
      simp [tenOcc,leftLabels,legal,na,nb,aStep,Fin.sum_univ_two,Finsupp.single_apply]),zero_smul]
theorem dilatino_central:cLeft dilatinoQ3=0∧cRight dilatinoQ3=0:=by
  constructor <;>rw [actual_dilatino_Q3] <;>
    simp [map_add,map_sub,map_smul,cLeft_read,cRight_read,dilLetter_legal,field_legal]

def colorDilatino{N:ℕ}(hN:0<N):ColorDouble N:=normalizedDilatino ⊗ₜ[ℂ] adjCasimir hN
theorem colorDilatino_physical{N:ℕ}(hN:0<N):colorPhysical (actualSU N) (colorDilatino hN):=by
  refine ⟨?_,?_,?_,?_⟩
  · rw [colorDilatino,letterLift_read,normalizedDilatino,map_smul,dilatino_central.1,smul_zero,TensorProduct.zero_tmul]
  · rw [colorDilatino,letterLift_read,normalizedDilatino,map_smul,dilatino_central.2,smul_zero,TensorProduct.zero_tmul]
  · rw [colorDilatino,totalSwap_read,normalizedDilatino,map_smul,dilatino_cyclic,adjCasimir_swap]
  · intro g hg
    rw [colorDilatino,gaugeAct_read,adjCasimir_conj]
def colorDilatinoRead(N:ℕ):ColorDouble N→ₗ[ℂ]ColorPair N:=
  (TensorProduct.lid ℂ (ColorPair N)).toLinearMap.comp
    (TensorProduct.map (doubleCoord (dilSlot 0)) LinearMap.id)
theorem color_Dilatino_read{N:ℕ}(hN:0<N):
    colorDilatinoRead N (colorDilatino hN)=(dilScale*dilPhase) • adjCasimir hN:=by
  simp [colorDilatinoRead,colorDilatino,normalized_dilatino_packet,packet_coord _ dil_slot_inj,dilCoeff]
theorem color_Dilatino_nonzero{N:ℕ}(hN:0<N)(a b:Fin N)(h:a≠b):colorDilatino hN≠0:=by
  intro E
  have F:=color_Dilatino_read hN
  rw [E,map_zero] at F
  have H:dilScale*dilPhase≠0:=by
    apply mul_ne_zero
    · intro S;have V:=dil_scale_norm;rw [S,Complex.normSq_zero] at V;norm_num at V
    · rcases dil_phase_sign with R|R <;>norm_num [R]
  exact (smul_eq_zero.mp F.symm).elim H (adjCasimir_nonzero hN a b h)
#print axioms colorDilatino_physical
#print axioms color_Dilatino_nonzero
end AdS5CFT4.SUSY.Singleton.Stress
