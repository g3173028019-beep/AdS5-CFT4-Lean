import AdS5CFT4.SUSY.StressSpinMaskColor
import AdS5CFT4.SUSY.StressSpinMaskWeights
/-! Unit-normalized actual finite-color spin-two stress descendant.
This fixes a genuine free SYM highest-state packet, without
claiming an interacting stress-tensor normalization from it. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct
open IndexDifferential

def spinMaskScale:ℂ:=((Real.sqrt 720:ℝ):ℂ)⁻¹
def spinMaskNormalized:DoubleFock:=spinMaskScale • actualSpinTwo
lemma spin_mask_scale_norm:Complex.normSq spinMaskScale=1/720:=by
 rw [spinMaskScale,Complex.normSq_inv,Complex.normSq_ofReal,←pow_two,Real.sq_sqrt (by norm_num)]
 norm_num

theorem spin_mask_normalized_packet:
 spinMaskNormalized=packet (mSlots spinMaskClosed) (fun i=>spinMaskScale*mCoeffs spinMaskClosed i):=by
 rw [spinMaskNormalized,spin_closed_value,mEval_packet]
 unfold packet
 simp only [smul_sum,smul_smul]
theorem spin_mask_normalized_norm:(doubleGram spinMaskNormalized spinMaskNormalized).re=1:=by
 have H:=actual_spin_mask_norm
 rw [spin_closed_value,mEval_packet,packet_norm _ (mSlots_inj _ spinMask_nodup)] at H
 rw [spin_mask_normalized_packet,packet_norm _ (mSlots_inj _ spinMask_nodup)]
 simp only [Complex.normSq_mul,spin_mask_scale_norm]
 calc
   _=(1/720:ℝ)*∑i,doubleWeight (mSlots spinMaskClosed i)*Complex.normSq (mCoeffs spinMaskClosed i):=by
     rw [mul_sum]
     apply sum_congr rfl;intro i _
     ring
   _=1:=by rw [H];norm_num

theorem normalized_spin_mask_quantum_numbers:
 (doubleGram spinMaskNormalized spinMaskNormalized).re=1 ∧
 doubleOp energy spinMaskNormalized=(4:ℂ) • spinMaskNormalized ∧
 (∀a:Bool,doubleOp (spinCartan a) spinMaskNormalized=spinMaskNormalized) ∧
 (∀a:Bool,doubleOp (spinRaise a) spinMaskNormalized=0) ∧
 (∀i j:Fin 2,doubleOp (K i j) spinMaskNormalized=0) ∧
 (∀a b:Fin 4,doubleOp (R a b) spinMaskNormalized=0):=by
 refine ⟨spin_mask_normalized_norm,?_,?_,?_,?_,?_⟩
 · rw [spinMaskNormalized,map_smul,spin_mask_energy,smul_comm]
 · intro a;rw [spinMaskNormalized,map_smul,spin_mask_spin,one_smul]
 · intro a;rw [spinMaskNormalized,map_smul,spin_mask_highest,smul_zero]
 · intro i j;rw [spinMaskNormalized,map_smul,spin_mask_K,smul_zero]
 · intro a b;rw [spinMaskNormalized,map_smul,spin_mask_Rsinglet,smul_zero]
def colorSpinNormalized{N:ℕ}(hN:0<N):ColorDouble N:=spinMaskNormalized ⊗ₜ[ℂ] adjCasimir hN
theorem spinNormalized_physical{N:ℕ}(hN:0<N):colorPhysical (actualSU N) (colorSpinNormalized hN):=by
 refine ⟨?_,?_,?_,?_⟩
 · rw [colorSpinNormalized,letterLift_read,spinMaskNormalized,map_smul,spin_mask_central.1,smul_zero,TensorProduct.zero_tmul]
 · rw [colorSpinNormalized,letterLift_read,spinMaskNormalized,map_smul,spin_mask_central.2,smul_zero,TensorProduct.zero_tmul]
 · rw [colorSpinNormalized,totalSwap_read,spinMaskNormalized,map_smul,spin_mask_cyclic,adjCasimir_swap]
 · intro g hg;rw [colorSpinNormalized,gaugeAct_read,adjCasimir_conj]
def spinFirstIndex:Fin spinMaskClosed.length:=⟨0,by decide⟩
def spinNormColorRead(N:ℕ):ColorDouble N→ₗ[ℂ]ColorPair N:=
 (TensorProduct.lid ℂ (ColorPair N)).toLinearMap.comp
   (TensorProduct.map (doubleCoord (mSlots spinMaskClosed spinFirstIndex)) LinearMap.id)
theorem spin_norm_color_read{N:ℕ}(hN:0<N):spinNormColorRead N (colorSpinNormalized hN)=
 ((-1:ℂ)*spinMaskScale) • adjCasimir hN:=by
 simp only [spinNormColorRead,colorSpinNormalized,LinearMap.comp_apply,LinearEquiv.coe_coe,TensorProduct.map_tmul,LinearMap.id_apply,TensorProduct.lid_tmul,spin_mask_normalized_packet,packet_coord _ (mSlots_inj _ spinMask_nodup)]
 have H:mCoeffs spinMaskClosed spinFirstIndex= -1:=by norm_num [mCoeffs,spinFirstIndex,spinMaskClosed]
 rw [H,mul_comm]
theorem spin_norm_color_nonzero{N:ℕ}(hN:0<N)(a b:Fin N)(h:a≠b):colorSpinNormalized hN≠0:=by
 intro E
 have H:=spin_norm_color_read hN
 rw [E,map_zero] at H
 have C':spinMaskScale≠0:=by
   intro H0;have F:=spin_mask_scale_norm;rw [H0,Complex.normSq_zero] at F;norm_num at F
 exact (smul_eq_zero.mp H.symm).elim (mul_ne_zero (by norm_num) C') (adjCasimir_nonzero hN a b h)
#print axioms spin_mask_normalized_norm
#print axioms normalized_spin_mask_quantum_numbers
#print axioms spinNormalized_physical
#print axioms spin_norm_color_nonzero
end AdS5CFT4.SUSY.Singleton.Stress
