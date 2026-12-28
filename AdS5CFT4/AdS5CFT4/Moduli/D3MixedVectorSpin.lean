import AdS5CFT4.Moduli.D3MixedWBackground
import AdS5CFT4.Moduli.D3MixedChiralSpin
/-! Reorder the actual dimensionally reduced Euclidean two-form
into its two active vector-spin blocks and six real directions
with zero field. This identifies the previously checked spin
supertrace with the honest ten-component vector exponential.
The sign convention is the Euclidean background-field operator
whose dimensionless field term is −2i F. -/
noncomputable section
namespace AdS5CFT4.Moduli.Schwinger.MixedSpin
open Matrix Finset ProbeGrad
open scoped BigOperators
def physicalAxis (p:Fin 2×Fin 5):Fin 4⊕Fin 6:=
  (![![Sum.inl 1,Sum.inl 2],![Sum.inl 3,Sum.inr 5],![Sum.inl 0,Sum.inr 0],
    ![Sum.inr 1,Sum.inr 2],![Sum.inr 3,Sum.inr 4]] : Fin 5→Fin 2→Fin 4⊕Fin 6) p.2 p.1
theorem physical_axis_complete:Function.Bijective physicalAxis:=by decide
def axisEquiv:Fin 2×Fin 5≃Fin 4⊕Fin 6:=Equiv.ofBijective physicalAxis physical_axis_complete
def actualVector(a b:ℝ):Matrix (Fin 2×Fin 5) (Fin 2×Fin 5) ℂ:=fun i j=>
    -(2:ℂ)*Complex.I*(tenLower (selectedMag a) (selectedGrad b) (physicalAxis i) (physicalAxis j):ℂ)
def physicalBlock(a b:ℝ)(k:Fin 5):Matrix (Fin 2) (Fin 2) ℂ:=if k=0 then vSpin (2*a) else if k=1 then vSpin (2*b) else 0
set_option maxHeartbeats 500000 in
theorem actual_vector_blocks(a b:ℝ):actualVector a b=blockDiagonal (physicalBlock a b):=by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;>fin_cases j <;>fin_cases k <;>fin_cases l <;>
    norm_num [actualVector,physicalBlock,physicalAxis,blockDiagonal,tenLower,Matrix.fromBlocks,
      selectedMag,selectedGrad,Matrix.transpose_apply,vSpin] <;> push_cast <;>ring

/-- Actual exponential of the reordered physical vector matrix, in block form. -/
theorem actual_vector_exponential(a b:ℝ):
    NormedSpace.exp (actualVector a b)=blockDiagonal (NormedSpace.exp (physicalBlock a b)):=by
  rw [actual_vector_blocks,Matrix.exp_blockDiagonal]
#print axioms physical_axis_complete
#print axioms actual_vector_blocks
#print axioms actual_vector_exponential
end AdS5CFT4.Moduli.Schwinger.MixedSpin
