import AdS5CFT4.Gauge.STULongIngoingUVCombo
import AdS5CFT4.Gauge.STULongUVDirichlet
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
/-! Actual unequal-STU source determinant from the six
genuine horizon-to-UV solutions. A singular determinant
is exactly a nonzero source-free combination in this
analytic ingoing class. At a nonsingular frequency the
actual five finite response data are determined from the
arbitrary six physical sources. Nondegeneracy itself and
holomorphic dependence on frequency are not yet assumed
or asserted universally. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter Finset Matrix AdS5CFT4.Moduli.STU
open scoped Topology BigOperators
def sourceMatrix{Q:Charge}{h:ℝ}{qp:∀i,0≤Q i}{s k:ℂ}(B:IngoingBasis Q h qp s k):Matrix (Fin 6) (Fin 6) ℂ:=
  fun i j=>physicalSource s (Complex.I*k) (B.src j) i
def finiteResponseMatrix{Q:Charge}{h:ℝ}{qp:∀i,0≤Q i}{s k:ℂ}(B:IngoingBasis Q h qp s k):Matrix (Fin 5) (Fin 6) ℂ:=
  fun i j=>B.resp j i
def sourceEvans{Q:Charge}{h:ℝ}{qp:∀i,0≤Q i}{s k:ℂ}(B:IngoingBasis Q h qp s k):ℂ:=
  (sourceMatrix B).det
theorem physical_combo_matrix{Q:Charge}{h:ℝ}{qp:∀i,0≤Q i}{s k:ℂ}(B:IngoingBasis Q h qp s k)(c:HorizonData):
    physicalSource s (Complex.I*k) (sourceCombo B c)=sourceMatrix B *ᵥ c:=by
  change physicalSourceL s (Complex.I*k) (∑j:Fin 6,c j • B.src j)=_
  rw [map_sum]
  simp only [map_smul]
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,sourceMatrix]
  apply Finset.sum_congr rfl;intro j _;change c j * physicalSource s (Complex.I*k) (B.src j) i=physicalSource s (Complex.I*k) (B.src j) i*c j;ring
theorem response_combo_matrix{Q:Charge}{h:ℝ}{qp:∀i,0≤Q i}{s k:ℂ}(B:IngoingBasis Q h qp s k)(c:HorizonData):
    responseCombo B c=finiteResponseMatrix B *ᵥ c:=by
  funext i
  simp only [responseCombo,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,finiteResponseMatrix]
  apply Finset.sum_congr rfl;intro j _;ring
theorem source_evans_zero_iff{Q:Charge}{h:ℝ}{qp:∀i,0≤Q i}{s k:ℂ}(B:IngoingBasis Q h qp s k):
    sourceEvans B=0↔∃c:HorizonData,c≠0∧physicalSource s (Complex.I*k) (sourceCombo B c)=0:=by
  simp_rw [physical_combo_matrix]
  exact Matrix.exists_mulVec_eq_zero_iff.symm
theorem actual_source_free_mode_of_zero{Q:Charge}{h:ℝ}(hp:0<h){qp:∀i,0≤Q i}
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)
    (B:IngoingBasis Q h qp s (k:ℂ))(H:sourceEvans B=0):
    ∃c:HorizonData,c≠0∧(∀ r:ℝ, h < r →horizonCombo B.u c r≠0)∧
      (∀ r:ℝ, h < r →HasDerivAt (horizonCombo B.u c) (physSlope Q h qp s (k:ℂ) (r,horizonCombo B.u c r)) r)∧
      EqOn (horizonCombo B.u c) (frobState Q h s (horizonCombo B.y c)) (Ioo h (h+B.δ))∧
      Tendsto (fun t=>uvSourceRead (uvPhysicalState (horizonCombo B.u c) t)) (𝓝[>] (0:ℝ)) (𝓝 (sourceCombo B c))∧
      physicalSource s (Complex.I*(k:ℂ)) (sourceCombo B c)=0:=by
  obtain ⟨c,cn,C⟩:=(source_evans_zero_iff B).mp H
  exact ⟨c,cn,fun r hr=>actual_combo_state_nonzero hp temp hs hk B c cn hr,
    fun r hr=>ingoing_combo_evolve B c hr,actual_ingoing_combo_match B c,actual_combo_source_limit B c,C⟩
def finiteResponseMap{Q:Charge}{h:ℝ}{qp:∀i,0≤Q i}{s k:ℂ}(B:IngoingBasis Q h qp s k)
    (j:Dirichlet6):UVResponses:=
  finiteResponseMatrix B *ᵥ ((sourceMatrix B)⁻¹ *ᵥ j)
theorem actual_nonsingular_response{Q:Charge}{h:ℝ}{qp:∀i,0≤Q i}{s k:ℂ}
    (B:IngoingBasis Q h qp s k)(H:sourceEvans B≠0)(j:Dirichlet6):
    ∃c:HorizonData,
      (∀ r:ℝ, h < r →HasDerivAt (horizonCombo B.u c) (physSlope Q h qp s k (r,horizonCombo B.u c r)) r)∧
      AnalyticAt ℝ (horizonCombo B.y c) 0∧
      EqOn (horizonCombo B.u c) (frobState Q h s (horizonCombo B.y c)) (Ioo h (h+B.δ))∧
      Tendsto (fun t=>uvSourceRead (uvPhysicalState (horizonCombo B.u c) t)) (𝓝[>] (0:ℝ)) (𝓝 (sourceCombo B c))∧
      physicalSource s (Complex.I*k) (sourceCombo B c)=j∧
      Tendsto (uvFiniteResponse (uvPhysicalState (horizonCombo B.u c)) (sourceCombo B c))
        (𝓝[>] (0:ℝ)) (𝓝 (finiteResponseMap B j))∧
      ∀d:HorizonData,physicalSource s (Complex.I*k) (sourceCombo B d)=j→d=c:=by
  let c:=(sourceMatrix B)⁻¹ *ᵥ j
  have D:(sourceMatrix B).det≠0:=H
  have C:sourceMatrix B *ᵥ c=j:=by
    unfold c
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr D),one_mulVec]
  refine ⟨c,fun r hr=>ingoing_combo_evolve B c hr,ingoing_combo_analytic B c,actual_ingoing_combo_match B c,
    actual_combo_source_limit B c,(physical_combo_matrix B c).trans C,?_,?_⟩
  · rw [show finiteResponseMap B j=responseCombo B c by rw [response_combo_matrix];rfl]
    exact actual_combo_response_limit B c
  · intro d E
    rw [physical_combo_matrix] at E
    exact mulVec_injective_of_det_ne_zero D (E.trans C.symm)
#print axioms actual_source_free_mode_of_zero
#print axioms actual_nonsingular_response
end AdS5CFT4.Gauge.STULongDual
