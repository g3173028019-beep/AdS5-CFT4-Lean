import AdS5CFT4.Protected.FiniteColorFixedScalarMoments
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset
open AdS5CFT4.SUSY.FullMixed (Label H scalarPairDensity scalarCoeffCap gram gram_positive)
open scoped Classical BigOperators
variable {K N m:ℕ}
theorem actual_physical_reverse_enclosure(hN:0<N)(hr:rowRatio N (m+2)<2)(a:Fin (m+2)→Label K 0)(v:P (m+2)→ℂ)(μ:ℝ)
 (V:scalarFockPacket N a v≠0)(P0:canonicalScalarPlanar N a v=(μ:ℂ)•scalarFockPacket N a v):
 ∃e:ℝ,(e-μ)^2≤(rowRatio N (m+2)/(2-rowRatio N (m+2)))*(scalarCoeffCap m/(N:ℝ))^2∧
 ∃u:ScalarPhysicalSpan N a,gram u.val u.val=1∧H (scalarPairDensity K) u.val=(e:ℂ)•u.val∧gram u.val (scalarFockPacket N a v)≠0:=by
 obtain ⟨B,es,O,E,_⟩:=actual_fixed_scalar_eigenbasis hN a
 let x:ScalarPhysicalSpan N a:=⟨scalarFockPacket N a v,⟨v,rfl⟩⟩
 let d:ℝ:=(rowRatio N (m+2)/(2-rowRatio N (m+2)))*(scalarCoeffCap m/(N:ℝ))^2
 have BP:=actual_physical_planar_bound hN hr a v
 unfold scalarPlanarResidual at BP
 rw [P0] at BP
 change (gram (H (scalarPairDensity K) x.val-(μ:ℂ)•x.val) (H (scalarPairDensity K) x.val-(μ:ℂ)•x.val)).re≤d*(gram x.val x.val).re at BP
 rw [actual_scalar_source_residual_norm B O es E x μ,actual_scalar_source_norm B O x] at BP
 have Pos:=gram_positive x.val (show x.val≠0 from V)
 have C0:∃i:ScalarSpecIndex N a,scalarSourceOverlap B x i≠0:=by
   by_contra! Z
   have J:(∑i:ScalarSpecIndex N a,‖scalarSourceOverlap B x i‖^2)=0:=sum_eq_zero (fun i _=>by rw [Z i];simp)
   rw [actual_scalar_source_norm B O x,J] at Pos
   exact (lt_irrefl 0) Pos
 have W:∃i:ScalarSpecIndex N a,scalarSourceOverlap B x i≠0∧(es i-μ)^2≤d:=by
   by_contra! H
   have LT:(∑i:ScalarSpecIndex N a,d*‖scalarSourceOverlap B x i‖^2)<∑i:ScalarSpecIndex N a,(es i-μ)^2*‖scalarSourceOverlap B x i‖^2:=by
     apply sum_lt_sum
     · intro i _;by_cases Z:scalarSourceOverlap B x i=0
       · simp [Z]
       · exact mul_le_mul_of_nonneg_right (H i Z).le (sq_nonneg _)
     · obtain ⟨i,Z⟩:=C0
       exact ⟨i,mem_univ _,mul_lt_mul_of_pos_right (H i Z) (pow_pos (norm_pos_iff.mpr Z) 2)⟩
   rw [←mul_sum] at LT
   exact (not_lt_of_ge BP) LT
 obtain ⟨i,I,D⟩:=W
 refine ⟨es i,D,B i,?_,E i,?_⟩
 · rw [O];simp
 · exact I
#print axioms actual_physical_reverse_enclosure
end AdS5CFT4.Protected.MultiFlavorJM
