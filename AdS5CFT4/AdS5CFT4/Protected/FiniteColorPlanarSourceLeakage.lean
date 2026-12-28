import AdS5CFT4.Protected.FiniteColorScalarWindowCore
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset
open AdS5CFT4.SUSY.FullMixed (Label H scalarPairDensity scalarCoeffCap gram gram_positive)
open scoped Classical BigOperators
variable {K N m:ℕ} {a:Fin (m+2)→Label K 0}
theorem actual_planar_source_leakage(hN:0<N)(hr:rowRatio N (m+2)<2)(v:P (m+2)→ℂ)(μ g:ℝ)(hg:0<g)
 (V:scalarFockPacket N a v≠0)(P0:canonicalScalarPlanar N a v=(μ:ℂ)•scalarFockPacket N a v)
 (B:ScalarSpecBasis N a)(O:∀i j,gram (B i).val (B j).val=if i=j then 1 else 0)
 (e:ScalarSpecIndex N a→ℝ)(E:∀i,H (scalarPairDensity K) (B i).val=(e i:ℂ)•(B i).val)
 (x:ScalarPhysicalSpan N a)(X:x.val=scalarFockPacket N a v):
 (∑i∈univ.filter (fun i:ScalarSpecIndex N a=>g^2≤(e i-μ)^2),scalarSourceWeight B x i)≤
 ((rowRatio N (m+2)/(2-rowRatio N (m+2)))*(scalarCoeffCap m/(N:ℝ))^2)/g^2:=by
 apply finite_gap_leakage (scalarSourceWeight B x) e μ g _ hg (actual_scalar_source_weight_nonnegative B x)
 rw [actual_normalized_source_residual B O e E x μ]
 have BP:=actual_physical_planar_bound hN hr a v
 unfold scalarPlanarResidual at BP
 rw [P0] at BP
 rw [X]
 exact (div_le_iff₀ (gram_positive _ V)).mpr BP
#print axioms actual_planar_source_leakage
end AdS5CFT4.Protected.MultiFlavorJM
