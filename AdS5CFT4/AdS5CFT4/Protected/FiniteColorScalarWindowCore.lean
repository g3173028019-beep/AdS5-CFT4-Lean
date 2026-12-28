import AdS5CFT4.Protected.FiniteColorFixedScalarMoments
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset
open AdS5CFT4.SUSY.FullMixed (Label H scalarPairDensity gram)
open scoped Classical BigOperators
lemma finite_gap_leakage {I:Type*}[Fintype I](w e:I→ℝ)(μ g d:ℝ)(hg:0<g)(W:∀i,0≤w i)(R:(∑i,(e i-μ)^2*w i)≤d):
 (∑i∈univ.filter (fun i=>g^2≤(e i-μ)^2),w i)≤d/g^2:=by
 let bad:=univ.filter (fun i=>g^2≤(e i-μ)^2)
 have Q:g^2*(∑i∈bad,w i)≤∑i∈bad,(e i-μ)^2*w i:=by
   rw [mul_sum];apply sum_le_sum;intro i hi
   exact mul_le_mul_of_nonneg_right (mem_filter.mp hi).2 (W i)
 have J:(∑i∈bad,(e i-μ)^2*w i)≤∑i:I,(e i-μ)^2*w i:=
   sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>mul_nonneg (sq_nonneg _) (W i))
 change (∑i∈bad,w i)≤d/g^2
 apply (le_div_iff₀ (pow_pos hg 2)).mpr
 rw [mul_comm];exact Q.trans (J.trans R)
variable {K N m:ℕ}{a:Fin (m+2)→Label K 0}
lemma actual_normalized_source_residual(B:ScalarSpecBasis N a)(O:∀i j,gram (B i).val (B j).val=if i=j then 1 else 0)
 (e:ScalarSpecIndex N a→ℝ)(E:∀i,H (scalarPairDensity K) (B i).val=(e i:ℂ)•(B i).val)(x:ScalarPhysicalSpan N a)(μ:ℝ):
 (∑i:ScalarSpecIndex N a,(e i-μ)^2*scalarSourceWeight B x i)=
 (gram (H (scalarPairDensity K) x.val-(μ:ℂ)•x.val) (H (scalarPairDensity K) x.val-(μ:ℂ)•x.val)).re/(gram x.val x.val).re:=by
 rw [actual_scalar_source_residual_norm B O e E x μ]
 unfold scalarSourceWeight
 simp_rw [←mul_div_assoc]
 rw [←sum_div]
#print axioms finite_gap_leakage
#print axioms actual_normalized_source_residual
end AdS5CFT4.Protected.MultiFlavorJM
