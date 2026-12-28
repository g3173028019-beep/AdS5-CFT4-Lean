import AdS5CFT4.Protected.FiniteColorPlanarPureSource
import AdS5CFT4.Protected.FiniteColorPlanarSourceLeakage
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset
open AdS5CFT4.SUSY.FullMixed (H scalarPairDensity scalarCoeffCap gram gram_positive)
open scoped Classical BigOperators
variable {p q N:ℕ}
lemma bps_block_fock_nonzero(hN:0<N)(s:P (p+1))(t:P (q+1)):
 scalarFockPacket N (bpsBlockLabel p q) (bpsBlockCoeff s t)≠0:=by
 intro Z;apply actual_bps_fixed_source_nonzero hN s t;exact Subtype.ext Z
theorem actual_bps_OPE_second_moment(hN:0<N)(hr:rowRatio N (p+q+2)<2)(s:P (p+1))(t:P (q+1))
 (B:ScalarSpecBasis N (bpsBlockLabel p q))(O:∀i j,gram (B i).val (B j).val=if i=j then 1 else 0)
 (e:ScalarSpecIndex N (bpsBlockLabel p q)→ℝ)(E:∀i,H (scalarPairDensity 2) (B i).val=(e i:ℂ)•(B i).val):
 (∑i:ScalarSpecIndex N (bpsBlockLabel p q),(e i)^2*‖bpsOPEAmplitude B s t i‖^2)≤(rowRatio N (p+q+2)/(2-rowRatio N (p+q+2)))*(scalarCoeffCap (p+q)/(N:ℝ))^2:=by
 simp_rw [actual_bps_OPE_weight hN]
 have R:=actual_normalized_source_residual B O e E (bpsFixedSource N s t) 0
 simp only [sub_zero,Complex.ofReal_zero,zero_smul] at R
 rw [R]
 have BP:=actual_physical_planar_bound hN hr (bpsBlockLabel p q) (bpsBlockCoeff s t)
 unfold scalarPlanarResidual at BP
 rw [actual_bps_canonical_planar_zero,sub_zero] at BP
 exact (div_le_iff₀ (gram_positive _ (bps_block_fock_nonzero hN s t))).mpr BP
theorem actual_bps_OPE_long_window(hN:0<N)(hr:rowRatio N (p+q+2)<2)(s:P (p+1))(t:P (q+1))(g:ℝ)(hg:0<g)
 (B:ScalarSpecBasis N (bpsBlockLabel p q))(O:∀i j,gram (B i).val (B j).val=if i=j then 1 else 0)
 (e:ScalarSpecIndex N (bpsBlockLabel p q)→ℝ)(E:∀i,H (scalarPairDensity 2) (B i).val=(e i:ℂ)•(B i).val):
 (∑i∈univ.filter (fun i:ScalarSpecIndex N (bpsBlockLabel p q)=>g^2≤(e i)^2),‖bpsOPEAmplitude B s t i‖^2)≤
 ((rowRatio N (p+q+2)/(2-rowRatio N (p+q+2)))*(scalarCoeffCap (p+q)/(N:ℝ))^2)/g^2:=by
 have R:=actual_bps_OPE_second_moment hN hr s t B O e E
 have J:=finite_gap_leakage (fun i:ScalarSpecIndex N (bpsBlockLabel p q)=>‖bpsOPEAmplitude B s t i‖^2) e 0 g _ hg (fun i=>sq_nonneg _) (by simpa only [sub_zero] using R)
 simpa only [sub_zero] using J
#print axioms actual_bps_OPE_second_moment
#print axioms actual_bps_OPE_long_window
end AdS5CFT4.Protected.MultiFlavorJM
