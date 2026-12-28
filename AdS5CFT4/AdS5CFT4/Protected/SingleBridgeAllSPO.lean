import AdS5CFT4.Protected.SingleBridgePolarization
import AdS5CFT4.Protected.TraceGradientMultiSpan
import AdS5CFT4.Protected.CubicShortRaiseParticle

/-! Exact single-bridge nonextremal three-point coefficient between
 arbitrary finite-rank monic SPOs at charges s,p,t=s+p−2. Both
 incoming multiparticle corrections vanish under the measured
 outgoing projection, because the actual crossed-gradient join
 preserves the multiparticle span for incoming charges ≥2. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset Matrix
open AdS5CFT4.Protected.TraceSplit (P tr centerDeriv)
open AdS5CFT4.Protected.SingleParticle
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj inner_add_right)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL)
open scoped Classical ComplexConjugate

lemma join_residual_multi{N s p:ℕ}(hs:2≤s)(hp:2≤p)(hN:s+p-2≤N):
 traceGradient (tr N s) (tr N p)-traceGradient (projectedSingle N s) (projectedSingle N p)∈multiSpan N (s+p-2):=by
 have hSN:s≤N:=by omega
 have hPN:p≤N:=by omega
 have A:=gradient_multi_left hp (tr N s-projectedSingle N s) (tr N p)
  (projection_residual_in_multi hSN (by omega)) (tr_mem_word N p (by omega))
 have B:=gradient_multi_right hs (projectedSingle N s) (tr N p-projectedSingle N p)
  (hom_le_wordSpan _ _ (projected_mem N s)) (projection_residual_in_multi hPN (by omega))
 have E:traceGradient (tr N s) (tr N p)-traceGradient (projectedSingle N s) (projectedSingle N p)=
  traceGradient (tr N s-projectedSingle N s) (tr N p)+traceGradient (projectedSingle N s) (tr N p-projectedSingle N p):=by
   have A0:traceGradient (tr N s-projectedSingle N s) (tr N p)=traceGradient (tr N s) (tr N p)-traceGradient (projectedSingle N s) (tr N p):=(gradientLinL (tr N p)).map_sub _ _
   have B0:traceGradient (projectedSingle N s) (tr N p-projectedSingle N p)=traceGradient (projectedSingle N s) (tr N p)-traceGradient (projectedSingle N s) (projectedSingle N p):=(gradientLinR (projectedSingle N s)).map_sub _ _
   rw [A0,B0];ring
 rw [E]
 exact (multiSpan N (s+p-2)).add_mem A B

theorem actual_all_single_bridge_SPO{N s p:ℕ}(hs:2≤s)(hp:2≤p)(hN:s+p-2≤N):
 joinedWick (projectedSingle N s) (projectedSingle N p) (projectedSingle N (s+p-2))=
 (s:ℂ)*(p:ℂ)*Gaussian.inner (projectedSingle N (s+p-2)) (projectedSingle N (s+p-2)):=by
 have M:=join_residual_multi hs hp hN
 have H:=projection_orthogonal_span hN _ M
 have E:=congrArg conj H
 rw [inner_conj,map_zero,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,
  gradient_two_traces s p (by omega) (by omega),inner_scalarL,map_mul,map_natCast,map_natCast,
  monic_short_pair (show 0<s+p-2 by omega) hN] at E
 rw [actual_joined_Wick]
 exact (sub_eq_zero.mp E).symm

def unitAllSingleBridge(N s p:ℕ):ℝ:=
 (joinedWick (projectedSingle N s) (projectedSingle N p) (projectedSingle N (s+p-2))).re/
  (Real.sqrt (monicNorm N s)*Real.sqrt (monicNorm N p)*Real.sqrt (monicNorm N (s+p-2)))

theorem actual_unit_all_single_bridge{N s p:ℕ}(hs:2≤s)(hp:2≤p)(hN:s+p-2≤N):
 unitAllSingleBridge N s p=(s:ℝ)*(p:ℝ)*Real.sqrt (monicNorm N (s+p-2))/
  (Real.sqrt (monicNorm N s)*Real.sqrt (monicNorm N p)):=by
 have A:=monicNorm_positive (show 0<s by omega) (show s≤N by omega)
 have B:=monicNorm_positive (show 0<p by omega) (show p≤N by omega)
 have D:=monicNorm_positive (show 0<s+p-2 by omega) hN
 rw [unitAllSingleBridge,actual_all_single_bridge_SPO hs hp hN]
 have E:((s:ℂ)*(p:ℂ)*Gaussian.inner (projectedSingle N (s+p-2)) (projectedSingle N (s+p-2))).re=
  (s:ℝ)*(p:ℝ)*monicNorm N (s+p-2):=by simp [Complex.mul_re,monicNorm]
 rw [E]
 calc _=(s:ℝ)*(p:ℝ)*(Real.sqrt (monicNorm N (s+p-2)))^2/
    (Real.sqrt (monicNorm N s)*Real.sqrt (monicNorm N p)*Real.sqrt (monicNorm N (s+p-2))):=by rw [Real.sq_sqrt D.le]
      _=_:=by field_simp [(Real.sqrt_pos.2 A).ne',(Real.sqrt_pos.2 B).ne',(Real.sqrt_pos.2 D).ne'] <;>ring

theorem original_SPO_three_point{N s p:ℕ}(hs:2≤s)(hp:2≤p)(hN:s+p-2≤N):
 (∫z:Fin 3×Edge N→ℂ,
 shortPolar (projectedSingle N s) (triCenter z 0) (triCenter z 1)*
  conj (eval (fun e=>triCenter z 1 e.1 e.2+triCenter z 2 e.1 e.2) (projectedSingle N p))*
  eval (fun e=>triCenter z 0 e.1 e.2+triCenter z 2 e.1 e.2) (projectedSingle N (s+p-2))
  ∂Gaussian.ensemble (Fin 3×Edge N))=
 (s:ℂ)*(p:ℂ)*Gaussian.inner (projectedSingle N (s+p-2)) (projectedSingle N (s+p-2)):=by
 rw [←original_all_centered_single_bridge _ _ _ (projected_center_ground (by omega) hs)
  (projected_center_ground (by omega) hp) (projected_center_ground hN (by omega)),actual_all_single_bridge_SPO hs hp hN]

#print axioms join_residual_multi
#print axioms actual_all_single_bridge_SPO
#print axioms actual_unit_all_single_bridge
#print axioms original_SPO_three_point
end AdS5CFT4.Protected.OneBridge
