import AdS5CFT4.Protected.CubicShortRaiseCentered
import AdS5CFT4.Protected.CubicShortRaiseWord
import AdS5CFT4.Protected.Traceless334Unit

/-! Exact finite-N nonextremal protected three-point coefficient
 between monic single-particle states at adjacent arbitrary charges.
 The physical short charge three is the actual centered trace.
 The Gram solution is not assumed diagonal on general multi-traces;
 the crucial raising derivative preserves the full multi-trace span.
 Every squared norm here is the original matrix Gaussian integral. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (tr centerDeriv)
open AdS5CFT4.Protected.SingleParticle
open AdS5CFT4.Perturbative.BargmannTransport (inner_sub_left inner_conj)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL)
open scoped Classical ComplexConjugate

def monicNorm(N p:ℕ):ℝ:=(Gaussian.inner (projectedSingle N p) (projectedSingle N p)).re

lemma monicNorm_positive{N p:ℕ}(hp:0<p)(hN:p≤N):0<monicNorm N p:=by
 unfold monicNorm
 apply Gaussian.self_pos
 intro E
 have H:=projected_value hN hp
 rw [E,show value N p 0=0 by simp [value]] at H
 exact (show (p:ℂ)≠0 by exact_mod_cast hp.ne') H.symm

lemma monic_short_pair{N p:ℕ}(hp:0<p)(hN:p≤N):
 Gaussian.inner (tr N p) (projectedSingle N p)=Gaussian.inner (projectedSingle N p) (projectedSingle N p):=by
 have H:=projection_orthogonal_span hN _ (projection_residual_in_multi hN hp)
 have C:=congrArg conj H
 rw [inner_conj,map_zero,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left] at C
 exact sub_eq_zero.mp C

theorem actual_monic_raising{N p:ℕ}(hp:0<p)(hN:p+1≤N):
 Gaussian.inner (rawRaise (projectedSingle N p)) (projectedSingle N (p+1))=
 (p:ℂ)*Gaussian.inner (projectedSingle N (p+1)) (projectedSingle N (p+1)):=by
 have hPN:p≤N:=by omega
 let F:=projectedSingle N p
 let G:=projectedSingle N (p+1)
 have M:=raise_multiSpan p (tr N p-F) (projection_residual_in_multi hPN hp)
 have H:=projection_orthogonal_span hN _ M
 have E:=congrArg conj H
 rw [inner_conj,map_zero] at E
 change Gaussian.inner (rawRaise (tr N p-F)) G=0 at E
 have R:rawRaise (tr N p-F)=rawRaise (tr N p)-rawRaise F:=(raiseLin N).map_sub _ _
 rw [R,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,raise_trace p hp,inner_scalarL,map_natCast,monic_short_pair (by omega:0<p+1) hN] at E
 exact (sub_eq_zero.mp E).symm

theorem exact_adjacent_SPO_cubic{N p:ℕ}(hp:2≤p)(hN:p+1≤N):
 cubicRaise (projectedSingle N p) (projectedSingle N (p+1))=
 3*(p:ℂ)*Gaussian.inner (projectedSingle N (p+1)) (projectedSingle N (p+1)):=by
 rw [measured_raising _ _ (projected_center_ground (by omega) hp) (projected_center_ground hN (by omega)),
  actual_monic_raising (by omega:0<p) hN]
 ring

lemma physical_short3_norm_positive{N:ℕ}(hN:3≤N):0<suNorm N 3:=by
 rw [norm3_re (by omega)]
 have K:(3:ℝ)≤N:=by exact_mod_cast hN
 apply div_pos _ (by linarith)
 have A:0<(N:ℝ)^2-1:=by nlinarith
 have B:0<(N:ℝ)^2-4:=by nlinarith
 positivity

def unitAdjacentCubic(N p:ℕ):ℝ:=
 (cubicRaise (projectedSingle N p) (projectedSingle N (p+1))).re/
 (Real.sqrt (suNorm N 3)*Real.sqrt (monicNorm N p)*Real.sqrt (monicNorm N (p+1)))

theorem actual_unit_adjacent_SPO{N p:ℕ}(hp:2≤p)(hN:p+1≤N):
 unitAdjacentCubic N p=3*(p:ℝ)*Real.sqrt (monicNorm N (p+1))/
  (Real.sqrt (3*((N:ℝ)^2-1)*((N:ℝ)^2-4)/N)*Real.sqrt (monicNorm N p)):=by
 have A:=physical_short3_norm_positive (show 3≤N by omega)
 have B:=monicNorm_positive (show 0<p by omega) (show p≤N by omega)
 have C:=monicNorm_positive (show 0<p+1 by omega) hN
 unfold unitAdjacentCubic
 rw [exact_adjacent_SPO_cubic hp hN]
 have E:((3:ℂ)*(p:ℂ)*Gaussian.inner (projectedSingle N (p+1)) (projectedSingle N (p+1))).re=
  3*(p:ℝ)*monicNorm N (p+1):=by
  simp [Complex.mul_re,monicNorm]
 rw [E,←norm3_re (show 0<N by omega)]
 calc _=3*(p:ℝ)*(Real.sqrt (monicNorm N (p+1)))^2/(Real.sqrt (suNorm N 3)*Real.sqrt (monicNorm N p)*Real.sqrt (monicNorm N (p+1))):=by rw [Real.sq_sqrt C.le]
      _=_:=by field_simp [(Real.sqrt_pos.2 A).ne',(Real.sqrt_pos.2 B).ne',(Real.sqrt_pos.2 C).ne'] <;>ring

theorem actual_monic_norm_formula{N p:ℕ}(hp:0<p)(hN:p≤N):monicNorm N p=
 (p:ℝ)^2/(particleNorm N p).re:=by
 rw [monicNorm,projection_norm hN hp]
 have H:particleNorm N p=((particleNorm N p).re:ℂ):=by
  have Z:=congrArg Complex.im (norm_real N p)
  simp at Z
  apply Complex.ext <;>simp <;>linarith
 rw [H,show (p:ℂ)^2=(((p:ℝ)^2:ℝ):ℂ) by push_cast;rfl,←Complex.ofReal_div,Complex.ofReal_re]
 simp

#print axioms actual_monic_raising
#print axioms exact_adjacent_SPO_cubic
#print axioms actual_unit_adjacent_SPO
#print axioms actual_monic_norm_formula
end AdS5CFT4.Protected.OneBridge
