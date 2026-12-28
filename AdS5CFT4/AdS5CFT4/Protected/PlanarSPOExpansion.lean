import AdS5CFT4.Protected.PlanarMonicNorm

/-! Actual expansion of each rank-supported monic SPO in the
fixed-charge cycle-shape basis, and the genuine limit of EVERY
normalized coefficient. The single-particle coefficient tends
to one and every other shape to zero by the previously measured
positive diagonal Gram and its real inverse-column limit;
no formal planar truncation of the operator itself. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle.PlanarMonic
open Matrix MvPolynomial Finset Filter
open AdS5CFT4.Protected.SingleParticle
open AdS5CFT4.Protected.TraceSplit (P tr)
open AdS5CFT4.Protected.OneBridge (monicNorm)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj)
open scoped Classical Topology ComplexConjugate
local instance spoExpFinite(p:ℕ):Fintype (Shape p):=Fintype.ofFinite _
local instance spoExpDec(p:ℕ):DecidableEq (Shape p):=Classical.decEq _

def tracePacket(p N:ℕ)(a:Shape p→ℂ):P N:=∑s:Shape p,C (a s)*traceOf N s
def shapeDelta{p:ℕ}(s:Shape p)(t:Shape p):ℂ:=if t=s then 1 else 0

lemma packet_delta(p N:ℕ)(s:Shape p):tracePacket p N (shapeDelta s)=traceOf N s:=by
 unfold tracePacket
 rw [sum_eq_single s]
 · simp [shapeDelta]
 · intro t ht hne;simp [shapeDelta,hne]
 · simp

def normScale(p N:ℕ):ℂ:=((monicNorm N p/(N:ℝ)^p:ℝ):ℂ)
def monicCoeff(p N:ℕ)(s:Shape p):ℂ:=normScale p N*dualCoeff p N s


lemma monic_norm_complex{p N:ℕ}(hp:0<p)(hN:p≤N):
 (monicNorm N p:ℂ)=(p:ℂ)^2/particleNorm N p:=by
 let F:=projectedSingle N p
 have H:conj (Gaussian.inner F F)=Gaussian.inner F F:=inner_conj _ _
 have J:=congrArg Complex.im H
 have I:(Gaussian.inner F F).im=0:=by
  simp only [Complex.conj_im] at J
  linarith
 have K:((Gaussian.inner F F).re:ℂ)=Gaussian.inner F F:=by
  apply Complex.ext <;>simp [I]
 unfold monicNorm
 change ((Gaussian.inner F F).re:ℂ)=_
 rw [K]
 exact projection_norm hN hp

theorem exact_monic_packet{p N:ℕ}(hp:2≤p)(hN:p≤N)(hdet:(gramScale p N).det≠0):
 tracePacket p N (monicCoeff p N)=projectedSingle N p:=by
 calc
  _=C (normScale p N)*dualPoly p N:=by
   unfold tracePacket monicCoeff dualPoly
   rw [mul_sum]
   apply sum_congr rfl;intro i hi
   rw [map_mul];ring
  _=_:=by
   rw [dualPoly_exact hp hN hdet,projectedSingle,normScale,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
      monic_norm_complex (by omega) hN,←mul_assoc,←map_mul]
   congr 2
   field_simp [norm_ne hN (by omega),show (N:ℂ)≠0 by exact_mod_cast (show N≠0 by omega),
      show (p:ℂ)≠0 by exact_mod_cast (show p≠0 by omega)]

lemma dual_coeff_all_limit(p:ℕ)(hp:2≤p)(s:Shape p):
 Tendsto (fun N:ℕ=>dualCoeff p N s) atTop (𝓝 (if s=singleShape p then (p:ℂ)⁻¹ else 0)):=by
 by_cases h:s=singleShape p
 · subst s;simpa using actual_dual_coefficient_limit p hp
 · have H:Continuous (fun A:Matrix (Shape p) (Shape p) ℂ=>A s (singleShape p)):=continuous_apply_apply _ _
   have E:=H.continuousAt.tendsto.comp (gram_inverse_limit p)
   change Tendsto (fun N=>dualCoeff p N s) atTop (𝓝 (((limitGram p)⁻¹) s (singleShape p))) at E
   rw [limitGram,Matrix.inv_diagonal,Matrix.diagonal_apply_ne _ h] at E
   simpa [h] using E

theorem monic_coeff_limit(p:ℕ)(hp:2≤p)(s:Shape p):
 Tendsto (fun N:ℕ=>monicCoeff p N s) atTop (𝓝 (shapeDelta (singleShape p) s)):=by
 have B: Tendsto (normScale p) atTop (𝓝 (p:ℂ)):=by
  have H:=Complex.continuous_ofReal.continuousAt.tendsto.comp (actual_fixed_charge_monic_limit p hp)
  change Tendsto (fun N:ℕ=>((monicNorm N p/(N:ℝ)^p:ℝ):ℂ)) atTop (𝓝 (p:ℂ))
  simpa [Function.comp_def] using H
 have E:=B.mul (dual_coeff_all_limit p hp s)
 by_cases h:s=singleShape p
 · simp only [if_pos h,shapeDelta,monicCoeff] at E ⊢
   rwa [mul_inv_cancel₀ (show (p:ℂ)≠0 by exact_mod_cast (show p≠0 by omega))] at E
 · simpa [shapeDelta,monicCoeff,h] using E

#print axioms exact_monic_packet
#print axioms monic_coeff_limit
end AdS5CFT4.Protected.SingleParticle.PlanarMonic
