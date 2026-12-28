import AdS5CFT4.Protected.SingleParticleRiesz
import AdS5CFT4.Protected.SingleParticleProjection
/-! The historical genuine all-Young Gaussian metric and its explicit
Riesz sum are now connected to the actual monic SPO projection
defined independently through the full measured inverse Gram.
This is an exact finite-color spectral formula, with no planar or
Schur-character formula assumed for the point evaluations. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (P)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj)
open AdS5CFT4.Moduli.LLM.Edge (field)
open AdS5CFT4.Moduli.LLM.Radial (contentNorm)
open AdS4CFT3.D4FluxActualSingleFlavorFixedSector (Labels)
open scoped Classical ComplexConjugate

theorem actual_riesz_is_particle(N J:ℕ):riesz N J=particle N J:=by
 let R:GramHom N J:=⟨riesz N J,riesz_in_hom N J⟩
 have E:R=inverseGramVector N J:=by
   apply gram_injective N J
   ext m
   change Gaussian.inner (gramBasis N J m).val (riesz N J)=
     Gaussian.inner (gramBasis N J m).val (particle N J)
   calc _=conj (Gaussian.inner (riesz N J) (gramBasis N J m).val):=(inner_conj _ _).symm
        _=conj (value N J (gramBasis N J m).val):=by rw [reproduces (gramBasis N J m)]
        _=_:=by rw [←pair_basis,inner_conj]
 exact congrArg Subtype.val E

def youngInverseNorm(N J:ℕ):ℂ:=
 ∑m:Labels N J,conj (value N J (field m.val)/contentNorm m.val)*value N J (field m.val)

theorem actual_particle_spectral_norm(N J:ℕ):particleNorm N J=youngInverseNorm N J:=by
 unfold particleNorm youngInverseNorm
 rw [←actual_riesz_is_particle,measured_norm]

/-- Exact finite rank monic SPO norm as a literal sum of measured
inverse Young norms weighted by the actual point evaluation. -/
theorem monic_exact_spectral_norm{N J:ℕ}(hN:J≤N)(hJ:0<J):
 Gaussian.inner (projectedSingle N J) (projectedSingle N J)= (J:ℂ)^2/youngInverseNorm N J:=by
 rw [projection_norm hN hJ,actual_particle_spectral_norm]

lemma inverse_norm_positive{N J:ℕ}(hN:J≤N)(hJ:0<J):0<(youngInverseNorm N J).re:=by
 rw [←actual_particle_spectral_norm]
 exact norm_pos hN hJ

#print axioms actual_riesz_is_particle
#print axioms monic_exact_spectral_norm
end AdS5CFT4.Protected.SingleParticle
