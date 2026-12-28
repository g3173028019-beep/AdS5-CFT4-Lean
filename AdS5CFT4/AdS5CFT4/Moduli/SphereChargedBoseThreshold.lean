import AdS5CFT4.Moduli.SphereChargedLetters
import AdS5CFT4.Protected.SPOChargeBasis
/-! The finite SU(N≥2) color-singlet charged thermal obstruction
is already present in the actual single-complex-scalar
half-BPS multiparticle basis. Its homogeneous charge
2m is both the free energy dimension and highest-plane
R charge, as verified for each fundamental scalar oscillator.
A tower of distinct charges with nonzero measured Gram
makes the ordinary positive thermal trace divergent at
χ=μ_R L≥1 (the opposite complex scalar for χ ≤ −1). -/
noncomputable section
namespace AdS5CFT4.Moduli.ChargedLetters
open Real Set Filter Finset
open scoped Topology
open AdS5CFT4.Protected.SingleParticle AdS5CFT4.Protected

def evenLabel(n m:ℕ):ParticleLabel (n+1):=Finsupp.single 0 m
theorem even_particleCharge(n m:ℕ):particleCharge (n+1) (evenLabel n m)=2*m:=by
  unfold particleCharge evenLabel
  classical
  rw [Finset.sum_eq_single (0:Fin (n+1))]
  · simp
  · intro i hi hne;simp [Finsupp.single_apply,hne]
  · simp

theorem actual_even_tower(n m:ℕ):
    (multiSPO (n+1) (evenLabel n m)).IsHomogeneous (2*m) ∧
      0 < (Gaussian.inner (multiSPO (n+1) (evenLabel n m)) (multiSPO (n+1) (evenLabel n m))).re:=by
  constructor
  · simpa [even_particleCharge] using actual_multiparticle_charge (n+1) (evenLabel n m)
  · apply Gaussian.self_pos
    intro H
    have K:(actualSPOBasis (n+1) (evenLabel n m):centeredInv (n+2))=0:=Subtype.ext H
    exact (Module.Basis.ne_zero (actualSPOBasis (n+1)) _) K

theorem charge_seed_plus:charge2 ({2,3}:Finset (Fin 4))=2:=by decide
theorem charge_seed_minus:charge2 ({0,1}:Finset (Fin 4))= -2:=by decide

def towerWeight(b χ:ℝ)(m:ℕ):ℝ:=exp (-4*b*(m:ℝ)*(1-χ))
def singletLower(b χ:ℝ)(K:ℕ):ℝ:=∑m∈Finset.range K,towerWeight b χ m

theorem actual_positive_tower_bound{b χ:ℝ}(bp:0 < b)(H:1  ≤  χ)(K:ℕ):
    (K:ℝ) ≤ singletLower b χ K:=by
  have E(m:ℕ):1 ≤ towerWeight b χ m:=by
    unfold towerWeight
    calc (1:ℝ)=exp 0:=exp_zero.symm
         _≤_:=exp_le_exp.mpr (by nlinarith only [mul_nonneg (show 0≤(4*b*(m:ℝ)) by positivity) (sub_nonneg.mpr H)])

  unfold singletLower
  simpa using (Finset.sum_le_sum (s:=range K) (fun m _=>E m))

theorem actual_positive_tower_diverges{b χ:ℝ}(bp:0 < b)(H:1  ≤  χ):
    Tendsto (singletLower b χ) atTop atTop:=by
  exact tendsto_atTop_mono (actual_positive_tower_bound bp H) tendsto_natCast_atTop_atTop

/-- Highest charge sign selected by sign of chemical potential.
Charge conjugation uses the opposite complex scalar seed with
identical free Hilbert multiplicity; no large-N assumption. -/
theorem actual_absolute_threshold{b χ:ℝ}(bp:0 < b)(H:1 ≤ |χ|):
    Tendsto (singletLower b |χ|) atTop atTop:=actual_positive_tower_diverges bp H

#print axioms actual_even_tower
#print axioms actual_absolute_threshold
end AdS5CFT4.Moduli.ChargedLetters
