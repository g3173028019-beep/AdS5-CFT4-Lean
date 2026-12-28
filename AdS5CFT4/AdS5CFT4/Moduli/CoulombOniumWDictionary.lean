import AdS5CFT4.Moduli.CoulombOniumPhysicalMeasure
import AdS5CFT4.Moduli.CoulombOniumRadialReduction
import AdS5CFT4.Moduli.CoulombStaticPotential
import AdS5CFT4.Moduli.CoulombDecayMass
/-! Selected leading massive W–anti-W Coulomb Hamiltonian, with the
actual finite-color photon and scalar exchange coupling and the
independent physical W mass. This is a two-particle NR model:
annihilation, radiation, short-distance relativistic corrections
and higher-coupling corrections are deliberately outside it. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombOnium
open AdS5CFT4.Moduli.StaticForce Real Set
def kappa(g:ℝ):ℝ:=g^2/π
def reducedMass(M:ℝ):ℝ:=M/2
theorem opposite_W_actual_potential{N:ℕ}(g:ℝ)(x:Positions N){a b:Fin N}
 (ne:a≠b)(sep:displacement x a b≠0){X:Space}(Xn:X≠0):
 potential g x a b b a X= -kappa g/radius X:=by
 rw [opposite_root_attraction g x ne sep Xn,radius_norm]
 unfold kappa
 ring
theorem actual_W_binding{N:ℕ}(g:ℝ)(x:Positions N)(a b:Fin N):
 energy0 (reducedMass (physicalMass g x a b)) (kappa g)=
   -(physicalMass g x a b)*g^4/(4*π^2):=by
 unfold energy0 reducedMass kappa
 ring
def totalOniumEnergies(M κ:ℝ):Set ℝ:=
 {E | ∃e∈normalizedRadialEnergies (reducedMass M) κ,E=2*M+e}
theorem actual_W_ground_least{N:ℕ}{g:ℝ}(gp:0<g)(x:Positions N){a b:Fin N}
 (sep:displacement x a b≠0):
 IsLeast (totalOniumEnergies (physicalMass g x a b) (kappa g))
  (2*physicalMass g x a b-(physicalMass g x a b)*g^4/(4*π^2)):=by
 have M:0<physicalMass g x a b:=by
  rw [physical_mass_exact gp]
  exact mul_pos gp (sqrt_pos.mpr (mass_pos sep))
 have P:0<reducedMass (physicalMass g x a b):=by unfold reducedMass;positivity
 have K:0<kappa g:=by unfold kappa;positivity
 have L:=actual_radial_ground_least P K
 have E:=actual_W_binding g x a b
 refine ⟨⟨_,L.1,?_⟩,?_⟩
 · rw [E]
   ring
 · rintro Z ⟨e,he,rfl⟩
   have H:=L.2 he
   rw [E] at H
   have J:-(physicalMass g x a b*g^4/(4*π^2))≤e:=by simpa [neg_mul,neg_div] using H
   rw [sub_eq_add_neg]
   exact add_le_add le_rfl J
theorem actual_ground_below_twoW{N:ℕ}{g:ℝ}(gp:0<g)(x:Positions N){a b:Fin N}
 (sep:displacement x a b≠0):
 2*physicalMass g x a b-(physicalMass g x a b)*g^4/(4*π^2)<2*physicalMass g x a b:=by
 have M:0<physicalMass g x a b:=by
  rw [physical_mass_exact gp]
  exact mul_pos gp (sqrt_pos.mpr (mass_pos sep))
 have B:0<(physicalMass g x a b)*g^4/(4*π^2):=by positivity
 linarith only [B]
def bohrRadius(M g:ℝ):ℝ:=1/(reducedMass M*kappa g)
theorem actual_W_bohr_scale{M g:ℝ}(mp:0<M)(gp:0<g):
 bohrRadius M g=2*π/(M*g^2):=by
 unfold bohrRadius reducedMass kappa
 field_simp [mp.ne',gp.ne',pi_ne_zero]
 <;>ring
#print axioms opposite_W_actual_potential
#print axioms actual_W_ground_least
#print axioms actual_ground_below_twoW
end AdS5CFT4.Moduli.CoulombOnium
