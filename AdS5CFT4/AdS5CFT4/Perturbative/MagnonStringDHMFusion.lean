import AdS5CFT4.Perturbative.MagnonStringCharges
import AdS5CFT4.Perturbative.BESDHMPhaseReadout
/-! # Genuine physical exterior BES dressing of two arbitrary strings.
The independently proved DHM Cauchy integral and its full absolutely
convergent coefficient series are valid on every constituent link of
the selected real-centre exterior strings. Finite fusion of their actual
four-term phases telescopes exactly; hence the compound scalar dressing
is the original exterior endpoint dressing, not an assigned new phase.
No mirror continuation or cut crossing is used. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonString
open Complex Finset BES
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
theorem extPhase_fused(g ℓ:ℝ)(Q R:ℕ)(x y:ℕ→ℂ):
    (∑ j∈range Q,∑ k∈range R,extPhase g ℓ (x j) (x (j+1)) (y k) (y (k+1)))=
      extPhase g ℓ (x 0) (x Q) (y 0) (y R):=by
  have A (j:ℕ):(∑ k∈range R,extPhase g ℓ (x j) (x (j+1)) (y k) (y (k+1)))=
      extPhase g ℓ (x j) (x (j+1)) (y 0) (y R):=by
    let F (k:ℕ):ℂ:=exteriorDHM g ℓ (x j) (y k)-exteriorDHM g ℓ (x (j+1)) (y k)
    have E (k:ℕ):extPhase g ℓ (x j) (x (j+1)) (y k) (y (k+1))=F (k+1)-F k:=by unfold extPhase F;ring
    simp_rw [E]
    rw [sum_range_sub]
    unfold F extPhase
    ring
  simp_rw [A]
  let F (j:ℕ):ℂ:=exteriorDHM g ℓ (x j) (y R)-exteriorDHM g ℓ (x j) (y 0)
  have E (j:ℕ):extPhase g ℓ (x j) (x (j+1)) (y 0) (y R)=F j-F (j+1):=by unfold extPhase F;ring
  simp_rw [E]
  rw [sum_range_sub']
  unfold F extPhase;ring
theorem exterior_charge_readout(g ℓ v w:ℝ)(Q R:ℕ)(G:0<g)(V:2*g<v)(W:2*g<w):
    HasSum (fun k:ℕ×ℕ=>(allCoefficient g k.1 k.2:ℂ)*
      highCharge k.1 (xLink g v Q 0) (xLink g v Q Q)*
      highCharge k.2 (xLink g w R 0) (xLink g w R R))
      (∑ j∈range Q,∑ k∈range R,extPhase g ℓ (xLink g v Q j) (xLink g v Q (j+1))
        (xLink g w R k) (xLink g w R (k+1))):=by
  rw [extPhase_fused]
  have H:=actual_phase_series g ℓ (xLink g v Q 0) (xLink g v Q Q) (xLink g w R 0) (xLink g w R R)
    (link_spec g v Q 0 G V).1 (link_spec g v Q Q G V).1
    (link_spec g w R 0 G W).1 (link_spec g w R R G W).1
  convert H using 1
  funext k
  unfold highCharge exteriorCharge
  push_cast
  rfl
end AdS5CFT4.Perturbative.MagnonString
#print axioms AdS5CFT4.Perturbative.MagnonString.exterior_charge_readout
