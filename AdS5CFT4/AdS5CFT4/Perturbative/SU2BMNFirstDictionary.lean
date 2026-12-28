import AdS5CFT4.Perturbative.SU2BMNFirstEnergy
import AdS5CFT4.Perturbative.NearBMNFiniteBoxFeedback

/-! Match the actual selected sphere-SU2 two-impurity asymptotic
Bethe-Yang branch to the independent finite-circle sphere string
quartic matrix element / length feedback, with the same R charge J.
No assumption equating the two Hamiltonians. Worldsheet higher-order
control is conditional exactly as in physical_selected_energy_shift. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real BES MagnonRep Filter Set
open AdS5CFT4.Perturbative.NearBMN.FiniteBox
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem physical_sphere_bmn_frequency(ell:ℝ)(n:ℕ):
    boxOmega (2*sphereBMNP ell n)=bmnEnergy (sphereBMNP ell n):=by
  unfold boxOmega bmnEnergy
  congr 1
  ring

theorem actual_sphere_BMN_quantum_classical_dictionary{ell K:ℝ}{n:ℕ}
    {P:ℕ→ℝ}(E:0<ell)(N:0<n)
    (B:∀ᶠ J in atTop,sphereBMNRoot ell J n K (P J))
    (a:ℝ)(H r:ℕ→ℝ)
    (hh:Tendsto H atTop (𝓝 (2*boxOmega (2*sphereBMNP ell n))))
    (hr:Tendsto (fun J:ℕ=>r J/(J:ℝ)⁻¹) atTop (𝓝 0))
    (hEq:∀ᶠ J:ℕ in atTop,H J=
      2*boxOmega (movingMomentum a (2*sphereBMNP ell n) (J:ℝ)⁻¹ (H J))+
      movingInteraction a (2*sphereBMNP ell n) (J:ℝ)⁻¹ (H J)+r J):
    Tendsto (fun J:ℕ=>(J:ℝ)*(2*energy (sphereBMNg ell J) (P J/sphereBMNg ell J)-H J)) atTop (𝓝 0):=by
  let p:=sphereBMNP ell n
  have he:Tendsto (fun J:ℕ=>(J:ℝ)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hn:∀ᶠ J:ℕ in atTop,(J:ℝ)⁻¹≠0:=by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with J J0
    exact inv_ne_zero (Nat.cast_ne_zero.mpr J0.ne')
  have W:=physical_selected_energy_shift a (2*p) (fun J:ℕ=>(J:ℝ)⁻¹) H r he hn hh hr hEq
  rw [physical_sphere_bmn_frequency,show -2*(2*p)^2 = -8*p^2 by ring] at W
  have G:=actual_sphere_BMN_energy_first E N B
  have T:=G.sub W
  rw [sub_self] at T
  apply T.congr
  intro J
  change (J:ℝ)*(2*energy (sphereBMNg ell J) (P J/sphereBMNg ell J)-2*bmnEnergy p)-
    ((H J-2*bmnEnergy p)/(J:ℝ)⁻¹)=_
  rw [div_inv_eq_mul]
  ring

#print axioms actual_sphere_BMN_quantum_classical_dictionary
end AdS5CFT4.Perturbative.BetheFiniteG
