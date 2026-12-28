import AdS5CFT4.Localization.MagneticChiralPole
/-! Actual U(N) fundamental magnetic orbit with the selected
Hermite-normal-ordered north-pole wave. The independent electric
observable is the previously measured arbitrary-state Wilson mixed
integral; its finite exponential character is integrated only once.
The overall charge-J phase is explicit, at arbitrary positive
coupling and theta for the specified pole convention. -/
open Finset MeasureTheory Real UpperHalfPlane
open scoped BigOperators UpperHalfPlane MatrixGroups
noncomputable section
namespace AdS5CFT4.Localization.MagneticChiral
open MinusculeMagnet

lemma z_nonzero(τ:ℍ):z τ≠0:=by
  unfold z
  apply mul_ne_zero
  · exact_mod_cast (sqrt_pos.2 (div_pos pi_pos τ.im_pos)).ne'
  · intro H
    have P:=congrArg Complex.im H
    simp at P
    exact τ.im_pos.ne' P
lemma S_strength(τ:ℍ):sqrt (π/(ModularGroup.S • τ).im)=‖z τ‖:=by
  rw [DyonicCircle.S_parameter,←phase_norm,sqrt_sq (norm_nonneg _)]
lemma single_exp{N:ℕ}(j:Fin N)(r:ℝ)(x:cartan N):
    (∑i,r*singleSource j 1 i*x i)=r*x j:=by
  unfold singleSource
  simp [mul_ite,ite_mul]
lemma single_density{N:ℕ}(ν:Fin N→ℕ)(j:Fin N)(r:ℝ)(x:cartan N):
    electricPoleDensity ν (fun i↦r*singleSource j 1 i) x=
      exp (r*x j)*ChiralArbitrary.localWave ν x:=by
  unfold electricPoleDensity
  rw [single_exp]
theorem sum_electric{N:ℕ}(ν:Fin N→ℕ)(r:ℝ):
    (∑j:Fin N,electricPole ν (fun i↦r*singleSource j 1 i))=
      ∫x,ChiralArbitrary.localWave ν x*(∑j:Fin N,exp (r*x j)) ∂weylMeasure N:=by
  unfold electricPole
  rw [←integral_finsetSum univ (fun j _↦electric_pole_L1 ν (fun i↦r*singleSource j 1 i))]
  apply integral_congr_ae
  filter_upwards with x
  simp_rw [single_density,mul_comm (exp _) (ChiralArbitrary.localWave ν x)]
  rw [mul_sum]

def magneticOrbit{N:ℕ}(ν:Fin N→ℕ)(τ:ℍ):ℂ:=
  (∑j:Fin N,magneticPole ν (singleSource j 1) (z τ))/(partition N:ℂ)
theorem mixed_orbit{N:ℕ}(ν:Fin N→ℕ)(τ:ℍ)(J:ℕ)
    (G:(∑i,ν i)=(∑i:Fin N,i.val)+J):
    magneticOrbit ν τ=
      (z τ/(‖z τ‖:ℂ))^J*(ChiralArbitrary.mixed ν (sqrt (π/(ModularGroup.S • τ).im)):ℂ):=by
  unfold magneticOrbit ChiralArbitrary.mixed
  simp_rw [physical_pole_phase ν _ (z τ) (z_nonzero τ) J G]
  rw [←mul_sum,←Complex.ofReal_sum,sum_electric ν ‖z τ‖,S_strength,Complex.ofReal_div,mul_div_assoc]
#print axioms sum_electric
#print axioms mixed_orbit
end AdS5CFT4.Localization.MagneticChiral
