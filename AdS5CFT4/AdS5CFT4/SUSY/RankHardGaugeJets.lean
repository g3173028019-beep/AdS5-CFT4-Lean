import AdS5CFT4.SUSY.RankHardGaugeExact
/-! Actual coordinate derivatives underlying the previous radial
gauge-exact intertwiner. These scalar identities hold for every
component of an actual fixed finite-dimensional colour-linear
map L_i; no independent derivatives of L_i are introduced. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankHard
open Complex Filter Set
open scoped Topology
def invZ(t:ℝ):ℂ:=(t:ℂ)⁻¹
lemma inv_jet{z:ℝ}(Z:0<z):HasDerivAt invZ (-(invZ z)^2) z:=by
 have H:HasDerivAt (fun t:ℝ=>t⁻¹) (-(z⁻¹)^2) z:=by
  convert hasDerivAt_inv Z.ne' using 1 <;>ring
 convert H.ofReal_comp using 1 <;>simp [invZ] <;>first | rfl | ring
def gscalar(f:ℝ→ℂ)(z:ℝ):ℂ:=I*invZ z*f z
def gfirst(f u:ℝ→ℂ)(z:ℝ):ℂ:=I*(invZ z*u z-(invZ z)^2*f z)
theorem actual_gauge_first(f:ℝ→ℂ)(u:ℂ){z:ℝ}(Z:0<z)(H:HasDerivAt f u z):
 HasDerivAt (gscalar f) (I*(invZ z*u-(invZ z)^2*f z)) z:=by
 unfold gscalar
 apply (((inv_jet Z).const_mul I).mul H).congr_deriv
 ring
theorem actual_gauge_second(f df:ℝ→ℂ)(dd:ℂ){z:ℝ}(Z:0<z)
 (H:∀t:ℝ,0<t→HasDerivAt f (df t) t)(D:HasDerivAt df dd z):
 HasDerivAt (deriv (gscalar f))
   (I*(invZ z*dd-2*(invZ z)^2*df z+2*(invZ z)^3*f z)) z:=by
 have E:deriv (gscalar f)=ᶠ[𝓝 z] gfirst f df:=by
  filter_upwards [eventually_gt_nhds Z] with t T
  exact (actual_gauge_first f (df t) T (H t T)).deriv
 have K:=inv_jet Z
 have J:HasDerivAt (fun t=>invZ t*df t) _ z:=K.mul D
 have B:HasDerivAt (fun t=>(invZ t)^2*f t) _ z:=(K.pow 2).mul (H z Z)
 unfold gfirst at E
 apply ((((J.sub B).const_mul I)).congr_of_eventuallyEq E).congr_deriv
 simp only [Pi.pow_apply]
 ring
theorem actual_ghost_potential_derivative(f:ℝ→ℂ)(u:ℂ){z:ℝ}(Z:0<z)
 (H:HasDerivAt f u z):
 HasDerivAt (fun t=>(invZ t)^2*f t) ((invZ z)^2*u-2*(invZ z)^3*f z) z:=by
 apply (((inv_jet Z).pow 2).mul H).congr_deriv
 simp only [Pi.pow_apply]
 ring
#print axioms inv_jet
#print axioms actual_gauge_first
#print axioms actual_gauge_second
#print axioms actual_ghost_potential_derivative
end AdS5CFT4.SUSY.RankHard
