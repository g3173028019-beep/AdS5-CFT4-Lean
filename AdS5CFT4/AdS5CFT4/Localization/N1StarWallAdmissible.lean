import AdS5CFT4.Localization.N1StarWallDictionary
/-! The explicit saturated profile belongs to the entire
differentiable/integrable boundary W class in the lower bound,
including the actual flux integrability, rather than only a
formal asymptotic comparison. -/
noncomputable section
open Real Filter MeasureTheory Matrix
open scoped Topology
namespace AdS5CFT4.Localization.N1StarWall
open RankJumpNahm N1StarPotential
open BetaSuperpotential (norm2 D)
def wallFlux(k:ℕ)(c x:ℝ):ℝ:=
  flux (c:ℂ) (wallField c x (X k)) (wallField c x (Y k)) (wallField c x (Z k))
      (wallVelocity c x (X k)) (wallVelocity c x (Y k)) (wallVelocity c x (Z k))
theorem saturates(k:ℕ)(g c x:ℝ):
    density k g c x=-(4*Real.sqrt 2/g^2)*wallFlux k c x:=by
  unfold density wallFlux
  rw [actual_wall_square,wall_gradient]
  rw [show D (wallField c x (X k)) (wallField c x (Y k)) (wallField c x (Z k))=0 from
    ray_D k c (profile (mass c) x)]
  rw [(BetaSuperpotential.norm_zero _).mpr (rfl : (0:RankJumpNahm.M k)=0)]
  ring
theorem integrable_flux(k:ℕ){g c:ℝ}(G:0<g)(C:0<c):Integrable (wallFlux k c):=by
  have F:-(4*Real.sqrt 2/g^2)≠0:=neg_ne_zero.mpr (by positivity)
  have T:wallFlux k c=(fun x↦(1/(-(4*Real.sqrt 2/g^2)))*density k g c x):=by
    funext x
    rw [saturates]
    field_simp [F]
  rw [T]
  exact (density_integrable k g C).const_mul _
theorem wall_Wleft(k:ℕ){c:ℝ}(C:0<c):
    Tendsto (fun x↦(W (c:ℂ) (wallField c x (X k)) (wallField c x (Y k)) (wallField c x (Z k))).re)
      atBot (𝓝 0):=by
  have M:0 < mass c:=by unfold mass;positivity
  convert (prim_left M).const_mul (-c^3*spinWeight k) using 1
  · exact funext (wall_Wre k c)
  · simp
theorem wall_Wright(k:ℕ){c:ℝ}(C:0<c):
    Tendsto (fun x↦(W (c:ℂ) (wallField c x (X k)) (wallField c x (Y k)) (wallField c x (Z k))).re)
      atTop (𝓝 (-c^3*spinWeight k/6)):=by
  have M:0 < mass c:=by unfold mass;positivity
  convert (prim_right M).const_mul (-c^3*spinWeight k) using 1
  · exact funext (wall_Wre k c)
  · ring
theorem wall_rays{k:ℕ}{c:ℝ}(C:0<c)(T:RankJumpNahm.M k)(i j:Fin k):
    Tendsto (fun t↦wallField c t T i j) atBot (𝓝 0) ∧
    Tendsto (fun t↦wallField c t T i j) atTop (𝓝 (ray c 1 T i j)):=by
  have M:0 < mass c:=by unfold mass;positivity
  have H:Continuous (fun f:ℝ↦ray c f T i j):=by unfold ray; simp only [Matrix.smul_apply,smul_eq_mul];fun_prop
  constructor
  · convert (H.continuousAt (x:=0)).tendsto.comp (profile_left M) using 1 <;> simp [Function.comp_def,wallField,ray]
  · exact (H.continuousAt (x:=1)).tendsto.comp (profile_right M)
#print axioms integrable_flux
#print axioms wall_Wleft
#print axioms wall_Wright
#print axioms wall_rays
end AdS5CFT4.Localization.N1StarWall
