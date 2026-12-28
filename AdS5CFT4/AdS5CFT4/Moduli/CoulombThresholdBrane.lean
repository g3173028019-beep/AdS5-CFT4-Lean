import AdS5CFT4.Moduli.CoulombThresholdUVTotal
/-! Read the large invariant-mass coefficient of the actual finite-color
neutral spectrum as a genuine squared-distance moment of the D3 centers,
using the prior independent stretched-string normalization. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open MultiPhoton StaticForce Real Filter Set Finset
open scoped Topology BigOperators
def centerD3 {N:ℕ}(α g:ℝ)(x:Positions N)(a:Fin N):D3Transverse:=
 branePosition α (fun I=>g*x a I)
def centerD3Moment {N:ℕ}(α g:ℝ)(x:Positions N):ℝ:=
 ∑r:RootPair N,‖centerD3 α g x r.val.2-centerD3 α g x r.val.1‖^2
theorem root_actual_distance{N:ℕ}{α:ℝ}(ap:0<α)(g:ℝ)(x:Positions N)(r:RootPair N):
 rootMass g x r=stringTension α*‖centerD3 α g x r.val.2-centerD3 α g x r.val.1‖:=by
 exact (open_string_mass ap (fun a I=>g*x a I) r.val.1 r.val.2).symm
theorem actual_mass_geometric_moment{N:ℕ}{α:ℝ}(ap:0<α)(g:ℝ)(x:Positions N):
 (∑r:RootPair N,(rootMass g x r)^2)=stringTension α^2*centerD3Moment α g x:=by
 unfold centerD3Moment
 simp_rw [root_actual_distance ap,mul_pow]
 rw [mul_sum]
theorem geometric_first_uv{N:ℕ}{α:ℝ}(ap:0<α)(g:ℝ)(x:Positions N)(c:ℝ):
 Tendsto (fun v=>(actualPairSpectrum g x c v⁻¹-uvConstant (rootMass g x) c)/v)
  (𝓝[>]0) (𝓝 (-(stringTension α^2*centerD3Moment α g x)/(8*π^2))):=by
 simp_rw [actual_spectral_color_read]
 have A:=actual_finite_uv_first (rootMass g x) c
 rw [first_mass_power,actual_mass_geometric_moment ap] at A
 exact A
#print axioms actual_mass_geometric_moment
#print axioms geometric_first_uv
end AdS5CFT4.Moduli.CoulombThreshold
