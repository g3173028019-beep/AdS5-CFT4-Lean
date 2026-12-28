import AdS5CFT4.Moduli.SU2MonopoleReducedEnergy
/-! Independent reduced radial magnetic flux at infinity in the PS field
side and true spherical-coordinate tangent components used by the
radial energy. The orientation here is negative unit magnetic charge;
the normalized radial tensor flux is measured rather than supplied as a charge label; Cartesian bridge remains pending. -/
noncomputable section
namespace AdS5CFT4.Moduli.SU2Monopole
open Real Matrix Filter Set
open AdS5CFT4.Moduli.D3BornInfeld (Vec)
open scoped Topology BigOperators

theorem spherical_actual_jets(r θ φ:ℝ)(a:Fin 3):
    HasDerivAt (fun s=>sphericalPoint s θ φ a) (sphericalTangent r θ φ 0 a) r∧
    HasDerivAt (fun s=>sphericalPoint r s φ a) (sphericalTangent r θ φ 1 a) θ∧
    HasDerivAt (fun s=>sphericalPoint r θ s a) (sphericalTangent r θ φ 2 a) φ:=by
  fin_cases a
  · refine ⟨?_,?_,?_⟩
    · simpa [sphericalPoint,sphericalTangent] using ((hasDerivAt_id r).mul_const (sin θ)).mul_const (cos φ)
    · simpa [sphericalPoint,sphericalTangent] using ((hasDerivAt_sin θ).const_mul r).mul_const (cos φ)
    · apply ((hasDerivAt_cos φ).const_mul (r*sin θ)).congr_deriv
      norm_num [sphericalTangent]
  · refine ⟨?_,?_,?_⟩
    · simpa [sphericalPoint,sphericalTangent] using ((hasDerivAt_id r).mul_const (sin θ)).mul_const (sin φ)
    · simpa [sphericalPoint,sphericalTangent] using ((hasDerivAt_sin θ).const_mul r).mul_const (sin φ)
    · simpa [sphericalPoint,sphericalTangent] using (hasDerivAt_sin φ).const_mul (r*sin θ)
  · refine ⟨?_,?_,?_⟩
    · simpa [sphericalPoint,sphericalTangent] using (hasDerivAt_id r).mul_const (cos θ)
    · apply ((hasDerivAt_cos θ).const_mul r).congr_deriv
      norm_num [sphericalTangent]
    · simpa [sphericalPoint,sphericalTangent] using (hasDerivAt_const φ (r*cos θ))

def projection(n:Vec)(M:Fin 3→Vec):ℝ:=∑i:Fin 3,∑a:Fin 3,n i*n a*M i a
theorem radial_projection_raw(n:Vec)(A C:ℝ):
    projection n (radialTensor n A C)=A*(AdS5CFT4.Moduli.D3BornInfeld.sq n)^2+
      C*(AdS5CFT4.Moduli.D3BornInfeld.sq n-(AdS5CFT4.Moduli.D3BornInfeld.sq n)^2):=by
  norm_num [projection,radialTensor,δ,AdS5CFT4.Moduli.D3BornInfeld.sq,AdS5CFT4.Moduli.D3BornInfeld.dot,Fin.sum_univ_succ]
  ring
theorem reduced_magnetic_projection {v r:ℝ}(vp:0<v)(rp:0<r)(n:Vec)
    (nn:AdS5CFT4.Moduli.D3BornInfeld.sq n=1):
    projection n (bJet n (gaugeProfile (PSK v) r)
      (gaugeSlope (PSK v r) (-PSK v r*PSH v r) r) r)= -(1-PSK v r^2)/r^2:=by
  have e:bJet n (gaugeProfile (PSK v) r) (gaugeSlope (PSK v r) (-PSK v r*PSH v r) r) r=
      radialTensor n (-(1-PSK v r^2)/r^2) (-PSK v r*PSH v r/r):=by
    funext i a
    rw [raw_magnetic,nn]
    unfold gaugeProfile gaugeSlope radialTensor
    field_simp [rp.ne'];ring
  rw [e,radial_projection_raw,nn];ring

def reducedFlux(v r:ℝ):ℝ:=AdS5CFT4.Moduli.D3BIon.measuredFlux r
  (projection (basis 0) (bJet (basis 0) (gaugeProfile (PSK v) r)
    (gaugeSlope (PSK v r) (-PSK v r*PSH v r) r) r))
theorem reduced_flux_actual {v r:ℝ}(vp:0<v)(rp:0<r):
    reducedFlux v r= -4*π*(1-PSK v r^2):=by
  unfold reducedFlux
  have N:AdS5CFT4.Moduli.D3BornInfeld.sq (basis 0)=1:=by norm_num [AdS5CFT4.Moduli.D3BornInfeld.sq,AdS5CFT4.Moduli.D3BornInfeld.dot,basis,δ]
  rw [reduced_magnetic_projection vp rp _ N,AdS5CFT4.Moduli.D3BIon.measuredFlux_actual]
  field_simp [rp.ne']
theorem reduced_flux_infty {v:ℝ}(vp:0<v):Tendsto (reducedFlux v) atTop (𝓝 (-4*π)):=by
  have h:=(((PSK_infty vp).pow 2).const_sub 1).const_mul (-4*π)
  apply (show Tendsto (fun r=> -4*π*(1-PSK v r^2)) atTop (𝓝 (-4*π)) by simpa using h).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (reduced_flux_actual vp hr).symm
theorem reduced_flux_core {v:ℝ}(vp:0<v):Tendsto (reducedFlux v) (𝓝[>]0) (𝓝 0):=by
  have h:=(((PSK_zero vp).pow 2).const_sub 1).const_mul (-4*π)
  apply (show Tendsto (fun r=> -4*π*(1-PSK v r^2)) (𝓝[>]0) (𝓝 0) by simpa using h).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (reduced_flux_actual vp hr).symm
#print axioms spherical_actual_jets
#print axioms reduced_flux_infty
#print axioms reduced_flux_core
end AdS5CFT4.Moduli.SU2Monopole
