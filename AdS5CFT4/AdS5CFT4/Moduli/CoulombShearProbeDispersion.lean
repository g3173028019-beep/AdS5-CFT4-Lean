import AdS5CFT4.Moduli.CoulombShearProbeReadout
/-! Independent geometric readout from the low-momentum coefficient
of the selected, genuinely four-subtracted massive shear response.
Q⁸ means q⁴ with q=Q². -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombShear
open CoulombThreshold StaticForce MultiPhoton Real MeasureTheory Finset Set Filter
open scoped BigOperators Topology

def probeShearSubtracted{N:ℕ}(g:ℝ)(x:Positions (N+1))(B:RootPair (N+1)→FullScalarFrame)(q:ℝ):ℝ:=
 ∫s:ℝ,probeShearSpectrum g x B s*((s+q)⁻¹-s⁻¹+q/s^2-q^2/s^3+q^3/s^4)

theorem actual_probe_shear_subtracted{N:ℕ}{g:ℝ}(gp:0<g)(x:Positions (N+1))
 (sep:∀a:Fin N,rootD x (probePairIndex a)≠0)(B:RootPair (N+1)→FullScalarFrame)
 {q:ℝ}(hq:0≤q):
 probeShearSubtracted g x B q=∑a:Fin N,5*(∫s:ℝ,fourSubtracted (probeMass g x a) q s):=by
 have A(a:Fin N):Integrable (fourSubtracted (probeMass g x a) q):=by
  have E:=funext (actual_four_factor (actual_probe_mass_pos gp x sep a) hq)
  rw [E]
  exact (shear_dispersion_integrable (actual_probe_mass_pos gp x sep a) hq).const_mul _
 have E:(fun s:ℝ=>probeShearSpectrum g x B s*((s+q)⁻¹-s⁻¹+q/s^2-q^2/s^3+q^3/s^4))=
   fun s:ℝ=>∑a:Fin N,5*fourSubtracted (probeMass g x a) q s:=by
  funext s
  rw [actual_probe_shear_spectrum,mul_sum,sum_mul]
  apply sum_congr rfl;intro a _
  unfold fourSubtracted
  ring
 unfold probeShearSubtracted
 rw [E,integral_finsetSum _ (fun a _=>(A a).const_mul _)]
 simp only [integral_const_mul]

theorem actual_probe_shear_dispersion_limit {N:ℕ}{g:ℝ}(gp:0<g)(x:Positions (N+1))
 (sep:∀a:Fin N,rootD x (probePairIndex a)≠0)(B:RootPair (N+1)→FullScalarFrame):
 Tendsto (fun q:ℝ=>probeShearSubtracted g x B q/q^4) (𝓝[>]0) (𝓝 (probeShearInverse g x B)):=by
 have H:=finite_uv_limit (univ:Finset (Fin N))
  (fun a q=>5*((∫s:ℝ,fourSubtracted (probeMass g x a) q s)/q^4))
  (fun a=>5*shearFourth (probeMass g x a))
  (fun a _=>(actual_four_subtracted_coefficient (actual_probe_mass_pos gp x sep a)).const_mul 5)
 have E:(∑a:Fin N,5*shearFourth (probeMass g x a))=probeShearInverse g x B:=by
  rw [(actual_probe_shear_inverse gp x sep B).2]
  unfold shearFourth
  apply sum_congr rfl;intro a _
  ring
 rw [E] at H
 apply H.congr'
 filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with q hq
 have P:0<q:=hq
 rw [actual_probe_shear_subtracted gp x sep B P.le,sum_div]
 apply sum_congr rfl;intro a _
 ring

theorem actual_D3_from_low_shear {N:ℕ}{α g gs:ℝ}(ap:0<α)(gp:0<g)
 (x:Positions (N+1))(sep:∀a:Fin N,rootD x (probePairIndex a)≠0)
 (B:RootPair (N+1)→FullScalarFrame)(hInf:ℝ):
 Tendsto (fun q:ℝ=>(12096*gs/(π*α^2))*(probeShearSubtracted g x B q/q^4)) (𝓝[>]0)
  (𝓝 (multiWarp hInf (fun j:Fin N=>centerD3 α g x j.succ) (fun _=>d3Charge gs α 1)
   (centerD3 α g x 0)-hInf)):=by
 rw [actual_warp_from_shear ap gp x sep B]
 exact (actual_probe_shear_dispersion_limit gp x sep B).const_mul _

#print axioms actual_probe_shear_dispersion_limit
#print axioms actual_D3_from_low_shear
end AdS5CFT4.Moduli.CoulombShear
