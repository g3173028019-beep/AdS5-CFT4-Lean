import AdS5CFT4.Moduli.CoulombThresholdDispersion
import AdS5CFT4.Moduli.CoulombThresholdWarpRead
/-! True twice-subtracted Euclidean response of the selected
probe trace, with q=Q². Its coefficient of q² equals the physical
D3 harmonic value in the independent normalization already checked. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open StaticForce MultiPhoton Real Filter Set MeasureTheory Finset
open scoped Topology BigOperators
def probeSubtractedResponse{N:ℕ}(g:ℝ)(x:Positions (N+1))(B:RootPair (N+1)→FullScalarFrame)(q:ℝ):ℝ:=
 ∫s:ℝ,probeSpectrum g x B s*((s+q)⁻¹-s⁻¹+q/s^2)
theorem actual_probe_subtracted_sum{N:ℕ}{g:ℝ}(gp:0<g)(x:Positions (N+1))
 (sep:∀a:Fin N,rootD x (probePairIndex a)≠0)(B:RootPair (N+1)→FullScalarFrame){q:ℝ}(hq:0≤q):
 probeSubtractedResponse g x B q=∑a:Fin N,5*(∫s:ℝ,doubleSubtracted (probeMass g x a) q s):=by
 have A(a:Fin N):Integrable (doubleSubtracted (probeMass g x a) q):=by
  have E:doubleSubtracted (probeMass g x a) q=fun s=>q^2*dispersionKernel (probeMass g x a) q s:=
    funext (actual_dispersion_factor (actual_probe_mass_pos gp x sep a) hq)
  rw [E]
  exact (dispersion_integrable (actual_probe_mass_pos gp x sep a) hq).const_mul _
 have E:(fun s:ℝ=>probeSpectrum g x B s*((s+q)⁻¹-s⁻¹+q/s^2))=
   fun s:ℝ=>∑a:Fin N,5*doubleSubtracted (probeMass g x a) q s:=by
  funext s
  rw [actual_probe_spectrum,mul_sum,sum_mul]
  apply sum_congr rfl;intro a _
  unfold doubleSubtracted
  ring
 unfold probeSubtractedResponse
 rw [E,integral_finsetSum _ (fun a _=>(A a).const_mul _)]
 simp only [integral_const_mul]
theorem actual_probe_dispersion_limit{N:ℕ}{g:ℝ}(gp:0<g)(x:Positions (N+1))
 (sep:∀a:Fin N,rootD x (probePairIndex a)≠0)(B:RootPair (N+1)→FullScalarFrame):
 Tendsto (fun q:ℝ=>probeSubtractedResponse g x B q/q^2) (𝓝[>]0) (𝓝 (probeInverseMoment g x B)):=by
 have H:=finite_uv_limit (univ:Finset (Fin N))
  (fun a q=>5*((∫s:ℝ,doubleSubtracted (probeMass g x a) q s)/q^2))
  (fun a=>5*spectralSecond (probeMass g x a))
  (fun a _=>(actual_double_subtracted_coefficient (actual_probe_mass_pos gp x sep a)).const_mul 5)
 have E:(∑a:Fin N,5*spectralSecond (probeMass g x a))=probeInverseMoment g x B:=by
  rw [(actual_probe_inverse_moment gp x sep B).2]
  unfold spectralSecond
  apply sum_congr rfl;intro a _
  ring
 rw [E] at H
 apply H.congr'
 filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with q hq
 have P:0<q:=hq
 rw [actual_probe_subtracted_sum gp x sep B P.le,sum_div]
 apply sum_congr rfl;intro a _
 ring
theorem actual_D3_from_low_q{N:ℕ}{α g gs:ℝ}(ap:0<α)(gp:0<g)
 (x:Positions (N+1))(sep:∀a:Fin N,rootD x (probePairIndex a)≠0)
 (B:RootPair (N+1)→FullScalarFrame)(hInf:ℝ):
 Tendsto (fun q:ℝ=>(48*gs/(π*α^2))*(probeSubtractedResponse g x B q/q^2)) (𝓝[>]0)
  (𝓝 (multiWarp hInf (fun j:Fin N=>centerD3 α g x j.succ) (fun _=>d3Charge gs α 1)
   (centerD3 α g x 0)-hInf)):=by
 rw [actual_warp_from_inverse_spectrum ap gp x sep B]
 exact (actual_probe_dispersion_limit gp x sep B).const_mul _
#print axioms actual_probe_dispersion_limit
#print axioms actual_D3_from_low_q
end AdS5CFT4.Moduli.CoulombThreshold
