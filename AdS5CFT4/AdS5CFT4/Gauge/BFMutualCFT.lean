import AdS5CFT4.Gauge.BFMutualDictionary
import AdS5CFT4.Protected.S5SpectralCFTCount
/-! The selected scalar comparison is two independent routes:
actual normalized AdS5 bulk Green between hemispheres, and the
unit-normalized CFT lowest-primary bilinear replica prescription.
The latter uses the independently established finite-colour
primitive degree-two flavor count (r+1 colors, r≥1). This
does not establish quantum nonrenormalization or interacting
finite-distance mutual information. -/
noncomputable section
namespace AdS5CFT4.Gauge.BFMutual
open Real Filter Set MeasureTheory
open AdS4CFT3.DistantDiskFLM
open AdS5CFT4.Protected.Witten.BFExchange
open AdS5CFT4.Protected.S5Spectral
open scoped Topology

/-- The physical source normalization cancels only after taking
the actual measured rotated image limit, then extracting the
two-point OPE coefficient with the two inverse field factors. -/
theorem actual_twist_normalization {R z θ φ:ℝ}(hr:0<R)(hz:0<z)(hf:cos (θ-φ)<1):
    Tendsto (fun ε=>green ε (circle R θ) ε (circle R φ)/ε^4/(c^2*z^4))
      (𝓝[>] (0:ℝ))
      (𝓝 (twistFactor 2 c R z/(2-2*cos (θ-φ))^2)):=by
  have C:c≠0:=by unfold c;positivity
  have T:=(normalized_rotated_image hr hf).div_const (c^2*z^4)
  convert T using 1
  unfold twistFactor
  norm_num [rpow_natCast]
  set A:=2-2*cos (θ-φ)
  have B:A≠0:=by dsimp [A];linarith
  field_simp [C,hz.ne',B] <;>ring

def cftCount(r:ℕ)(hr:0<r):ℕ:=
  Module.finrank ℂ (LinearMap.range (primitiveMap (⟨0,hr⟩:Fin r)))
theorem actual_finite_color_count(r:ℕ)(hr:0<r):cftCount r hr=20:=by
  unfold cftCount
  rw [true_finite_color_rank]
  change Module.finrank ℂ (Harmonic 0)=20
  rw [←matching_angular_count,actual_real_multiplicity]

def boundaryScalar(N:ℕ)(r R x:ℝ):ℝ:=
  (N:ℝ)/2*(∫s:ℝ,physicalModular s)*(4*r*R)^4*x^8
lemma exact_boundary_coefficient(N:ℕ)(r R x:ℝ):
    boundaryScalar N r R x=(N:ℝ)*(64/315)*(r*R)^4*x^8:=by
  have B:=m2_minus_two.2
  unfold coefficient at B
  rw [show 2*(2:ℝ)=((4:ℕ):ℝ) by norm_num,rpow_natCast] at B
  unfold boundaryScalar
  simp_rw [actual_modular_kernel]
  linear_combination ((N:ℝ)*(r*R)^4*x^8)*B
theorem selected_boundary_limit {r R:ℝ}(N:ℕ):
    Tendsto (fun x=>boundaryScalar N r R x/x^8) (𝓝[>] (0:ℝ))
      (𝓝 ((N:ℝ)*(64/315)*(r*R)^4)):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with x hx
  have H:0<x:=hx
  rw [exact_boundary_coefficient]
  field_simp [H.ne']

theorem actual_CFT_bulk_match {r R z Z:ℝ}(hr:0<r)(hR:0<R)(hz:0<z)(hZ:0<Z)
    (rank:ℕ)(hN:0<rank):
    Tendsto (fun x=>(physicalExchange (Module.finrank ℝ TracelessSym) r R z Z x-
      boundaryScalar (cftCount rank hN) r R x)/x^8) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have H:=selected_boundary_limit (r:=r) (R:=R) (cftCount rank hN)
  rw [actual_finite_color_count] at H
  norm_num at H
  have J:=(real_twenty_prime_exchange hr hR hz hZ).sub H
  rw [sub_self] at J
  apply J.congr'
  filter_upwards with x
  simp [actual_finite_color_count]
  ring
#print axioms actual_twist_normalization
#print axioms actual_finite_color_count
#print axioms actual_CFT_bulk_match
end AdS5CFT4.Gauge.BFMutual
