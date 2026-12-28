import AdS5CFT4.Gauge.GlobalMaxwellJacobi
import AdS5CFT4.Protected.GiantWorldvolumeMaxwellMode
/-! Actual transverse angular field, not simply a presumed
multiplicity. Reuse the actual quaternion polynomial coexact seed
with curl ℓ+1 (ℓ=n_ang+1), its differentiated time wave and
actual bodyExterior/bodyCodiff on a unit round S³. The compact
five-dimensional radial weights were measured independently from
the global metric. The full selected temporal/radial Gauss rows
and angular Maxwell divergence are now reached by the actual
potential A_a=ψ(x)Y_a(q)e^{iωτ}, Aτ=A_x=0. Multiple angular
seeds and completeness are not inferred from this selected family. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalMaxwell
open Complex Real Quaternion
open scoped Quaternion
open AdS4CFT3.OneLoop.Frame
open AdS5CFT4.Protected.GiantFluct

def transversePotential (u:ℝ→ℝ)(m:ℕ)(w t x:ℝ):VecField:=
    scaleVec (u x:ℂ) (vectorWave m w t)
def transverseTime (u:ℝ→ℝ)(m:ℕ)(w t x:ℝ):VecField:=
    fun i q=>deriv (fun a=>transversePotential u m w a x i q) t
def transverseRadial (u:ℝ→ℝ)(m:ℕ)(w t x:ℝ):VecField:=
    fun i q=>deriv (fun a=>transversePotential u m w t a i q) x

theorem actual_transverse_t (u:ℝ→ℝ)(m:ℕ)(w t x:ℝ):
    transverseTime u m w t x=scaleVec (Complex.I*(w:ℂ)*(u x:ℂ)) (vectorWave m w t):=by
  funext i q
  unfold transverseTime transversePotential scaleVec
  rw [deriv_const_mul_field,vector_time_first]
  ring
theorem actual_transverse_x {u:ℝ→ℝ}{x d:ℝ}(h:HasDerivAt u d x)(m:ℕ)(w t:ℝ):
    transverseRadial u m w t x=scaleVec (d:ℂ) (vectorWave m w t):=by
  funext i q
  unfold transverseRadial transversePotential scaleVec
  exact ((h.ofReal_comp).mul_const (vectorWave m w t i q)).deriv

theorem transverse_wave_diff (m:ℕ)(w t:ℝ)(i:Fin 3)(q:H):DifferentiableAt ℝ (vectorWave m w t i) q:=by
  exact (positive_vec_diff m 0 1 i q).const_mul (timeWave w t)
theorem transverse_wave_div (m:ℕ)(w t:ℝ)(q:H):bodyDiv (vectorWave m w t) q=0:=by
  rw [vectorWave,actual_div_scale _ _ _ (fun i=>positive_vec_diff m 0 1 i q),actual_positive_div_zero,mul_zero]

theorem actual_gauss_rows {u:ℝ→ℝ}{x d:ℝ}(h:HasDerivAt u d x)(m:ℕ)(w t:ℝ)(q:H):
    bodyDiv (transverseTime u m w t x) q=0∧
    bodyDiv (transverseRadial u m w t x) q=0:=by
  rw [actual_transverse_t,actual_transverse_x h]
  rw [actual_div_scale _ _ _ (fun i=>transverse_wave_diff m w t i q),
      actual_div_scale _ _ _ (fun i=>transverse_wave_diff m w t i q),transverse_wave_div,mul_zero,mul_zero]
  exact ⟨rfl,rfl⟩
theorem actual_spatial (u:ℝ→ℝ)(m:ℕ)(w t x:ℝ):
    bodyCodiff (bodyExterior (transversePotential u m w t x))=
       scaleVec (((m:ℂ)+2)^2) (transversePotential u m w t x):=by
  have D:∀i q,DifferentiableAt ℝ (bodyCurl (transversePotential u m w t x) i) q:=by
    intro i q
    rw [transversePotential,actual_curl_scale _ _ (transverse_wave_diff m w t)]
    exact (vectorWave_curl_diff m w t i q).const_mul _
  rw [actual_deltaExterior_curlSquare _ D,transversePotential,
      actual_curl_scale _ _ (transverse_wave_diff m w t),
      actual_curl_scale _ _ (vectorWave_curl_diff m w t),
      ←actual_deltaExterior_curlSquare _ (vectorWave_curl_diff m w t),
      actual_vectorWave_spatial]
  funext i q;unfold scaleVec;ring

def physicalResidual (L:ℝ)(u:ℝ→ℝ)(m:ℕ)(w t x:ℝ)(i:Fin 3)(q:H):ℂ:=
    deriv (fun a=> -(electricAngular L x:ℂ)*transverseTime u m w a x i q) t+
    deriv (fun a=>(magneticRadial L a:ℂ)*transverseRadial u m w t a i q) x-
    (magneticAngular L x:ℂ)*bodyCodiff (bodyExterior (transversePotential u m w t x)) i q

theorem actual_full_transverse {L x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1)
    {u:ℝ→ℝ}{d dd:ℝ}(h:HasDerivAt u d x)(hh:HasDerivAt (deriv u) dd x)
    (uDiff:∀z∈Set.Ioo (0:ℝ) 1,DifferentiableAt ℝ u z)
    (m:ℕ)(w t:ℝ)(i:Fin 3)(q:H):
    physicalResidual L u m w t x i q=
      (vectorResidual L w (((m:ℝ)+2)^2) u x:ℂ)*vectorWave m w t i q:=by
  have C1:deriv (fun a=> -(electricAngular L x:ℂ)*transverseTime u m w a x i q) t=
        (electricAngular L x:ℂ)*(w:ℂ)^2*(u x:ℂ)*vectorWave m w t i q:=by
    have E: (fun a=> -(electricAngular L x:ℂ)*transverseTime u m w a x i q)=
        fun a=> (-(electricAngular L x:ℂ)*Complex.I*(w:ℂ)*(u x:ℂ))*vectorWave m w a i q:=by
      funext a;rw [actual_transverse_t];unfold scaleVec;ring
    rw [E,deriv_const_mul_field,vector_time_first]
    ring_nf <;>simp [Complex.I_sq] <;>ring
  have A:HasDerivAt (magneticRadial L) (2*L) x:=by
    unfold magneticRadial
    simpa using (hasDerivAt_id x).const_mul (2*L)
  have d0:HasDerivAt (fun a=>magneticRadial L a*deriv u a) (2*L*d+2*L*x*dd) x:=by
    simpa [magneticRadial,h.deriv] using A.fun_mul hh
  have F:HasDerivAt (fun a=>(magneticRadial L a:ℂ)*transverseRadial u m w t a i q)
      (((2*L*d+2*L*x*dd:ℝ):ℂ)*vectorWave m w t i q) x:=by
    -- The displayed derivative magnitude multiplies the actual angular wave.
    apply (d0.ofReal_comp.mul_const (vectorWave m w t i q)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds (show x∈Set.Ioo (0:ℝ) 1 from ⟨xp,xh⟩)] with a ha
    rw [actual_transverse_x (uDiff a ha).hasDerivAt]
    unfold scaleVec;push_cast;ring
  unfold physicalResidual vectorResidual
  rw [C1,F.deriv,actual_spatial,d0.deriv]
  simp only [scaleVec,transversePotential]
  push_cast
  ring

theorem actual_transverse_potential_tower {L x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1)(m n:ℕ)
    (t:ℝ)(i:Fin 3)(q:H):
    let l:=m+1
    let w:=frequency false l n
    let u:=mode false l n
    physicalResidual L u m w t x i q=0∧
      bodyDiv (transverseTime u m w t x) q=0∧bodyDiv (transverseRadial u m w t x) q=0:=by
  dsimp only
  have h:=actual_mode_first false (m+1) n xp xh
  have hh:=actual_mode_second false (m+1) n xp xh
  have Hf:∀z∈Set.Ioo (0:ℝ) 1,DifferentiableAt ℝ (mode false (m+1) n) z:=
    fun z p=>(actual_mode_first false (m+1) n p.1 p.2).differentiableAt
  constructor
  · rw [actual_full_transverse lp xp xh h hh Hf]
    have E:angularEigen false (m+1)=((m:ℝ)+2)^2:=by simp [angularEigen];push_cast;ring
    rw [←E,actual_vector_tower lp xp xh,Complex.ofReal_zero,zero_mul]
  · exact actual_gauss_rows h _ _ _ _
#print axioms actual_gauss_rows
#print axioms actual_full_transverse
#print axioms actual_transverse_potential_tower
end AdS5CFT4.Gauge.GlobalMaxwell
