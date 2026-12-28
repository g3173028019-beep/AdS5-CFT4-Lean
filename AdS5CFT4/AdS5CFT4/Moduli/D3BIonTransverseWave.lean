import AdS5CFT4.Moduli.D3BIonTransverseWorldsheet
/-! Actual differential wave operator of the already derived
transverse BIon quadratic action. In the scalar embedding length
σ=Q/r, the s-wave mode equation has the precise flat-string
kinetic normalization, plus the controlled Q²/σ⁴ correction.
This is one orthogonal scalar polarization, not the full D3
fluctuation multiplet or its scattering spectrum. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BIon.Transverse
open Real Filter
open scoped Topology

def radialMode(p Q r:ℝ)(f fp:ℝ):ℝ:=p*((r^2+Q^2/r^2)*f^2-r^2*fp^2)

/-- The radial frequency quadratic functional is the actual
s-wave action after a single separated harmonic factor and its
positive common time average. Both jets are varied explicitly. -/
theorem radialMode_jet(T Q r ω f fp v vp:ℝ):
    HasDerivAt (fun s=>radialQuadratic T Q r (ω*(f+s*v)) (fp+s*vp))
      (4*π*T*((r^2+Q^2/r^2)*ω^2*f*v-r^2*fp*vp)) 0:=by
  have H:=(((hasDerivAt_id (0:ℝ)).mul_const v).const_add f).const_mul ω
  have P:=((hasDerivAt_id (0:ℝ)).mul_const vp).const_add fp
  have J:=((((H.pow 2).const_mul (r^2+Q^2/r^2)).sub ((P.pow 2).const_mul (r^2))).const_mul (2*π*T))
  convert J using 1
  · funext s;rfl
  · simp;ring

/-- Local radial integration-by-parts identity for an arbitrary
smooth test variation. Its surface term is the actual derivative
of r² f′v. The remaining local coefficient is precisely the
radial wave equation. -/
theorem radialMode_Euler {r:ℝ}(rp:0<r)(T Q ω:ℝ)(f fp v:ℝ→ℝ)
    (v1:ℝ)(f1:HasDerivAt f (fp r) r)(f2:HasDerivAt fp v1 r)
    (test:HasDerivAt v (deriv v r) r):
    HasDerivAt (fun s=>s^2*fp s*v s)
      (((2*r*fp r+r^2*v1)*v r)+r^2*fp r*deriv v r) r:=by
  have J:=((hasDerivAt_pow 2 r).mul f2).mul test
  convert J using 1 <;>simp only [Pi.mul_apply] <;>ring

/-- Actual radial Euler coefficient after the local boundary derivative
of a smooth test variation is exhibited. -/
theorem actual_radial_variation {r:ℝ}(rp:0<r)(T Q ω:ℝ)(f fp v:ℝ→ℝ)
    (fpp:ℝ)(f1:HasDerivAt f (fp r) r)(f2:HasDerivAt fp fpp r)
    (test:HasDerivAt v (deriv v r) r):
    deriv (fun s=>radialQuadratic T Q r (ω*(f r+s*v r)) (fp r+s*deriv v r)) 0=
      4*π*T*((ω^2*(r^2+Q^2/r^2)*f r+2*r*fp r+r^2*fpp)*v r-
        deriv (fun s=>s^2*fp s*v s) r):=by
  rw [(radialMode_jet T Q r ω (f r) (fp r) (v r) (deriv v r)).deriv,
    (radialMode_Euler rp T Q ω f fp v fpp f1 f2 test).deriv]
  ring

def radialResidual(Q ω:ℝ)(f:ℝ→ℝ)(r:ℝ):ℝ:=
    deriv (fun s=>s^2*deriv f s) r+ω^2*(r^2+Q^2/r^2)*f r

def worldResidual(Q ω:ℝ)(g:ℝ→ℝ)(z:ℝ):ℝ:=
    deriv (deriv g) z+ω^2*(1+Q^2/z^4)*g z

theorem true_pullback_flux {Q r:ℝ}(qp:0<Q)(rp:0<r)(g v:ℝ→ℝ)
    (g1:∀z>0,HasDerivAt g (v z) z):
    r^2*deriv (fun s=>g (spikeCoord Q s)) r= -Q*v (spikeCoord Q r):=by
  have z:0<spikeCoord Q r:=div_pos qp rp
  rw [(actual_pullback_gradient qp rp (g1 _ z)).deriv]
  field_simp [rp.ne'] <;>ring

theorem actual_spike_radial_second_flux {Q r:ℝ}(qp:0<Q)(rp:0<r)(g v w:ℝ→ℝ)
    (g1:∀z>0,HasDerivAt g (v z) z)(g2:∀z>0,HasDerivAt v (w z) z):
    HasDerivAt (fun s=>s^2*deriv (fun u=>g (spikeCoord Q u)) s)
      (Q^2/r^2*w (spikeCoord Q r)) r:=by
  have z:0<spikeCoord Q r:=div_pos qp rp
  have H:HasDerivAt (fun s=> -Q*v (spikeCoord Q s)) (Q^2/r^2*w (spikeCoord Q r)) r:=by
    apply ((actual_pullback_gradient qp rp (g2 _ z)).const_mul (-Q)).congr_deriv;ring
  have ev:(fun s=>s^2*deriv (fun u=>g (spikeCoord Q u)) s)=ᶠ[𝓝 r](fun s=> -Q*v (spikeCoord Q s)):=by
    filter_upwards [Ioi_mem_nhds rp] with s hs
    exact true_pullback_flux qp hs g v g1
  exact H.congr_of_eventuallyEq ev

theorem actual_spike_wave_transform {Q r:ℝ}(qp:0<Q)(rp:0<r)(ω:ℝ)(g v w:ℝ→ℝ)
    (g1:∀z>0,HasDerivAt g (v z) z)(g2:∀z>0,HasDerivAt v (w z) z):
    radialResidual Q ω (fun r=>g (spikeCoord Q r)) r=(spikeCoord Q r)^2*worldResidual Q ω g (spikeCoord Q r):=by
  have z:0<spikeCoord Q r:=div_pos qp rp
  have V:deriv g=ᶠ[𝓝 (spikeCoord Q r)]v:=by filter_upwards [Ioi_mem_nhds z] with s hs;exact (g1 s hs).deriv
  have W:HasDerivAt (deriv g) (w (spikeCoord Q r)) (spikeCoord Q r):=(g2 _ z).congr_of_eventuallyEq V
  unfold radialResidual worldResidual
  rw [(actual_spike_radial_second_flux qp rp g v w g1 g2).deriv,W.deriv]
  unfold spikeCoord
  field_simp [qp.ne',rp.ne'] <;>ring

theorem wave_equivalence {Q r:ℝ}(qp:0<Q)(rp:0<r)(ω:ℝ)(g v w:ℝ→ℝ)
    (g1:∀z>0,HasDerivAt g (v z) z)(g2:∀z>0,HasDerivAt v (w z) z):
    radialResidual Q ω (fun r=>g (spikeCoord Q r)) r=0↔worldResidual Q ω g (spikeCoord Q r)=0:=by
  rw [actual_spike_wave_transform qp rp ω g v w g1 g2]
  exact mul_eq_zero.trans ⟨fun h=>h.resolve_left (pow_ne_zero _ (div_pos qp rp).ne'),Or.inr⟩

theorem near_string_wave_coefficient(Q ω:ℝ):Tendsto (fun z:ℝ=>ω^2*(1+Q^2/z^4)) atTop (𝓝 (ω^2)):=by
  have h:Tendsto (fun z:ℝ=>1/z^4) atTop (𝓝 0):=by
    have I:Tendsto (fun z:ℝ=>z⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
    simpa [one_div,inv_pow] using (I.pow (4:ℕ))
  have hh:Tendsto (fun z:ℝ=>Q^2/z^4) atTop (𝓝 0):=by simpa [div_eq_mul_inv,mul_zero] using h.const_mul (Q^2)
  have C:Tendsto (fun _:ℝ=>(1:ℝ)) atTop (𝓝 1):=tendsto_const_nhds
  have J:=((C.add hh).const_mul (ω^2))
  simpa using J
#print axioms radialMode_jet
#print axioms actual_radial_variation
#print axioms actual_spike_wave_transform
#print axioms wave_equivalence
#print axioms near_string_wave_coefficient
end AdS5CFT4.Moduli.D3BIon.Transverse
