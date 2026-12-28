import AdS5CFT4.Moduli.D3VolumeTauBlackEL
import AdS5CFT4.Moduli.D3VolumeWarpPotential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! A genuinely nonlinear no-hair result in the specified neutral
static planar radial Einstein-frame scalar sector. The actual
volume potential force has the sign of U, and the real current
identities come from the literal Euler--Lagrange rows. At the
regular horizon and at the fixed AdS boundary the actual scalar
boundary flux vanishes. No claim for charged black holes, general
ten-dimensional hair, alternative boundary data or quantum theory.
-/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp
open Real Filter Set
open scoped Topology
def volumeBoundary (A f U Up:ℝ→ℝ)(r:ℝ):ℝ:=U r*Jvolume A f Up r
theorem force_positive {L U:ℝ}(lp:0<L)(up:0<U):0<scalarForce L U:=by
  unfold scalarForce curvedS fluxScaled
  have d:0<4/L^2:=by positivity
  have e:exp (-40*U/3)<exp (-16*U/3):=exp_lt_exp.mpr (by linarith)
  linarith [mul_lt_mul_of_pos_left e d]
theorem force_negative {L U:ℝ}(lp:0<L)(un:U<0):scalarForce L U<0:=by
  unfold scalarForce curvedS fluxScaled
  have d:0<4/L^2:=by positivity
  have e:exp (-16*U/3)<exp (-40*U/3):=exp_lt_exp.mpr (by linarith)
  linarith [mul_lt_mul_of_pos_left e d]
theorem force_sign {L:ℝ}(lp:0<L)(U:ℝ):
    0≤U*scalarForce L U∧(U*scalarForce L U=0↔U=0):=by
  rcases lt_trichotomy U 0 with un|uz|up
  · have P:=mul_pos_of_neg_of_neg un (force_negative lp un)
    exact ⟨P.le,by simp [P.ne',un.ne]⟩
  · subst U;simp
  · have P:=mul_pos up (force_positive lp up)
    exact ⟨P.le,by simp [P.ne',up.ne']⟩
theorem monotone_current {h:ℝ}{J d:ℝ→ℝ}
    (dj:∀r>h,HasDerivAt J (d r) r)(p:∀r>h,0≤d r):
    MonotoneOn J (Ioi h):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · intro r hr;exact (dj r hr).continuousAt.continuousWithinAt
  · intro r hr;exact (dj r (interior_subset hr)).differentiableAt.differentiableWithinAt
  · intro r hr;rw [(dj r (interior_subset hr)).deriv];exact p r (interior_subset hr)
theorem vanishing_monotone_flux {h:ℝ}{J:ℝ→ℝ}
    (m:MonotoneOn J (Ioi h))(jh:Tendsto J (𝓝[>]h) (𝓝 0))(ji:Tendsto J atTop (𝓝 0)):
    ∀r>h,J r=0:=by
  intro r rp
  have lo:0≤J r:=by
    apply le_of_tendsto jh
    filter_upwards [Ioo_mem_nhdsGT rp] with x hx
    exact m hx.1 rp hx.2.le
  have hi:J r≤0:=by
    apply ge_of_tendsto ji
    filter_upwards [eventually_ge_atTop r] with x hx
    exact m rp (rp.trans_le hx) hx
  exact le_antisymm hi lo
theorem zero_current_horizon {h:ℝ}{J:ℝ→ℝ}
    (dj:∀r>h,HasDerivAt J 0 r)(jh:Tendsto J (𝓝[>]h) (𝓝 0)):
    ∀r>h,J r=0:=by
  have mp:MonotoneOn J (Ioi h):=monotone_current dj (fun _ _=>le_rfl)
  have mn:MonotoneOn (fun r=> -J r) (Ioi h):=by
    apply monotone_current (d:=fun _=>0)
    · intro r hr
      have hh:=(dj r hr).neg
      change HasDerivAt (fun x=> -J x) (-0) r at hh
      simpa using hh
    · intro r _;exact le_rfl
  intro r rp
  have lo:0≤J r:=by
    apply le_of_tendsto jh
    filter_upwards [Ioo_mem_nhdsGT rp] with x hx;exact mp hx.1 rp hx.2.le
  have jn:Tendsto (fun r=> -J r) (𝓝[>]h) (𝓝 (0:ℝ)):=by simpa using jh.neg
  have hi:0≤ -J r:=by
    apply le_of_tendsto jn
    filter_upwards [Ioo_mem_nhdsGT rp] with x hx;exact mn hx.1 rp hx.2.le
  linarith
theorem regulator_flux_jet {L t:ℝ}{A f U Up:ℝ→ℝ}
    (du:HasDerivAt U (Up t) t)
    (dJ:HasDerivAt (Jvolume A f Up) (exp (4*A t)*scalarForce L (U t)) t):
    HasDerivAt (volumeBoundary A f U Up)
      (staticWeight (A t) (f t)*(Up t)^2+exp (4*A t)*U t*scalarForce L (U t)) t:=by
  unfold volumeBoundary
  apply (du.fun_mul dJ).congr_deriv
  unfold Jvolume
  ring
theorem volume_no_hair {L h:ℝ}(lp:0<L){A f U Up:ℝ→ℝ}
    (fp:∀r>h,0<f r)(dU:∀r>h,HasDerivAt U (Up r) r)
    (dJ:∀r>h,HasDerivAt (Jvolume A f Up) (exp (4*A r)*scalarForce L (U r)) r)
    (horizon:Tendsto (volumeBoundary A f U Up) (𝓝[>]h) (𝓝 0))
    (UV:Tendsto (volumeBoundary A f U Up) atTop (𝓝 0)):
    ∀r>h,U r=0:=by
  let d:ℝ→ℝ:=fun t=>staticWeight (A t) (f t)*(Up t)^2+exp (4*A t)*U t*scalarForce L (U t)
  have dj(r:ℝ)(hr:h<r):HasDerivAt (volumeBoundary A f U Up) (d r) r:=
    regulator_flux_jet (dU r hr) (dJ r hr)
  have pn(r:ℝ)(hr:h<r):0≤d r:=by
    have a:0≤staticWeight (A r) (f r)*(Up r)^2:=by
      unfold staticWeight;positivity [fp r hr]
    have b:0≤exp (4*A r)*(U r*scalarForce L (U r)):=mul_nonneg (exp_pos _).le (force_sign lp (U r)).1
    dsimp [d];nlinarith
  have J0:=vanishing_monotone_flux (monotone_current dj pn) horizon UV
  intro r rp
  have ev:volumeBoundary A f U Up=ᶠ[𝓝 r] fun _=>0:=
    (lt_mem_nhds rp).mono (fun z hz=>J0 z hz)
  have zero: d r=0:=by rw [←(dj r rp).deriv,ev.deriv_eq,deriv_const]
  have a:0≤staticWeight (A r) (f r)*(Up r)^2:=by unfold staticWeight;positivity [fp r rp]
  have b:0≤U r*scalarForce L (U r):=(force_sign lp (U r)).1
  have c:0≤exp (4*A r)*(U r*scalarForce L (U r)):=mul_nonneg (exp_pos _).le b
  have z:exp (4*A r)*(U r*scalarForce L (U r))=0:=by dsimp [d] at zero;nlinarith
  exact (force_sign lp (U r)).2.mp ((mul_eq_zero.mp z).resolve_left (exp_pos _).ne')
theorem tau_no_hair {h:ℝ}{A f φ P Q:ℝ→ℝ}
    (fp:∀r>h,0<f r)
    (dχ:∀r>h,HasDerivAt (Jaxion A f φ Q) 0 r)
    (dφ:∀r>h,HasDerivAt (Jdilaton A f P) (staticWeight (A r) (f r)*exp (2*φ r)*(Q r)^2) r)
    (hχ:Tendsto (Jaxion A f φ Q) (𝓝[>]h) (𝓝 0))
    (hφ:Tendsto (Jdilaton A f P) (𝓝[>]h) (𝓝 0)):
    ∀r>h,P r=0∧Q r=0:=by
  have C:=zero_current_horizon dχ hχ
  have zχ(r:ℝ)(hr:h<r):Q r=0:=by
    have pc:0<staticWeight (A r) (f r)*exp (2*φ r):=by unfold staticWeight;positivity [fp r hr]
    exact (mul_eq_zero.mp (C r hr)).resolve_left pc.ne'
  have dφ0(r:ℝ)(hr:h<r):HasDerivAt (Jdilaton A f P) 0 r:=by
    simpa [zχ r hr] using dφ r hr
  have D:=zero_current_horizon dφ0 hφ
  intro r hr
  have pc:0<staticWeight (A r) (f r):=by unfold staticWeight;positivity [fp r hr]
  exact ⟨(mul_eq_zero.mp (D r hr)).resolve_left pc.ne',zχ r hr⟩
theorem derivative_zero_constant {h:ℝ}{f:ℝ→ℝ}(df:∀r>h,HasDerivAt f 0 r):
    ∃c:ℝ,∀r>h,f r=c:=by
  have mp:MonotoneOn f (Ioi h):=monotone_current df (fun _ _=>le_rfl)
  have mn:MonotoneOn (fun r=> -f r) (Ioi h):=by
    apply monotone_current (d:=fun _=>0)
    · intro r hr
      have hh:=(df r hr).neg
      change HasDerivAt (fun x=> -f x) (-0) r at hh
      simpa using hh
    · intro _ _;exact le_rfl
  refine ⟨f (h+1),fun r rp=>?_⟩
  have q:h<h+1:=by linarith
  rcases le_total r (h+1) with z|z
  · have u:=mp rp q z
    have v:=mn rp q z
    change -f r≤-f (h+1) at v
    exact le_antisymm u (neg_le_neg_iff.mp v)
  · have u:=mp q rp z
    have v:=mn q rp z
    change -f (h+1)≤-f r at v
    exact le_antisymm (neg_le_neg_iff.mp v) u
theorem static_regular_horizon_no_hair {L h:ℝ}(lp:0<L)
    {A f U Up φ χ P Q:ℝ→ℝ}(fp:∀r>h,0<f r)
    (dU:∀r>h,HasDerivAt U (Up r) r)(dφ:∀r>h,HasDerivAt φ (P r) r)
    (dχ:∀r>h,HasDerivAt χ (Q r) r)
    (eq:∀r>h,staticELRows L A f U Up φ P Q r)
    (hU:Tendsto (volumeBoundary A f U Up) (𝓝[>]h) (𝓝 0))
    (UV:Tendsto (volumeBoundary A f U Up) atTop (𝓝 0))
    (hχ:Tendsto (Jaxion A f φ Q) (𝓝[>]h) (𝓝 0))
    (hφ:Tendsto (Jdilaton A f P) (𝓝[>]h) (𝓝 0)):
    (∀r>h,U r=0)∧(∃φ0:ℝ,∀r>h,φ r=φ0)∧(∃χ0:ℝ,∀r>h,χ r=χ0):=by
  have H(r:ℝ)(hr:h<r):staticScalarCurrents L A f U Up φ P Q r:=
    (actual_static_EL_iff (L:=L) hr fp).mp (eq r hr)
  have Z:=tau_no_hair fp (fun r hr=>(H r hr).2.2) (fun r hr=>(H r hr).2.1) hχ hφ
  exact ⟨volume_no_hair lp fp dU (fun r hr=>(H r hr).1) hU UV,
    derivative_zero_constant (fun r hr=>by simpa [(Z r hr).1] using dφ r hr),
    derivative_zero_constant (fun r hr=>by simpa [(Z r hr).2] using dχ r hr)⟩
#print axioms force_sign
#print axioms volume_no_hair
#print axioms tau_no_hair
#print axioms static_regular_horizon_no_hair
end AdS5CFT4.Moduli.VolumeWarp
