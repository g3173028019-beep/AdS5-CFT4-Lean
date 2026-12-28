import AdS5CFT4.Gauge.HotShearReadout

/-! # Verifying the constructed retarded profile in the original areal equation

A Volterra solution with a correct radial momentum does not by itself
justify calling it the Einstein mode. We check the original differential
equation everywhere in the open exterior, and EF regularity right at the
horizon. Neither a Bessel ansatz nor analytic continuation from a Euclidean
black hole is used. -/
noncomputable section
namespace AdS5CFT4.Gauge.HotShear
open AdS5CFT4.Moduli.Black ShearVolterra Real Complex Filter Set
open scoped Topology

def rawMomentum (L H ω r : ℝ) :=
  (area L r:ℂ)*((lapse L H r:ℂ)*deriv (radialProfile L H ω) r+
    fourier ω*radialProfile L H ω r)

private theorem xD (H : ℝ) {r : ℝ} (hr : r≠0) :
    HasDerivAt (fun t : ℝ => H/t) (-H/r^2) r := by
  apply ((hasDerivAt_const r H).fun_div (hasDerivAt_id r) hr).congr_deriv; simp

theorem profile_areal_deriv (L H ω : ℝ) {r : ℝ} (hr : r≠0) :
    HasDerivAt (radialProfile L H ω) (((-H/r^2):ℝ) • liftSlope (freq L H ω) (H/r)) r :=
  (profile_deriv (freq L H ω) (H/r)).scomp r (xD H hr)

private theorem actual_at_radius {L H ω r : ℝ} (hL : 0<L) (hH : 0<H) (hr : H≤r)
    (small : ‖freq L H ω‖<1/4) :
    rawMomentum L H ω r = fourier ω*(area L H:ℂ)*P (freq L H ω) (H/r) := by
  have h := actual_momentum hL hH (div_pos hH (hH.trans_le hr)) ((div_le_one (hH.trans_le hr)).mpr hr) small
  simpa only [momentumAt,show H/(H/r)=r by field_simp [hH.ne',(hH.trans_le hr).ne'],rawMomentum] using h

theorem original_momentum_eq {L H ω r : ℝ} (hL : 0<L) (hH : 0<H) (hr : H<r)
    (small : ‖freq L H ω‖<1/4) :
    HasDerivAt (rawMomentum L H ω)
      (-fourier ω*(area L r:ℂ)*deriv (radialProfile L H ω) r) r := by
  have rp := hH.trans hr
  have p := (momentum_deriv (freq L H ω) (div_pos hH rp) ((div_le_one rp).mpr hr.le)).scomp r (xD H rp.ne')
  have e : rawMomentum L H ω =ᶠ[𝓝 r] (fun v => fourier ω*(area L H:ℂ)*P (freq L H ω) (H/v)) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht; exact actual_at_radius hL hH ht.le small
  apply ((p.const_mul (fourier ω*(area L H:ℂ))).congr_of_eventuallyEq e).congr_deriv
  rw [(profile_areal_deriv _ _ _ rp.ne').deriv,g]
  simp only [Complex.real_smul,area]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hH.ne', Complex.ofReal_ne_zero.mpr rp.ne',
    Complex.ofReal_ne_zero.mpr hL.ne']

/-- (BF f′)′ + (−iω)(2Bf′+B′f)=0 with actual r derivative. This is exactly
the divergence form of the fibre-anisotropy Einstein equation, not an
assumption on the solution. -/
theorem original_radial_einstein {L H ω r : ℝ} (hL : 0<L) (hH : 0<H) (hr : H<r)
    (small : ‖freq L H ω‖<1/4) :
    HasDerivAt (fun t => (area L t:ℂ)*(lapse L H t:ℂ)*deriv (radialProfile L H ω) t)
      (-fourier ω*(2*(area L r:ℂ)*deriv (radialProfile L H ω) r +
        (area' L r:ℂ)*radialProfile L H ω r)) r := by
  have M := original_momentum_eq hL hH hr small
  have rp := hH.trans hr
  have U := profile_areal_deriv L H ω rp.ne'
  have b : HasDerivAt (fun t => (area L t:ℂ)) (area' L r:ℂ) r :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (areaD L r)
  have q := M.fun_sub ((b.fun_mul U).const_mul (fourier ω))
  have e : (fun t => (area L t:ℂ)*(lapse L H t:ℂ)*deriv (radialProfile L H ω) t) =
      (fun t => rawMomentum L H ω t - fourier ω*((area L t:ℂ)*radialProfile L H ω t)) := by
    funext t; unfold rawMomentum; ring
  rw [e]; apply q.congr_deriv; rw [←U.deriv]; ring

theorem regular_ingoing_horizon (L H ω : ℝ) (hH : 0<H) :
    radialProfile L H ω H=1 ∧ DifferentiableAt ℝ (radialProfile L H ω) H := by
  refine ⟨by simp [radialProfile,hH.ne',profile_horizon],(profile_areal_deriv _ _ _ hH.ne').differentiableAt⟩

#print axioms original_radial_einstein
end AdS5CFT4.Gauge.HotShear
