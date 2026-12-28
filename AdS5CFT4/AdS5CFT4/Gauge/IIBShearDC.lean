import AdS5CFT4.Gauge.IIBShearEuler
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! # Construct the normalized retarded stationary shear to first order
The source E t and a radial solution are combined in ingoing coordinates.
The first-order field below is regular all the way to the horizon and
has exactly zero UV Dirichlet source. Its radial Noether momentum is
constant, not evaluated by assuming a universal membrane answer. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBShear
open AdS5CFT4.Moduli.Black Filter Real Set
open scoped Topology
def densityEH (L H r v:ℝ):=(r/L)^3*(2*U (lapse L H r) v)
def ehPi (L H r v:ℝ):=deriv (fun t=>densityEH L H r (v+t)) 0
theorem eh_actual (L H r v:ℝ):ehPi L H r v= -(r/L)^3*lapse L H r*v:=by
  have h:=(((((hasDerivAt_id' (0:ℝ)).const_add v).pow 2).const_mul (lapse L H r)).div_const 4).neg
  have D:=((h.const_mul 2).const_mul ((r/L)^3)).deriv
  change deriv (fun t=>((r/L)^3)*(2*(-(lapse L H r*(v+t)^2/4)))) 0=_
  simp only [Pi.neg_apply,Pi.pow_apply] at D
  rw [D];simp;ring
def regularCorrection (L H E r:ℝ):=E/L^4*(36*H^3*(-H^8+5*H^4*r^4+5*r^8)/r^13)
def radialCorrection (L H E r:ℝ):=E/L^4*(3*H^11/r^12-(45/2)*H^7/r^8-45*H^3/r^4)
theorem correction_deriv {r:ℝ} (hr:0<r) (L H E:ℝ):HasDerivAt (radialCorrection L H E) (regularCorrection L H E r) r:=by
  have x:=hasDerivAt_id' r
  have a:=(hasDerivAt_const r (3*H^11)).div (x.pow 12) (by simpa using pow_ne_zero 12 hr.ne')
  have b:=(hasDerivAt_const r ((45/2)*H^7)).div (x.pow 8) (by simpa using pow_ne_zero 8 hr.ne')
  have c:=(hasDerivAt_const r (45*H^3)).div (x.pow 4) (by simpa using pow_ne_zero 4 hr.ne')
  apply (((a.sub b).sub c).const_mul (E/L^4)).congr_deriv
  simp [regularCorrection,Pi.pow_apply];field_simp [hr.ne'] <;>ring <;>simp
private theorem zeroTail {m:ℕ} (m0:m≠0) (C:ℝ):Tendsto (fun r:ℝ=>C/r^m) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop m0)
theorem boundary_source (L H E:ℝ):Tendsto (radialCorrection L H E) atTop (𝓝 0):=by
  simpa [radialCorrection] using! (((zeroTail (m:=12) (by decide) (3*H^11)).sub (zeroTail (m:=8) (by decide) ((45/2)*H^7))).sub (zeroTail (m:=4) (by decide) (45*H^3))).const_mul (E/L^4)
theorem regular_ingoing {L H r:ℝ} (hL:L≠0) (hH:0<H) (hr:H<r) (E:ℝ):
    pureV L H E r-E/lapse L H r= -E*L^2*(r^2+r*H+H^2)/(r*(r+H)*(r^2+H^2)):=by
  have a:=(hH.trans hr).ne';have b:=(lapse_gap hH hr).ne'
  have rp:=hH.trans hr
  have F:lapse L H r=(r^4-H^4)/(L^2*r^2):=by unfold lapse;field_simp [hL,a] <;>ring
  rw [F];dsimp [pureV,v0];field_simp [hL,a,b,(add_pos rp hH).ne',show r^2+H^2≠0 by positivity] <;>ring
/-- First-order momentum (the coefficient of the original action at γ¹).
A shift of the Einstein area of the true saddle is treated separately. -/
def stringCurrent (L H E:ℝ) (v:ℝ→ℝ) (r:ℝ):=ehPi L H r (v r)+actualPi (fullDensity L H) (pureV L H E) (pureD L H E) r
theorem constant_current {L H r:ℝ} (hL:L≠0) (hH:0<H) (hr:H<r) (E:ℝ):
    stringCurrent L H E (regularCorrection L H E) r= -180*E*H^3/L^9:=by
  rw [stringCurrent,eh_actual,(first_momenta hL hH hr E).1]
  unfold regularCorrection reducedFlux lapse;field_simp [hL,(hH.trans hr).ne'] <;>ring
theorem regular_horizon {L H:ℝ} (hL:L≠0) (hH:0<H) (E:ℝ):Tendsto (regularCorrection L H E) (𝓝[>] H) (𝓝 (324*E/(L^4*H^2))):=by
  have e:regularCorrection L H E H=324*E/(L^4*H^2):=by unfold regularCorrection;field_simp [hH.ne',hL] <;>ring
  rw [←e];apply ContinuousAt.continuousWithinAt;unfold regularCorrection;fun_prop (disch:=positivity)
theorem uniqueness {L H:ℝ} (hL:0<L) (hH:0<H) (E:ℝ) (v:ℝ→ℝ) (c k:ℝ)
    (reg:Tendsto v (𝓝[>] H) (𝓝 c)) (eom:∀ r,H<r→stringCurrent L H E v r=k):
    k= -180*E*H^3/L^9 ∧ EqOn v (regularCorrection L H E) (Ioi H):=by
  have eqr (r) (hr:H<r):
      k-(-180*E*H^3/L^9)= -(r/L)^3*lapse L H r*(v r-regularCorrection L H E r):=by
    rw [←eom r hr,←constant_current hL.ne' hH hr E];simp only [stringCurrent,eh_actual];ring
  have S:Tendsto (lapse L H) (𝓝[>] H) (𝓝 0):=by rw [←(horizon_data hL hH).1];exact (lapse_derivative L H hH).continuousAt.continuousWithinAt
  have area:Tendsto (fun r:ℝ=> -(r/L)^3) (𝓝[>] H) (𝓝 (-(H/L)^3)):=by apply ContinuousAt.continuousWithinAt;fun_prop
  have Z: Tendsto (fun _ :ℝ=>k-(-180*E*H^3/L^9)) (𝓝[>] H) (𝓝 0):= by
    have y:=((area.mul S).mul (reg.sub (regular_horizon hL.ne' hH E)))
    have l:=y.congr' ((Filter.eventuallyEq_iff_exists_mem).mpr ⟨Ioi H,self_mem_nhdsWithin,fun r hr=>(eqr r hr).symm⟩)
    simpa using l
  have k0: k= -180*E*H^3/L^9:=sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds Z)
  refine ⟨k0,?_⟩;intro r hr
  have z:=eqr r hr
  rw [k0,sub_self] at z
  have pos:=AdS5CFT4.Localization.BlackStringWeyl.lapse_pos hL hH.le hr
  have r0:0<r:=hH.trans hr
  exact sub_eq_zero.mp ((mul_eq_zero.mp z.symm).resolve_left (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 (div_ne_zero r0.ne' hL.ne'))) pos.ne'))
#print axioms constant_current
#print axioms uniqueness
end AdS5CFT4.Gauge.IIBShear
