import AdS5CFT4.Moduli.SU2MonopoleRadial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! Prasad–Sommerfield analytic profiles in the N=4 one-scalar
SU(2) sector. Positive v is the eigenvalue gap (W mass in our
physical connection normalization D=∂−i[A,·]). Verify the true radial first-order equations; full Cartesian
identification remains a separate receipt.
Reference: Phys. Rev. Lett. 35, 760 (1975). -/
noncomputable section
namespace AdS5CFT4.Moduli.SU2Monopole
open Real Set
open AdS5CFT4.Moduli.D3BornInfeld (Vec)

def PSK(v r:ℝ):ℝ:=v*r/sinh (v*r)
def PSH(v r:ℝ):ℝ:=v*cosh (v*r)/sinh (v*r)-1/r

theorem PSK_jet {v r:ℝ}(vp:0<v)(rp:0<r):
    HasDerivAt (PSK v) (-PSK v r*PSH v r) r:=by
  have s:=sinh_pos_iff.mpr (mul_pos vp rp)
  have z:HasDerivAt (fun t:ℝ=>v*t) v r:=by
    simpa only [id_eq,mul_one] using (hasDerivAt_id r).const_mul v
  have d:=(z.div z.sinh s.ne')
  apply d.congr_deriv
  unfold PSK PSH
  field_simp [s.ne',rp.ne'];ring

theorem PSH_jet {v r:ℝ}(vp:0<v)(rp:0<r):
    HasDerivAt (PSH v) ((1-(PSK v r)^2)/r^2) r:=by
  have s:=sinh_pos_iff.mpr (mul_pos vp rp)
  have z:HasDerivAt (fun t:ℝ=>v*t) v r:=by
    simpa only [id_eq,mul_one] using (hasDerivAt_id r).const_mul v
  have d:=((z.cosh.const_mul v).div z.sinh s.ne').sub
    ((hasDerivAt_const r (1:ℝ)).div (hasDerivAt_id r) rp.ne')
  apply d.congr_deriv
  unfold PSK
  simp only [id_eq]
  field_simp [s.ne',rp.ne']
  linear_combination -(v^2*r^2)*cosh_sq_sub_sinh_sq (v*r)

theorem PSK_pos {v r:ℝ}(vp:0<v)(rp:0<r):0<PSK v r:=
  div_pos (mul_pos vp rp) (sinh_pos_iff.mpr (mul_pos vp rp))
theorem PSK_le_one {v r:ℝ}(vp:0<v)(rp:0<r):PSK v r≤1:=by
  unfold PSK
  have h: v*r≤sinh (v*r):=self_le_sinh_iff.mpr (mul_pos vp rp).le
  exact (div_le_one (sinh_pos_iff.mpr (mul_pos vp rp))).mpr h

theorem scalar_numerator_nonneg {z:ℝ}(zp:0≤z):0≤z*cosh z-sinh z:=by
  let f:=fun x:ℝ=>x*cosh x-sinh x
  have d(x:ℝ):HasDerivAt f (x*sinh x) x:=by
    apply (((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)).congr_deriv
    simp only [id_eq];ring
  have inc:MonotoneOn f (Ici (0:ℝ)):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · intro x _;exact (d x).continuousAt.continuousWithinAt
    · intro x _;exact (d x).differentiableAt.differentiableWithinAt
    · intro x hx;rw [interior_Ici] at hx
      rw [(d x).deriv];exact mul_nonneg hx.le (sinh_pos_iff.mpr hx).le
  have e:=inc (show (0:ℝ)∈Ici 0 from by simp) zp zp
  simpa [f] using e

theorem PSH_nonneg {v r:ℝ}(vp:0<v)(rp:0<r):0≤PSH v r:=by
  have s:=sinh_pos_iff.mpr (mul_pos vp rp)
  have e:PSH v r=(v*r*cosh (v*r)-sinh (v*r))/(r*sinh (v*r)):=by
    unfold PSH;field_simp [rp.ne',s.ne']
  rw [e]
  exact div_nonneg (scalar_numerator_nonneg (mul_pos vp rp).le) (mul_pos rp s).le

theorem reduced_PS_bogomolny {v r:ℝ}(vp:0<v)(rp:0<r)(n:Vec)
    (nn:AdS5CFT4.Moduli.D3BornInfeld.sq n=1)(i a:Fin 3):
    bJet n (gaugeProfile (PSK v) r) (gaugeSlope (PSK v r) (-PSK v r*PSH v r) r) r i a=
    -covJet n (gaugeProfile (PSK v) r) (PSH v r) ((1-PSK v r^2)/r^2) r i a:=by
  rw [raw_magnetic,raw_covariant,nn]
  unfold gaugeProfile gaugeSlope
  field_simp [rp.ne'];ring
#print axioms PSK_jet
#print axioms PSH_jet
#print axioms reduced_PS_bogomolny
end AdS5CFT4.Moduli.SU2Monopole
