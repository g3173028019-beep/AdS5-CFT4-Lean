import AdS5CFT4.Perturbative.BPSTHeatSpectral
import AdS5CFT4.Perturbative.BPSTEinsteinTrajectory

/-! # The physical rapidity evolution of conformal Regge exchange

The reduced scattering kernel uses the generator j−1 (the amplitude itself
has one additional overall s). Derive its true H³ PDE from the inverse
spectral transform, including the geodesic Gaussian, transverse curvature,
and endpoint chord. No arbitrary initial impact factors are fixed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge.H3
open Real Filter AdS5CFT4.Protected.Witten.ShearChord
open scoped Topology
set_option linter.unusedSimpArgs false

def amp (t:ℝ):=1/(8*π*t*sqrt (π*t))
def envelope (t r:ℝ):=exp (-t-r^2/(4*t))
def jet0 (t r:ℝ):=amp t*envelope t r*r
def jet1 (t r:ℝ):=amp t*envelope t r*(1-r^2/(2*t))
def jet2 (t r:ℝ):=amp t*envelope t r*(-3*r/(2*t)+r^3/(4*t^2))
theorem amp_deriv {t:ℝ} (T:0<t):HasDerivAt amp (-3*amp t/(2*t)) t:=by
  have P:=((hasDerivAt_id t).const_mul π).sqrt (by change π*t≠0;positivity)
  have D:=(hasDerivAt_const t (1:ℝ)).div (((hasDerivAt_id t).const_mul (8*π)).mul P) (by change 8*π*t*sqrt (π*t)≠0;positivity)
  apply D.congr_deriv;unfold amp;simp only [id_eq,Pi.mul_apply,Pi.div_apply,one_mul,mul_one]
  have S:=sq_sqrt (mul_pos pi_pos T).le
  field_simp [T.ne',pi_ne_zero,(sqrt_pos.mpr (mul_pos pi_pos T)).ne'];nlinarith [S]

theorem envelope_space (t r:ℝ):HasDerivAt (envelope t) (-(r/(2*t))*envelope t r) r:=by
  have D:=((hasDerivAt_const r (-t)).sub ((hasDerivAt_pow 2 r).div_const (4*t))).exp
  apply D.congr_deriv;simp [envelope];ring

theorem flatspace {t:ℝ} (T:0<t) (r:ℝ):
    HasDerivAt (jet0 t) (jet1 t r) r ∧ HasDerivAt (jet1 t) (jet2 t r) r:=by
  have E:=(envelope_space t r).const_mul (amp t)
  have U:=((hasDerivAt_const r (1:ℝ)).sub ((hasDerivAt_pow 2 r).div_const (2*t)))
  constructor
  · apply (E.mul (hasDerivAt_id r)).congr_deriv
    unfold jet1;simp only [Pi.mul_apply,id_eq,mul_one];ring
  · apply (E.mul U).congr_deriv
    unfold jet2;simp only [Pi.mul_apply,Pi.sub_apply,Pi.div_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one];ring

theorem flattime {t:ℝ} (T:0<t) (r:ℝ):
    HasDerivAt (fun s=>jet0 s r) (jet2 t r-jet0 t r) t:=by
  have Q:=((hasDerivAt_const t (r^2)).div ((hasDerivAt_id t).const_mul 4) (by change 4*t≠0;positivity))
  have E:=((hasDerivAt_id t).neg.sub Q).exp
  have D:=((amp_deriv T).mul E).mul_const r
  apply D.congr_deriv
  unfold jet0 jet2 envelope;simp only [Pi.sub_apply,Pi.neg_apply,Pi.div_apply,id_eq,Pi.mul_apply,neg_one_mul,mul_one]
  field_simp [T.ne'];ring

theorem heat_lift (t:ℝ):heat t=lift (jet0 t):=by funext r;unfold heat lift jet0 amp envelope;ring
theorem heat_equation {t r:ℝ} (T:0<t) (R:0<r):
    HasDerivAt (fun s=>heat s r) (lap (heat t) r) t:=by
  rw [heat_lift t,conjugate R (Eventually.of_forall fun s=>(flatspace T s).1) (flatspace T r).2]
  change HasDerivAt (fun s=>heat s r) ((jet2 t r-jet0 t r)/sinh r) t
  have E:(fun s=>heat s r)=fun s=>jet0 s r/sinh r:=by funext s;rw [heat_lift];rfl
  rw [E];exact (flattime T r).div_const _

def reduced (T Y r:ℝ):=exp ((1-3/(2*T))*Y)*heat (Y/(2*T)) r
theorem smooth_heat (t:ℝ):reg (heat t) 0:=by
  intro r R;rw [heat_lift];unfold lift jet0 envelope
  fun_prop (disch:=exact (sinh_pos_iff.mpr R).ne')
theorem smooth_reduced (T Y:ℝ):reg (reduced T Y) 0:=by
  intro r R;exact (contDiffAt_const (c:=exp ((1-3/(2*T))*Y))).mul (smooth_heat _ _ R)
theorem lap_scalar (a:ℝ) (f:ℝ→ℝ) (r:ℝ):lap (fun x=>a*f x) r=a*lap f r:=by
  unfold lap;rw [deriv_const_mul_field']
  have E:(fun t=>sinh t^2*(a*deriv f t))=fun t=>a*(sinh t^2*deriv f t):=by funext t;ring
  rw [E,deriv_const_mul_field];ring

theorem in_rapidity {T Y z b:ℝ} (P:0<T) (V:0<Y) (Z:0<z) (B:0<b) (x y:ℝ) (A:0<(z-b)^2+x^2+y^2):
    HasDerivAt (fun h=>inChart (reduced T h) b z x y)
      (spinOperator T (inChart (reduced T Y) b) z x y-inChart (reduced T Y) b z x y) Y:=by
  let r:=arcosh (chord z b x y)
  have R:0<r:=arcosh_pos (chord_pos Z B A)
  have h:=heat_equation (div_pos V (by positivity:0<2*T)) R
  have H:=(((hasDerivAt_id Y).const_mul (1-3/(2*T))).exp).mul (h.comp Y ((hasDerivAt_id Y).div_const (2*T)))
  unfold spinOperator;rw [ricci_shift _ Z x y (chart_regular (smooth_reduced T Y) Z B x y A),geometric_lap (smooth_reduced T Y) Z B x y A]
  change HasDerivAt (fun h=>reduced T h r) (2*reduced T Y r+(lap (reduced T Y) r-3*reduced T Y r)/(2*T)-reduced T Y r) Y
  unfold reduced;rw [lap_scalar];apply H.congr_deriv
  simp only [id_eq,Pi.mul_apply,Function.comp_apply];ring

end AdS5CFT4.Perturbative.Regge.H3
#print axioms AdS5CFT4.Perturbative.Regge.H3.in_rapidity
