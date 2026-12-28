import AdS5CFT4.Gauge.MagneticIRBTZWave
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Selected exact zero-spatial-momentum decaying topological mode in
the actual BTZ throat.  ν=|μ|ell>0 and s=−ν H/ell².
The genuine radial electric profile (r+H)^(-ν) is regular in EF
coordinates and has the normalizable massive falloff. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticIR.Wave
open Real Set Filter
open scoped Topology
open AdS5CFT4.Gauge.MagneticBTZ (f)

def decay (ell H nu:ℝ):ℝ:= -nu*H/ell^2
def profile (H nu r:ℝ):ℝ:= (r+H)^(-nu)
def af (ell H nu r:ℝ):ℝ:=ell/r*profile H nu r
def bf (H nu mu r:ℝ):ℝ:=nu/(mu*(r+H))*profile H nu r
def ef (ell H nu mu r:ℝ):ℝ:= -decay ell H nu/mu*profile H nu r

theorem profile_jet {H nu r:ℝ} (hp:0<r+H) :
    HasDerivAt (profile H nu) (-nu/(r+H)*profile H nu r) r := by
  have a:= (hasDerivAt_rpow_const (x:=r+H) (p:=-nu) (Or.inl hp.ne')).comp r
    ((hasDerivAt_id r).add_const H)
  apply a.congr_deriv
  unfold profile
  simp
  rw [show -nu-1=-nu+(-1) by ring,rpow_add hp,rpow_neg_one]
  ring

theorem U_exact {ell r:ℝ} (he:0<ell) (hr:0<r) (H nu:ℝ) :
    U ell (af ell H nu) r = profile H nu r := by
  unfold U af
  field_simp

theorem V_exact {ell r H mu:ℝ} (he:0<ell) (hr:0<r) (hp:0<r+H)
    (hm:mu≠0) (nu:ℝ) :
    Vv ell H (bf H nu mu) (ef ell H nu mu) r =
      nu/(mu*ell)*profile H nu r := by
  unfold Vv bf ef decay f
  field_simp
  ring

theorem U_jet {ell H r:ℝ} (he:0<ell) (hr:0<r) (hH:0<H) (nu:ℝ) :
    HasDerivAt (U ell (af ell H nu)) (-nu/(r+H)*profile H nu r) r :=
  (profile_jet (nu:=nu) (by positivity : 0<r+H)).congr_of_eventuallyEq
    ((eventually_gt_nhds hr).mono fun t ht=>U_exact he ht H nu)

theorem V_jet {ell H r mu:ℝ} (he:0<ell) (hr:0<r) (hH:0<H) (hm:mu≠0) (nu:ℝ) :
    HasDerivAt (Vv ell H (bf H nu mu) (ef ell H nu mu))
      (nu/(mu*ell)*(-nu/(r+H)*profile H nu r)) r :=
  ((profile_jet (nu:=nu) (by positivity : 0<r+H)).const_mul (nu/(mu*ell))).congr_of_eventuallyEq
    ((eventually_gt_nhds hr).mono fun t ht=>V_exact he ht (by positivity) hm nu)

theorem actual_EF_mode {ell H r mu nu W:ℝ} (he:0<ell) (hr:0<r) (hH:0<H) (hm:mu≠0)
    (hw:0<W) (hn:nu^2=(mu*ell)^2) (B v:ℝ) :
    waveEq ell H W B mu (decay ell H nu) (af ell H nu) (bf H nu mu) (ef ell H nu mu) v r := by
  rw [wave_equiv he hw hr H B mu v (V_jet he hr hH hm nu) (U_jet he hr hH nu)]
  rw [U_exact he hr H nu]
  unfold decay Vr af bf ef
  have hp:0<r+H:=by positivity
  refine ⟨?_,?_,?_⟩
  · field_simp [he.ne',hr.ne',hm,hp.ne']
    rw [mul_pow] at hn
    ring_nf
    rw [hn]
    ring
  · unfold decay
    field_simp [he.ne',hm]
    ring
  · field_simp [hm,hp.ne']

theorem physical_mode {ell H r mu W:ℝ} (he:0<ell) (hr:0<r) (hH:0<H) (hm:mu≠0)
    (hw:0<W) (B v:ℝ) :
    waveEq ell H W B mu (decay ell H (|mu| * ell))
      (af ell H (|mu| * ell)) (bf H (|mu| * ell) mu) (ef ell H (|mu| * ell) mu) v r :=
  actual_EF_mode he hr hH hm hw (by rw [mul_pow,mul_pow,sq_abs]) B v

theorem decay_negative {ell H mu:ℝ} (he:0<ell) (hH:0<H) (hm:mu≠0) :
    decay ell H (|mu| * ell)<0:=by
  unfold decay
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos
    (mul_pos (abs_pos.mpr hm) he)) hH) (by positivity)

def hawkingT (ell H:ℝ):ℝ:=H/(2*π*ell^2)

theorem measured_frequency {ell H mu:ℝ} (he:0<ell) :
    decay ell H (|mu| * ell)= -2*π*hawkingT ell H*(|mu| * ell) := by
  unfold decay hawkingT
  field_simp

theorem mode_nonzero {H r nu:ℝ} (hp:0<r+H) : profile H nu r≠0 :=
  (rpow_pos_of_pos hp _).ne'

#print axioms profile_jet
#print axioms physical_mode
#print axioms measured_frequency
end AdS5CFT4.Gauge.MagneticIR.Wave
