import AdS5CFT4.SUSY.StringFlatDigamma
import AdS5CFT4.SUSY.AllChargeStringSquare

/-! # The nonanalytic threshold and its physical lip discontinuity
Each renormalized s-channel amplitude is its original meromorphic tower,
minus its own local, scale-dependent polynomial, at s=−2Rx. Normalize
by R^degree. The limits and cuts are stripped of ζ₃/c² and ζ₃²/c²,
respectively. This calculation does not determine an entire (in
particular a local crossing-polynomial) addition. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.StringFlat
open MixedString

def T (s:ℂ):=2/64*pubT s
def B (s:ℂ):=1/64*pubB s

def homogeneousT (z u:ℂ):= -(1/2)*(63*z^4-644*z^3*u+2772*z^2*u^2-5776*z*u^3+4800*u^4)
def homogeneousB (z u:ℂ):= -(135/56)*(462*z^7-11627*z^6*u+134274*z^5*u^2-908180*z^4*u^3+
  3841208*z^3*u^4-10071488*z^2*u^5+15053056*z*u^6-9838080*u^7)
def headT (z:ℂ):= -(63/2)*z^4
def headB (z:ℂ):= -(4455/4)*z^7

theorem hom (z R:ℂ)(h:R≠0):
    R⁻¹^4*T (R*z)=homogeneousT z R⁻¹ ∧ R⁻¹^7*B (R*z)=homogeneousB z R⁻¹:=by
  unfold T B pubT pubB homogeneousT homogeneousB;constructor <;>field_simp <;>ring

theorem head (z:ℂ):homogeneousT z 0=headT z ∧ homogeneousB z 0=headB z:=by
  unfold homogeneousT homogeneousB headT headB;constructor <;>ring

def removed (d:ℕ)(f:ℂ→ℂ)(orders:ℂ)(R x:ℝ):ℂ:=
  (R:ℂ)⁻¹^d*(polar f orders ((R:ℂ)*(-2*x))-
    orders/64*f ((R:ℂ)*(-2*x))*((Real.log R:ℂ)+Real.eulerMascheroniConstant))

theorem subtract (d:ℕ)(f:ℂ→ℂ)(k:ℂ)(R x:ℝ):removed d f k R x=
  ((R:ℂ)⁻¹^d*(k/64*f ((R:ℂ)*(-2*x))))*(Complex.digamma ((2+R*x:ℝ):ℂ)-(Real.log R:ℂ)):=by
  unfold removed polar;push_cast;rw [show 2-(R:ℂ)*(-2*x)/2=2+R*x by ring];ring

theorem thresholds {x:ℝ}(hx:0<x):
    Tendsto (fun R:ℝ↦removed 4 pubT 2 R x) atTop (𝓝 (headT (-2*x)*(Real.log x:ℂ))) ∧
    Tendsto (fun R:ℝ↦removed 7 pubB 1 R x) atTop (𝓝 (headB (-2*x)*(Real.log x:ℂ))):=by
  have J:Tendsto (fun R:ℝ↦(R:ℂ)⁻¹) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  let z:ℂ:= -2*x
  have HT:ContinuousAt (homogeneousT z) 0:=by unfold homogeneousT;fun_prop
  have HB:ContinuousAt (homogeneousB z) 0:=by unfold homogeneousB;fun_prop
  have C:=((HT.tendsto.comp J).mul (euclidean hx))
  have D:=((HB.tendsto.comp J).mul (euclidean hx))
  rw [(head z).1] at C;rw [(head z).2] at D
  constructor
  · apply C.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with R h
    simp only [Function.comp_apply];rw [subtract,←(hom z (R:ℂ) (by exact_mod_cast h.ne')).1];rfl
  · apply D.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with R h
    simp only [Function.comp_apply];rw [subtract,←(hom z (R:ℂ) (by exact_mod_cast h.ne')).2];rfl

/-- The nonanalytic continuation uses the principal log in w=−s/2.
The upper physical s lip is the *lower* w lip, so Disc_s = −2πi head.
Real polynomial local terms have identical limits on both lips. -/
def cut (P:ℂ→ℂ)(w:ℂ):=P (-2*w)*Complex.log w

theorem lips {x:ℝ}(hx:0<x){P:ℂ→ℂ}(p:Continuous P):
    Tendsto (cut P) (𝓝[{w:ℂ|w.im<0}] (-(x:ℂ)))
      (𝓝 (P (2*x)*((Real.log x:ℂ)-Real.pi*Complex.I))) ∧
    Tendsto (cut P) (𝓝[{w:ℂ|0≤w.im}] (-(x:ℂ)))
      (𝓝 (P (2*x)*((Real.log x:ℂ)+Real.pi*Complex.I))):=by
  have A:ContinuousAt (fun w:ℂ↦P (-2*w)) (-(x:ℂ)):=by fun_prop
  have hn:(-(x:ℂ)).re<0:=by simpa using hx
  have hi:(-(x:ℂ)).im=0:=by simp
  have hm:‖-(x:ℂ)‖=x:=by rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  constructor
  · convert (A.continuousWithinAt.tendsto.mul (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hn hi)) using 1 <;>simp [cut,hm] <;>ext w <;>simp [cut,neg_mul]
  · convert (A.continuousWithinAt.tendsto.mul (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hn hi)) using 1 <;>simp [cut,hm] <;>ext w <;>simp [cut,neg_mul]

theorem discontinuity (x:ℝ)(P:ℂ→ℂ):
    P (2*x)*((Real.log x:ℂ)-Real.pi*Complex.I)-P (2*x)*((Real.log x:ℂ)+Real.pi*Complex.I)=
    -(2*Real.pi*Complex.I)*P (2*x):=by ring

#print axioms thresholds
#print axioms lips
end AdS5CFT4.SUSY.StringFlat
