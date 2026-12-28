import AdS5CFT4.Localization.CuspLadderHarmonicBounds
/-! A bounded rational Riccati test slope calibrated to the
actual cosh-well depression. Its exact positive excess over
the squared slope supplies a global O(1) error bound, not
only a local quadratic comparison. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.LadderHarmonic
open Perturbative.CuspLadder

def f(φ x:ℝ):ℝ:=Real.sqrt (curv φ)*x/(1+u φ x)
def fD(φ x:ℝ):ℝ:=Real.sqrt (curv φ)*(1-u φ x)/(1+u φ x)^2
def q(κ φ x:ℝ):ℝ:=Real.sqrt κ*f φ x
def qD(κ φ x:ℝ):ℝ:=Real.sqrt κ*fD φ x
def err(φ:ℝ):ℝ:=9*curv φ/(4*peak φ)

lemma u_den_pos{φ:ℝ}(P:-1<Real.cos φ)(x:ℝ):0<1+u φ x:=by positivity [u_nonneg P x]
lemma f_jet{φ:ℝ}(P:-1<Real.cos φ)(x:ℝ):HasDerivAt (f φ) (fD φ x) x:=by
  have U:HasDerivAt (u φ) (2*x/width φ) x:=by
    unfold u
    convert ((hasDerivAt_id x).pow 2).div_const (width φ) using 1
    · funext y;rfl
    · simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  have D:=((hasDerivAt_id x).const_mul (Real.sqrt (curv φ))).div (U.const_add 1) ((u_den_pos P x).ne')
  unfold f fD
  apply D.congr_deriv
  simp only [id_eq]
  unfold u
  field_simp [(width_pos P).ne', (u_den_pos P x).ne']
  ring

lemma f_sq{φ:ℝ}(P:-1<Real.cos φ)(x:ℝ):f φ x^2=peak φ*z φ x*(1-z φ x):=by
  unfold f z
  rw [div_pow,mul_pow,Real.sq_sqrt (curv_pos P).le]
  rw [show curv φ*x^2=peak φ*u φ x by unfold curv u;ring]
  field_simp [(u_den_pos P x).ne'] <;>ring

lemma fD_exact{φ:ℝ}(P:-1<Real.cos φ)(x:ℝ):fD φ x=Real.sqrt (curv φ)*(1-z φ x)*(1-2*z φ x):=by
  unfold fD z
  field_simp [(u_den_pos P x).ne']
  ring

lemma f_abs{φ:ℝ}(P:-1<Real.cos φ)(x:ℝ):|f φ x|≤Real.sqrt (peak φ):=by
  rw [←sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _),sq_abs,Real.sq_sqrt (peak_pos P).le,f_sq P]
  have Z:=z_nonneg P x
  have W: z φ x*(1-z φ x)≤1:=by nlinarith [sq_nonneg (z φ x)]
  have E:=mul_le_mul_of_nonneg_left W (peak_pos P).le
  nlinarith

lemma fD_abs{φ:ℝ}(P:-1<Real.cos φ)(x:ℝ):|fD φ x|≤Real.sqrt (curv φ):=by
  rw [fD_exact P,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  have Z:=z_nonneg P x
  have W: z φ x≤1:=(z_lt_one P x).le
  have A:|1-z φ x|≤1:=abs_le.mpr (by constructor <;>linarith)
  have B:|1-2*z φ x|≤1:=abs_le.mpr (by constructor <;>linarith)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left A (Real.sqrt_nonneg _)) B (abs_nonneg _) (by positivity)).trans_eq (by ring)

lemma q_jet{φ:ℝ}(P:-1<Real.cos φ)(κ x:ℝ):HasDerivAt (q κ φ) (qD κ φ x) x:=(f_jet P x).const_mul _
lemma q_abs{φ:ℝ}(P:-1<Real.cos φ)(κ x:ℝ):|q κ φ x|≤Real.sqrt κ*Real.sqrt (peak φ):=by unfold q;rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)];exact mul_le_mul_of_nonneg_left (f_abs P x) (Real.sqrt_nonneg _)
lemma qD_abs{φ:ℝ}(P:-1<Real.cos φ)(κ x:ℝ):|qD κ φ x|≤Real.sqrt κ*Real.sqrt (curv φ):=by unfold qD;rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)];exact mul_le_mul_of_nonneg_left (fD_abs P x) (Real.sqrt_nonneg _)
lemma qD_cont{φ:ℝ}(P:-1<Real.cos φ)(κ:ℝ):Continuous (qD κ φ):=by
  have U:Continuous (u φ):=by unfold u;fun_prop
  have C:Continuous (fun x:ℝ=>Real.sqrt (curv φ)*(1-u φ x)/(1+u φ x)^2):=
    (continuous_const.mul (continuous_const.sub U)).div ((continuous_const.add U).pow 2) (fun x:ℝ=>by change (1+u φ x)^2≠0;exact pow_ne_zero _ (u_den_pos P x).ne')
  exact continuous_const.mul C

lemma err_nonneg{φ:ℝ}(P:-1<Real.cos φ):0≤err φ:=by unfold err;positivity [curv_pos P,peak_pos P]

theorem global_calibration{κ φ:ℝ}(K:0<κ)(P:-1<Real.cos φ)(x:ℝ):
    Real.sqrt κ*Real.sqrt (curv φ)-err φ≤κ*dip φ x-(q κ φ x)^2+qD κ φ x:=by
  let b:=Real.sqrt (curv φ)
  let k:=Real.sqrt κ
  let a:=peak φ
  let s:=z φ x
  have A:0<a:=peak_pos P
  have B:0<b:=Real.sqrt_pos.mpr (curv_pos P)
  have C:0<k:=Real.sqrt_pos.mpr K
  have B2:b^2=curv φ:=Real.sq_sqrt (curv_pos P).le
  have K2:k^2=κ:=Real.sq_sqrt K.le
  have Z:0≤ s:=z_nonneg P x
  have D: a*s ≤ dip φ x:=dip_rational_lower P x
  have F:f φ x^2=a*s*(1-s):=f_sq P x
  have G:fD φ x=b*(1-s)*(1-2*s):=fD_exact P x
  have H:0≤(2*a*k*s-3*b)^2:=sq_nonneg _
  have E:4*a*(κ*a*s^2-3*k*b*s+err φ)=(2*a*k*s-3*b)^2:=by
    unfold err
    change 4*a*(κ*a*s^2-3*k*b*s+9*(curv φ)/(4*a))=_
    rw [←B2,←K2]
    field_simp [A.ne']
    ring
  have J:0≤κ*a*s^2-3*k*b*s+err φ:=by
    by_contra! N
    have W:=mul_neg_of_pos_of_neg (show 0<4*a by positivity) N
    rw [E] at W
    exact (not_lt_of_ge H) W
  have W:0≤2*k*b*s^2:=by positivity
  have V:=mul_le_mul_of_nonneg_left D K.le
  unfold q qD
  rw [mul_pow,Real.sq_sqrt K.le,F,G]
  change k*b-err φ≤κ*dip φ x-κ*(a*s*(1-s))+k*(b*(1-s)*(1-2*s))
  nlinarith only [J,W,V]

#print axioms f_jet
#print axioms global_calibration
end AdS5CFT4.Localization.LadderHarmonic
