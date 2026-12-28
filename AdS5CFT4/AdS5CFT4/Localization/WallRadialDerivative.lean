import AdS5CFT4.Localization.WallHemisphere
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Excited protected radial packets at the actual SU(N) S-wall:
arbitrary derivatives in the complex Gaussian width under the
literal tracefree Cartan Fourier integral are justified by a common
real positive polynomial-Gaussian envelope. -/
noncomputable section
open MeasureTheory Filter Real Finset
open scoped Topology
namespace AdS5CFT4.Localization.WallRadial
open WallCartan WallRootLimit WallGaussianPair WallGaussianLimit WallHemisphere

def qrad {n : ℕ} (x : C n) : ℝ := π*‖x‖^2

def jet {n : ℕ} (k : ℕ) (s : ℂ) (m x : C n) : ℂ :=
  (qrad x:ℂ)^k*(chi x m*packet s x)

def moment {n : ℕ} (k : ℕ) (s : ℂ) (m : C n) : ℂ :=
  ∫x:C n,jet k s m x

lemma gaussian_poly_i {n : ℕ} (k : ℕ) {a : ℝ} (A : 0<a) :
    Integrable (fun x:C n ↦ ‖x‖^k*Real.exp (-a*‖x‖^2)) := by
  have B:0<a/2:=half_pos A
  have G:Integrable (fun x:C n ↦Real.exp (-(a/2)*‖x‖^2)):=by
    by_contra K
    have Z:=integral_undef K
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm B] at Z
    exact (Real.rpow_pos_of_pos (div_pos pi_pos B) _).ne' Z
  apply (G.const_mul ((k.factorial:ℝ)*exp (1/(2*a)))).mono'
    (by apply Continuous.aestronglyMeasurable;fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have P:‖x‖^k≤(k.factorial:ℝ)*exp ‖x‖:=by
    have T:=Real.pow_div_factorial_le_exp ‖x‖ (norm_nonneg x) k
    simpa [mul_comm] using (div_le_iff₀ (show 0<(k.factorial:ℝ) by positivity)).mp T
  have S:‖x‖-a*‖x‖^2≤1/(2*a)-(a/2)*‖x‖^2:=by
    apply (le_of_mul_le_mul_left (a:=2*a) _ (by positivity))
    field_simp [A.ne']
    nlinarith [sq_nonneg (a*‖x‖-1)]
  calc
    _≤((k.factorial:ℝ)*exp ‖x‖)*exp (-a*‖x‖^2):=mul_le_mul_of_nonneg_right P (exp_pos _).le
    _=(k.factorial:ℝ)*exp (‖x‖-a*‖x‖^2):=by rw [mul_assoc,←exp_add,sub_eq_add_neg,neg_mul]
    _≤(k.factorial:ℝ)*exp (1/(2*a)-(a/2)*‖x‖^2):=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr S) (by positivity)
    _=_:=by rw [exp_sub,div_eq_mul_inv,←exp_neg,neg_mul];ring

lemma jet_meas {n : ℕ} (k : ℕ) (s : ℂ) (m : C n) :
    AEStronglyMeasurable (jet k s m) volume:=by
  apply Continuous.aestronglyMeasurable
  unfold jet qrad packet
  exact (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_norm.pow 2))).pow k |>.mul
    ((chi_cont m).mul ((show Continuous (W s) by unfold W;fun_prop).mul cont_poly))

def jetEnvelope {n : ℕ} (k : ℕ) (y : ℝ) (x : C n) : ℝ :=
  π^k*2^(n.choose 2)*(‖x‖^(2*k+n.choose 2)*exp (-π*y*‖x‖^2))

lemma jet_bound {n : ℕ} (k : ℕ) (s : ℂ) (m x : C n) {y : ℝ} (Y : y ≤ Complex.re s) :
    ‖jet k s m x‖≤jetEnvelope k y x := by
  unfold jet qrad jetEnvelope packet
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    norm_mul,norm_mul,chi_norm,one_mul,Wnorm]
  calc
    _≤(π*‖x‖^2)^k*(exp (-π*y*‖x‖^2)*(2*‖x‖)^(n.choose 2)):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul (exp_le_exp.mpr _) (poly_bound x) (norm_nonneg _) (exp_pos _).le
      unfold a
      nlinarith [mul_nonneg (mul_nonneg pi_pos.le (sub_nonneg.mpr Y)) (sq_nonneg ‖x‖)]
    _=_:=by rw [mul_pow,mul_pow,←pow_mul,pow_add];ring

lemma envelope_i {n : ℕ} (k : ℕ) {y : ℝ} (Y : 0<y) :
    Integrable (jetEnvelope (n:=n) k y):=by
  unfold jetEnvelope
  apply ((gaussian_poly_i (n:=n) (2*k+n.choose 2) (mul_pos pi_pos Y)).const_mul
    (π^k*2^(n.choose 2))).congr
  filter_upwards with x
  simp only [neg_mul]

lemma jet_i {n : ℕ} (k : ℕ) {s : ℂ} (S : 0<s.re) (m : C n) :
    Integrable (jet k s m) :=by
  apply (envelope_i k S).mono' (jet_meas k s m)
  exact Eventually.of_forall (fun x ↦jet_bound k s m x le_rfl)

lemma jet_D {n : ℕ} (k : ℕ) (s : ℂ) (m x : C n) :
    HasDerivAt (fun z:ℂ ↦jet k z m x) (-jet (k+1) s m x) s:=by
  let c:ℂ:=qrad x
  have D:HasDerivAt (fun z:ℂ ↦W z x) (-c*W s x) s:=by
    have T:=((hasDerivAt_id s).const_mul (-c)).cexp
    convert T using 1
    · funext z;unfold W c qrad;simp only [id_eq];congr 1;push_cast;ring
    · unfold W c qrad;simp only [id_eq];push_cast
      rw [show (- (π:ℂ)*s*(‖x‖:ℂ)^2)= -((π:ℂ)*(‖x‖:ℂ)^2)*s by ring]
      ring
  have H:=((D.mul_const (poly x)).const_mul (chi x m)).const_mul (c^k)
  convert H using 1
  · rfl
  · unfold jet packet c;rw [pow_succ];ring

theorem moment_D {n : ℕ} (k : ℕ) {s : ℂ} (S : 0<s.re) (m : C n) :
    HasDerivAt (fun z:ℂ ↦moment k z m) (-moment (k+1) s m) s:=by
  let U:Set ℂ:={z|s.re/2<z.re}
  have N:U∈𝓝 s:=(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by dsimp [U];linarith)
  have B:∀ᵐ x:C n ∂volume,∀z∈U,‖-jet (k+1) z m x‖≤jetEnvelope (k+1) (s.re/2) x:=by
    filter_upwards with x
    intro z hz
    rw [norm_neg]
    exact jet_bound (k+1) z m x hz.le
  have D:HasDerivAt (fun z:ℂ ↦∫x:C n,jet k z m x)
    (∫x:C n,-jet (k+1) s m x) s:=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=fun z x ↦jet k z m x) (F':=fun z x ↦-jet (k+1) z m x)
      N (Eventually.of_forall (fun z ↦jet_meas k z m)) (jet_i k S m)
      ((jet_i (k+1) S m).neg.aestronglyMeasurable) B
      (envelope_i (k+1) (half_pos S)) (Eventually.of_forall (fun x z _ ↦jet_D k z m x))).2
  rw [integral_neg] at D
  exact D

#print axioms jet_i
#print axioms moment_D
end AdS5CFT4.Localization.WallRadial
