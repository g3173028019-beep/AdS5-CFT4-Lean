import AdS5CFT4.Localization.DGWRadial
/-! The signed localization density and the proposed theta density
are NOT pointwise equal. Their true difference is an integrable
total derivative on the full physical real eigenvalue line. -/
open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DGWIntegrationByParts
open DGWRadial InstantonMode
theorem bounds {y : ℝ} (hy : 0≤y) (r : ℝ) :
    |L y r|≤8*y^2+16*y ∧ |rational r|≤18 ∧ |Q y r|≤4*y+6 := by
  have d := dpos r
  have one : 1≤D r := by unfold D;nlinarith only [sq_nonneg r]
  have sq : r^2≤D r := by unfold D;linarith
  have a : |r|≤D r := by unfold D;nlinarith only [sq_nonneg (|r|-1),sq_abs r]
  have ss := pow_le_pow_left₀ (sq_nonneg r) sq 2
  have c2 : r^4≤(D r)^2 := by convert ss using 1 <;>ring
  have dd2 : D r≤(D r)^2 := by nlinarith only [one,sq_nonneg (D r-1)]
  have dd3 : (D r)^2≤(D r)^3 := by simpa [pow_succ] using mul_le_mul_of_nonneg_left one (sq_nonneg (D r))
  have a3 : |r|^3≤(D r)^2 := by have M:=mul_le_mul a sq (sq_nonneg r) d.le;rw [←sq_abs r] at M;convert M using 1 <;>ring
  constructor
  · have u : L y r≤0 := by
      unfold L
      have z : 0≤8*y^2*r^4/(D r)^2 := by positivity
      have w : 0≤16*y*r^4/(D r)^3 := by positivity
      linear_combination z+w
    rw [abs_of_nonpos u]
    calc
      _ = 8*y^2*(r^4/D r^2)+16*y*(r^4/D r^3) := by unfold L;ring
      _ ≤ 8*y^2*1+16*y*1 := by gcongr <;>rw [div_le_one (by positivity)] <;>first | exact c2 | exact c2.trans dd3
      _ = _ := by ring
  constructor
  · unfold rational;rw [abs_div,abs_of_pos (pow_pos d 3),div_le_iff₀ (pow_pos d 3),abs_le]
    constructor <;>unfold D <;>apply sub_nonneg.mp <;>ring_nf <;>positivity
  · unfold Q;rw [abs_div,abs_of_pos (pow_pos d 2),div_le_iff₀ (pow_pos d 2)]
    apply (abs_add_le _ _).trans;simp only [abs_mul,abs_pow,abs_of_nonneg hy];norm_num
    exact (add_le_add (mul_le_mul_of_nonneg_left a3 (by positivity : 0≤4*y)) (mul_le_mul_of_nonneg_left (a.trans dd2) (by norm_num : (0:ℝ)≤6))).trans_eq (by ring)

theorem deriv_density (y r : ℝ) : HasDerivAt (fun x ↦e y x*Q y x)
    (e y r*L y r-e y r*rational r) r := by
  have D' : HasDerivAt D (2*r) r := by
    apply (((hasDerivAt_id' r).pow 2).add_const 4).congr_deriv;simp
  have E' : HasDerivAt (e y) ((-2*y*r)*e y r) r := by
    apply ((((hasDerivAt_id' r).pow 2).const_mul (-y)).exp).congr_deriv
    unfold e;simp;ring
  have Q' := ((((hasDerivAt_id' r).pow 3).const_mul (4*y)).fun_add ((hasDerivAt_id' r).const_mul 6)).div (D'.pow 2) (pow_ne_zero 2 (dpos _).ne')
  apply (E'.fun_mul Q').congr_deriv
  unfold L rational;simp only [Pi.pow_apply,Pi.add_apply,Pi.div_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  field_simp [(dpos r).ne'];unfold D;ring

theorem weighted_i {y : ℝ} (hy : 0<y) {f : ℝ→ℝ} {M : ℝ} (mf : Measurable f) (b : ∀r,|f r|≤M) :
    Integrable (fun r ↦e y r*f r) := by
  apply ((integrable_exp_neg_mul_sq (b:=y) hy).mul_const M).mono' (by apply Measurable.aestronglyMeasurable;unfold e;fun_prop)
  filter_upwards with r;rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<e y r from exp_pos _)];exact mul_le_mul_of_nonneg_left (b _) (exp_pos _).le

theorem rational_mode {y : ℝ} (hy : 0<y) : A y=pref y*∫r : ℝ,e y r*rational r := by
  have hL := weighted_i hy (f:=L y) (by unfold L D;fun_prop) (fun r ↦(bounds hy.le r).1)
  have hR := weighted_i hy (f:=rational) (by unfold rational D;fun_prop) (fun r ↦(bounds hy.le r).2.1)
  have P : Tendsto (e y) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    simpa [Function.comp_def,neg_mul] using tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos hy).2 (tendsto_pow_atTop (by decide : 2≠0)))
  have tail : Tendsto (fun x ↦e y x*Q y x) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun r ↦?_) (by simpa using P.mul_const (4*y+6))
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<e y r from exp_pos _)];exact mul_le_mul_of_nonneg_left (bounds hy.le r).2.2 (exp_pos _).le
  have left : Tendsto (fun r ↦e y r*Q y r) atBot (𝓝 0) := by
    have T := (tail.comp tendsto_neg_atBot_atTop).neg;convert T using 1
    · funext r;unfold e Q D;simp;ring
    · simp
  have Z := integral_of_hasDerivAt_of_tendsto (deriv_density y) (hL.sub hR) left tail
  rw [integral_sub hL hR,sub_self] at Z;rw [scaled hy,sub_eq_zero.mp Z]

#print axioms rational_mode
end AdS5CFT4.Localization.DGWIntegrationByParts
