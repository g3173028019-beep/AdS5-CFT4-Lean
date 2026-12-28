import AdS5CFT4.Localization.CurvatureTiltKernelCore
import Mathlib.Analysis.Calculus.SmoothSeries
/-! Real Abel regulator of the actual ordered twisted rational
kernel. The exact differential identity follows term-by-term
before removing r<1, when both series and derivative converge
absolutely. No log finite part is adjusted by hand. -/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureTiltKernel

def dampedTerm(r u:ℝ)(n:ℕ)(φ:ℝ):ℂ:=
  (r:ℂ)^(n+1)*Complex.exp (2*(φ:ℂ)*(u:ℂ))*term φ u n
def dampedSlope(r u:ℝ)(n:ℕ)(φ:ℝ):ℂ:=
  2*(r:ℂ)^(n+1)*Complex.exp (2*(φ:ℂ)*(u:ℂ))*(wave φ n-wave (-φ) n)
def dampedKernel(r u φ:ℝ):ℂ:=∑'n:ℕ,dampedTerm r u n φ
def dampedDiff(r u φ:ℝ):ℂ:=dampedKernel r u φ-dampedKernel r 0 φ

lemma real_exp_deriv(u φ:ℝ):HasDerivAt (fun t:ℝ=>Complex.exp (2*(t:ℂ)*(u:ℂ)))
    (2*(u:ℂ)*Complex.exp (2*(φ:ℂ)*(u:ℂ))) φ:=by
  have H:=(((hasDerivAt_id' φ).ofReal_comp).const_mul (2:ℂ)).mul_const (u:ℂ)
  convert H.cexp using 1 <;> push_cast <;> ring
lemma wave_deriv(n:ℕ)(φ:ℝ):HasDerivAt (fun t:ℝ=>wave t n) (2*I*(p n:ℂ)*wave φ n) φ:=by
  unfold wave
  have D:=(((hasDerivAt_id' φ).const_mul (2:ℝ)).mul_const (p n)).ofReal_comp.mul_const I
  convert D.cexp using 1 <;> (try simp only [Pi.neg_apply]) <;> push_cast <;> ring
lemma wave_neg_deriv(n:ℕ)(φ:ℝ):HasDerivAt (fun t:ℝ=>wave (-t) n) (-2*I*(p n:ℂ)*wave (-φ) n) φ:=by
  unfold wave
  have D:=((((hasDerivAt_id' φ).neg).const_mul (2:ℝ)).mul_const (p n)).ofReal_comp.mul_const I
  convert D.cexp using 1 <;> (try simp only [Pi.neg_apply]) <;> push_cast <;> ring
lemma term_deriv(n:ℕ)(u φ:ℝ):
    HasDerivAt (fun t:ℝ=>term t u n)
      (2*I*(p n:ℂ)*wave φ n/plusDen u n+
        2*I*(p n:ℂ)*wave (-φ) n/minusDen u n) φ:=by
  unfold term
  convert ((wave_deriv n φ).div_const _).sub ((wave_neg_deriv n φ).div_const _) using 1 <;>ring

theorem damped_deriv(r u:ℝ)(n:ℕ)(φ:ℝ):HasDerivAt (dampedTerm r u n) (dampedSlope r u n φ) φ:=by
  unfold dampedTerm dampedSlope
  have D:HasDerivAt (fun t:ℝ=>Complex.exp (2*(t:ℂ)*(u:ℂ))*term t u n) _ φ:=
    (real_exp_deriv u φ).mul (term_deriv n u φ)
  rw [show (fun t:ℝ=>(r:ℂ)^(n+1)*Complex.exp (2*(t:ℂ)*(u:ℂ))*term t u n)=
    (fun t:ℝ=>(r:ℂ)^(n+1)*(Complex.exp (2*(t:ℂ)*(u:ℂ))*term t u n)) by funext t;ring]
  apply (D.const_mul ((r:ℂ)^(n+1))).congr_deriv
  unfold term
  have P:=plus_ne u n
  have M:=minus_ne u n
  unfold plusDen at P ⊢
  unfold minusDen at M ⊢
  field_simp [P,M]
  ring

lemma damped_term_bound(r u:ℝ)(n:ℕ)(φ:ℝ)(R:0≤r):
    ‖dampedTerm r u n φ‖≤r^(n+1)*Real.exp (2*φ*u)*2:=by
  have A:‖term φ u n‖≤2:=by
    unfold term
    apply (norm_sub_le _ _).trans
    rw [norm_div,norm_div,wave_norm,wave_norm]
    have P:1≤‖plusDen u n‖:=le_trans (by unfold p;linarith [Nat.cast_nonneg (α:=ℝ) n]) (plus_bound u n)
    have M:1≤‖minusDen u n‖:=le_trans (by unfold p;linarith [Nat.cast_nonneg (α:=ℝ) n]) (minus_bound u n)
    have E:1/‖plusDen u n‖≤1:=div_le_one (by linarith :0<‖plusDen u n‖) |>.mpr P
    have F:1/‖minusDen u n‖≤1:=div_le_one (by linarith :0<‖minusDen u n‖) |>.mpr M
    exact (add_le_add E F).trans (by norm_num)
  unfold dampedTerm
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg R,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_left A (by positivity)
lemma damped_sum(r u φ:ℝ)(R:0≤r)(R1:r<1):Summable (fun n:ℕ=>dampedTerm r u n φ):=by
  apply Summable.of_norm_bounded (((summable_nat_add_iff 1).2
    (summable_geometric_of_lt_one R R1)).mul_right (Real.exp (2*φ*u)*2))
  intro n
  exact (damped_term_bound r u n φ R).trans (by ring_nf;exact le_rfl)

lemma damped_slope_bound(r u L:ℝ)(n:ℕ)(φ:ℝ)(R:0≤r)(F:|φ|≤L):
    ‖dampedSlope r u n φ‖≤4*Real.exp (2 * L * |u|)*r^(n+1):=by
  have W:‖wave φ n-wave (-φ) n‖≤2:=(norm_sub_le _ _).trans (by rw [wave_norm,wave_norm];norm_num)
  have E:Real.exp (2*φ*u)≤Real.exp (2 * L * |u|):=Real.exp_le_exp.mpr (by
    calc
      _≤|2*φ*u|:=le_abs_self _
      _=2 * |φ| * |u|:=by rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left F (by norm_num)) (abs_nonneg _))
  unfold dampedSlope
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg R,Complex.norm_exp,
    Complex.norm_ofNat,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,
    mul_zero,sub_zero]
  calc
    _≤2*r^(n+1)*Real.exp (2 * L * |u|)*2:=mul_le_mul
      (mul_le_mul_of_nonneg_left E (by positivity)) W (norm_nonneg _) (by positivity)
    _=_:=by ring

theorem actual_damped_deriv(r u φ:ℝ)(R:0≤r)(R1:r<1):
    HasDerivAt (dampedKernel r u) (∑'n:ℕ,dampedSlope r u n φ) φ:=by
  let L:=|φ|+1
  have P:φ∈Ioo (-L) L:=by unfold L;constructor <;>linarith [neg_abs_le φ,le_abs_self φ]
  exact hasDerivAt_tsum_of_isPreconnected
    (((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one R R1)).mul_left (4*Real.exp (2 * L * |u|)))
    isOpen_Ioo isPreconnected_Ioo (fun n y _=>damped_deriv r u n y)
    (fun n y Y=>damped_slope_bound r u L n y R (abs_le.mpr ⟨Y.1.le,Y.2.le⟩))
    P (damped_sum r u φ R R1) P

#print axioms actual_damped_deriv
end AdS5CFT4.Localization.CurvatureTiltKernel
