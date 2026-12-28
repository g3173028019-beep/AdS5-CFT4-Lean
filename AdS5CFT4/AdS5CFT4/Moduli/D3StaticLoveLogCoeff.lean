import AdS5CFT4.Moduli.D3StaticLoveLogGauss
import AdS5CFT4.Moduli.BFScreenWallis

/-! Actual shifted Legendre mode series coefficients are expressible
using the previous independent Wallis half-Gauss coefficients. The two
convergent endpoint sums telescope exactly, avoiding a quoted connection
formula at q=1. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.StaticLove
open Real Filter Set Finset
open scoped Topology ENNReal BigOperators
open AdS5CFT4.SUSY.Blocks AdS5CFT4.SUSY.PositiveBlock
open AdS5CFT4.Moduli.BFScreen (hc hc_exact hc_bounds hc_pos)

def gc(n:ℕ):ℝ:=hc n/(2*(n:ℝ)-1)^2

theorem hc_step (n:ℕ):
    hc (n+1)=((n:ℝ)+1/2)^2/((n:ℝ)+1)^2*hc n:=by
  unfold hc
  rw [coeff]
  unfold step
  ring

theorem odd_ne (n:ℕ):2*(n:ℝ)-1≠0:=by
  cases n with
  | zero=>norm_num
  | succ n=>
    push_cast
    exact ne_of_gt (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])

theorem gc_succ(n:ℕ):gc (n+1)=hc n/(4*((n:ℝ)+1)^2):=by
  unfold gc
  rw [hc_step]
  push_cast
  field_simp [show (n:ℝ)+1≠0 by positivity,show 2*((n:ℝ)+1)-1≠0 by exact ne_of_gt (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])]
  ring

theorem gc_step(n:ℕ):
    gc (n+1)=((n:ℝ)-1/2)^2/((n:ℝ)+1)^2*gc n:=by
  rw [gc_succ]
  unfold gc
  rw [show ((n:ℝ)-1/2)^2=(2*(n:ℝ)-1)^2/4 by ring]
  rw [div_div,div_mul_div_comm,mul_comm ((2*(n:ℝ)-1)^2) (hc n),
    mul_div_mul_right _ _ (pow_ne_zero 2 (odd_ne n))]


theorem gc_complex(n:ℕ):(gc n:ℂ)=logGauss.coeff n:=by
  induction n with
  | zero=>norm_num [gc,BFScreen.hc,coeff,logGauss,gauss,ordinaryHypergeometricSeries,ordinaryHypergeometricCoefficient]
  | succ n ih=>
    have E:=gauss_step (-1/2:ℂ) (-1/2) 1 log_regular n
    rw [gc_step]
    push_cast
    rw [ih]
    have P:(n:ℂ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero n
    change ((n:ℂ)+1)*(1+n)*(logGauss.coeff (n+1))=
      ((-1/2:ℂ)+n)*((-1/2:ℂ)+n)*logGauss.coeff n at E
    rw [div_mul_eq_mul_div,div_eq_iff (pow_ne_zero 2 P)]
    linear_combination -E

theorem gc_pos(n:ℕ):0<gc n:=div_pos (hc_pos n) (sq_pos_of_ne_zero (odd_ne n))

theorem gc_partial(n:ℕ):∑j∈range (n+1),gc j=(4*(n:ℝ)+1)*hc n:=by
  induction n with
  | zero=>norm_num [gc,BFScreen.hc,coeff]
  | succ n ih=>
    rw [sum_range_succ,ih,gc_succ,hc_step]
    push_cast
    field_simp [show (n:ℝ)+1≠0 by positivity]
    ring

theorem g1c_partial(n:ℕ):∑j∈range (n+1),(j:ℝ)*gc j=(n:ℝ)*hc n:=by
  induction n with
  | zero=>norm_num
  | succ n ih=>
    rw [sum_range_succ,ih,gc_succ,hc_step]
    push_cast
    field_simp [show (n:ℝ)+1≠0 by positivity]
    ring

theorem g0_series {q:ℝ}(hq:|q|<1):HasSum (fun n:ℕ=>q^n*gc n) (g0 q):=by
  have R:‖(q:ℂ)‖ₑ<1:=by
    have H:‖(q:ℂ)‖<1:=by simpa [Complex.norm_real,Real.norm_eq_abs] using hq
    exact ENNReal.coe_lt_coe.mpr (show ‖(q:ℂ)‖₊<1 from H)
  have J:=Complex.reCLM.hasSum (powers logGauss (R.trans_le log_radius))
  simpa only [←gc_complex,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.reCLM_apply,
    Complex.ofReal_re,g0] using J

theorem g1_series {q:ℝ}(hq:|q|<1):
    HasSum (fun n:ℕ=>q^n*((n:ℝ)+1)*gc (n+1)) (g1 q):=by
  have R:‖(q:ℂ)‖ₑ<1:=by
    have H:‖(q:ℂ)‖<1:=by simpa [Complex.norm_real,Real.norm_eq_abs] using hq
    exact ENNReal.coe_lt_coe.mpr (show ‖(q:ℂ)‖₊<1 from H)
  have J:=Complex.reCLM.hasSum (powers (AdS5CFT4.SUSY.Blocks.slope logGauss) ((R.trans_le log_radius).trans_le (slope_radius logGauss)))
  convert J using 1
  · funext n
    rw [slope_coeff,←gc_complex]
    rw [show (n:ℂ)+1=(((n:ℝ)+1):ℂ) by push_cast;rfl]
    simp only [←Complex.ofReal_pow,Complex.reCLM_apply,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,Complex.natCast_re,Complex.natCast_im,zero_mul,mul_zero,sub_zero,zero_add,add_zero]
    ring
  · rfl

theorem g2_series {q:ℝ}(hq:|q|<1):
    HasSum (fun n:ℕ=>q^n/4*((n:ℝ)+1)/((n:ℝ)+2)*hc (n+1)) (g2 q):=by
  have R:‖(q:ℂ)‖ₑ<1:=by
    have H:‖(q:ℂ)‖<1:=by simpa [Complex.norm_real,Real.norm_eq_abs] using hq
    exact ENNReal.coe_lt_coe.mpr (show ‖(q:ℂ)‖₊<1 from H)
  have L:‖(q:ℂ)‖ₑ< (AdS5CFT4.SUSY.Blocks.slope (AdS5CFT4.SUSY.Blocks.slope logGauss)).radius:=
     ((R.trans_le log_radius).trans_le (slope_radius logGauss)).trans_le (slope_radius _)
  have J:=Complex.reCLM.hasSum (powers (AdS5CFT4.SUSY.Blocks.slope (AdS5CFT4.SUSY.Blocks.slope logGauss)) L)
  convert J using 1
  · funext n
    rw [slope_coeff,slope_coeff,←gc_complex]
    rw [show (n:ℂ)+1=(((n:ℝ)+1):ℂ) by push_cast;rfl,
      show ((n+1:ℕ):ℂ)+1=(((n:ℝ)+2):ℂ) by push_cast;ring]
    simp only [←Complex.ofReal_pow,Complex.reCLM_apply,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,Complex.natCast_re,Complex.natCast_im,zero_mul,mul_zero,sub_zero,zero_add,add_zero]
    norm_num
    rw [gc_succ (n+1)]
    push_cast
    field_simp [show (n:ℝ)+2≠0 by positivity]
    ring
  · rfl

#print axioms gc_complex
#print axioms gc_partial
#print axioms g1c_partial
#print axioms g2_series
end AdS5CFT4.Moduli.FullBlackD3.StaticLove
