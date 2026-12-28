import AdS5CFT4.Moduli.BFScreenHorizonGauss
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.PSeries
/-! Exact connection between the *actual* horizon Gauss
coefficients and Wallis' product. Sharp coefficient bounds
give the logarithmic UV term and an absolutely convergent
regular finite part without invoking an asymptotic series
formula at the singular endpoint. -/
noncomputable section
namespace AdS5CFT4.Moduli.BFScreen
open Real Filter Set Finset
open scoped Topology
open AdS5CFT4.SUSY.PositiveBlock

def hc(n:ℕ):ℝ:=coeff (1/2) n
def hErr(n:ℕ):ℝ:=hc n-1/(π*(n:ℝ))

theorem hc_pos(n:ℕ):0<hc n:=coeff_pos (by norm_num) n

theorem wallis_hc(n:ℕ):Wallis.W n*(2*(n:ℝ)+1)*hc n=1:=by
  induction n with
  | zero => norm_num [Wallis.W,hc,coeff]
  | succ n ih =>
    rw [Wallis.W_succ]
    unfold hc at ih ⊢
    rw [coeff]
    unfold step
    push_cast
    have A:0<(n:ℝ)+1:=by positivity
    have B:0<2*(n:ℝ)+1:=by positivity
    have C:0<2*(n:ℝ)+3:=by positivity
    calc _=Wallis.W n*(2*(n:ℝ)+1)*coeff (1/2) n:=by
           norm_num
           field_simp [A.ne',B.ne',C.ne'] <;>ring
         _=1:=ih

theorem hc_exact(n:ℕ):hc n=1/(Wallis.W n*(2*(n:ℝ)+1)):=by
  apply (eq_div_iff (by positivity [Wallis.W_pos n])).mpr
  linear_combination wallis_hc n

theorem hc_bounds{n:ℕ}(hn:0<n):
    2/(π*(2*(n:ℝ)+1)) ≤ hc n ∧ hc n ≤ 1/(π*(n:ℝ)):=by
  have N:0<(n:ℝ):=by exact_mod_cast hn
  have P:=Real.pi_pos
  have W:=Wallis.W_pos n
  have Q:0<2*(n:ℝ)+1:=by positivity
  have R:0<2*(n:ℝ)+2:=by positivity
  rw [hc_exact]
  constructor
  · apply (div_le_div_iff₀ (mul_pos P Q) (mul_pos W Q)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right (Wallis.W_le n) Q.le]
  · apply (div_le_div_iff₀ (mul_pos W Q) (mul_pos P N)).mpr
    have L:=Wallis.le_W n
    have L':π*(2*(n:ℝ)+1) ≤ 2*(2*(n:ℝ)+2)*Wallis.W n:=by
      have K:((2:ℝ)*n+1)/(2*n+2)*(π/2)=π*(2*n+1)/(2*(2*n+2)):=by field_simp [R.ne'] <;>ring
      rw [K] at L
      have K:= (div_le_iff₀ (mul_pos (by norm_num:0<(2:ℝ)) R)).mp L
      nlinarith only [K]
    have T:=mul_le_mul_of_nonneg_right L' Q.le
    have S:π*(n:ℝ)* (2*(2*(n:ℝ)+2)) ≤ π*(2*(n:ℝ)+1)^2:=by
      calc _=π*((n:ℝ)*(2*(2*(n:ℝ)+2))):=by ring
           _≤_:=mul_le_mul_of_nonneg_left (by nlinarith: (n:ℝ)*(2*(2*(n:ℝ)+2))≤(2*(n:ℝ)+1)^2) P.le
    have I:π*(n:ℝ)* (2*(2*(n:ℝ)+2)) ≤ (Wallis.W n*(2*(n:ℝ)+1))*(2*(2*(n:ℝ)+2)):=by
      nlinarith only [S,T]
    simp only [one_mul]
    by_contra! e
    have B:=mul_lt_mul_of_pos_right e (show 0<2*(2*(n:ℝ)+2) by positivity)
    nlinarith only [B,I]

theorem hErr_bound{n:ℕ}(N:0<n):
    |hErr n| ≤ 1/(π*(n:ℝ)^2):=by
  have P:=pi_pos
  have Q:0<(n:ℝ):=by exact_mod_cast N
  have C:=hc_bounds N
  unfold hErr
  rw [abs_of_nonpos (sub_nonpos.mpr C.2)]
  calc _≤1/(π*(n:ℝ))-2/(π*(2*(n:ℝ)+1)):=by linarith [C.1]
       _=1/(π*(n:ℝ)*(2*(n:ℝ)+1)):=by
         field_simp [P.ne',Q.ne',show 2*(n:ℝ)+1≠0 by positivity] <;>ring
       _≤_:=by
         apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
         calc _≤π*((n:ℝ)*(2*(n:ℝ)+1)):=mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (n:ℝ),Q]) P.le
              _=_:=by ring

theorem hErr_summable:Summable (fun n:ℕ=>|hErr n|):=by
  rw [←summable_nat_add_iff 1]
  have S:Summable (fun n:ℕ=>1/(π*((n:ℝ)+1)^2)):=by
    have H:=((summable_one_div_nat_pow (p:=2)).mpr (by decide)).mul_left (π⁻¹)
    have T:= (summable_nat_add_iff 1).mpr H
    apply T.congr
    intro n
    push_cast
    field_simp [pi_ne_zero,show (n:ℝ)+1≠0 by positivity] <;>ring
  apply S.of_nonneg_of_le (fun n=>abs_nonneg _) _
  intro n
  simpa using hErr_bound (Nat.succ_pos n)

theorem halfGauss_cast:halfGauss=AdS5CFT4.SUSY.Blocks.gauss ((1/2:ℝ):ℂ) ((1/2:ℝ):ℂ) (2*((1/2:ℝ):ℂ)):=by
  unfold halfGauss
  rw [show ((1/2:ℝ):ℂ)=1/2 by norm_num,show (2:ℂ)*(1/2)=1 by norm_num]

theorem half_real_series{x:ℝ}(x0:0≤x)(x1:x<1):
    HasSum (fun n:ℕ=>x^n*hc n) (h0 x):=by
  have H:=complex_sum (h:=1/2) (by norm_num) x0 x1
  rw [←halfGauss_cast] at H
  have J:=Complex.reCLM.hasSum H
  simpa only [Complex.reCLM_apply,Complex.ofReal_re,hc,h0] using J

#print axioms wallis_hc
#print axioms hErr_summable
#print axioms half_real_series
end AdS5CFT4.Moduli.BFScreen
