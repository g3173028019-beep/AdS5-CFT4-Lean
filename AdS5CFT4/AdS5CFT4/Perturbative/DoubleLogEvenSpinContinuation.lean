import AdS5CFT4.Perturbative.DoubleLogCatalanBranch
import AdS5CFT4.Perturbative.TwistTwoContinuedInteger

/-! Independent leading two-loop pole check at S=-2+w rather than
the previously checked BFKL point -1+w. Use the original even
signature harmonic continuation with its actual summed tails,
shifted by two integer sites. This is the source analytic
continuation convention, not uniqueness of arbitrary interpolation.
Only the leading double logarithmic poles are compared. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DoubleLog
open Real Filter Set
open scoped Topology
open TwistTwo

def h2 (w:ℝ) := HC w-1/w-1/(w-1)
def combReg (p:ℕ) (w:ℝ) := (2/(2:ℝ)^p)*(Z p-∑'n:ℕ,1/(pos n+w/2)^p)
def combShift (p:ℕ) (w:ℝ) := combReg p w-2/w^p
def nestedShift (w:ℝ) :=
  (∑'n:ℕ,chi n*R n)-tail w+(HC w-1/w)/(w-1)^2-HC w/w^2

def oneShift (w:ℝ) := 8*h2 w
def twoShift (w:ℝ) := -16*(combShift 3 w-2*nestedShift w+2*h2 w*combShift 2 w)

theorem w_zero : Tendsto (fun w:ℝ=>w) nearZero (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds

theorem hc_zero : Tendsto HC nearZero (𝓝 0):=by simpa [H] using HC_shift_cont 0

theorem actual_comb_tail {p:ℕ} (P:1<p) :
    Tendsto (fun w:ℝ=>∑'n:ℕ,1/(pos n+w/2)^p) nearZero (𝓝 (Z p)):=by
  apply tendsto_tsum_of_dominated_convergence (powers_summable P)
  · intro n
    have A:0<pos n:=pos_pos n
    have T:ContinuousAt (fun w:ℝ=>1/(pos n+w/2)^p) 0:=by
      have C:ContinuousAt (fun w:ℝ=>pos n+w/2) 0:=by fun_prop
      apply continuousAt_const.div (C.pow p)
      change (pos n+0/2)^p≠0
      exact pow_ne_zero p (by simpa using A.ne')
    simpa using T.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [pos_near] with w W n
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity [pos_pos n])]
    exact one_div_le_one_div_of_le (pow_pos (pos_pos n) p) (pow_le_pow_left₀ (pos_pos n).le (by linarith) p)

theorem comb_regular_zero {p:ℕ} (P:1<p) : Tendsto (combReg p) nearZero (𝓝 0):=by
  have H:=((tendsto_const_nhds (x:=Z p) (f:=nearZero)).sub (actual_comb_tail P)).const_mul (2/(2:ℝ)^p)
  change Tendsto (fun w=>2/(2:ℝ)^p*(Z p-∑'n:ℕ,1/(pos n+w/2)^p)) nearZero (𝓝 0)
  simpa using H

theorem comb_leading {p:ℕ} (P:1<p) :
    Tendsto (fun w=>w^p*combShift p w) nearZero (𝓝 (-2)):=by
  have E:=((w_zero.pow p).mul (comb_regular_zero P)).sub_const 2
  rw [mul_zero,zero_sub] at E
  apply E.congr'
  filter_upwards [pos_near] with w W
  unfold combShift
  field_simp [W.ne'] <;>ring

theorem shifted_h1 :
    Tendsto (fun w=>w*h2 w) nearZero (𝓝 (-1)):=by
  have H:=(w_zero.mul hc_zero).sub_const 1
  have D := w_zero.div (w_zero.sub_const 1) (by norm_num)
  simp only [zero_sub,zero_mul,zero_div] at H D
  have E:=H.sub D
  rw [sub_zero] at E
  apply E.congr'
  filter_upwards [pos_near] with w W
  unfold h2
  rw [show w*(HC w-1/w-1/(w-1))=w*HC w-1-w/(w-1) by
    rw [mul_sub,mul_sub,mul_one_div,mul_one_div,div_self W.ne'] ]
  rfl

theorem shifted_nested :
    Tendsto (fun w=>w^3*nestedShift w) nearZero (𝓝 0) := by
  have A := (w_zero.pow 3).mul ((tendsto_const_nhds (x:=∑'n:ℕ,chi n*R n) (f:=nearZero)).sub tail_limit)
  have B := (((w_zero.pow 3).mul hc_zero).sub (w_zero.pow 2)).div ((w_zero.sub_const 1).pow 2) (by norm_num)
  have C := w_zero.mul hc_zero
  simp only [zero_pow (by decide:3≠0),zero_pow (by decide:2≠0),zero_mul,zero_sub,zero_div,sub_self] at A B C
  have E:=(A.add B).sub C
  simp only [zero_add,sub_zero] at E
  apply E.congr'
  have T:∀ᶠ w:ℝ in nearZero,w<1 := w_zero.eventually_lt_const (by norm_num)
  filter_upwards [pos_near,T] with w W V
  simp only [Pi.div_apply]
  unfold nestedShift
  field_simp [W.ne',(sub_ne_zero.mpr V.ne)] <;>ring

theorem actual_even_negative_poles :
    Tendsto (fun w=>w*oneShift w) nearZero (𝓝 (-8)) ∧
    Tendsto (fun w=>w^3*twoShift w) nearZero (𝓝 (-32)) := by
  constructor
  · have E:=shifted_h1.const_mul 8
    norm_num at E
    apply E.congr'
    exact Eventually.of_forall (fun w=>by unfold oneShift;ring)
  · have E:=(((comb_leading (show 1<3 by decide)).sub (shifted_nested.const_mul 2)).add
      ((shifted_h1.mul (comb_leading (show 1<2 by decide))).const_mul 2)).const_mul (-16)
    have T:Tendsto (fun w=> -16*(w^3*combShift 3 w-2*(w^3*nestedShift w)+
      2*(w*h2 w)*(w^2*combShift 2 w))) nearZero (𝓝 (-32)):=by
      convert E using 1 <;> norm_num <;>try ring
    apply T.congr'
    exact Eventually.of_forall (fun w=>by unfold twoShift;ring)

/-- Each actual Mellin term, with the N=4 leading-DLA identification,
has the leading Catalan pole normalization. -/
theorem ladder_gamma_first (g ω:ℝ) (W:ω≠0) :
    -8*g^2*weight (4*g^2) ω 0= -8*g^2/ω ∧
    -8*g^2*weight (4*g^2) ω 1= -32*g^4/ω^3:=by
  constructor <;>unfold weight <;>norm_num [catalan_one] <;>field_simp [W] <;>ring

#print axioms actual_even_negative_poles
#print axioms ladder_gamma_first
end AdS5CFT4.Perturbative.DoubleLog
