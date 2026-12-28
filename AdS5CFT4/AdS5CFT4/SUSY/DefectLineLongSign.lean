import AdS5CFT4.SUSY.GaussEquation
/-! Choice of basis and relative sign for the long defect block on the open interval. See arXiv:1806.01862v2, arXiv:2103.10440. -/
noncomputable section
namespace AdS5CFT4.SUSY.DefectLine.SignAudit
open Blocks Filter
open scoped Topology ENNReal

def H(x:ℂ):ℂ:=(gauss 3 4 8).sum x
def Hp(x:ℂ):ℂ:=(slope (gauss 3 4 8)).sum x
def f(x:ℂ):ℂ:= -(x^3)*H x
def g(h:ℕ)(x:ℂ):ℂ:=x^h*(gauss h h (2*(h:ℂ))).sum x
def B20(a b:ℂ):ℂ:=1-a-b
def B02(a b:ℂ):ℂ:=3/10-a/2-b/2+a*b
def wardLong(x a b:ℂ):ℂ:=(2/x-a-b)*f x-x^2*(a-x⁻¹)*(b-x⁻¹)*deriv f x
def R20(x:ℂ):ℂ:=f x-x*deriv f x+x^2/2*deriv f x
def R02(x:ℂ):ℂ:= -x^2*deriv f x
def R00(x:ℂ):ℂ:=2*f x/x-deriv f x-f x+x*deriv f x-x^2/5*deriv f x

theorem actual_harmonic_read{x:ℂ}(hx:x≠0)(a b:ℂ):
 wardLong x a b=R00 x+B20 a b*R20 x+B02 a b*R02 x:=by
 unfold wardLong R00 R20 R02 B20 B02
 field_simp [hx]
 <;>ring

lemma regN(k:ℕ)(hk:0<k):Regular (k:ℂ):=by
 intro n
 have h:k+n≠0:=by omega
 exact_mod_cast h
lemma Hrad:1≤(gauss 3 4 8).radius:=gauss_radius _ _ _ (regN 8 (by decide))
theorem fjet{x:ℂ}(rx:‖x‖ₑ<1):
 HasDerivAt f (-3*x^2*H x-x^3*Hp x) x:=by
 have D:=slope_deriv (gauss 3 4 8) (rx.trans_le Hrad)
 have J:=((hasDerivAt_pow 3 x).neg).mul D
 convert J using 1
 · rfl
 · simp only [Nat.reduceSub,Nat.cast_ofNat,H,Hp,Pi.neg_apply];ring

def actualScaled(x:ℂ):ℂ:=(2*H x+x*Hp x)-x/2*(3*H x+x*Hp x)
def alternateScaled(x:ℂ):ℂ:= -2*(gauss 3 3 6).sum x-(5/21:ℂ)*x^2*(gauss 5 5 10).sum x
def alternateR20(x:ℂ):ℂ:= -2*g 3 x-(5/21:ℂ)*g 5 x

theorem R20_factor{x:ℂ}(rx:‖x‖ₑ<1):R20 x=x^3*actualScaled x:=by
 rw [R20,(fjet rx).deriv]
 unfold f actualScaled
 ring
theorem alternate_factor(x:ℂ):alternateR20 x=x^3*alternateScaled x:=by
 unfold alternateR20 alternateScaled g
 norm_num
 ring
theorem actual_regular_value:actualScaled 0=2:=by simp [actualScaled,H,gauss_normalization]
theorem alternate_regular_value:alternateScaled 0= -2:=by simp [alternateScaled,gauss_normalization]

lemma gauss_cont0(a b:ℂ)(k:ℕ)(hk:0<k):ContinuousAt (gauss a b k).sum 0:=by
 have R:=gauss_radius a b (k:ℂ) (regN k hk)
 have E:‖(0:ℂ)‖ₑ<(gauss a b k).radius:=by simpa only [enorm_zero] using zero_lt_one.trans_le R
 exact (slope_deriv (gauss a b k) E).continuousAt
lemma actual_cont0:ContinuousAt actualScaled 0:=by
 have A:ContinuousAt H 0:=gauss_cont0 3 4 8 (by decide)
 have E:‖(0:ℂ)‖ₑ<(slope (gauss 3 4 8)).radius:=by
  simpa only [enorm_zero] using zero_lt_one.trans_le (Hrad.trans (slope_radius _))
 have B:ContinuousAt Hp 0:=(slope_deriv (slope (gauss 3 4 8)) E).continuousAt
 unfold actualScaled
 fun_prop (disch:=assumption)
lemma alternate_cont0:ContinuousAt alternateScaled 0:=by
 have A:ContinuousAt (gauss 3 3 6).sum 0:=gauss_cont0 3 3 6 (by decide)
 have B:ContinuousAt (gauss 5 5 10).sum 0:=gauss_cont0 5 5 10 (by decide)
 have D:ContinuousAt (fun x:ℂ=>(5/21:ℂ)*x^2) 0:=(continuousAt_id.pow 2).const_mul _
 exact (A.const_mul (-2)).sub (D.mul B)

theorem actual_leading:
 Tendsto (fun t:ℝ=>R20 (t:ℂ)/(t:ℂ)^3) (𝓝[>] 0) (𝓝 (2:ℂ)):=by
 have E: Tendsto (fun t:ℝ=>actualScaled (t:ℂ)) (𝓝[>]0) (𝓝 (actualScaled 0)):=
  (actual_cont0.tendsto.comp Complex.continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
 rw [actual_regular_value] at E
 apply E.congr'
 filter_upwards [Ioo_mem_nhdsGT (show 0<(1:ℝ) by norm_num)] with t ht
 have rad:‖(t:ℂ)‖ₑ<1:=by apply ENNReal.coe_lt_coe.mpr;change ‖(t:ℂ)‖<1;simpa [Complex.norm_real,abs_of_pos ht.1] using ht.2
 rw [R20_factor rad,mul_div_cancel_left₀]
 exact pow_ne_zero _ (by exact_mod_cast ht.1.ne')
theorem alternate_leading:
 Tendsto (fun t:ℝ=>alternateR20 (t:ℂ)/(t:ℂ)^3) (𝓝[>] 0) (𝓝 (-2:ℂ)):=by
 have E: Tendsto (fun t:ℝ=>alternateScaled (t:ℂ)) (𝓝[>]0) (𝓝 (alternateScaled 0)):=
  (alternate_cont0.tendsto.comp Complex.continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
 rw [alternate_regular_value] at E
 apply E.congr'
 filter_upwards [self_mem_nhdsWithin] with t ht
 rw [alternate_factor,mul_div_cancel_left₀]
 exact pow_ne_zero _ (by exact_mod_cast (show 0<t from ht).ne')

/-- Exact nonidentity on the whole regular positive interval.
The source formula's B20 channel and Eq.2.18's displayed
B20 channel cannot be the same function. -/
theorem branches_distinct:¬(∀x:ℝ,0<x→x<1→R20 (x:ℂ)=alternateR20 (x:ℂ)):=by
 intro H
 have E: (fun t:ℝ=>R20 (t:ℂ)/(t:ℂ)^3)=ᶠ[𝓝[>]0] (fun t:ℝ=>alternateR20 (t:ℂ)/(t:ℂ)^3):=by
  filter_upwards [Ioo_mem_nhdsGT (show 0<(1:ℝ) by norm_num)] with t ht
  rw [H t ht.1 ht.2]
 have D:=actual_leading.congr' E
 have bad:=tendsto_nhds_unique D alternate_leading
 norm_num at bad

#print axioms actual_harmonic_read
#print axioms actual_leading
#print axioms alternate_leading
#print axioms branches_distinct
end AdS5CFT4.SUSY.DefectLine.SignAudit
