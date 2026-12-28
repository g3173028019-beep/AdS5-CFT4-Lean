import AdS5CFT4.SUSY.LongAtomic2222
import AdS5CFT4.SUSY.PositiveGaussKernels
/-! Actual two-variable 2222 atomic long wave at fixed physical
collinear coordinate z and the other coordinate w↓0. Strip
U^((Δ−ell)/2) from the true u⁻² Dolan–Osborn long block with
Δ=2h−ell. The remaining limit is exactly z^ell F_{h+2}(z).
This is one long block, not a uniform interacting twist sum. -/
noncomputable section
namespace AdS5CFT4.Protected.NeutralTwist
open Real Filter
open scoped Topology ENNReal
open AdS5CFT4.SUSY.PositiveBlock
open AdS5CFT4.SUSY.Blocks
open AdS5CFT4.SUSY.Long2222 (atomic)

def atomReal(h:ℝ)(ell:ℕ)(z w:ℝ):ℝ:=
 (z*w/(z-w)*
 ((z^(h+2)*series (h+2) z)*(w^(h-ell+1)*series (h-ell+1) w)-
  (z^(h-ell+1)*series (h-ell+1) z)*(w^(h+2)*series (h+2) w)))/(z*w)^2
def stripReal(h:ℝ)(ell:ℕ)(z w:ℝ):ℝ:=
 (z^(ell+1)*series (h+2) z*series (h-ell+1) w-
  w^(ell+1)*series (h-ell+1) z*series (h+2) w)/(z-w)

lemma actual_atom_real{h z w:ℝ}(ell:ℕ)(hh:(ell:ℝ)+1≤h)
 (hz:0<z)(hz1:z<1)(hw:0<w)(hw1:w<1):
 ((atomReal h ell z w:ℝ):ℂ)=atomic ((2*h-(ell:ℝ):ℝ):ℂ) ell z w:=by
 have H:0<h+2:=by linarith [show 0≤(ell:ℝ) by positivity]
 have L:0<h-(ell:ℝ)+1:=by linarith
 unfold atomReal atomic dolanOsborn block alternating pref
 have A:high (((2*h-(ell:ℝ):ℝ):ℂ)+4) ell=((h+2:ℝ):ℂ):=by unfold high;push_cast;ring
 have B:low (((2*h-(ell:ℝ):ℝ):ℂ)+4) ell=((h-ell+1:ℝ):ℂ):=by unfold low;push_cast;ring
 rw [A,B,←real_seed H hz.le hz1,←real_seed H hw.le hw1,
    ←real_seed L hz.le hz1,←real_seed L hw.le hw1]
 push_cast
 ring

lemma actual_stripped_real{h z w:ℝ}(ell:ℕ)(hz:0<z)(hw:0<w)(gne:z≠w):
 atomReal h ell z w/(z*w)^(h-ell:ℝ)=stripReal h ell z w:=by
 have high_read(x:ℝ)(hx:0<x):x^(h+2:ℝ)=x^(h-ell:ℝ)*x*x^(ell+1):=by
   have E:h+2=(h-(ell:ℝ))+1+((ell+1:ℕ):ℝ):=by push_cast;ring
   rw [E,rpow_add hx,rpow_add hx,rpow_one,rpow_natCast]
 have low_read(x:ℝ)(hx:0<x):x^(h-ell+1:ℝ)=x^(h-ell:ℝ)*x:=by
   rw [rpow_add hx,rpow_one]
 unfold atomReal stripReal
 rw [high_read z hz,high_read w hw,low_read z hz,low_read w hw,mul_rpow hz.le hw.le]
 field_simp [hz.ne',hw.ne',sub_ne_zero.mpr gne,ne_of_gt (rpow_pos_of_pos hz _),ne_of_gt (rpow_pos_of_pos hw _)]

lemma real_series_zero(h:ℝ)(hh:0<h):
 Tendsto (series h) (𝓝[>] (0:ℝ)) (𝓝 1):=by
 let p:=gauss (h:ℂ) h (2*(h:ℂ))
 have R:‖(0:ℂ)‖ₑ<p.radius:=by simpa only [eNorm_zero] using zero_lt_one.trans_le (gauss_radius _ _ _ (regular hh))
 have T: Tendsto (fun w:ℝ=>p.sum (w:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (p.sum 0)):=by
   apply (slope_deriv p R).continuousAt.tendsto.comp
   simpa using (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
 rw [show p.sum 0=1 from gauss_normalization ..] at T
 have S:=Complex.continuous_re.continuousAt.tendsto.comp T
 apply S.congr'
 filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)), nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with w hw hw1
 have E:=complex_series hh hw.le hw1
 change (p.sum (w:ℂ)).re=series h w
 rw [←E,Complex.ofReal_re]

theorem real_stripped_limit{h z:ℝ}(ell:ℕ)(hh:(ell:ℝ)+1≤h)(hz:0<z):
 Tendsto (fun w=>stripReal h ell z w) (𝓝[>] (0:ℝ))
 (𝓝 (z^ell*series (h+2) z)):=by
 have A:=real_series_zero (h+2) (by linarith [show 0≤(ell:ℝ) by positivity])
 have B:=real_series_zero (h-ell+1) (by linarith)
 have T:Tendsto (fun w:ℝ=>w) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
 have P:=T.pow (ell+1)
 rw [zero_pow (by omega:ell+1≠0)] at P
 have C: Tendsto (fun w:ℝ=>z-w) (𝓝[>] 0) (𝓝 (z-0)):=tendsto_const_nhds.sub T
 have K:=((B.const_mul (z^(ell+1)*series (h+2) z)).sub ((P.mul_const (series (h-ell+1) z)).mul A)).div C (by simpa using hz.ne')
 simp only [mul_one,zero_mul,sub_zero] at K
 -- the ordinary integer spin factor z^(ell+1)/z leaves z^ell.
 have E:z^(ell+1)*series (h+2) z/z=z^ell*series (h+2) z:=by
   rw [pow_succ];field_simp [hz.ne']
 rw [E] at K
 exact K

theorem actual_collinear_atomic{h z:ℝ}(ell:ℕ)(hh:(ell:ℝ)+1≤h)(hz:0<z)(hz1:z<1):
 Tendsto (fun w:ℝ=>atomic ((2*h-(ell:ℝ):ℝ):ℂ) ell z w/(((z*w)^(h-ell:ℝ):ℝ):ℂ))
  (𝓝[>] (0:ℝ)) (𝓝 ((z^ell*series (h+2) z:ℝ):ℂ)):=by
 have E:=Complex.continuous_ofReal.continuousAt.tendsto.comp (real_stripped_limit ell hh hz)
 apply E.congr'
 filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)),nhdsWithin_le_nhds (Iio_mem_nhds hz)] with w hw hwz
 rw [←actual_atom_real ell hh hz hz1 hw (hwz.trans hz1),←Complex.ofReal_div,
    actual_stripped_real ell hz hw (Ne.symm (ne_of_lt hwz))]
 rfl

#print axioms actual_collinear_atomic
end AdS5CFT4.Protected.NeutralTwist
