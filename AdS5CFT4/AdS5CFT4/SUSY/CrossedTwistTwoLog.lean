import AdS5CFT4.SUSY.LightconeTwistTwo
import AdS5CFT4.SUSY.FreeCurrentTower

/-! Exact lightcone logarithm of a single actual four-dimensional
twist-two Dolan--Osborn current block. Since the lower seed is
k₀=1, the fixed-w limit is a pure crossed power, not just its
first asymptotic term near w=1. The dimension-two external
crossing prefactor is retained before taking the limit. -/
noncomputable section
namespace AdS5CFT4.SUSY.LightconeTwistTwo
open Real Filter Set FreeCurrents PositiveBlock ZeroBalanced
open scoped Topology

def crossed(l:ℕ)(z w:ℝ):ℝ:=
 (z*w/((1-z)*(1-w)))^2*current l (1-z) (1-w)

lemma k_real(l:ℕ)(z:ℝ):k l z=realSeed ((l:ℝ)+1) z:=by
 unfold k realSeed
 rw [←Nat.cast_add_one,Real.rpow_natCast]

lemma reflect_at_zero:
 Tendsto (fun z:ℝ=>1-z) (𝓝[>] 0) (𝓝[<] 1):=by
 rw [tendsto_nhdsWithin_iff]
 constructor
 · have C:ContinuousAt (fun z:ℝ=>1-z) 0:=by fun_prop
   have H:Tendsto (fun z:ℝ=>1-z) (𝓝[>](0:ℝ)) (𝓝 (1-(0:ℝ))):=
     C.tendsto.mono_left nhdsWithin_le_nhds
   simpa only [sub_zero] using H
 · have E:∀ᶠ z:ℝ in 𝓝[>] 0,z∈Ioi 0:=self_mem_nhdsWithin
   filter_upwards [E] with z hz
   exact sub_lt_self _ (show 0<z from hz)

lemma crossed_k_limit(l:ℕ):
 Tendsto (fun z:ℝ=>k l (1-z)/(-Real.log z)) (𝓝[>] 0) (𝓝 (A l)):=by
 have H:=(actual_log_coefficient l).comp reflect_at_zero
 simpa only [Function.comp_def,k_real,sub_sub_cancel] using H

lemma pref_limit{w:ℝ}(w0:0<w)(w1:w<1):
 Tendsto (fun z:ℝ=>w^2/((1-z)*(1-w)*(w-z))) (𝓝[>] 0) (𝓝 (w/(1-w))):=by
 have D:ContinuousAt (fun z:ℝ=>(1-z)*(1-w)*(w-z)) 0:=by fun_prop
 have P:ContinuousAt (fun z:ℝ=>w^2/((1-z)*(1-w)*(w-z))) 0:=
   continuousAt_const.div D (by
     change (1-(0:ℝ))*(1-w)*(w-0)≠0
     exact (mul_pos (mul_pos (by norm_num) (sub_pos.mpr w1)) (by simpa using w0)).ne')
 have H:Tendsto (fun z:ℝ=>w^2/((1-z)*(1-w)*(w-z))) (𝓝[>](0:ℝ))
   (𝓝 (w^2/((1-0)*(1-w)*(w-0)))):=P.tendsto.mono_left nhdsWithin_le_nhds
 rw [show w^2/((1-0)*(1-w)*(w-0))=w/(1-w) by
     field_simp [w0.ne',(sub_pos.mpr w1).ne'] <;>ring] at H
 exact H

theorem actual_crossed_log(l:ℕ){w:ℝ}(w0:0<w)(w1:w<1):
 Tendsto (fun z:ℝ=>crossed l z w/(z^2*(-Real.log z))) (𝓝[>] 0)
  (𝓝 (A l*w/(1-w))):=by
 have L:Tendsto (fun z:ℝ=>-Real.log z) (𝓝[>] 0) atTop:=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
 have H:=(crossed_k_limit l).sub
   ((tendsto_const_nhds:Tendsto (fun _:ℝ=>k l (1-w)) (𝓝[>] 0) (𝓝 (k l (1-w)))).div_atTop L)
 rw [sub_zero] at H
 have M:=(pref_limit w0 w1).mul H
 rw [show w/(1-w)*A l=A l*w/(1-w) by ring] at M
 apply M.congr'
 have E:∀ᶠ z:ℝ in 𝓝[>] 0,z∈Iio w:=by
  have R:∀ᶠ z:ℝ in 𝓝 (0:ℝ), z∈Iio w:=by
   change Iio w∈𝓝 (0:ℝ)
   exact Iio_mem_nhds w0
  exact R.filter_mono nhdsWithin_le_nhds
 have E0:∀ᶠ z:ℝ in 𝓝[>] 0,z∈Ioi 0:=self_mem_nhdsWithin
 filter_upwards [E,E0] with z hz hz0
 have wz:0<w-z:=sub_pos.mpr hz
 have z0:0<z:=hz0
 have z1:z<1:=lt_trans hz w1
 have N:(Real.log z)≠0:=(Real.log_neg z0 z1).ne
 unfold crossed current
 field_simp [w0.ne',z0.ne',(sub_pos.mpr z1).ne',(sub_pos.mpr w1).ne',wz.ne',N,show (1-z)-(1-w)≠0 by linarith]
 <;>ring

/-- Physical logarithmic slope in the isolated crossed block.
The signed exchange coefficient is explicit, so odd-spin R
structures are not implicitly treated as positive identical
external coefficients. -/
theorem measured_log(l:ℕ)(p:ℝ){w:ℝ}(w0:0<w)(w1:w<1):
 Tendsto (fun z:ℝ=>p*crossed l z w/(z^2*(-Real.log z))) (𝓝[>] 0)
  (𝓝 (p*A l*w/(1-w))):=by
 have H:=(actual_crossed_log l w0 w1).const_mul p
 convert H using 1
 · funext z;ring
 · ring

#print axioms actual_crossed_log
#print axioms measured_log
end AdS5CFT4.SUSY.LightconeTwistTwo
