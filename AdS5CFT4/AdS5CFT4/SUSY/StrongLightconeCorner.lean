import AdS5CFT4.SUSY.HahnSupergravityWave
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Independent double-lightcone endpoint of the actual tree-SG
Mellin log-U residue. Read the other order of the two Fourier
beta factors in mixed_glue. Multiplying by V then gives a bounded
Euler density and a true DCT limit at V→0⁺. No hypergeometric
analytic continuation or assumed large-spin asymptotic is used. -/
noncomputable section
namespace AdS5CFT4.SUSY.LightconeTwistTwo
open Real MeasureTheory Filter Hahn BetaContour Set
open scoped Topology

def cornerDensity(V x:ℝ):ℝ:=density 3 3 x/(1-(1-V)*sigmoid x)^2

theorem corner_rep{V:ℝ}(V0:0<V):
 (V:ℂ)*sgWave V=((-6:ℝ)*(∫x,cornerDensity V x):ℝ):=by
 have H(x:ℝ):profile 2 2 x*profile 1 1 (x+log V)=
    (V*cornerDensity V x:ℝ):=by
  change profile ((2:ℕ):ℝ) ((2:ℕ):ℝ) x*profile ((1:ℕ):ℝ) ((1:ℕ):ℝ) (x+log V)=_
  rw [nat_profile,nat_profile,←Complex.ofReal_mul]
  congr 1
  let d:=1-(1-V)*sigmoid x
  have d0:0<d:=
    by unfold d;have B:=sigmoid_lt_one x;have P:=mul_pos V0 (sigmoid_pos x);nlinarith
  have S:sigmoid (x+log V)=V*sigmoid x/d:=by rw [sigmoid_shift,exp_log V0]
  have T:1-sigmoid (x+log V)=(1-sigmoid x)/d:=by
    rw [S];apply (eq_div_iff d0.ne').2
    rw [sub_mul,div_mul_cancel₀ _ d0.ne']
    unfold d;ring
  unfold cornerDensity density
  rw [T,S]
  change _=V*(sigmoid x^3*(1-sigmoid x)^3/d^2)
  field_simp [d0.ne'] <;>ring
 unfold sgWave
 simp_rw [sg_reduced]
 rw [mixed_glue]
 simp_rw [H]
 have C:(∫x,(V*cornerDensity V x:ℝ):ℂ)=((V*(∫x,cornerDensity V x):ℝ):ℂ):=by
  rw [←integral_const_mul];exact integral_ofReal
 rw [C]
 norm_num [show Gamma 4=6 by norm_num [show (4:ℝ)=((3:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial]]
 push_cast
 field_simp [Complex.ofReal_ne_zero.mpr V0.ne'] <;>ring

lemma corner_denom(V x:ℝ)(h:0≤V):
 0<1-(1-V)*sigmoid x:=by
 have A:=sigmoid_lt_one x
 have B:=mul_nonneg h (sigmoid_nonneg x)
 nlinarith

lemma corner_bound(V x:ℝ)(h:0≤V):
 ‖cornerDensity V x‖≤density 3 1 x:=by
 have d:=corner_denom V x h
 have H:1-sigmoid x≤1-(1-V)*sigmoid x:=by
  nlinarith [mul_nonneg h (sigmoid_nonneg x)]
 have H0:0<1-sigmoid x:=sub_pos.mpr (sigmoid_lt_one x)
 unfold cornerDensity
 rw [Real.norm_of_nonneg (div_nonneg (by unfold density;exact mul_nonneg (pow_nonneg (sigmoid_nonneg x) _) (pow_nonneg H0.le _)) (sq_nonneg _))]
 unfold density
 rw [div_le_iff₀ (sq_pos_of_pos d)]
 have I: (1-sigmoid x)^2≤(1-(1-V)*sigmoid x)^2:=
  pow_le_pow_left₀ H0.le H 2
 have J:=mul_le_mul_of_nonneg_left I
   (mul_nonneg (pow_nonneg (sigmoid_nonneg x) 3) H0.le)
 convert J using 1 <;>ring

theorem actual_corner_limit:
 Tendsto (fun V:ℝ=>∫ x,cornerDensity V x) (𝓝[>] 0) (𝓝 (1/3:ℝ)):=by
 have I:=density_int (i:=3) (j:=1) (by decide) (by decide)
 have M:∫x,density 3 1 x=1/3:=by
  rw [density_mass (by decide) (by decide)]
  norm_num [mass,show Gamma 3=2 by norm_num [show (3:ℝ)=((2:ℕ):ℝ)+1 by norm_num,Gamma_nat_eq_factorial],
    show Gamma 4=6 by norm_num [show (4:ℝ)=((3:ℕ):ℝ)+1 by norm_num,Gamma_nat_eq_factorial]]
 rw [←M]
 apply tendsto_integral_filter_of_dominated_convergence (density 3 1)
 · filter_upwards [self_mem_nhdsWithin] with V h
   have V0:0<V:=h
   apply Continuous.aestronglyMeasurable
   unfold cornerDensity density
   fun_prop (disch:=exact fun x=>(pow_ne_zero 2 (corner_denom V x V0.le).ne'))
 · filter_upwards [self_mem_nhdsWithin] with V h
   exact ae_of_all _ (fun x=>corner_bound V x (show 0<V from h).le)
 · exact I
 · filter_upwards with x
   have h:0<1-sigmoid x:=sub_pos.mpr (sigmoid_lt_one x)
   have den: (1-(1-(0:ℝ))*sigmoid x)^2≠0:=by simpa using (pow_ne_zero 2 h.ne')
   have C:ContinuousAt (fun V:ℝ=>cornerDensity V x) 0:=by
    unfold cornerDensity
    have D:ContinuousAt (fun V:ℝ=>(1-(1-V)*sigmoid x)^2) 0:=by fun_prop
    exact (continuousAt_const:ContinuousAt (fun _:ℝ=>density 3 3 x) 0).div D den
   have E:cornerDensity 0 x=density 3 1 x:=by
    unfold cornerDensity density
    norm_num
    field_simp [h.ne'] <;>ring
   rw [←E]
   exact C.tendsto.mono_left nhdsWithin_le_nhds

theorem actual_strong_corner:
 Tendsto (fun V:ℝ=>V*(sgWave V).re) (𝓝[>] 0) (𝓝 (-2:ℝ)):=by
 have H:=actual_corner_limit.const_mul (-6)
 rw [show (-6:ℝ)*(1/3) = -2 by norm_num] at H
 apply H.congr'
 filter_upwards [self_mem_nhdsWithin] with V V0
 have E:=congrArg Complex.re (corner_rep (show 0<V from V0))
 simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using E.symm

#print axioms corner_rep
#print axioms actual_corner_limit
#print axioms actual_strong_corner
end AdS5CFT4.SUSY.LightconeTwistTwo
