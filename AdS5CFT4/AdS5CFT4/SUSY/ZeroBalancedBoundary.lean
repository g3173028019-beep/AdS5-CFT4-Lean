import AdS5CFT4.SUSY.ZeroBalancedCoeff
import AdS5CFT4.SUSY.RecombineParameterContinuity
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Actual zero-balanced Gauss boundary coefficient, derived from
the summable factorial remainder, not an input asymptotic. -/
noncomputable section
namespace AdS5CFT4.SUSY.ZeroBalanced
open Filter Set FreeCurrents PositiveBlock
open scoped Topology

def remSeries(l:ℕ)(z:ℝ):ℝ:=∑' n:ℕ,z^n*remCoeff l n

lemma remSeries_sum(l:ℕ){z:ℝ}(z0:0≤z)(z1:z≤1):
 HasSum (fun n:ℕ=>z^n*remCoeff l n) (remSeries l z):=by
 apply Summable.hasSum
 apply (rem_summable l).of_norm_bounded
 intro n
 rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg z0 _) (rem_nonneg l n))]
 exact mul_le_of_le_one_left (rem_nonneg l n) (pow_le_one₀ z0 z1)

lemma inUnit_eventually:∀ᶠ z:ℝ in 𝓝[<] 1,0<z∧z<1:=by
 have h:∀ᶠ z:ℝ in 𝓝[<] 1,z∈Iio (1:ℝ):=self_mem_nhdsWithin
 have p0:∀ᶠ z:ℝ in 𝓝 (1:ℝ),z∈Ioi (0:ℝ):=by
   change Ioi (0:ℝ) ∈ 𝓝 (1:ℝ)
   exact Ioi_mem_nhds (by norm_num : (0:ℝ)<1)
 have p:=p0.filter_mono (nhdsWithin_le_nhds : 𝓝[<](1:ℝ)≤𝓝 1)
 filter_upwards [h,p] with z hz hp
 exact ⟨hp,hz⟩

theorem remSeries_limit(l:ℕ):
 Tendsto (remSeries l) (𝓝[<] 1) (𝓝 (∑' n:ℕ,remCoeff l n)):=by
 unfold remSeries
 apply tendsto_tsum_of_dominated_convergence (rem_summable l)
 · intro n
   have H:ContinuousAt (fun z:ℝ=>z^n*remCoeff l n) 1:=by fun_prop
   have K:Tendsto (fun z:ℝ=>z^n*remCoeff l n) (𝓝[<] (1:ℝ)) (𝓝 (1^n*remCoeff l n)):=
     H.tendsto.mono_left nhdsWithin_le_nhds
   simpa only [one_pow,one_mul] using K
 · filter_upwards [inUnit_eventually] with z hz n
   rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hz.1.le _) (rem_nonneg l n))]
   exact mul_le_of_le_one_left (rem_nonneg l n) (pow_le_one₀ hz.1.le hz.2.le)

theorem actual_series(l:ℕ){z:ℝ}(z0:0<z)(z1:z<1):
 series ((l:ℝ)+1) z=A l*((-Real.log (1-z))/z-remSeries l z):=by
 have L:=Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_pos z0] : |z|<1)
 have H:HasSum (fun n:ℕ=>z^n/(n+1:ℝ)) ((-Real.log (1-z))/z):=by
  convert L.div_const z using 1
  funext n
  rw [pow_succ]
  field_simp [z0.ne',show (n+1:ℝ)≠0 by positivity]
 have R:=remSeries_sum l z0.le z1.le
 have S:=((H.sub R).mul_left (A l))
 have T:HasSum (fun n:ℕ=>z^n*coeff ((l:ℝ)+1) n)
    (A l*((-Real.log (1-z))/z-remSeries l z)):=by
  convert S using 1
  funext n
  rw [coefficient]
  unfold remCoeff
  ring
 exact (real_sum (by positivity) z0.le z1).unique T

theorem actual_seed(l:ℕ){z:ℝ}(z0:0<z)(z1:z<1):
 realSeed ((l:ℝ)+1) z=A l*z^l*(-Real.log (1-z))-
   A l*z^(l+1)*remSeries l z:=by
 unfold realSeed
 rw [actual_series l z0 z1,← Nat.cast_add_one,Real.rpow_natCast,pow_succ]
 field_simp [z0.ne']

lemma log_diverges:Tendsto (fun z:ℝ=>-Real.log (1-z)) (𝓝[<] 1) atTop:=by
 have H:Tendsto (fun z:ℝ=>1-z) (𝓝[<] 1) (𝓝[>] 0):=by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have C:ContinuousAt (fun z:ℝ=>1-z) 1:=by fun_prop
    have K:Tendsto (fun z:ℝ=>1-z) (𝓝[<](1:ℝ)) (𝓝 ((1:ℝ)-1)):=
      C.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using K
  · filter_upwards [inUnit_eventually] with z hz
    exact sub_pos.mpr hz.2
 exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp H)

theorem actual_log_coefficient(l:ℕ):
 Tendsto (fun z:ℝ=>realSeed ((l:ℝ)+1) z/(-Real.log (1-z)))
   (𝓝[<] 1) (𝓝 (A l)):=by
 have P:∀ n:ℕ,Tendsto (fun z:ℝ=>A l*z^n) (𝓝[<] 1) (𝓝 (A l)):=by
  intro n
  have C:ContinuousAt (fun z:ℝ=>A l*z^n) 1:=by fun_prop
  have K:Tendsto (fun z:ℝ=>A l*z^n) (𝓝[<](1:ℝ)) (𝓝 (A l*1^n)):=
    C.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [one_pow,mul_one] using K
 have Z:=((P (l+1)).mul (remSeries_limit l)).div_atTop log_diverges
 have G:= (P l).sub Z
 rw [sub_zero] at G
 apply G.congr'
 filter_upwards [inUnit_eventually] with z hz
 have h:0 < -Real.log (1-z):=neg_pos.mpr (Real.log_neg (sub_pos.mpr hz.2) (by linarith [hz.1]))
 rw [actual_seed l hz.1 hz.2]
 have hlog:Real.log (1-z)≠0:=by linarith
 field_simp [hlog] <;> ring

theorem gamma_log_coefficient(l:ℕ):
 A l=Real.Gamma (2*((l:ℝ)+1))/(Real.Gamma ((l:ℝ)+1))^2:=by
 unfold A TwistFour.fac
 rw [show 2*((l:ℝ)+1)=((2*l+1:ℕ):ℝ)+1 by push_cast;ring,
   Real.Gamma_nat_eq_factorial,Real.Gamma_nat_eq_factorial]

#print axioms remSeries_limit
#print axioms actual_series
#print axioms actual_seed
#print axioms actual_log_coefficient
#print axioms gamma_log_coefficient
end AdS5CFT4.SUSY.ZeroBalanced
