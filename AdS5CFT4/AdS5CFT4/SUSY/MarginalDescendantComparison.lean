import AdS5CFT4.SUSY.MarginalDescendantRatio
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.PSeries
/-! Actual rigorous positive-family spectral convergence. The
exact first-order ratio at t=0 gives comparison with a summable
power, so no numerical root or uncontrolled asymptotic used. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalDescendant
open Real Filter Set
open scoped Topology

def powerCompare(q:ℝ)(n:ℕ):ℝ:=((n:ℝ)+1)^(-q)
lemma powerCompare_pos(q:ℝ)(n:ℕ):0<powerCompare q n:=rpow_pos_of_pos (by positivity) _
lemma powerCompare_step(q:ℝ)(n:ℕ):
 powerCompare q (n+1)=((1+(((n:ℝ)+1)⁻¹))^(-q))*powerCompare q n:=by
 unfold powerCompare
 push_cast
 rw [←mul_rpow (by positivity) (by positivity)]
 congr 1
 field_simp
 <;>ring

lemma inv_nat_succ_tendsto_right:
 Tendsto (fun n:ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝[>] (0:ℝ)):=by
 apply tendsto_nhdsWithin_iff.mpr
 constructor
 · exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
 · apply Eventually.of_forall
   intro n
   change (0:ℝ)<((n:ℝ)+1)⁻¹
   exact inv_pos.mpr (by positivity)

theorem actual_ratio_eventually_le(Δa Δb q:ℝ)(p:ℕ)(hq:q<2*Δa+p-4):
 ∀ᶠ n:ℕ in atTop,
 ratioFun Δa Δb p (((n:ℝ)+1)⁻¹)≤(1+(((n:ℝ)+1)⁻¹))^(-q):=by
 have P:=((hasDerivAt_id' (0:ℝ)).const_add 1)
 have D:HasDerivAt (fun x:ℝ=>(1+x)^(-q)) (-q) 0:=by
   convert P.rpow_const (p:= -q) (by norm_num) using 1
   norm_num
 have H:HasDerivAt (fun x=>ratioFun Δa Δb p x-(1+x)^(-q)) (4-2*Δa-p+q) 0:=by
   convert (actual_ratio_derivative Δa Δb p).sub D using 1 <;>ring
 have E:4-2*Δa-p+q<0:=by linarith
 have S: Tendsto (fun n:ℕ=>(((n:ℝ)+1)⁻¹)⁻¹*
      (ratioFun Δa Δb p (((n:ℝ)+1)⁻¹)-(1+(((n:ℝ)+1)⁻¹))^(-q))) atTop
      (𝓝 (4-2*Δa-p+q)):=by
   simpa [Function.comp_def,ratioFun_at_zero] using H.tendsto_slope_zero_right.comp inv_nat_succ_tendsto_right
 filter_upwards [S.eventually (Iio_mem_nhds E)] with n hn
 have L:0<(((n:ℝ)+1)⁻¹)⁻¹:=by positivity
 exact le_of_lt (sub_neg.mp (neg_of_mul_neg_right hn L.le))
theorem scaledWeight_eventual_major(Δa:ℝ){Δb q:ℝ}(hΔ:1<Δb)(p:ℕ)(hq:q<2*Δa+p-4):
 ∃N:ℕ,∀n:ℕ,scaledWeight Δa Δb p (N+n)≤
 (scaledWeight Δa Δb p N/powerCompare q N)*powerCompare q (N+n):=by
 obtain ⟨N,hN⟩:=eventually_atTop.1 (actual_ratio_eventually_le Δa Δb q p hq)
 let C:=scaledWeight Δa Δb p N/powerCompare q N
 refine ⟨N,?_⟩
 change ∀n,scaledWeight Δa Δb p (N+n)≤C*powerCompare q (N+n)
 have HC:0≤C:=div_nonneg (scaledWeight_nonneg Δa hΔ p N) (powerCompare_pos _ _).le
 intro n
 induction n with
 | zero=>
    simp only [Nat.add_zero]
    unfold C
    field_simp [(powerCompare_pos q N).ne'] <;> exact le_rfl
 | succ n ih=>
    rw [show N+(n+1)=N+n+1 by omega,actual_scaledWeight_step Δa hΔ p,powerCompare_step]
    have R:=hN (N+n) (by omega)
    have M:0≤(1+(((N+n:ℕ):ℝ)+1)⁻¹)^(-q):=by positivity
    calc
      _≤(1+(((N+n:ℕ):ℝ)+1)⁻¹)^(-q)*scaledWeight Δa Δb p (N+n):=
       mul_le_mul_of_nonneg_right R (scaledWeight_nonneg Δa hΔ _ _)
      _≤(1+(((N+n:ℕ):ℝ)+1)⁻¹)^(-q)*(C*powerCompare q (N+n)):=
       mul_le_mul_of_nonneg_left ih M
      _=_:=by ring

theorem actual_scaledWeight_summable(Δa:ℝ){Δb:ℝ}(hΔ:1<Δb)(p:ℕ)(h:1<2*Δa+p-4):
 Summable (scaledWeight Δa Δb p):=by
 let q:ℝ:=(1+(2*Δa+p-4))/2
 have hq1:1<q:=by unfold q;linarith
 have hq2:q<2*Δa+p-4:=by unfold q;linarith
 obtain ⟨N,H⟩:=scaledWeight_eventual_major Δa hΔ p hq2
 have P:Summable (powerCompare q):=by
   have G:=Real.summable_nat_rpow.mpr (show -q< -1 by linarith)
   have K:Summable (fun n:ℕ=>(((n+1:ℕ):ℝ))^(-q)):=(summable_nat_add_iff 1).2 G
   change Summable (fun n:ℕ=>((n:ℝ)+1)^(-q)); simpa only [Nat.cast_add,Nat.cast_one] using K
 have R:Summable (fun n:ℕ=>powerCompare q (N+n)):=by
   simpa [Nat.add_comm] using (summable_nat_add_iff N).2 P
 have A:=R.mul_left (scaledWeight Δa Δb p N/powerCompare q N)
 have B:=Summable.of_nonneg_of_le (fun n=>scaledWeight_nonneg Δa hΔ p (N+n)) H A
 exact (summable_nat_add_iff N).1 (by simpa [Nat.add_comm] using B)
#print axioms actual_ratio_eventually_le
#print axioms actual_scaledWeight_summable
end AdS5CFT4.SUSY.MarginalDescendant
