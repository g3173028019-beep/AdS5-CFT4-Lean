import AdS5CFT4.Protected.SPOBMNSinhMean
/-! True BMN double-scaling limit of the finite-rank measured
monic SPO normalization, including the zero scaled-charge limit.
All corrections are bounded by the actual finite hook packet
estimate, rather than assuming interchange of the genus series. -/
noncomputable section
namespace AdS5CFT4.Protected.SPOExact.BMN
open Finset Real Filter
open scoped Classical Topology

theorem normalized_limit{β:Type*}(l:Filter β)(N J:β→ℕ)(x:ℝ)(hx:0≤x)
 (hN:∀ᶠ i in l,0<N i)(hJ:∀ᶠ i in l,0<J i)
 (hs:Tendsto (fun i=>(J i:ℝ)/N i) l (𝓝 0))
 (hL:Tendsto (fun i=>largeArg (N i) (J i)) l (𝓝 x)):
 Tendsto (fun i=>relativeNorm (N i) (J i)) l (𝓝 (sinhc x)⁻¹):=by
 have H:∀ᶠ i in l,0<N i∧0<J i∧2*J i≤N i:=by
   filter_upwards [hN,hJ,hs.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with i n j s
   have n':0<(N i:ℝ):=by exact_mod_cast n
   have B:((J i:ℝ)/N i)<1/2:=s
   have C:2*(J i:ℝ)≤N i:=by have E:=(div_lt_iff₀ n').mp B;linarith
   exact ⟨n,j,by exact_mod_cast C⟩
 have Hs:Tendsto (fun i=>smallArg (N i) (J i)) l (𝓝 0):=by
   have G:=hs.div_const 2
   simp only [zero_div] at G
   apply G.congr
   intro i
   unfold smallArg
   ring
 have hE:Tendsto (fun i=>error (N i) (J i)) l (𝓝 0):=by
   have G:= (hL.mul hs).const_mul 4
   simp only [mul_zero] at G
   apply G.congr
   intro i
   unfold error largeArg
   ring
 have P:Tendsto (fun i=>sinhc (smallArg (N i) (J i))) l (𝓝 1):=by
   change Tendsto (sinhc ∘ fun i=>smallArg (N i) (J i)) l (𝓝 1)
   rw [←sinhc_zero]
   exact sinhc_continuous.continuousAt.tendsto.comp Hs
 have Q:Tendsto (fun i=>sinhc (largeArg (N i) (J i))) l (𝓝 (sinhc x)):=
   sinhc_continuous.continuousAt.tendsto.comp hL
 have R:Tendsto (fun i=>(expMean (N i) (J i))⁻¹) l (𝓝 (sinhc x)⁻¹):=by
   have G:=P.div Q (sinhc_pos hx).ne'
   simp only [one_div] at G
   apply G.congr'
   filter_upwards [H] with i hi
   exact (actual_expMean_ratio hi.1 hi.2.1).symm
 have lo:Tendsto (fun i=>exp (-error (N i) (J i))*(expMean (N i) (J i))⁻¹)
   l (𝓝 (sinhc x)⁻¹):=by
   have G:=continuous_exp.continuousAt.tendsto.comp hE.neg
   simpa only [neg_zero,exp_zero,one_mul,Function.comp_apply] using G.mul R
 have up:Tendsto (fun i=>exp (error (N i) (J i))*(expMean (N i) (J i))⁻¹)
   l (𝓝 (sinhc x)⁻¹):=by
   have G:=continuous_exp.continuousAt.tendsto.comp hE
   simpa only [exp_zero,one_mul,Function.comp_apply] using G.mul R
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
 · filter_upwards [H] with i hi
   exact (actual_uniform_BMN_bound hi.1 hi.2.1 hi.2.2).1
 · filter_upwards [H] with i hi
   exact (actual_uniform_BMN_bound hi.1 hi.2.1 hi.2.2).2

/-- The physically customary scaling J/√N→α. This is a real limit
of the measured Gaussian quantities, not just a formula for fixed J. -/
theorem true_BMN_scaling{β:Type*}(l:Filter β)(N J:β→ℕ)(α:ℝ)
 (hN:Tendsto N l atTop)(hJ:∀ᶠ i in l,0<J i)
 (hα:Tendsto (fun i=>(J i:ℝ)/sqrt (N i)) l (𝓝 α)):
 Tendsto (fun i=>relativeNorm (N i) (J i)) l (𝓝 (sinhc (α^2/2))⁻¹):=by
 have HN:∀ᶠ i in l,0<N i:=hN.eventually_gt_atTop 0
 have Hsqrt:Tendsto (fun i=>sqrt (N i:ℝ)) l atTop:=
   tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
 have HS:=tendsto_inv_atTop_zero.comp Hsqrt
 have T:Tendsto (fun i=>(J i:ℝ)/N i) l (𝓝 0):=by
   have G:=hα.mul HS
   rw [mul_zero] at G
   apply G.congr'
   filter_upwards [HN] with i hi
   have E:0<(N i:ℝ):=by exact_mod_cast hi
   have P:0<sqrt (N i:ℝ):=sqrt_pos.mpr E
   have S:=sq_sqrt E.le
   simp only [Function.comp_apply]
   rw [div_eq_mul_inv,mul_assoc,←mul_inv_rev,←pow_two,S,←div_eq_mul_inv]
 have L:Tendsto (fun i=>largeArg (N i) (J i)) l (𝓝 (α^2/2)):=by
   apply ((hα.pow 2).div_const 2).congr'
   filter_upwards [HN] with i hi
   have E:0<(N i:ℝ):=by exact_mod_cast hi
   have P:0<sqrt (N i:ℝ):=sqrt_pos.mpr E
   unfold largeArg
   have S:=sq_sqrt E.le
   field_simp
   nlinarith
 exact normalized_limit l N J _ (by positivity) HN hJ T L

#print axioms normalized_limit
#print axioms true_BMN_scaling
end AdS5CFT4.Protected.SPOExact.BMN
