import AdS5CFT4.Protected.SO6SingletResolventLargeRank
/-! Large physical integer rank along the independently established
negative weak one-loop root (SO6SingletNegativeBranch/RankBranch).
Their prior true polynomial bound is explicitly exposed:
|y_N+20|≤2000/N² and P(N⁻²,N⁻²*y_N)=0 for N≥4.
This connects the new residue loss to that same actual branch. -/
noncomputable section
namespace AdS5CFT4.Protected.SingletResolve
open Filter Set
open scoped Topology

def inverseRank(n:ℕ):ℝ:=((n:ℝ)^2)⁻¹
lemma inverse_rank_zero:Tendsto inverseRank atTop (𝓝 0):=by
 have J:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=
   tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
 change Tendsto (fun n:ℕ=>((n:ℝ)^2)⁻¹) atTop (𝓝 0)
 simpa [inv_pow] using J.pow 2
lemma inverse_rank_eventually_ne:∀ᶠ n:ℕ in atTop,inverseRank n≠0:=by
 filter_upwards [eventually_ge_atTop 1] with n hn
 unfold inverseRank
 exact inv_ne_zero (pow_ne_zero _ (by exact_mod_cast (show n≠0 by omega)))

theorem actual_scaled_root_limit(y:ℕ→ℝ)
 (B:∀n:ℕ,4≤n→|y n+20|≤2000*inverseRank n):
 Tendsto y atTop (𝓝 (-20)):=by
 have R:Tendsto (fun n:ℕ=>2000*inverseRank n) atTop (𝓝 0):=by
   simpa using inverse_rank_zero.const_mul 2000
 have E:Tendsto (fun n:ℕ=>y n+20) atTop (𝓝 0):=by
   apply squeeze_zero_norm' _ R
   filter_upwards [eventually_ge_atTop 4] with n hn
   simpa [Real.norm_eq_abs] using B n hn
 have T:=E.sub (tendsto_const_nhds (x:=(20:ℝ)):Tendsto (fun _ :ℕ=>(20:ℝ)) atTop (𝓝 20))
 simpa using T

theorem physical_rank_weight(y:ℕ→ℝ)
 (B:∀n:ℕ,4≤n→|y n+20|≤2000*inverseRank n):
 Tendsto (fun n:ℕ=>(poleWeight (inverseRank n) (inverseRank n*y n)-1)/inverseRank n)
 atTop (𝓝 (-21/8:ℝ))∧
 Tendsto (fun n:ℕ=>poleWeight (inverseRank n) (inverseRank n*y n)) atTop (𝓝 1):=
 ⟨actual_weight_first_correction inverseRank y inverse_rank_zero (actual_scaled_root_limit y B)
     inverse_rank_eventually_ne,
   planar_weight_limit inverseRank y inverse_rank_zero (actual_scaled_root_limit y B)
     inverse_rank_eventually_ne⟩

theorem physical_root_is_eventually_simple(y:ℕ→ℝ)
 (B:∀n:ℕ,4≤n→|y n+20|≤2000*inverseRank n)
 (R:∀n:ℕ,4≤n→P (inverseRank n) (inverseRank n*y n)=0):
 ∀ᶠ n:ℕ in atTop,Tendsto
 (fun z:ℝ=>(z-inverseRank n*y n)*rational (inverseRank n) z)
 (𝓝[≠] (inverseRank n*y n)) (𝓝 (poleWeight (inverseRank n) (inverseRank n*y n))):=by
 have Y:=actual_scaled_root_limit y B
 have Z:Tendsto (fun n:ℕ=>denominator (inverseRank n) (y n)) atTop (𝓝 (1152:ℝ)):=by
   have C:Continuous (fun p:ℝ×ℝ=>denominator p.1 p.2):=by unfold denominator dP;fun_prop
   have E:denominator 0 (-20)=1152:=by norm_num [denominator,dP]
   simpa only [Function.comp_def,E] using (C.continuousAt (x:=(0,-20)).tendsto.comp
       (inverse_rank_zero.prodMk_nhds Y))
 have W:∀ᶠ n:ℕ in atTop,0<denominator (inverseRank n) (y n):=Z.eventually (Ioi_mem_nhds (by norm_num))
 filter_upwards [W,eventually_ge_atTop 4] with n hn Hn
 have D:((inverseRank n)-3)*dP (inverseRank n) (inverseRank n*y n)≠0:=hn.ne'
 have A:= (mul_ne_zero_iff.mp D).1
 exact actual_pole_residue _ _ (R n Hn) (sub_ne_zero.mp A) (mul_ne_zero_iff.mp D).2

#print axioms actual_scaled_root_limit
#print axioms physical_rank_weight
#print axioms physical_root_is_eventually_simple
end AdS5CFT4.Protected.SingletResolve
