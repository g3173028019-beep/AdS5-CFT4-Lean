import AdS5CFT4.Protected.S5SpectralHarmonicRank
import Mathlib.Analysis.SpecificLimits.Normed
/-! Exact measured round-harmonic integrated counting law.
The counted sector has physical angular degrees k=2,…,K, thus
excludes the k=0 background and k=1 one-particle color-center
issue. Its actual rank grows as K^5/60. The eigenvalues
k(k+4)/L² then have λ^(5/2) counting law. This is genuine
five-dimensional *spectral* evidence for this tower, not a
statement of unique geometric reconstruction or complete
quantum spectrum at all couplings. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Spectral
open Finset Filter Real
open scoped BigOperators Topology
def cumulative(n:ℕ):ℕ:=∑k∈range n,Module.finrank ℂ (LinearMap.range (angularRead k))
theorem actual_cumulative_rank(n:ℕ):
 120*(cumulative n:ℚ)=((n:ℚ)+2)*(n+3)*(n+4)*(n+5)*(2*n+7)-840:=by
 induction n with
 | zero=>norm_num [cumulative]
 | succ n ih=>
   rw [cumulative,sum_range_succ,Nat.cast_add,measured_spherical_eigenspace_rank]
   have H:=true_harmonic_multiplicity n
   change 120*((cumulative n:ℚ)+Module.finrank ℂ (Harmonic n))=_ 
   push_cast at ih H ⊢
   linear_combination ih+10*H
lemma actual_cumulative_real(n:ℕ):
 (cumulative n:ℝ)=(((n:ℝ)+2)*(n+3)*(n+4)*(n+5)*(2*n+7)-840)/120:=by
 have H:120*(cumulative n:ℝ)=((n:ℝ)+2)*(n+3)*(n+4)*(n+5)*(2*n+7)-840:=by exact_mod_cast actual_cumulative_rank n
 linarith
lemma inverse_nat_limit:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
theorem actual_Weyl_degree:Tendsto (fun n:ℕ=>(cumulative n:ℝ)/(n:ℝ)^5) atTop (𝓝 (1/60:ℝ)):=by
 have E:∀ᶠ n:ℕ in atTop,(cumulative n:ℝ)/(n:ℝ)^5=
   ((1+2*(n:ℝ)⁻¹)*(1+3*(n:ℝ)⁻¹)*(1+4*(n:ℝ)⁻¹)*(1+5*(n:ℝ)⁻¹)*(2+7*(n:ℝ)⁻¹))/120-
     7*((n:ℝ)⁻¹)^5:=by
   filter_upwards [eventually_ge_atTop 1] with n hn
   rw [actual_cumulative_real]
   have N:(n:ℝ)≠0:=by exact_mod_cast (show n≠0 by omega)
   field_simp [N];ring
 apply (tendsto_congr' E).2
 let g:ℝ→ℝ:=fun u=>((1+2*u)*(1+3*u)*(1+4*u)*(1+5*u)*(2+7*u))/120-7*u^5
 have hg:Continuous g:=by unfold g;fun_prop
 have F: Tendsto (fun n:ℕ=>g ((n:ℝ)⁻¹)) atTop (𝓝 (g 0)):=hg.continuousAt.tendsto.comp inverse_nat_limit
 have E0:g 0=(1/60:ℝ):=by unfold g;norm_num
 rw [E0] at F
 exact F
/-- The largest counted angular degree is K=n+1, with actual
orbital scalar eigenvalue λ_K=(n+1)(n+5). -/
def massSq(n:ℕ):ℝ:=((n:ℝ)+1)*(n+5)
def mass(n:ℕ):ℝ:=sqrt (massSq n)
theorem normalized_mass_limit:Tendsto (fun n:ℕ=>mass n/(n:ℝ)) atTop (𝓝 1):=by
 let g:ℝ→ℝ:=fun u=>(1+u)*(1+5*u)
 have hg:Continuous g:=by unfold g;fun_prop
 have G:Tendsto (fun n:ℕ=>g ((n:ℝ)⁻¹)) atTop (𝓝 (g 0)):=hg.continuousAt.tendsto.comp inverse_nat_limit
 have A:Tendsto (fun n:ℕ=>(1+(n:ℝ)⁻¹)*(1+5*(n:ℝ)⁻¹)) atTop (𝓝 (1:ℝ)):=by simpa [g] using G
 have E:∀ᶠ n:ℕ in atTop,mass n/(n:ℝ)=sqrt ((1+(n:ℝ)⁻¹)*(1+5*(n:ℝ)⁻¹)):=by
   filter_upwards [eventually_ge_atTop 1] with n hn
   have H:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
   have F:massSq n/(n:ℝ)^2=(1+(n:ℝ)⁻¹)*(1+5*(n:ℝ)⁻¹):=by unfold massSq;field_simp [H.ne']
   rw [←F,sqrt_div (by unfold massSq;positivity),sqrt_sq_eq_abs,abs_of_pos H,mass]
 apply (tendsto_congr' E).2
 simpa [Function.comp_def] using (continuous_sqrt.continuousAt (x:=1)).tendsto.comp A
theorem actual_Weyl_mass:Tendsto (fun n:ℕ=>(cumulative n:ℝ)/(mass n)^5) atTop (𝓝 (1/60:ℝ)):=by
 have F:∀ᶠ n:ℕ in atTop,(cumulative n:ℝ)/(mass n)^5=
   ((cumulative n:ℝ)/(n:ℝ)^5)/((mass n/(n:ℝ))^5):=by
   filter_upwards [eventually_ge_atTop 1] with n hn
   have H:(n:ℝ)≠0:=by exact_mod_cast (show n≠0 by omega)
   have M:mass n≠0:=by unfold mass massSq;positivity
   field_simp [H,M]
 apply (tendsto_congr' F).2
 have H:=actual_Weyl_degree.div (normalized_mass_limit.pow 5) (by norm_num)
 change Tendsto (fun n:ℕ=>((cumulative n:ℝ)/(n:ℝ)^5)/((mass n/(n:ℝ))^5)) atTop (𝓝 ((1/60:ℝ)/(1:ℝ)^5)) at H
 simpa using H
end AdS5CFT4.Protected.S5Spectral
#print axioms AdS5CFT4.Protected.S5Spectral.actual_cumulative_rank
#print axioms AdS5CFT4.Protected.S5Spectral.actual_Weyl_degree
#print axioms AdS5CFT4.Protected.S5Spectral.actual_Weyl_mass
