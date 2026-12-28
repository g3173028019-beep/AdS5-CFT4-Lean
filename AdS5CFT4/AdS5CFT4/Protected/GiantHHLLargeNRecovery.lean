import AdS5CFT4.Protected.GiantHHLLightNorms
/-! The actual finite-color unit amplitudes approach the two independent
D3 probe profiles when J/N has a finite limit. Keep the finite-N
single-trace norms and adjacent-charge offset before taking the limit. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL.Color
open Exterior Real Filter
open scoped Topology
theorem read3{N J:ℕ}(h:J<N):
 measured3 N J=sqrt 3*((J:ℝ)/N)*sqrt (1-(J:ℝ)/N)/sqrt (1+(N:ℝ)⁻¹^2):=by
 have hn:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
 have hj:(J:ℝ)<(N:ℝ):=by exact_mod_cast h
 have q:0≤1-(J:ℝ)/N:=by apply sub_nonneg.mpr;exact (div_le_one hn).mpr hj.le
 rw [final3 h,Nat.cast_sub h.le]
 have a:(N:ℝ)-(J:ℝ)=N*(1-(J:ℝ)/N):=by field_simp [hn.ne'] <;>ring
 have b:3*(N:ℝ)^3+3*N=3*((N:ℝ)*(N:ℝ)^2)*(1+(N:ℝ)⁻¹^2):=by field_simp [hn.ne'] <;>ring
 rw [a,b,sqrt_mul hn.le,sqrt_mul (by positivity:0≤3*((N:ℝ)*(N:ℝ)^2)),sqrt_mul (by norm_num:0≤(3:ℝ)),sqrt_mul hn.le,sqrt_sq hn.le]
 have r:sqrt (3:ℝ)≠0:=(sqrt_pos.mpr (by norm_num)).ne'
 field_simp [r,hn.ne',(sqrt_pos.mpr hn).ne',(sqrt_pos.mpr (by positivity:0<1+(N:ℝ)⁻¹^2)).ne']
 rw [sq_sqrt (by norm_num:0≤(3:ℝ))]
 ring
theorem read4 {N J:ℕ}(h:J+1≤N):
 measured4 N J=((J:ℝ)/N)*(2-3*(J:ℝ)/N-(N:ℝ)⁻¹)/sqrt (1+5*(N:ℝ)⁻¹^2):=by
 have hn:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
 rw [final4 h,Nat.cast_sub (by omega:J≤N)]
 have d:4*(N:ℝ)^4+20*(N:ℝ)^2=4*((N:ℝ)^2)^2*(1+5*(N:ℝ)⁻¹^2):=by field_simp [hn.ne'] <;>ring
 rw [d,sqrt_mul (by positivity:0≤4*((N:ℝ)^2)^2),sqrt_mul (by norm_num:0≤(4:ℝ)),sqrt_sq (by positivity:0≤(N:ℝ)^2),show sqrt (4:ℝ)=2 by norm_num]
 field_simp [hn.ne',(sqrt_pos.mpr (by positivity:0<1+5*(N:ℝ)⁻¹^2)).ne']
 ring
theorem classical_limit (J:ℕ→ℕ)(x:ℝ)(hj:∀ᶠ N in atTop,J N<N)
 (hx:Tendsto (fun N=>(J N:ℝ)/N) atTop (𝓝 x)):
 Tendsto (fun N=>measured3 N (J N)) atTop (𝓝 (sqrt 3*x*sqrt (1-x))) ∧
 Tendsto (fun N=>measured4 N (J N)) atTop (𝓝 (x*(2-3*x))) :=by
 have v:=tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)
 have den3:=Real.continuous_sqrt.continuousAt.tendsto.comp ((v.pow 2).const_add 1)
 have den4:=Real.continuous_sqrt.continuousAt.tendsto.comp (((v.pow 2).const_mul 5).const_add 1)
 have r:=Real.continuous_sqrt.continuousAt.tendsto.comp (hx.const_sub 1)
 have a:=((hx.const_mul (sqrt 3)).mul r).div den3 (by norm_num)
 have b:=(hx.mul (((hx.const_mul 3).const_sub 2).sub v)).div den4 (by norm_num)
 constructor
 · apply (by convert a using 1 <;> try norm_num; all_goals first | (funext N; simp [Function.comp_def,Pi.div_apply]) | simp : Tendsto (fun N:ℕ=>sqrt 3*((J N:ℝ)/N)*sqrt (1-(J N:ℝ)/N)/sqrt (1+(N:ℝ)⁻¹^2)) atTop (𝓝 (sqrt 3*x*sqrt (1-x)))).congr'
   filter_upwards [hj] with N h;exact (read3 h).symm
 · apply (by convert b using 1 <;> try norm_num; all_goals first | (funext N; simp [Function.comp_def,Pi.div_apply,mul_div_assoc]) | simp : Tendsto (fun N:ℕ=>((J N:ℝ)/N)*(2-3*(J N:ℝ)/N-(N:ℝ)⁻¹)/sqrt (1+5*(N:ℝ)⁻¹^2)) atTop (𝓝 (x*(2-3*x)))).congr'
   filter_upwards [hj] with N h;exact (read4 (by omega:J N+1≤N)).symm
end AdS5CFT4.Protected.GiantHHL.Color
#print axioms AdS5CFT4.Protected.GiantHHL.Color.classical_limit
