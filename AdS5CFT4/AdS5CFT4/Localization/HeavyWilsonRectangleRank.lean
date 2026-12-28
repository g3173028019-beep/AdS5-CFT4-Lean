import AdS5CFT4.Localization.HeavyWilsonDiagonalNorm
import AdS5CFT4.Localization.SurfaceWilsonMovingPlanar
/-! Rectangular determinant^M heavy pole state: occupy exactly
M,...,M+N−1 oscillator levels. Its genuine normalized diagonal
Wilson is a difference of TWO original finite-rank Wilson seas,
not a proposed saddle. Then use the already checked *moving*
rank/source Tannery theorem at fixed 't Hooft λ=4u. -/
noncomputable section
open Finset Filter Real
open scoped Topology
namespace AdS5CFT4.Localization.HeavyWilsonRectangle
open HeavyWilsonCross

def occ(N M:ℕ)(i:Fin N):ℕ:=M+i.val
theorem occ_inj(N M:ℕ):Function.Injective (occ N M):=by
  intro i j H;apply Fin.ext;unfold occ at H;omega

def measured(N M:ℕ)(t:ℝ):ℝ:=unitCross (occ N M) (occ N M) t
theorem sea_sum(N:ℕ)(t:ℝ):
    ∑i∈range N,orbital i t=(N:ℝ)*wilson N t:=by
  rw [wilson_orbital_trace,←Fin.sum_univ_eq_sum_range (fun i↦orbital i t)]
  by_cases H:N=0
  · subst N;simp
  · field_simp [show (N:ℝ)≠0 by exact_mod_cast H]
theorem actual_rect(N M:ℕ)(t:ℝ):
    measured N M t=(((M+N:ℕ):ℝ)*wilson (M+N) t-(M:ℝ)*wilson M t)/N:=by
  unfold measured
  rw [unit_diagonal _ (occ_inj N M)]
  change (∑k:Fin N,orbital (M+k.val) t)/(N:ℝ)=_
  rw [Fin.sum_univ_eq_sum_range (fun i↦orbital (M+i) t)]
  have E:=sum_range_add (fun i:ℕ↦orbital i t) M N
  rw [sea_sum,sea_sum] at E
  congr 1
  linarith only [E]

def frac(M:ℕ→ℕ)(n:ℕ):ℝ:=(M n:ℝ)/n
def addRank(M:ℕ→ℕ)(n:ℕ):ℕ:=M n+n
def rankFrac(r:ℕ→ℕ)(n:ℕ):ℝ:=(r n:ℝ)/n
theorem add_tendsto(M:ℕ→ℕ):Tendsto (addRank M) atTop atTop:=
  tendsto_atTop_mono (fun n↦by change n≤M n+n;omega) tendsto_id
theorem frac_add_limit{M:ℕ→ℕ}{μ:ℝ}(H:Tendsto (frac M) atTop (𝓝 μ)):
    Tendsto (rankFrac (addRank M)) atTop (𝓝 (μ+1)):=by
  apply (H.add_const 1).congr'
  filter_upwards [eventually_ge_atTop 1] with n N
  unfold rankFrac addRank frac
  push_cast
  field_simp [show (n:ℝ)≠0 by exact_mod_cast (by omega:n≠0)]
theorem rank_goes{M:ℕ→ℕ}{μ:ℝ}(U:0<μ)(H:Tendsto (frac M) atTop (𝓝 μ)):
    Tendsto M atTop atTop:=by
  apply tendsto_atTop.2
  intro k
  have P:0<μ/2:=by positivity
  have E:=H (Ioi_mem_nhds (show μ/2<μ by linarith))
  filter_upwards [E,eventually_ge_atTop 1,eventually_ge_atTop (Nat.ceil ((k:ℝ)/(μ/2)))] with n X N K
  have Npos:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have B:μ/2*(n:ℝ)<(M n:ℝ):=(lt_div_iff₀ Npos).mp X
  have C:(k:ℝ)/(μ/2)≤(n:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast K)
  have D:(k:ℝ)≤μ/2*(n:ℝ):=by nlinarith only [(div_le_iff₀ P).mp C]
  exact_mod_cast D.trans B.le

theorem moving_sea{r:ℕ→ℕ}(R:Tendsto r atTop atTop){f:ℝ}(H:Tendsto (rankFrac r) atTop (𝓝 f))
    (F:0≤f){u:ℝ}(U:0≤u):
    Tendsto (fun n↦rankFrac r n*wilson (r n) (sqrt (u/n))) atTop (𝓝 (f*besselRatio (u*f))):=by
  have T:=SurfaceWilson.moving_planar R (H.const_mul u) (fun n↦mul_nonneg U (by unfold rankFrac;positivity)) (mul_nonneg U F)
  apply (H.mul T).congr'
  filter_upwards [R (eventually_ge_atTop 1),eventually_ge_atTop 1] with n Rn N
  change rankFrac r n*wilson (r n) (sqrt ((u*rankFrac r n)/(r n:ℝ)))=_
  have R0:(r n:ℝ)≠0:=by exact_mod_cast (by have R1:1≤r n:=Rn;omega:r n≠0)
  rw [show (u*rankFrac r n)/(r n:ℝ)=u/n by unfold rankFrac;field_simp [R0]]
def limit(μ u:ℝ):ℝ:=(μ+1)*besselRatio (u*(μ+1))-μ*besselRatio (u*μ)
theorem rectangular_limit{M:ℕ→ℕ}{μ:ℝ}(U:0<μ)(H:Tendsto (frac M) atTop (𝓝 μ)){u:ℝ}(L:0≤u):
    Tendsto (fun n↦measured n (M n) (sqrt (u/n))) atTop (𝓝 (limit μ u)):=by
  have A:=moving_sea (add_tendsto M) (frac_add_limit H) (by linarith :0≤μ+1) L
  have B:=moving_sea (rank_goes U H) H U.le L
  change Tendsto _ _ (𝓝 ((μ+1)*besselRatio (u*(μ+1))-μ*besselRatio (u*μ)))
  apply (A.sub B).congr'
  filter_upwards with n
  rw [actual_rect]
  unfold rankFrac addRank
  ring
#print axioms actual_rect
#print axioms rectangular_limit
end AdS5CFT4.Localization.HeavyWilsonRectangle
