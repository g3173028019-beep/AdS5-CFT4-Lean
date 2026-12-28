import AdS5CFT4.Localization.SurfacePointSplit
import AdS5CFT4.Localization.SurfaceNeutralPrimary
/-! # Actual finite-color quadratic surface contraction
Restore the independent perturbative input to the neutral one-point
test: in the α=0 semiclassical off-block regime m>1, use the genuinely
point-split propagator difference. Same-block modes cancel. Count
ordered off-block colors in the physical 1+M Levi block, not a planar
replacement. In the Hermitian quadratic normalization adopt the sign
conversion from the anti-Hermitian contraction of 2406.08541 E.48,E.49;
this is a selected leading quantum correction, not a proof at all orders. -/
open Real Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SurfaceLeviQuantum
open SurfacePointSplit
def block(M:ℕ):Fin 2→ℕ:=![1,M]
abbrev Slot(M:ℕ):=Σ i:Fin 2,Fin (block M i)
def off {M:ℕ}(i j:Slot M):ℝ:=if i.1=j.1 then 0 else 1
theorem count (M:ℕ):∑i:Slot M,∑j:Slot M,off i j=2*(M:ℝ):=by
  simp only [off,Fintype.sum_sigma]
  simp_rw [Fin.sum_univ_two]
  simp [block]
  ring_nf
  change (↑((univ:Finset (Fin 1)).card):ℝ)*(↑((univ:Finset (Fin M)).card):ℝ)*2=(M:ℝ)*2
  simp
def wick {M:ℕ}(g r:ℝ)(i j k l:Slot M):ℝ:=
  if i=l ∧ j=k then (-g^2/(16*π^2*r^2))*off i j else 0
theorem trace_wick (M:ℕ)(g r:ℝ):
    ∑i:Slot M,∑j:Slot M,wick g r i j j i=(-g^2/(16*π^2*r^2))*(2*(M:ℝ)):=by
  simp only [wick,true_and,if_true,←Finset.mul_sum,count]
def split {M:ℕ}(m g r t:ℝ)(i j k l:Slot M):ℂ:=
  if i=l ∧ j=k then (off i j:ℂ)*difference m g r t 0 else 0
theorem entry_limit {M:ℕ}{m:ℝ}(H:1< m)(g r:ℝ)(i j k l:Slot M):
    Tendsto (fun t:ℝ ↦split m g r t i j k l) (𝓝[>] 0) (𝓝 ((wick g r i j k l:ℝ):ℂ)):=by
  by_cases E:i=l ∧ j=k
  · rcases E with ⟨rfl,rfl⟩
    simp only [split,wick,true_and,if_true,Complex.ofReal_mul]
    simpa [mul_comm] using (coincident (show 0< m by linarith) g r).const_mul (off i j:ℂ)
  · simp only [split,wick,E,if_false,Complex.ofReal_zero];exact tendsto_const_nhds
theorem actual_trace {m:ℝ}(H:1< m)(M:ℕ)(g r:ℝ):
    Tendsto (fun t:ℝ ↦∑i:Slot M,∑j:Slot M,split m g r t i j j i) (𝓝[>] 0)
       (𝓝 (((-g^2/(16*π^2*r^2))*(2*(M:ℝ)):ℝ):ℂ)):=by
  rw [←trace_wick M g r]
  simp_rw [Complex.ofReal_sum]
  exact tendsto_finsetSum _ fun i _ ↦tendsto_finsetSum _ fun j _ ↦entry_limit H g r i j j i
def correction(M:ℕ)(g r:ℝ):ℝ:=
  -(16*π^2/(sqrt 6*((M:ℝ)+1)*g^2))*(∑i:Slot M,∑j:Slot M,wick g r i j j i)
theorem normalize (M:ℕ){g r:ℝ}(G:g≠0)(R:0< r):
    correction M g r=(sqrt 2/sqrt 3)/r^2*((M:ℝ)/((M:ℝ)+1)):=by
  unfold correction;rw [trace_wick]
  have P:0<sqrt (6:ℝ):=by positivity
  have Q:0<sqrt (3:ℝ):=by positivity
  have V:2/sqrt 6=sqrt 2/sqrt 3:=by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow,div_pow,sq_sqrt (by norm_num:0≤(6:ℝ)),sq_sqrt (by norm_num:0≤(3:ℝ)),sq_sqrt (by norm_num:0≤(2:ℝ))];norm_num
  rw [←V]
  field_simp [G,R.ne',pi_ne_zero,P.ne',show (M:ℝ)+1≠0 by positivity] <;> ring
theorem matched(M:ℕ){g r:ℝ}(G:g≠0)(R:0< r)(u:ℝ):
    correction M g r=(SurfaceNeutralPrimary.neutral r u-(sqrt 2/sqrt 3)*(sinh u)^2/r^2)*((M:ℝ)/((M:ℝ)+1)):=by
  rw [normalize M G R,SurfaceNeutralPrimary.excess R]
theorem planar_factor:Tendsto (fun M:ℕ ↦(M:ℝ)/((M:ℝ)+1)) atTop (𝓝 1):=by
  have T:Tendsto (fun n:ℕ ↦1/((n:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  convert (tendsto_const_nhds (x:=(1:ℝ))).sub T using 1
  · funext n;field_simp [show (n:ℝ)+1≠0 by positivity];ring
  · norm_num
#print axioms actual_trace
#print axioms matched
#print axioms planar_factor
end AdS5CFT4.Localization.SurfaceLeviQuantum
