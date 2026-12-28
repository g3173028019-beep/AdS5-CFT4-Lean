import AdS5CFT4.Protected.Quartic444SPO
import AdS5CFT4.Protected.SingleBridgeGenusCorrection

/-! Genuine fixed-charge large-rank limit and first nonplanar
correction of the all-SPO double-line cubic. This correction is
obtained from the actual finite-N Hessian and positive measured
norm; it is not inferred from the previous single-bridge family. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Real Filter
open AdS5CFT4.Protected.SingleParticle
open scoped Topology

lemma four_norm_root{N:ℕ}(hN:4≤N):rootMonic N 4=spo4ShortNorm N/(2*(N:ℝ)^2):=by
 unfold rootMonic relativeMonic monicNorm
 rw [←exact_existing_particle hN]
 change sqrt ((Gaussian.inner (spo4 N) (spo4 N)).re/((4:ℝ)*(N:ℝ)^4))=_
 rw [sqrt_div' _ (show 0≤(4:ℝ)*(N:ℝ)^4 by positivity),show (4:ℝ)*(N:ℝ)^4=(2*(N:ℝ)^2)^2 by ring,sqrt_sq (by positivity)]
 rfl

def invRankSquare(N:ℕ):ℝ:=1/(N:ℝ)^2
def quarticShape(N:ℕ):ℝ:=(1-20*invRankSquare N+9*(invRankSquare N)^2)/(1+invRankSquare N)
def relative444(N:ℕ):ℝ:=(N:ℝ)*exact444Real N/8

theorem relative444_exact{N:ℕ}(hN:4≤N):relative444 N=quarticShape N/rootMonic N 4:=by
 rw [four_norm_root hN]
 unfold relative444 exact444Real quarticShape invRankSquare
 have E:(N:ℝ)≠0:=by exact_mod_cast (show N≠0 by omega)
 have P:(N:ℝ)^2+1≠0:=(by positivity : 0<(N:ℝ)^2+1).ne'
 have Q:1+1/(N:ℝ)^2≠0:=by positivity
 field_simp [E,P,Q,(spo4ShortNorm_pos hN).ne']
 ring

lemma inv_rank_square_limit:Tendsto invRankSquare atTop (𝓝 0):=by
 have H:Tendsto (fun N:ℕ=>(N:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
 have J:=H.pow 2
 change Tendsto (fun N:ℕ=>1/(N:ℝ)^2) atTop (𝓝 0)
 simpa [one_div,inv_pow] using J

lemma quartic_shape_limit:Tendsto quarticShape atTop (𝓝 1):=by
 have H:=(((tendsto_const_nhds (x:=1)).sub (inv_rank_square_limit.const_mul (20:ℝ))).add ((inv_rank_square_limit.pow 2).const_mul (9:ℝ))).div
   (inv_rank_square_limit.const_add 1) (by norm_num : (1:ℝ)+0≠0)
 change Tendsto (fun N:ℕ=>(1-20*invRankSquare N+9*(invRankSquare N)^2)/(1+invRankSquare N)) atTop (𝓝 1)
 simpa [Pi.div_def] using H

lemma quartic_shape_first:Tendsto (fun N:ℕ=>(N:ℝ)^2*(quarticShape N-1)) atTop (𝓝 (-21)):=by
 have H:=((inv_rank_square_limit.const_mul (9:ℝ)).const_add (-21)).div (inv_rank_square_limit.const_add 1) (by norm_num : (1:ℝ)+0≠0)
 have J:Tendsto (fun N:ℕ=>(-21+9*invRankSquare N)/(1+invRankSquare N)) atTop (𝓝 (-21)) :=by simpa [Pi.div_def] using H
 apply J.congr'
 filter_upwards [eventually_ge_atTop 1] with N hN
 unfold quarticShape invRankSquare
 have E:(N:ℝ)≠0:=by exact_mod_cast (show N≠0 by omega)
 have P:1+1/(N:ℝ)^2≠0:=by positivity
 field_simp [E,P]
 ring

theorem actual_444_planar:Tendsto (fun N:ℕ=>(N:ℝ)*exact444Real N) atTop (𝓝 8):=by
 have H:=quartic_shape_limit.div (root_limit 4 (by decide)) (by norm_num : (1:ℝ)≠0)
 have J:Tendsto relative444 atTop (𝓝 1):=by
  rw [div_one] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 4] with N hN
  exact (relative444_exact hN).symm
 have K:=J.const_mul (8:ℝ)
 rw [mul_one] at K
 apply K.congr
 intro N;unfold relative444;ring

theorem actual_444_relative_genus:Tendsto (fun N:ℕ=>(N:ℝ)^2*(relative444 N-1)) atTop (𝓝 (-27/2)):=by
 have H:= (quartic_shape_first.sub (root_first 4 (by decide))).div (root_limit 4 (by decide)) (by norm_num : (1:ℝ)≠0)
 have J:Tendsto (fun N:ℕ=>((N:ℝ)^2*(quarticShape N-1)-(N:ℝ)^2*(rootMonic N 4-1))/rootMonic N 4) atTop (𝓝 (-27/2)):=by
  norm_num [relativeGenus] at H ⊢
  exact H
 apply J.congr'
 filter_upwards [eventually_ge_atTop 4] with N hN
 rw [relative444_exact hN]
 have E:rootMonic N 4≠0:=by
  unfold rootMonic
  exact (sqrt_pos.2 (relative_monic_pos (by decide) hN)).ne'
 field_simp [E]
 ring

#print axioms actual_444_planar
#print axioms actual_444_relative_genus
end AdS5CFT4.Protected.OneBridge
