import AdS5CFT4.Localization.CurvatureNotebookBesselTail
/-! Minimal explicit normalized ratio correction through genuine
shifted positive factorial series. This avoids hidden division at
g=0 and avoids differentiating the ratio by a broad analytic tactic. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.WilsonZeros
open AdS5CFT4.Localization.DefectBPS
open AdS5CFT4.Localization.CurvatureContour (shift_cont)

def extraTerm(a k:ℕ)(z:ℝ):ℝ:=z^k/(((k+1).factorial:ℝ)*(k+1+a).factorial)
def extra(a:ℕ)(z:ℝ):ℝ:=∑'k:ℕ,extraTerm a k z
lemma extra_bound(a k:ℕ)(z R:ℝ)(H:|z|≤R):
    ‖extraTerm a k z‖≤R^k/k.factorial:=by
  unfold extraTerm
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < ((k+1).factorial:ℝ)*(k+1+a).factorial by positivity),abs_pow]
  have K:((k.factorial:ℕ):ℝ)≤(((k+1).factorial:ℕ):ℝ):=by
    exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  have D:0≤(((k+1).factorial:ℕ):ℝ):=by positivity
  have L:1≤(((k+1+a).factorial:ℕ):ℝ):=by exact_mod_cast Nat.factorial_pos _
  have M:((k.factorial:ℕ):ℝ)≤(((k+1).factorial:ℕ):ℝ)*((k+1+a).factorial:ℝ):=
    K.trans (le_mul_of_one_le_right D L)
  exact (div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg z) _) (by positivity) M).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg z) H _) (by positivity))
lemma extra_cont(a:ℕ):Continuous (extra a):=by
  rw [continuous_iff_continuousAt]
  intro z
  let R:=|z|+1
  have C:ContinuousOn (extra a) (Icc (-R) R):=by
    unfold extra
    apply continuousOn_tsum (fun k=>(show Continuous (extraTerm a k) by
      unfold extraTerm
      exact (continuous_id.pow _).div_const _).continuousOn)
      (Real.summable_pow_div_factorial R)
      (fun k w W=>extra_bound a k w R (abs_le.mpr W))
  exact (C z (by unfold R;exact ⟨by linarith [neg_abs_le z],by linarith [le_abs_self z]⟩)).continuousAt
    (Icc_mem_nhds (by unfold R;linarith [neg_abs_le z]) (by unfold R;linarith [le_abs_self z]))
lemma extra_bind(a:ℕ)(z:ℝ):shiftBessel a z=1/a.factorial+z*extra a z:=by
  rw [shift_decomp]
  unfold extra
  rw [←tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  unfold extraTerm shiftTerm
  rw [pow_succ]
  ring

def ratio2Error(g φ:ℝ):ℝ:=8*φ*D φ*(2*extra 2 (arg g φ)-extra 1 (arg g φ))/shiftBessel 1 (arg g φ)
theorem ratio2_exact(g φ:ℝ)(H:|φ|<π):
    normalized 2 g φ/normalized 1 g φ=2*φ+g^2*ratio2Error g φ:=by
  rw [normalization1,normalization2]
  let u:=arg g φ
  have P:shiftBessel 1 u≠0:=(shift_positive 1 (by dsimp [u,arg];positivity [D_pos H])).ne'
  have A:shiftBessel 1 u=1+u*extra 1 u:=by simpa using extra_bind 1 u
  have B:shiftBessel 2 u=1/2+u*extra 2 u:=by norm_num at *;exact extra_bind 2 u
  unfold ratio2Error
  change 8*π*φ*shiftBessel 2 u/(2*π*shiftBessel 1 u)=
    2*φ+g^2*(8*φ*D φ*(2*extra 2 u-extra 1 u)/shiftBessel 1 u)
  field_simp [P,Real.pi_ne_zero]
  rw [A,B]
  dsimp [u,arg]
  ring
lemma ratio2Error_cont {φ:ℝ}(H:|φ|<π):Continuous (fun g=>ratio2Error g φ):=by
  have U:Continuous (fun g=>arg g φ):=by unfold arg;fun_prop
  have B:Continuous (fun g=>extra 2 (arg g φ)):= (extra_cont 2).comp U
  have C:Continuous (fun g=>extra 1 (arg g φ)):= (extra_cont 1).comp U
  have P:∀g:ℝ,shiftBessel 1 (arg g φ)≠0:=fun g=>(shift_positive _ (by unfold arg;positivity [D_pos H])).ne'
  unfold ratio2Error
  exact (continuous_const.mul ((continuous_const.mul B).sub C)).div₀ ((shift_cont 1).comp U) P
lemma ratio3_cont {φ:ℝ}(H:|φ|<π):
    Continuous (fun g=>normalized 3 g φ/normalized 1 g φ):=
  (norm_cont 3 φ).div₀ (norm_cont 1 φ) (fun g=>(norm1_pos g φ H).ne')

#print axioms ratio2_exact
#print axioms ratio2Error_cont
end AdS5CFT4.Localization.CurvatureNotebookBessel
