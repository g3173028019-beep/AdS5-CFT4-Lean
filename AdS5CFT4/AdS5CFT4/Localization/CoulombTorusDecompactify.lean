import AdS5CFT4.Localization.CoulombTorusLattice
/-! Actual decompactification of both transverse periods at
fixed shape and fixed physical separation. A uniform quantitative
bound on all nonzero lattice images is derived before taking
the infinite-area limit. The protected selected rank-four
coefficient thus reduces to its genuine 8d local power law,
not merely the formal n=m=0 term. -/
noncomputable section
open Real Complex UpperHalfPlane Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.CoulombTorus
open IIBR4Lattice (Lattice)

def remainder(p:ℕ)(τ:ℍ)(a b:ℝ)(Z:ℂ)(v:Lattice):ℝ:=
  if v=0 then 0 else term p τ a b Z v
def latticePower(p:ℕ)(τ:ℍ):ℝ:=∑'v:Lattice,1/‖period τ v‖^(2*p)

theorem lattice_power_summable(p:ℕ)(P:2≤p)(τ:ℍ):
    Summable (fun v:Lattice=>1/‖period τ v‖^(2*p)):=by
  have K:3≤(2*(p:ℤ)):=by omega
  have H:=EisensteinSeries.summable_norm_eisSummand (k:=2*(p:ℤ)) K τ
  refine H.congr (fun v=>?_)
  unfold EisensteinSeries.eisSummand period
  rw [norm_zpow]
  rw [show -(2*(p:ℤ))= -((2*p:ℕ):ℤ) by push_cast;ring,zpow_neg,zpow_natCast,one_div]

theorem remainder_nonneg(p:ℕ)(τ:ℍ){a b:ℝ}(A:0 < a)(B:0 < b)(Z:ℂ)(v:Lattice):
    0≤remainder p τ a b Z v:=by
  unfold remainder
  split_ifs
  · exact le_rfl
  · unfold term;have :=den_pos τ A B Z v;positivity

theorem remainder_major(p:ℕ)(τ:ℍ){a b:ℝ}(A:0 < a)(B:0 < b)(Z:ℂ)(v:Lattice):
    remainder p τ a b Z v≤majorC τ a b Z^p*(1/‖period τ v‖^(2*p)):=by
  by_cases V:v=0
  · subst v
    simp only [remainder,if_pos rfl]
    unfold majorC
    have :=τ.im_pos
    positivity
  · simpa [remainder,V,div_eq_mul_inv] using term_major p τ A B Z V

theorem zero_split(p:ℕ)(P:2≤p)(τ:ℍ){a b:ℝ}(A:0 < a)(B:0 < b)(Z:ℂ):
    0≤sum p τ a b Z-term p τ a b Z 0 ∧
    sum p τ a b Z-term p τ a b Z 0≤majorC τ a b Z^p*latticePower p τ:=by
  have M:Summable (fun v:Lattice=>majorC τ a b Z^p*(1/‖period τ v‖^(2*p))):=
    (lattice_power_summable p P τ).mul_left _
  have R:=M.of_nonneg_of_le (remainder_nonneg p τ A B Z) (remainder_major p τ A B Z)
  have S:Summable (fun v:Lattice=>if v=0 then term p τ a b Z 0 else 0):=
    summable_of_hasFiniteSupport ((Set.finite_singleton (0:Lattice)).subset (by
      intro v V
      by_cases E:v=0
      · simpa [E]
      · exact (V (by simp [E])).elim))
  have F:term p τ a b Z=(fun v=>if v=0 then term p τ a b Z 0 else 0)+remainder p τ a b Z:=by
    funext v
    by_cases E:v=0 <;>simp [remainder,E]
  have E:sum p τ a b Z-term p τ a b Z 0=∑'v,remainder p τ a b Z v:=by
    unfold sum
    rw [F]
    simp only [Pi.add_apply]
    rw [Summable.tsum_add S R]
    simp [show remainder p τ a b Z 0=0 from by simp [remainder]]
  rw [E]
  constructor
  · exact tsum_nonneg (remainder_nonneg p τ A B Z)
  · have T:=R.tsum_le_tsum (remainder_major p τ A B Z) M
    rw [tsum_mul_left] at T
    exact T

def physicalS(p:ℕ)(τ:ℍ)(a s:ℝ)(q:ℂ):ℝ:=
  sum p τ a (s^2*τ.im) (q/(s:ℂ))

theorem central_read(p:ℕ)(τ:ℍ){s:ℝ}(S:0 < s)(a:ℝ)(q:ℂ):
    term p τ a (s^2*τ.im) (q/(s:ℂ)) 0=1/(a+‖q‖^2)^p:=by
  unfold term den period
  simp only [Pi.zero_apply,Int.cast_zero,zero_mul,add_zero,sub_zero]
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos S,div_pow]
  congr 2
  field_simp [S.ne',τ.im_pos.ne']
  <;>ring

theorem scaled_majorC(τ:ℍ){a s:ℝ}(A:0 < a)(S:0 < s)(q:ℂ):
    majorC τ a (s^2*τ.im) (q/(s:ℂ))=2*(‖q‖^2/a+1)/s^2:=by
  unfold majorC
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos S,div_pow]
  field_simp [A.ne',S.ne',τ.im_pos.ne']
  <;>ring

theorem true_decompactification_bound(p:ℕ)(P:2≤p)(τ:ℍ){a s:ℝ}(A:0 < a)(S:0 < s)(q:ℂ):
    0≤physicalS p τ a s q-1/(a+‖q‖^2)^p ∧
    physicalS p τ a s q-1/(a+‖q‖^2)^p≤
      ((2*(‖q‖^2/a+1))^p*latticePower p τ)/s^(2*p):=by
  have B:0 < s^2*τ.im:=mul_pos (sq_pos_of_pos S) τ.im_pos
  have H:=zero_split p P τ A B (q/(s:ℂ))
  rw [central_read p τ S,scaled_majorC τ A S] at H
  refine ⟨H.1,H.2.trans_eq ?_⟩
  rw [div_pow,←pow_mul]
  ring

theorem true_decompactification(p:ℕ)(P:2≤p)(τ:ℍ){a:ℝ}(A:0 < a)(q:ℂ):
    Tendsto (fun s:ℝ=>physicalS p τ a s q) atTop (𝓝 (1/(a+‖q‖^2)^p)):=by
  have H:Tendsto (fun s:ℝ=>((2*(‖q‖^2/a+1))^p*latticePower p τ)/s^(2*p)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  have J:Tendsto (fun s:ℝ=>physicalS p τ a s q-1/(a+‖q‖^2)^p) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with s S
      exact (true_decompactification_bound p P τ A S q).1
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with s S
      exact (true_decompactification_bound p P τ A S q).2
  have E:=J.add_const (1/(a+‖q‖^2)^p)
  simpa only [sub_add_cancel,zero_add] using E

#print axioms zero_split
#print axioms true_decompactification_bound
#print axioms true_decompactification
end AdS5CFT4.Localization.CoulombTorus
