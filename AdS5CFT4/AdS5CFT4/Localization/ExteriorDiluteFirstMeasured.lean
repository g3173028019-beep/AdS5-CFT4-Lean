import AdS5CFT4.Localization.ExteriorDiluteFirstLimit
import AdS5CFT4.Localization.ExteriorDiluteLimit
import AdS5CFT4.Localization.AnnularWilsonCylinder
/-! The first collision coefficient is evaluated in the actual finite-rank
Hermite compression. The connected covariance has a finite planar
limit, so the second compressed spectral moment per color is the
actual twice-wound planar Wilson. The observable is the original
exterior localization integral divided by the dimension and by the
fundamental expectation to the fixed representation degree. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.ExteriorDilute
open FermiSpectrum ExteriorWilson DoubleWilson

def collisionCoeff(u:ℝ):ℝ:=planarL (2*sqrt (4*u))/(planarL (2*sqrt u))^2

theorem actual_second_exact{N:ℕ}(N0:0<N)(t:ℝ):
    second univ (eig N t)=(N:ℝ)*wilson N (2*t)-connected N t t:=by
  have H:=sum_cost N0 t
  simp only [cost_split,sum_sub_distrib,sum_moments,←one_trace N0] at H
  unfold second
  linarith only [H]

lemma source_scale(N:ℕ)(u:ℝ)(U:0≤u):source N u=sqrt u*JointHermite.scale N:=by
  unfold source JointHermite.scale
  rw [sqrt_div U,div_eq_mul_inv]

theorem connected_limit(u:ℝ)(U:0≤u):
    Tendsto (fun N:ℕ=>connected N (source N u) (source N u)) atTop
      (𝓝 (Annular.cylinderLimit (sqrt u) (sqrt u))):=by
  apply (tendsto_add_atTop_iff_nat 2).mp
  simpa only [Annular.wilsonConnected,source_scale _ u U] using
    (Annular.actual_wilson_cylinder (sqrt_nonneg u) (sqrt_nonneg u))

theorem measured_second_limit(u:ℝ)(U:0≤u):
    Tendsto (fun N:ℕ=>second univ (eig N (source N u))/(N:ℝ)) atTop
      (𝓝 (planarL (2*sqrt (4*u)))):=by
  have T:=(second_limit u U).sub ((connected_limit u U).div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N N0
  rw [actual_second_exact N0]
  field_simp [show (N:ℝ)≠0 by exact_mod_cast N0.ne']

def weightedSea(u:ℝ)(N:ℕ):Fin N → ℝ:=eig N (source N u)
def uniformSea(N:ℕ):Fin N → ℝ:=fun _=>1

lemma weighted_good(u:ℝ):Good (weightedSea u):=by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N N0
  exact ⟨eig_nonneg N _,actual_total_pos N0 _⟩

lemma uniform_good:Good uniformSea:=by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N N0
  refine ⟨fun _=>zero_le_one,?_⟩
  simpa [uniformSea,total] using (show (0:ℝ)<N by exact_mod_cast N0)

theorem measured_collision_limit(u:ℝ)(U:0≤u):
    Tendsto (fun N:ℕ=>(N:ℝ)*ηseq (weightedSea u) N) atTop (𝓝 (collisionCoeff u)):=by
  have T:=(measured_second_limit u U).div ((first_limit u U).pow 2) (pow_pos (planarL_pos _) 2).ne'
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N N0
  unfold ηseq weightedSea collision
  change (second univ (eig N (source N u))/(N:ℝ))/(wilson N (source N u))^2=(N:ℝ)*(second univ (eig N (source N u))/(total univ (eig N (source N u)))^2)
  rw [actual_total N0]
  field_simp [show (N:ℝ)≠0 by exact_mod_cast N0.ne',(wilson_positive N0 _).ne']
  <;> ring

theorem uniform_collision_limit:
    Tendsto (fun N:ℕ=>(N:ℝ)*ηseq uniformSea N) atTop (𝓝 1):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N N0
  unfold ηseq uniformSea
  rw [uniform_collision N0]
  field_simp [show (N:ℝ)≠0 by exact_mod_cast N0.ne']

theorem actual_first_correction(u:ℝ)(U:0≤u)(k:ℕ):
    Tendsto (fun N:ℕ=>(N:ℝ)*(ratioU N k u-1)) atTop
      (𝓝 (((k:ℝ)*((k:ℝ)-1)/2)*(1-collisionCoeff u))):=by
  have T:=((first_coefficient_limit uniform_good uniform_collision_limit k).sub
    (first_coefficient_limit (weighted_good u) (measured_collision_limit u U) k)).div
    (prob_limit uniform_good uniform_collision_limit k) one_ne_zero
  rw [div_one,mul_one] at T
  have E:((k:ℝ)*((k:ℝ)-1)/2)-((k:ℝ)*((k:ℝ)-1)/2)*collisionCoeff u=((k:ℝ)*((k:ℝ)-1)/2)*(1-collisionCoeff u):=by ring
  rw [E] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop k] with N N0 K
  change ((N:ℝ)*(1-uniformProb N k)-(N:ℝ)*(1-weightedProb N k u))/uniformProb N k=
    (N:ℝ)*(ratioU N k u-1)
  rw [←actual_ratio N0 K u]
  have P:uniformProb N k≠0:=by
    rw [uniformProb,uniform_prob]
    have A:(N.choose k:ℝ)>0:=by exact_mod_cast Nat.choose_pos K
    positivity
  field_simp [P] <;> ring

#print axioms measured_collision_limit
#print axioms actual_first_correction
end AdS5CFT4.Localization.ExteriorDilute
