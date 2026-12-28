import AdS5CFT4.Localization.RankJumpMPPowerLimit
import AdS5CFT4.Localization.RankJumpMPWeightedMean
import AdS5CFT4.Localization.AnnularWilsonBessel
/-! All fixed trace moments of the actual undamped finite-rank
rank-jump Cartan measure have a large-rank limit. The filled sea
averages the fixed-orbital arcsines over their occupied radius,
rather than substituting a single planar semicircle. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.RankJumpMP

theorem walk_eq(p:ℕ)(z:ℤ):walk p z=Annular.walk p z:=by
  induction p generalizing z with
  | zero=>rfl
  | succ p ih=>simp only [walk,Annular.walk,ih]

theorem walk_even(p:ℕ):walk (2*p) 0=((2*p).choose p:ℝ):=by
  rw [walk_eq]
  simpa using Annular.walk_matching 0 p

theorem walk_odd(p:ℕ):walk (2*p+1) 0=0:=by
  rw [walk_eq]
  exact Annular.walk_off_support (2*p+1) 0 (by rintro ⟨j,H⟩;omega)

def normalizedPower(odd:Bool)(m p j:ℕ):ℝ:=
    orbitalPower odd m j p/((j:ℝ)+1)^p

theorem normalizedPower_limit(odd:Bool)(m p:ℕ):
    Tendsto (normalizedPower odd m p) atTop (𝓝 (walk p 0/(2:ℝ)^p)):=by
  apply (tendsto_add_atTop_iff_nat (p+1)).mp
  have H:=actual_limit odd m (p+2) p (p+1) (p+1) (by omega) (by omega)
  simp only [sub_self] at H
  have K:=H.div_const ((2:ℝ)^p)
  apply K.congr
  intro n
  rw [measured_diagonal odd m (r_pos (p+2) n (by omega))]
  unfold normalizedPower r
  push_cast
  rw [mul_pow,inv_pow]
  have E:(n:ℝ)+((p:ℝ)+2)=(n:ℝ)+(p+1)+1:=by ring
  rw [E]
  field_simp [show (n:ℝ)+(p+1)+1 ≠ 0 by positivity] <;> ring

def seaMoment(N:ℕ)(odd:Bool)(m p:ℕ):ℝ:=
    ((∑j:Fin N,source N odd m (powerMark p j))/(source N odd m fun _=>1))/(N:ℝ)^(p+1)

theorem seaMoment_exact(N:ℕ)(odd:Bool)(m p:ℕ):
    seaMoment N odd m p=weightedMean p (normalizedPower odd m p) N:=by
  unfold seaMoment weightedMean
  rw [measured_power,Fin.sum_univ_eq_sum_range (fun j:ℕ=>orbitalPower odd m j p)]
  congr 1
  apply sum_congr rfl
  intro j J
  unfold normalizedPower
  field_simp [show (0:ℝ) < (j:ℝ)+1 by positivity]

theorem seaMoment_limit(odd:Bool)(m p:ℕ):
    Tendsto (fun N:ℕ=>seaMoment N odd m p) atTop
      (𝓝 ((walk p 0/(2:ℝ)^p)/((p:ℝ)+1))):=by
  simp_rw [seaMoment_exact]
  exact weightedMean_limit p (normalizedPower_limit odd m p)

theorem seaMoment_even(odd:Bool)(m p:ℕ):
    Tendsto (fun N:ℕ=>seaMoment N odd m (2*p)) atTop
      (𝓝 (((2*p).choose p:ℝ)/(4^p*(2*(p:ℝ)+1)))):=by
  have H:=seaMoment_limit odd m (2*p)
  rw [walk_even,pow_mul] at H
  push_cast at *
  norm_num [div_div] at H ⊢
  exact H

theorem seaMoment_odd(odd:Bool)(m p:ℕ):
    Tendsto (fun N:ℕ=>seaMoment N odd m (2*p+1)) atTop (𝓝 0):=by
  simpa only [walk_odd,zero_div] using seaMoment_limit odd m (2*p+1)

#print axioms seaMoment_limit
#print axioms seaMoment_even
#print axioms seaMoment_odd
end AdS5CFT4.Localization.RankJumpMP
