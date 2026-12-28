import AdS5CFT4.Localization.WilsonGenusFirst

/-! # Traceless versus unitary leading nonplanar correction
The center Gaussian changes the actual genus-one observable, already at
finite 't Hooft coupling. We take the divided difference of its exponential,
not a formal expansion substituted into a physical integral. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WilsonGenus

def firstCorrectionSU (u : ℝ) := firstCorrection u-u/2*besselRatio u

private theorem invRank_sq :
    Tendsto (fun N : ℕ ↦ 1/(N:ℝ)^2) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_,?_⟩
  · simpa only [div_pow,one_pow,zero_pow (by decide : 2≠0)] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).pow 2
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact one_div_pos.mpr (by positivity : (0:ℝ)<(N:ℝ)^2)

private theorem center_slope (u : ℝ) :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^2*(exp (-u/(2*N^2))-1)) atTop (𝓝 (-u/2)) := by
  have hi : HasDerivAt (fun x : ℝ ↦ (-u/2)*x) (-u/2) 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0:ℝ)).const_mul (-u/2)
  have he : HasDerivAt (fun x : ℝ ↦ exp ((-u/2)*x)) (-u/2) 0 := by
    simpa only [mul_zero,exp_zero,one_mul,Function.comp_def] using
      (Real.hasDerivAt_exp ((-u/2)*0)).comp 0 hi
  have H := he.tendsto_slope_zero_right.comp invRank_sq
  apply H.congr
  intro N
  change (1/(N:ℝ)^2)⁻¹*(exp ((-u/2)*(0+1/(N:ℝ)^2))-exp ((-u/2)*0))=_
  rw [zero_add,mul_zero,exp_zero,show (1/(N:ℝ)^2)⁻¹=(N:ℝ)^2 by simp,
    show (-u/2)*(1/(N:ℝ)^2)=-u/(2*N^2) by ring]

theorem finite_rank_first_correction_SU {u : ℝ} (hu : 0≤u) :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^2*(wilsonSU N (sqrt (u/N))-besselRatio u))
      atTop (𝓝 (firstCorrectionSU u)) := by
  have hz : Tendsto (fun N : ℕ ↦ exp (-u/(2*N^2))) atTop (𝓝 1) := by
    have H := ((tendsto_nhds_of_tendsto_nhdsWithin invRank_sq).const_mul (-u/2)).rexp
    simp only [mul_zero,exp_zero] at H
    exact H.congr fun N ↦ congrArg exp (by ring)
  have H := (hz.mul (finite_rank_first_correction hu)).add ((center_slope u).mul_const (besselRatio u))
  simp only [one_mul] at H
  have val : firstCorrection u+(-u/2)*besselRatio u=firstCorrectionSU u := by
    unfold firstCorrectionSU;ring
  rw [val] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [wilsonSU_factor N hN,Real.sq_sqrt (by positivity)]
  rw [show -(u/(N:ℝ))/(2*N)= -u/(2*N^2) by ring]
  ring

#print axioms finite_rank_first_correction_SU
end AdS5CFT4.Localization.WilsonGenus
