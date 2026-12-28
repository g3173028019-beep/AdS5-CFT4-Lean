import AdS5CFT4.Localization.CaloronConstituentAction
/-! Combined semiclassical classical action/angle factor of
the N constituents. The magnetic dual-photon phase is a physical
compactification input, not a derivation of the quantum measure.
The individual fractional factors combine to a neutral unit
four-dimensional instanton factor even at nonuniform holonomy. -/
noncomputable section
open Complex Finset Real MeasureTheory Set
namespace AdS5CFT4.Localization.Caloron
variable {n:ℕ}
def dualAngle(σ:colors n→ℝ)(i:colors n):ℝ:=∑j:colors n,σ j*charge n i j
theorem dual_angle_sum(σ:colors n→ℝ):∑i:colors n,dualAngle σ i=0:=by
  unfold dualAngle
  rw [sum_comm]
  simp_rw [←mul_sum,neutral_total,mul_zero]
  simp
def fugacity(L g θ:ℝ)(μ σ:colors n→ℝ)(i:colors n):ℂ:=
  exp (- (constituentAction L g μ i:ℂ)+I*((θ*constituentCharge L μ i+dualAngle σ i:ℝ):ℂ))
theorem physical_fugacity{L:ℝ}(H:L≠0)(g θ:ℝ)(μ σ:colors n→ℝ)(i:colors n)
    (R:(∫r in Ioi (0:ℝ),r^2*psDensity (higgsGap L μ i) r)=higgsGap L μ i):
    fugacity L g θ μ σ i=
      exp (-(8*π^2/g*gap μ i:ℝ)+I*((θ*gap μ i+σ (next n i)-σ i:ℝ):ℂ)):=by
  rw [fugacity,(constituent_bridge H g μ i R).1,(constituent_bridge H g μ i R).2]
  rw [dualAngle,root_pairing μ σ]
  congr 1
  push_cast
  ring

theorem neutral_product{L:ℝ}(H:L≠0)(g θ:ℝ)(μ σ:colors n→ℝ)
    (R:∀i:colors n,(∫r in Ioi (0:ℝ),r^2*psDensity (higgsGap L μ i) r)=higgsGap L μ i):
    (∏i:colors n,fugacity L g θ μ σ i)=exp (-(8*π^2/g:ℝ)+I*(θ:ℂ)):=by
  unfold fugacity
  rw [←Complex.exp_sum]
  congr 1
  simp only [sum_add_distrib,Finset.sum_neg_distrib,←mul_sum,←Complex.ofReal_sum]
  rw [dual_angle_sum,add_zero,
    (total_constituent_bridge H g μ R).1,(total_constituent_bridge H g μ R).2,mul_one]

#print axioms physical_fugacity
#print axioms neutral_product
end AdS5CFT4.Localization.Caloron
