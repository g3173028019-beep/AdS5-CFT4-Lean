import AdS5CFT4.Localization.CuspLadderQuadraticKernel
import AdS5CFT4.Localization.CuspLadderGroundInsertion
/-! True finite-effective-coupling expansion at zero geometric angle.
A measured stability bound for every Trial replaces analytic-eigenstate
perturbation assumptions. Optimizing the exact remainder gives
Eφ=E0−8κ(1−cosφ)<p0²>G+O((1−cosφ)²). -/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS5CFT4.Localization.LadderFinite
open AdS5CFT4.Perturbative.CuspLadder

def gapC(v:ℝ):ℝ:=tailConstant v*(4/v^2)
def expansionR(κ:ℝ):ℝ:=128*κ^2*M0^2*gapC (nu κ)+κ/32

lemma gapC_pos(v:ℝ)(V:0 < v):0 < gapC v:=by
  unfold gapC tailConstant
  positivity

lemma actual_trial_gap_ratio(κ:ℝ)(K:0 < κ)(F:Trial):
    (∫x,(difference (nu κ) F x)^2)/trialNorm F ≤
       gapC (nu κ)*(rayleigh κ 0 F-groundEnergy κ 0):=by
  apply (div_le_iff₀ F.norm_pos).2
  rw [mul_assoc]
  exact actual_zero_spectral_stability κ K F

lemma actual_refined_trial_lower(κ φ:ℝ)(K:0 < κ)(P:0 ≤ cos φ)
    (D:0 < dAngle φ)(S:16*κ*dAngle φ*M0*gapC (nu κ) ≤ 1)(F:Trial):
    groundEnergy κ 0-8*κ*dAngle φ*groundMean (nu κ) pSquared-expansionR κ*(dAngle φ)^2 ≤ rayleigh κ φ F:=by
  let d:=dAngle φ
  let c:=gapC (nu κ)
  let m:=groundMean (nu κ) pSquared
  let e:=rayleigh κ 0 F-groundEnergy κ 0
  let η:=16*κ*d*M0*c
  have C:0 < c:=gapC_pos _ (nu_pos κ K)
  have M:0 < M0:=by norm_num [M0]
  have Hη:0 < η:=by dsimp [η];positivity
  have G:0 ≤ e:=sub_nonneg.mpr (ground_upper K.le (show -1 < cos (0:ℝ) by simp) F)
  have A:=actual_mean_stability (nu κ) (nu_pos κ K) F pSquared M0 η pSquared_measurable pSquared_bound Hη
  change trialMean F pSquared-m ≤ M0*(η+(1+1/η)*((∫x,(difference (nu κ) F x)^2)/trialNorm F)) at A
  have B:=actual_trial_gap_ratio κ K F
  change (∫x,(difference (nu κ) F x)^2)/trialNorm F ≤ c*e at B
  have B1:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left B (show 0 ≤ 1+1/η by positivity)) M.le
  have L:trialMean F pSquared-m ≤ M0*(η+(1+1/η)*(c*e)):=by linarith only [A,B1]
  have L1:=mul_le_mul_of_nonneg_left L (show 0 ≤ 8*κ*d by positivity)
  have P1:8*κ*d*M0*(1+1/η)*c ≤ 1:=by
    have E:8*κ*d*M0*(1+1/η)*c=η/2+1/2:=by
      have T:8*κ*d*M0*c=η/2:=by dsimp [η];ring
      rw [show 8*κ*d*M0*(1+1/η)*c=(8*κ*d*M0*c)*(1+1/η) by ring,T]
      field_simp [Hη.ne']
    rw [E]
    change η ≤ 1 at S
    linarith only [S]
  have U:=mul_le_mul_of_nonneg_right P1 G
  have T:8*κ*d*M0*η=128*κ^2*M0^2*c*d^2:=by dsimp [η];ring
  have Q:8*κ*d*M0*(η+(1+1/η)*(c*e))=
      128*κ^2*M0^2*c*d^2+(8*κ*d*M0*(1+1/η)*c)*e:=by
    have E:8*κ*d*M0*(η+(1+1/η)*(c*e))=
        8*κ*d*M0*η+(8*κ*d*M0*(1+1/η)*c)*e:=by ring
    rw [E,T]
  have L2:8*κ*d*(trialMean F pSquared-m) ≤ 128*κ^2*M0^2*c*d^2+e:=by
    have Z:8*κ*d*(trialMean F pSquared-m) ≤ 8*κ*d*M0*(η+(1+1/η)*(c*e)):=by
      convert L1 using 1 <;> ring
    rw [Q] at Z
    linarith only [Z,U]
  have H:potential φ F ≤ potential 0 F+8*d*trialMean F pSquared+d^2/32:=(actual_potential_expansion φ P F).2
  have J:=mul_le_mul_of_nonneg_left H K.le
  change groundEnergy κ 0-8*κ*d*m-(128*κ^2*M0^2*c+κ/32)*d^2 ≤ rayleigh κ φ F
  unfold rayleigh at *
  dsimp only [e] at L2
  unfold rayleigh at L2
  linarith only [J,L2]

lemma actual_ground_mean_binding(κ:ℝ)(K:0 < κ):
    trialMean (zeroTrial κ K) pSquared=groundMean (nu κ) pSquared:=rfl

theorem actual_energy_remainder(κ φ:ℝ)(K:0 < κ)(P:0 ≤ cos φ)
    (D:0 < dAngle φ)(S:16*κ*dAngle φ*M0*gapC (nu κ) ≤ 1):
    0 ≤ groundEnergy κ 0-8*κ*dAngle φ*groundMean (nu κ) pSquared-groundEnergy κ φ ∧
    groundEnergy κ 0-8*κ*dAngle φ*groundMean (nu κ) pSquared-groundEnergy κ φ ≤ expansionR κ*(dAngle φ)^2:=by
  have Q:-1 < cos φ:=by linarith
  have A:groundEnergy κ φ≤ groundEnergy κ 0-8*κ*dAngle φ*groundMean (nu κ) pSquared:=by
    let F:=zeroTrial κ K
    have H:rayleigh κ φ F≤ rayleigh κ 0 F-8*κ*dAngle φ*groundMean (nu κ) pSquared:=by
      have J:=(actual_potential_expansion φ P F).1
      change potential 0 F+8*dAngle φ*trialMean (zeroTrial κ K) pSquared≤ _ at J
      rw [actual_ground_mean_binding κ K] at J
      have L:=mul_le_mul_of_nonneg_left J K.le
      unfold rayleigh
      linarith only [L]
    have E:rayleigh κ 0 F=groundEnergy κ 0:=(actual_zero_trial κ K).trans (actual_zero_energy κ K).symm
    rw [E] at H
    exact (ground_upper K.le Q F).trans H
  have B:groundEnergy κ 0-8*κ*dAngle φ*groundMean (nu κ) pSquared-expansionR κ*(dAngle φ)^2≤ groundEnergy κ φ:=by
    unfold groundEnergy
    have N:(Set.range (rayleigh κ φ)).Nonempty:=⟨rayleigh κ φ (zeroTrial κ K),zeroTrial κ K,rfl⟩
    apply le_csInf N
    rintro _ ⟨F,rfl⟩
    exact actual_refined_trial_lower κ φ K P D S F
  constructor <;>linarith only [A,B]

#print axioms actual_energy_remainder
end AdS5CFT4.Localization.LadderFinite
