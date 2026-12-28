import AdS5CFT4.Perturbative.KonishiSpectralNormalization
import AdS5CFT4.Perturbative.TwistTwoGaugeTwoLoop

/-! Exact, actually UV-subtracted spectral readout of the unit
CFT position-space normalization, specialized to the Konishi
canonical engineering dimension 2 plus an arbitrary real anomaly.
This is the physical timelike cut from the existing KL proof;
we keep the subtraction scale S separate from the operator's
mass renormalization scale M=μ_R². -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiSpectral
open Real Filter Set
open scoped Topology
open AdS5CFT4.Protected.ScalarKL

theorem normalized_actual_cut (n:ℕ) (δ Q M S:ℝ)
    (hd:1<2+δ) (hn:δ<n) (hQ:0<Q) (hM:0<M) (hS:0<S) :
    Tendsto (fun ε:ℝ=>M^(-δ)*(retardedTransform n (2+δ) S Q ε).im/
      (π*rhoFactor 2)) (𝓝[>] 0) (𝓝 (spectralUnit δ (log (Q/M)))) := by
  have H:=((actual_retarded_cut n (2+δ) S Q hd (by linarith) hS hQ).const_mul (M^(-δ))).div_const (π*rhoFactor 2)
  have E:M^(-δ)*(π*density (2+δ) Q)/(π*rhoFactor 2)=spectralUnit δ (log (Q/M)):=by
    unfold density spectralUnit
    rw [show 2+δ-2=δ by ring,log_div hQ.ne' hM.ne',
      show δ*(log Q-log M)=log Q*δ+log M*(-δ) by ring,exp_add,
      ←Real.rpow_def_of_pos hQ,←Real.rpow_def_of_pos hM,rho_at_two]
    field_simp [pi_ne_zero] <;>ring
  rwa [E] at H

theorem spectral_scale_ratio (δ L K:ℝ) :
    spectralUnit δ (L+K)=spectralUnit δ L*exp (δ*K):=by
  unfold spectralUnit
  rw [mul_add,exp_add]
  ring

/-- No finite normalization constant is fixed by the CFT conformal
shape alone. Match the actual independent inclusive one-loop
constant (-28 at L=0), converting unit CFT position normalization. -/
def positionJet : ℝ := -28-12*(-log 4+2*eulerMascheroniConstant-1)
def anomaly (s:ℝ) := 12*s-48*s^2
def rateOne (L s:ℝ) := (1+positionJet*s)*spectralUnit (anomaly s) L

theorem gammaTwo_exact : TwistTwo.gammaTwo 2= -48:=by
  norm_num [TwistTwo.gammaTwo,TwistTwo.hsum,TwistTwo.alt,TwistTwo.nested,
    TwistTwo.H,TwistTwo.pos,TwistTwo.chi,Finset.sum_range_succ]

theorem anomaly_deriv : HasDerivAt anomaly 12 0 := by
  unfold anomaly
  convert ((hasDerivAt_id (0:ℝ)).const_mul 12).sub (((hasDerivAt_id (0:ℝ)).pow 2).const_mul 48) using 1 <;>norm_num
  funext s
  rfl

theorem unit_at_zero (L:ℝ) : spectralUnit 0 L=1:=by
  rw [actual_unit_as_exp (by norm_num)]
  simp [logUnit,InclusiveBPS.logReg,Gamma_one]

theorem actual_position_normalized_NLO (L:ℝ) : HasDerivAt (rateOne L) (12*L-28) 0:=by
  have A:=actual_unit_deriv L
  have E:HasDerivAt (fun s=>spectralUnit (anomaly s) L)
      ((L-log 4+2*eulerMascheroniConstant-1)*12) 0:=by
    have T:anomaly 0=0:=by simp [anomaly]
    rw [←T] at A
    exact A.comp 0 anomaly_deriv
  have P:HasDerivAt (fun s:ℝ=>1+positionJet*s) positionJet 0:=by
    convert ((hasDerivAt_id (0:ℝ)).const_mul positionJet).const_add 1 using 1 <;>simp
  have H:=P.mul E
  convert H using 1
  · funext s;rfl
  · simp [anomaly,unit_at_zero,positionJet]
    ring

/-- Arbitrary coefficient of the O(g^4) finite normalization is kept
outside the log prediction. The local-scale dependence follows
from separated conformal shape, not from a claimed NNLO calculation. -/
def normalizedRate (c₂ L s:ℝ) := (1-28*s+c₂*s^2)*exp (anomaly s*L)

theorem normalized_rate_from_reference (c₂ L s:ℝ) :
    (1-28*s+c₂*s^2)*spectralUnit (anomaly s) L
      =normalizedRate c₂ L s*spectralUnit (anomaly s) 0:=by
  rw [←add_zero L]
  unfold normalizedRate spectralUnit
  simp
  ring

theorem NNLO_log_coefficient (L c₂:ℝ) :
    c₂+(-48)*L+(12*L)^2/2-28*(12*L)=c₂+72*L^2-384*L:=by ring

#print axioms normalized_actual_cut
#print axioms gammaTwo_exact
#print axioms actual_position_normalized_NLO
end AdS5CFT4.Perturbative.KonishiSpectral
