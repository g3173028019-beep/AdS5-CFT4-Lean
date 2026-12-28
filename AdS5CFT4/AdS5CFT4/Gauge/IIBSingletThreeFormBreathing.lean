import AdS5CFT4.Gauge.IIBSingletThreeFormWarp
import AdS5CFT4.Moduli.D3VolumeWarpReduction
/-! Actual inner mixed Einstein component in the independently
verified warped radial geometry. The G₃ source is extracted from
the genuine ten-dimensional trace-reversed contraction, including
its warp factors. It agrees with the independent first variation
of the reduced original three-form density. No claim of a complete
radial solution with arbitrary anisotropic external H,F is made:
such fields must also satisfy the other external Einstein and
form equations. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct.ThreeForm
open Matrix Real
open scoped BigOperators
open AdS5CFT4.Gauge.IIBProduct (I M block)
open AdS5CFT4.Moduli.VolumeWarp

def internalMixedSource(g s:M)(U φ:ℝ)(H F:Form3 I)(i j:I):ℝ:=
  ∑k:I,(intScale U•s)⁻¹ i k*
    traceReversed (warpProduct g s U) φ (lift3 H) (lift3 F) (.inr k) (.inr j)

theorem actual_warped_internal_source {g s:M}(hg:g.det≠0)(hs:s.det≠0)
    (U φ:ℝ)(H F:Form3 I)(i j:I):
    internalMixedSource g s U φ H F i j=
      -(exp (10*U)*weightedNorm g φ H F/48)*(1:M) i j:=by
  obtain ⟨A,B⟩:=warp_det_regular hg hs U
  have S:=actual_stress_split A B φ H F
  have N:=actual_warp_full_norm hg hs U φ H F
  unfold warpProduct at N
  rw [actual_weighted_norm A B] at N
  unfold internalMixedSource
  have K(k:I):traceReversed (warpProduct g s U) φ (lift3 H) (lift3 F) (.inr k) (.inr j)=
      -(exp (10*U)*weightedNorm g φ H F/48)*(intScale U•s) k j:=by
    have T:=congrArg (fun A:AdS5CFT4.Gauge.IIBProduct.MM=>A (.inr k) (.inr j)) S
    simpa [warpProduct,block,Matrix.smul_apply,smul_eq_mul,N] using T
  simp_rw [K]
  have X:(∑k:I,(intScale U•s)⁻¹ i k*
      (-(exp (10*U)*weightedNorm g φ H F/48)*(intScale U•s) k j))=
        -(exp (10*U)*weightedNorm g φ H F/48)*((intScale U•s)⁻¹*(intScale U•s)) i j:=by
    rw [Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro k _;ring
  rw [X,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr B)]

def threeForce (g:M)(U φ:ℝ)(H F:Form3 I):ℝ:=
  exp (20*U/3)*weightedNorm g φ H F/48

theorem actual_internal_radial_force {L R t:ℝ}(lp:0<L)(ht:R<t)
    {A U Ap Up:ℝ→ℝ}{app upp:ℝ}
    (dA:∀r>R,HasDerivAt A (Ap r) r)(dU:∀r>R,HasDerivAt U (Up r) r)
    (ddA:HasDerivAt Ap app t)(ddU:HasDerivAt Up upp t)
    {g s:M}(hg:g.det≠0)(hs:s.det≠0)(φ:ℝ)(H F:Form3 I)(i:I):
    (breathingRicci L A U t (.s i) (.s i)=frameSource L (U t) (.s i)+
      internalMixedSource g s (U t) φ H F i i) ↔
      scalarBox (Ap t) (Up t) upp=scalarForce L (U t)+threeForce g (U t) φ H F:=by
  rw [actual_breathing_Ricci lp ht dA dU ddA ddU,actual_RR_source lp,source_factor,
    actual_warped_internal_source hg hs]
  simp only [scaledRicci,AdS5CFT4.Moduli.Localized.δ,if_true,one_mul,Matrix.one_apply,scaledSource,mul_one]
  have e:exp (10*U t)=exp (10*U t/3)*exp (20*U t/3):=by rw [←exp_add];congr 1;ring
  rw [e]
  unfold scaledSS scalarForce threeForce
  rw [show exp (10*U t/3)*fluxScaled L (U t)+
      -(exp (10*U t/3)*exp (20*U t/3)*weightedNorm g φ H F/48)=
      exp (10*U t/3)*(fluxScaled L (U t)-exp (20*U t/3)*weightedNorm g φ H F/48) by ring]
  rw [mul_right_inj' (exp_pos _).ne']
  constructor <;>intro h <;>linarith only [h]

def reducedFluxPotential(g:M)(L U φ:ℝ)(H F:Form3 I):ℝ:=
  volumePotential L U+exp (20*U/3)*weightedNorm g φ H F/12

theorem actual_reduced_force_jet(g:M)(L U φ:ℝ)(H F:Form3 I):
    HasDerivAt (fun u=>reducedFluxPotential g L u φ H F)
      ((80/3)*(scalarForce L U+threeForce g U φ H F)) U:=by
  unfold reducedFluxPotential threeForce
  have E:=((((hasDerivAt_id' U).const_mul 20).div_const 3).exp.mul_const
    (weightedNorm g φ H F)).div_const 12
  apply ((potential_jet L U).fun_add E).congr_deriv
  ring

theorem original_density_force_match {g s:M}(hg:g.det≠0)(hs:s.det≠0)(L U φ:ℝ)(H F:Form3 I):
    HasDerivAt (fun u=> -(gramVolume g*gramVolume s*volumePotential L u)+
      actualThreeActionDensity g s u φ H F)
      (-(gramVolume g*gramVolume s)*((80/3)*(scalarForce L U+threeForce g U φ H F))) U:=by
  have D:=((potential_jet L U).const_mul (gramVolume g*gramVolume s)).neg
  apply (D.fun_add (actual_breathing_density_variation hg hs U φ H F)).congr_deriv
  unfold threeForce
  ring

#print axioms actual_warped_internal_source
#print axioms actual_internal_radial_force
#print axioms actual_reduced_force_jet
#print axioms original_density_force_match
end AdS5CFT4.Gauge.IIBProduct.ThreeForm
