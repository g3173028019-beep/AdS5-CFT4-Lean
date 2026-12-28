import AdS5CFT4.Moduli.D3BIonTransverseSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-! Actual radial-to-spike coordinate σ=Q/r, which is the scalar
embedding length (up to orientation/translation). Both the
worldsheet Jacobian and pulled-back gradient are differentiated,
not substituted by a stipulated 1+1-dimensional action. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BIon.Transverse
open Real MeasureTheory Set Filter
open scoped Interval Topology

def spikeCoord(Q r:ℝ):ℝ:=Q/r

theorem spike_coord_jet {r:ℝ}(rp:0<r)(Q:ℝ):HasDerivAt (spikeCoord Q) (-Q/r^2) r:=by
  apply ((hasDerivAt_const r Q).div (hasDerivAt_id r) rp.ne').congr_deriv
  simp only [id_eq];ring

theorem inverse_spike_coord {Q r:ℝ}(qp:0<Q)(rp:0<r):spikeCoord Q (spikeCoord Q r)=r:=by
  unfold spikeCoord;field_simp [qp.ne',rp.ne']

theorem actual_pullback_gradient {Q r:ℝ}(qp:0<Q)(rp:0<r){f:ℝ→ℝ}{u:ℝ}
    (h:HasDerivAt f u (spikeCoord Q r)):
    HasDerivAt (fun r=>f (spikeCoord Q r)) (-Q/r^2*u) r:=by
  apply (h.comp r (spike_coord_jet rp Q)).congr_deriv;ring

def worldDensity(T Q σ wt wz:ℝ):ℝ:=2*π*T*Q*((1+Q^2/σ^4)*wt^2-wz^2)

theorem actual_spike_worldsheet_density {Q σ:ℝ}(qp:0<Q)(sp:0<σ)(T wt wz:ℝ):
    radialQuadratic T Q (Q/σ) wt ((-Q/(Q/σ)^2)*wz)*(Q/σ^2)=worldDensity T Q σ wt wz:=by
  unfold radialQuadratic worldDensity
  field_simp [qp.ne',sp.ne'] <;>ring

/-- The actual finite-radial-interval action equals the genuine
worldsheet-coordinate action for pulled-back continuous derivative
profiles. The orientation of the inverse radial map is reversed. -/
theorem actual_spike_action_transform {Q lo hi:ℝ}(qp:0<Q)(lp:0<lo)(lh:lo≤hi)(T:ℝ)
    (wt wz:ℝ→ℝ)(ct:Continuous wt)(cw:Continuous wz):
    (∫r in Q/hi..Q/lo,radialQuadratic T Q r (wt (spikeCoord Q r)) ((-Q/r^2)*wz (spikeCoord Q r)))=
      ∫z in lo..hi,worldDensity T Q z (wt z) (wz z):=by
  let W:=fun r=>radialQuadratic T Q r (wt (spikeCoord Q r)) ((-Q/r^2)*wz (spikeCoord Q r))
  have N:∀r∈Ioi (0:ℝ),r≠0:=fun r hr=>(show 0<r from hr).ne'
  have N2:∀r∈Ioi (0:ℝ),r^2≠0:=fun r hr=>pow_ne_zero _ (N r hr)
  have ccoord:ContinuousOn (spikeCoord Q) (Ioi 0):=continuousOn_const.div continuousOn_id N
  have cd:ContinuousOn (fun r:ℝ=> -Q/r^2) (Ioi 0):=continuousOn_const.div (continuous_id.pow 2).continuousOn N2
  have cW:ContinuousOn W (Ioi 0):=by
    have c1:=ct.comp_continuousOn ccoord
    have c2:=cd.mul (cw.comp_continuousOn ccoord)
    unfold W radialQuadratic
    exact continuousOn_const.mul (((((continuous_id.pow 2).continuousOn).add
      (continuousOn_const.div (continuous_id.pow 2).continuousOn N2)).mul (c1.pow 2)).sub
      (((continuous_id.pow 2).continuousOn).mul (c2.pow 2)))
  have sub:uIcc lo hi ⊆ Ioi (0:ℝ):=by rw [uIcc_of_le lh];intro z hz;exact lp.trans_le hz.1
  have sub':spikeCoord Q ''uIcc lo hi ⊆ Ioi (0:ℝ):=by
    rintro _ ⟨s,hs,rfl⟩;exact div_pos qp (sub hs)
  have H:=intervalIntegral.integral_comp_mul_deriv' (g:=W)
    (fun s hs=>spike_coord_jet (sub hs) Q) (cd.mono sub) (cW.mono sub')
  change (∫r in spikeCoord Q hi..spikeCoord Q lo,W r)=_
  rw [intervalIntegral.integral_symm,←H,←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro z hz
  have zp:0<z:=sub hz
  change -(W (spikeCoord Q z)*(-Q/z^2))=worldDensity T Q z (wt z) (wz z)
  unfold W
  rw [inverse_spike_coord qp zp]
  change -(radialQuadratic T Q (Q/z) (wt z) (-Q/(Q/z)^2*wz z)*(-Q/z^2))=_
  calc _=radialQuadratic T Q (Q/z) (wt z) (-Q/(Q/z)^2*wz z)*(Q/z^2):=by ring
    _=_:=actual_spike_worldsheet_density qp zp T _ _

theorem actual_string_limit(T Q wt wz:ℝ):Tendsto (fun σ:ℝ=>worldDensity T Q σ wt wz) atTop
    (𝓝 (2*π*T*Q*(wt^2-wz^2))):=by
  have h:Tendsto (fun σ:ℝ=>1/σ^4) atTop (𝓝 0):=by
    have I:Tendsto (fun z:ℝ=>z⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
    simpa [one_div,inv_pow] using (I.pow (4:ℕ))
  have hh:Tendsto (fun σ:ℝ=>Q^2/σ^4) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,mul_zero] using h.const_mul (Q^2)
  have C:Tendsto (fun _:ℝ=>(1:ℝ)) atTop (𝓝 1):=tendsto_const_nhds
  have J:=(((C.add hh).mul_const (wt^2)).sub_const (wz^2)).const_mul (2*π*T*Q)
  simpa [worldDensity] using J

theorem physical_dyonic_worldsheet_limit {gs α:ℝ}(gp:0<gs)(ap:0<α)(χ:ℝ)(p q:ℤ)(wt wz:ℝ):
    let Q:=chargeNorm (magneticCoeff α q) (electricCoeff gs α χ p q)
    Tendsto (fun σ:ℝ=>worldDensity (Probe4.tension3 gs α) Q σ wt wz) atTop
      (𝓝 (stringTension α*sqrt (stringFactorSq p q χ (1/gs))/2*(wt^2-wz^2))) :=by
  dsimp only
  have J:=actual_string_limit (Probe4.tension3 gs α) (chargeNorm (magneticCoeff α q) (electricCoeff gs α χ p q)) wt wz
  have L:=exact_string_tension gp ap χ p q
  have H:2*π*Probe4.tension3 gs α*chargeNorm (magneticCoeff α q) (electricCoeff gs α χ p q)=
     stringTension α*sqrt (stringFactorSq p q χ (1/gs))/2:=by linarith [L]
  rw [H] at J
  exact J
#print axioms actual_pullback_gradient
#print axioms actual_spike_action_transform
#print axioms physical_dyonic_worldsheet_limit
end AdS5CFT4.Moduli.D3BIon.Transverse
