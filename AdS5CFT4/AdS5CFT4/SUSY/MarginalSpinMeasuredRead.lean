import AdS5CFT4.SUSY.MarginalSpinMeasured
import AdS5CFT4.SUSY.MarginalSpinScalarMatch
/-! Absolutely summable true radial spectral series and
independent literal spin-zero source cross-check. The spin
tensor normalization at spin zero matches the genuine Gram and
marginal source exactly, including the S³ area on both legs. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real MarginalDescendant

theorem actual_measured_spin0_match(d:Packet)(spin0:d.spin=0)(C:ℂ)(n:ℕ):
 measuredLevel d (Complex.normSq C) n=
 Complex.normSq (rawDescIntegrated d.external d.dim n C):=by
 unfold measuredLevel
 rw [actual_scalar_tower_match d spin0 n,
    actual_desc_weight d.external d.dim (lt_trans (by norm_num) (dim_gap d)) n C]

theorem actual_measured_family_hasSum(d:Packet){r:ℝ}(hr:0<r)(hr1:r<1)(C2:ℝ):
 HasSum (fun n:ℕ=>measuredLevel d C2 n*r^(spinGap d n)) (physicalAngularFamily d r C2):=by
 obtain ⟨S,I⟩:=actual_scalar_series_read d hr hr1
 have H:Summable (fun n:ℕ=>measuredLevel d C2 n*r^(spinGap d n)):=by
   apply (S.mul_left (4*π^4*C2*r^(d.dim-d.external))).congr
   intro n
   unfold scalarRad measuredLevel spinGap
   rw [←Real.rpow_natCast r (2*n+d.spin)]
   calc _=4*π^4*C2*scalarCoeff d n*(r^(d.dim-d.external)*r^((2*n+d.spin:ℕ):ℝ)):=by ring
        _=_:=by rw [←Real.rpow_add hr,show d.dim-d.external+((2*n+d.spin:ℕ):ℝ)=d.dim+d.spin+2*n-d.external by push_cast;ring] <;>ring
 rw [actual_measured_family_series d hr hr1 C2]
 exact H.hasSum
#print axioms actual_measured_spin0_match
#print axioms actual_measured_family_hasSum
end AdS5CFT4.SUSY.MarginalSpin
