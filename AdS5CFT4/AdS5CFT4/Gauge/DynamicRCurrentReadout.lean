import AdS5CFT4.Gauge.DynamicRCurrentPhysical
/-! Actual unit-boundary-source representative of the mixed pole.
The same original regular bulk field has nonzero UV potential;
normalization is a true quotient and the finite-part current
limit equals the actual 4d boundary source term. -/
noncomputable section
namespace AdS5CFT4.Gauge.DynamicRCurrent
open Complex Filter Set
open AdS5CFT4.Gauge.RNVector.Hot
open AdS5CFT4.Moduli Charge
open scoped Topology

theorem unit_source_limit {L H G:ℝ}(hl:0<L){l:ℂ}(hs:source neutral l≠0)
    (U:Tendsto (fun r=>subtractedJ neutral L H G 0 l r/(potential neutral H l r/(L:ℂ)))
      atTop (𝓝 (response neutral L H G l))):
    Tendsto (fun r=>potential neutral H l r/source neutral l) atTop (𝓝 1) ∧
    Tendsto (fun r=>((L:ℂ)*subtractedJ neutral L H G 0 l r)/source neutral l)
      atTop (𝓝 (response neutral L H G l)):=by
  have P:=potential_UV neutral H l
  have P1:Tendsto (fun r=>potential neutral H l r/source neutral l) atTop (𝓝 1):=by
    simpa [div_self hs] using P.div_const (source neutral l)
  refine ⟨P1,?_⟩
  have J:=U.mul P1
  simp only [mul_one] at J
  apply J.congr'
  filter_upwards [P.eventually_ne hs] with r hr
  field_simp [hr,hs,ofReal_ne_zero.mpr hl.ne'] <;>ring

theorem physical_field_rows {L H G:ℝ}(hl:0<L)(hH:0<H){l:ℂ}(hg:good neutral l){r:ℝ}(hr:H<r):
    HasDerivAt (electricCurrent neutral L H G 0 l)
      (((L/(16*Real.pi*G):ℝ):ℂ)*freq L H l*((r/L:ℝ):ℂ)*deriv (potential neutral H l) r) r:=by
  have ht:=neutral_temperature hl hH
  have g:good (geometry L H 0 hl hH ht) l:=by rwa [neutral_geometry hl hH ht]
  have J:=(all_vector_rows (G:=G) hl hH ht hr g)
  dsimp only at J
  rw [neutral_geometry hl hH ht] at J
  exact J.1

theorem unit_mixed_current {L H G:ℝ}(hl:0<L)(hH:0<H){l:ℂ}(hl0:l≠0):
    response neutral L H G l=
      retardedSigma neutral L H G (freq L H l)*eAmplitude (freq L H l) 1:=by
  have H:freq L H l≠0:=by
    unfold freq;exact div_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hH.ne') hl0)
      (pow_ne_zero _ (ofReal_ne_zero.mpr hl.ne'))
  unfold retardedSigma eAmplitude
  rw [freq_inverse hl hH l]
  field_simp [H] <;>ring

#print axioms unit_source_limit
#print axioms physical_field_rows
#print axioms unit_mixed_current
end AdS5CFT4.Gauge.DynamicRCurrent
