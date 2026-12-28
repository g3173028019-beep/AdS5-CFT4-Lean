import AdS5CFT4.Localization.LargeChargeRadialEntire
import AdS5CFT4.Localization.LargeChargeSU2Wilson
/-! Actual SU(2) maximal-trace heavy-source circular fundamental
Wilson readout in the N=4 S⁴ Gaussian. The radial normalized moment
limit and actual Hermitian trace exponential meet at I₀(2c).
The supersymmetric mixed heavy-primary/loop identification itself is
physical input; only its exact matrix observable is claimed here.
-/
noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.LargeChargeRadial
open JanusGaugeFrame Annular
def heavyCircle(c:ℝ)(j:ℕ):ℝ:=
  ∫u:SU 2,stateDensity j u*actualCircle (sqrt 2*c/sqrt (j:ℝ)) u
lemma actual_scale(c:ℝ){j:ℕ}(J:0<j)(u:SU 2):
    actualCircle (sqrt 2*c/sqrt (j:ℝ)) u=actualTest c j u:=by
  rw [actual_circle_radial,actualTest]
  congr 1
  rw [Real.sqrt_mul (by positivity),Real.sqrt_inv,Real.sqrt_sq (norm_nonneg _)]
  have E:Real.sqrt (2:ℝ)≠0:=by positivity
  have F:Real.sqrt (j:ℝ)≠0:=by positivity
  field_simp [E,F]
lemma limit_term(c:ℝ)(p:ℕ):
    c^(2*p)*((2*p).choose p:ℝ)/((2*p).factorial:ℝ)=besselTerm c 0 p:=by
  have H:=Nat.choose_mul_factorial_mul_factorial (n:=2*p) (k:=p) (by omega)
  have J:(((2*p).choose p:ℝ)*(p.factorial:ℝ))*(p.factorial:ℝ)=((2*p).factorial:ℝ):=by
    exact_mod_cast (by simpa only [show 2*p-p=p by omega] using H :
      (2*p).choose p*p.factorial*p.factorial=(2*p).factorial)
  unfold besselTerm
  simp only [zero_add]
  field_simp
  rw [←J]
  ring
theorem physical_matrix_limit(c:ℝ):Tendsto (heavyCircle c) atTop (𝓝 (besselI c 0)):=by
  have H:=actual_entire_limit (N:=2) (by decide) c
  simp_rw [limit_term] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j J
  unfold heavyCircle
  simp_rw [actual_scale c J]
#print axioms physical_matrix_limit
end AdS5CFT4.Localization.LargeChargeRadial
