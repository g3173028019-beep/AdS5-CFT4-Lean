import AdS5CFT4.Gauge.VectorShearBoundary
import AdS5CFT4.Moduli.D3BlackThermal

/-! # Source-free helicity-one mode in the original black-brane radial coordinate

For a regular black-brane shear mode, Q denotes radial momentum density and
S the scaled longitudinal electric source; both satisfy the exact second-order
radial equation, in first-order form. The mode has zero ultraviolet source and
nonzero ultraviolet response, rather than just a formal hydrodynamic pole. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorShear
open Real Set Filter MeasureTheory
open ShearVolterra (Seg clip clipC)
open AdS5CFT4.Moduli.Black
open scoped Topology BigOperators Interval

def charge (W : S) (x : ℝ) := 1-∫ t in x..1,extn W t
def src (W : S) (p : ℝ) (x : ℝ) := -(∫ t in 0..x, t^3*extn (V p W) t)
private theorem cext (W : S) : Continuous (extn W) := W.continuous.comp clipC

theorem charge_deriv (W : S) (x : ℝ) : HasDerivAt (charge W) (extn W x) x := by
  have d := intervalIntegral.integral_hasDerivAt_left (a:=x) (b:=1) ((cext W).intervalIntegrable x 1)
    ((cext W).stronglyMeasurableAtFilter ..) (cext W).continuousAt
  apply ((hasDerivAt_const x (1:ℝ)).fun_sub d).congr_deriv; simp

theorem src_deriv (W : S) (p x : ℝ) : HasDerivAt (src W p) (-(x^3*extn (V p W) x)) x := by
  have c : Continuous (fun t : ℝ=>t^3*extn (V p W) t) := (continuous_id.pow 3).mul (cext (V p W))
  exact (intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=x) (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter ..) c.continuousAt).neg

theorem exact_compact_mode {p : ℝ} (small : |p|<1/64) (x : Seg) :
    let W := branch p small
    src W p (x:ℝ)=(x:ℝ)^3*(rate p small*charge W x-(1-(x:ℝ)^4)*deriv (charge W) x) ∧
    deriv (src W p) x = -(x:ℝ)^3*(rate p small*deriv (charge W) x+p*charge W x) := by
  dsimp only
  have co := constitutive small x
  rw [(charge_deriv _ _).deriv,(src_deriv _ _ _).deriv,extn_at,extn_at]
  change _ ∧ -((x:ℝ)^3*(eig p (branch p small)*branch p small x+p*Q (branch p small) x))=_
  rw [show charge (branch p small) x=Q (branch p small) x from (Q_integral _ _).symm]
  constructor
  · rw [src,←left_frame]; linear_combination (x:ℝ)^3*co
  · unfold rate; ring

theorem mode_endpoints {p : ℝ} (small : |p|<1/64) :
    let W := branch p small
    charge W 1=1 ∧ src W p 0=0 ∧ src W p 1=rate p small ∧ 3/4≤charge W 0 := by
  dsimp only
  have c := (exact_compact_mode small one).1
  change src _ p (1:ℝ)=_^3*(_*charge _ 1-(1-(1:ℝ)^4)*_) at c
  have b := ((Q (branch p small)-1).norm_coe_le_norm zero).trans (Q_one_diff _)
  change |Q (branch p small) zero-1|≤_ at b
  rw [Q_integral] at b
  change |charge (branch p small) 0-1|≤_ at b
  have h := branch_good p small
  unfold good at h
  refine ⟨by simp [charge],by simp [src],by simpa [charge,one] using c,?_⟩
  linarith [(abs_le.mp b).1]

/-- λ=sL²/H, p=(kL²/H)², so λ=−p/4+O(p²) reads s=−D k²+O(k⁴). -/
def momentum2 (L H k : ℝ) := (k*L^2/H)^2
def decay (L H k : ℝ) (small : |momentum2 L H k|<1/64) := H/L^2*rate _ small
def diffusion (L H : ℝ) := L^2/(4*H)
theorem physical_dispersion {L H k : ℝ} (hL : 0<L) (hH : 0<H)
    (small : |momentum2 L H k|<1/64) :
    |decay L H k small+diffusion L H*k^2|≤(18*L^6/H^3)*k^4 ∧
    diffusion L H=1/(4*hawkingT L H*Real.pi) := by
  have e := rate_error small
  constructor
  · rw [show decay L H k small+diffusion L H*k^2=(H/L^2)*(rate _ small+momentum2 L H k/4) by
      unfold decay diffusion momentum2; field_simp <;> ring,abs_mul,abs_of_pos (by positivity : 0<H/L^2)]
    apply (mul_le_mul_of_nonneg_left e (by positivity : 0≤H/L^2)).trans_eq
    unfold momentum2; field_simp <;> ring
  · unfold diffusion hawkingT; field_simp

#print axioms exact_compact_mode
#print axioms mode_endpoints
#print axioms physical_dispersion
end AdS5CFT4.Gauge.VectorShear
