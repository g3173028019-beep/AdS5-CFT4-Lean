import AdS5CFT4.Localization.BlackStringInvariant
import AdS5CFT4.Localization.VirasoroContact
import AdS5CFT4.Moduli.D3ThermalMatch
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! # The first string correction to the thermal D3 free-energy density
The input is the IIB action in its Weyl-only scheme on this background:
γ W with γ=(2ζ₃)α′³/16, constant dilaton and the separately specified
five-form sector. The Γ-ratio/contact supplied the stripped 2ζ₃.
No new corrected metric or all-order interpolation is assumed. -/
open Matrix MeasureTheory Set Real Filter
open scoped BigOperators Topology
noncomputable section
namespace AdS5CFT4.Localization.BlackStringThermal
open BlackStringCartan BlackStringWeyl BlackStringInvariant AdS5CFT4.Moduli AdS5CFT4.Moduli.Black IIBR4Constant

def diagG (L H r : ℝ) : I→ℝ
  | none => (lapse L H r)⁻¹
  | some i => if i=0 then lapse L H r else r^2/L^2
def volumeDensity (L H r : ℝ) := sqrt (Matrix.diagonal (diagG L H r)).det
theorem volume_form {L H r : ℝ} (hL : 0<L) (hH : 0≤H) (hr : H<r) :
    volumeDensity L H r=(r/L)^3 := by
  have hf := (lapse_pos hL hH hr).ne'
  have rr := lt_of_le_of_lt hH hr
  have D : (Matrix.diagonal (diagG L H r)).det=((r/L)^3)^2 := by
    rw [Matrix.det_diagonal,Fintype.prod_option]
    norm_num [diagG,Fin.prod_univ_succ];field_simp [hf,hL.ne'] <;>ring
  rw [volumeDensity,D,sqrt_sq (by positivity)]

theorem exterior_int {L H : ℝ} (hL : 0<L) (hH : 0<H) :
    (∫r in Ioi H, volumeDensity L H r * W L H r)=15*H^4/L^11 := by
  have T := integral_Ioi_rpow_of_lt (a:=(-13:ℝ)) (by norm_num) hH
  norm_num at T
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr ↦show volumeDensity L H r*W L H r=
      (180*H^16/L^11)*(r^13)⁻¹ by
    rw [volume_form hL hH.le hr,actual hL hH.le hr]
    field_simp [hL.ne',(hH.trans hr).ne'] <;>ring),integral_const_mul,T]
  field_simp [hL.ne',hH.ne'] <;>ring

def gamma (α : ℝ) := (2*zeta 3)*α^3/16
def deltaF (α L H G : ℝ) := -(gamma α)/(16*π*G)*
  ∫r in Ioi H,volumeDensity L H r*W L H r
/-- Zero-temperature vacuum normalization, integrating S=−∂F/∂T. -/
def classical (L G T : ℝ) := -(∫ t in (0:ℝ)..T,horizonEntropy L (π*L^2*t) G)
theorem classical_exact {L G T : ℝ} (hL : 0<L) (hT : 0<T) :
    classical L G T= -π^3*L^3*T^4/(16*G) := by
  unfold classical
  have e := intervalIntegral.integral_congr_Ioo_of_le (μ:=volume) hT.le (f:=fun t ↦horizonEntropy L (π*L^2*t) G)
    (g:=fun t ↦(π^3*L^3/(4*G))*t^3) (fun t ht ↦by
      change horizonEntropy L (π*L^2*t) G=_
      rw [horizon_entropy_exact hL (show 0<π*L^2*t by have := ht.1;positivity)]
      field_simp [hL.ne'] <;>ring)
  rw [e,intervalIntegral.integral_const_mul,integral_pow];norm_num;ring

/-- The ratio before the α′/λ and color dictionaries. -/
theorem measured_ratio {α L H G : ℝ} (hL : 0<L) (hH : 0<H) :
    deltaF α L H G=classical L G (hawkingT L H)*(15*gamma α/L^6) := by
  have T : 0<hawkingT L H := by unfold hawkingT;positivity
  rw [deltaF,exterior_int hL hH,classical_exact hL T,hawkingT]
  field_simp [hL.ne',pi_pos.ne'] <;>ring

/-- Stationarity at fixed boundary data: no first-order shift from the
displaced saddle of the two-derivative action. It does not construct a
string-corrected black-brane solution. -/
theorem stationary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₀ S₁ : E→ℝ} {g : ℝ→E} {v : E} (hg : HasDerivAt g v 0)
    (base : HasFDerivAt S₀ (0 : E →L[ℝ] ℝ) (g 0)) (pert : DifferentiableAt ℝ S₁ (g 0)) :
    HasDerivAt (fun e : ℝ ↦ S₀ (g e)+e*S₁ (g e)) (S₁ (g 0)) 0 := by
  have a := base.comp_hasDerivAt 0 hg
  have b := (pert.comp 0 hg.differentiableAt).hasDerivAt
  simpa [Function.comp_def,Pi.add_def,Pi.mul_def,id_eq] using! a.add ((hasDerivAt_id (0:ℝ)).mul b)

#print axioms exterior_int
#print axioms measured_ratio
#print axioms stationary
end AdS5CFT4.Localization.BlackStringThermal
