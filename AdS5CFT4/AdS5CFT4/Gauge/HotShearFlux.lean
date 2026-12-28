import AdS5CFT4.Moduli.D3BlackThermal
import Mathlib.Tactic

/-! # Conserved real-frequency shear absorption on the actual D3 black brane

Use e^(−iωv) in regular ingoing coordinates. Real and imaginary parts are
kept separate, so the signs of the cross terms and of the absorptive current
are checked directly. A retarded C¹ mode is an input here. Its radial
current conservation is proved from its differential equation, not imposed. -/
noncomputable section
namespace AdS5CFT4.Gauge.HotShear
open AdS5CFT4.Moduli.Black
open Set Filter
open scoped Topology

def area (L r : ℝ) := (r/L)^3
def area' (L r : ℝ) := 3*r^2/L^3
theorem areaD (L r : ℝ) : HasDerivAt (area L) (area' L r) r := by
  have h := (((hasDerivAt_id r).div_const L).pow 3)
  apply h.congr_deriv; simp [area',Pi.div_apply]; ring

/-- The original radial equation in divergence form has two real rows:
(B F f′)′ − iω (2B f′+B′ f) = 0. Real regularity at r=H encodes ingoing
EF selection; the outgoing singular branch is not silently allowed. -/
structure Ingoing (L H ω : ℝ) where
  u : ℝ→ℝ
  v : ℝ→ℝ
  du : ℝ→ℝ
  dv : ℝ→ℝ
  ur : ∀ r ≥ H, HasDerivAt u (du r) r
  vr : ∀ r ≥ H, HasDerivAt v (dv r) r
  eu : ∀ r ≥ H, HasDerivAt (fun x => area L x*lapse L H x*du x)
    (-ω*(2*area L r*dv r + area' L r*v r)) r
  ev : ∀ r ≥ H, HasDerivAt (fun x => area L x*lapse L H x*dv x)
    (ω*(2*area L r*du r + area' L r*u r)) r

def piRe {L H ω : ℝ} (a : Ingoing L H ω) (r : ℝ) :=
  area L r*lapse L H r*a.du r+ω*area L r*a.v r
def piIm {L H ω : ℝ} (a : Ingoing L H ω) (r : ℝ) :=
  area L r*lapse L H r*a.dv r-ω*area L r*a.u r

theorem piDeriv {L H ω r : ℝ} (a : Ingoing L H ω) (hr : H≤r) :
    HasDerivAt (piRe a) (-ω*area L r*a.dv r) r ∧
    HasDerivAt (piIm a) (ω*area L r*a.du r) r := by
  constructor
  · apply ((a.eu r hr).fun_add (((areaD L r).const_mul ω).fun_mul (a.vr r hr))).congr_deriv; ring
  · apply ((a.ev r hr).fun_sub (((areaD L r).const_mul ω).fun_mul (a.ur r hr))).congr_deriv; ring

/-- Im(f̄ Π), where Π=B(F f′−iωf). -/
def spectralCurrent {L H ω : ℝ} (a : Ingoing L H ω) (r : ℝ) :=
  a.u r*piIm a r-a.v r*piRe a r

theorem derivative_current {L H ω r : ℝ} (a : Ingoing L H ω) (hr : H≤r) :
    HasDerivAt (spectralCurrent a) 0 r := by
  obtain ⟨p,q⟩ := piDeriv a hr
  apply (((a.ur r hr).fun_mul q).fun_sub ((a.vr r hr).fun_mul p)).congr_deriv
  unfold piRe piIm; ring

/-- The identity is valid at every radial cutoff and at nonzero ω, before
taking the hydrodynamic limit. -/
theorem horizon_current {L H ω : ℝ} (hL : 0<L) (hH : 0<H) (a : Ingoing L H ω)
    {r : ℝ} (hr : H≤r) :
    spectralCurrent a r = -ω*area L H*(a.u H^2+a.v H^2) := by
  have eq : spectralCurrent a r=spectralCurrent a H := by
    have Q := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=H) (b:=r)
      (f:=spectralCurrent a) (f':=fun _ => (0:ℝ))
      (fun t ht => derivative_current a (by rw [uIcc_of_le hr] at ht; exact ht.1))
      intervalIntegrable_const
    simpa using (sub_eq_zero.mp (by simpa using Q.symm) : spectralCurrent a r=spectralCurrent a H)
  rw [eq,spectralCurrent,piRe,piIm,(horizon_data hL hH).1]
  ring

/-- Any real, local additive counterterm P(r,ω)f leaves Im(f̄Π) unchanged. -/
theorem local_counterterm {L H ω : ℝ} (a : Ingoing L H ω) (r P : ℝ) :
    a.u r*(piIm a r+P*a.v r)-a.v r*(piRe a r+P*a.u r)=spectralCurrent a r := by
  unfold spectralCurrent; ring

#print axioms horizon_current
end AdS5CFT4.Gauge.HotShear
