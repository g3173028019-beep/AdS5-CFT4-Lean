import AdS5CFT4.Gauge.VectorShearPotentials
import AdS5CFT4.Gauge.VectorShearKillingForm

/-! # All three helicity-one Einstein/Komar equations at the constructed rate

The EF potentials reconstructed at zero boundary source satisfy the radial
Gauss equation, the longitudinal momentum equation and the constraint on
the original radial coordinate r, using the actual (r/L)^5 and (r/L)^3
Komar currents of the five-dimensional black-brane metric. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorShear
open AdS5CFT4.Moduli.Black
open ShearVolterra (Seg clip)
open Set Filter
open scoped Topology

def B (L r : ℝ) := (r/L)^3
def Z (L r : ℝ) := (r/L)^5
def Av (L H : ℝ) (W : S) (r : ℝ) := timePot L H W (H/r)
def Ax (L H k : ℝ) (W : S) (r : ℝ) := spacePot L H k W (H/r)
def Efield (L H k s : ℝ) (W : S) (r : ℝ) := s*Ax L H k W r+k*Av L H W r
def rho (L H : ℝ) (W : S) (r : ℝ) := Z L r*deriv (Av L H W) r
def flow (L H k s : ℝ) (W : S) (r : ℝ) := B L r*(lapse L H r*deriv (Ax L H k W) r+Efield L H k s W r)

private theorem xD (H : ℝ) {r : ℝ} (hr : 0<r) : HasDerivAt (fun t : ℝ=>H/t) (-H/r^2) r := by
  apply ((hasDerivAt_const r H).fun_div (hasDerivAt_id r) hr.ne').congr_deriv; simp
private theorem AvD (L H : ℝ) (W : S) {r : ℝ} (hr : 0<r) :
    HasDerivAt (Av L H W) ((-(L^5/H^4))*((H/r)^3*extn (Q W) (H/r))*(-H/r^2)) r :=
  ((primitiveD (Q W) (H/r)).const_mul (-(L^5/H^4))).comp r (xD H hr)
private theorem AxD (L H k : ℝ) (W : S) {r : ℝ} (hr : 0<r) :
    HasDerivAt (Ax L H k W) ((-((L/H)^3/k))*((H/r)^3*extn W (H/r))*(-H/r^2)) r :=
  ((primitiveD W (H/r)).const_mul (-((L/H)^3/k))).comp r (xD H hr)

theorem rho_charge {L H r : ℝ} (hL : 0<L) (hH : 0<H) (hr : H≤r) (W : S) :
    rho L H W r=charge W (H/r) := by
  have rp := hH.trans_le hr
  let x : Seg := ⟨H/r,(div_pos hH rp).le,(div_le_one rp).mpr hr⟩
  have e : extn (Q W) (H/r)=charge W (H/r) := (extn_at (Q W) x).trans (Q_integral W x)
  rw [rho,(AvD L H W rp).deriv,e]; unfold Z; field_simp [hL.ne',hH.ne',rp.ne']

private theorem current_constraint {L H k r : ℝ} (hL : 0<L) (hH : 0<H) (hr : H≤r)
    (hk : k≠0) (small : |momentum2 L H k|<1/64) :
    let W := branch _ small
    k*flow L H k (decay L H k small) W r=decay L H k small*charge W (H/r) := by
  let W := branch _ small
  have rp := hH.trans_le hr
  let x : Seg := ⟨H/r,(div_pos hH rp).le,(div_le_one rp).mpr hr⟩
  have ed := electric_identification hL hH hk small (H/r)
  have co := (exact_compact_mode small x).1
  dsimp only at ed co ⊢
  change k*Efield L H k (decay L H k small) W r=(L/H^2)*src W (momentum2 L H k) (H/r) at ed
  rw [(charge_deriv _ _).deriv] at co
  have ex : Efield L H k (decay L H k small) W r=(L/H^2)*src W (momentum2 L H k) (H/r)/k := by
    apply (eq_div_iff hk).2; linarith only [ed]
  change k*flow L H k (decay L H k small) W r=_
  rw [flow,ex,show src W (momentum2 L H k) (H/r)=(H/r)^3*(rate _ small*charge W (H/r)-(1-(H/r)^4)*extn W (H/r)) from co,
    (AxD L H k W rp).deriv]
  unfold B decay lapse; field_simp [hL.ne',hH.ne',rp.ne',hk] <;> ring

theorem physical_vector_equations {L H k r : ℝ} (hL : 0<L) (hH : 0<H) (hr : H<r) (hk : k≠0)
    (small : |momentum2 L H k|<1/64) :
    let W := branch _ small; let s := decay L H k small
    HasDerivAt (rho L H W) (-k*B L r*deriv (Ax L H k W) r) r ∧
    HasDerivAt (flow L H k s W) (-s*B L r*deriv (Ax L H k W) r) r ∧
    k*flow L H k s W r=s*rho L H W r := by
  let W := branch _ small
  let s := decay L H k small
  have rp := hH.trans hr
  have q : HasDerivAt (rho L H W) (-k*B L r*deriv (Ax L H k W) r) r := by
    have e : rho L H W =ᶠ[𝓝 r] (fun t=>charge W (H/t)) := by
      filter_upwards [Ioi_mem_nhds hr] with t ht; exact rho_charge hL hH ht.le W
    apply (((charge_deriv W (H/r)).comp r (xD H rp)).congr_of_eventuallyEq e).congr_deriv
    rw [(AxD L H k W rp).deriv]; unfold B; field_simp [hL.ne',hH.ne',rp.ne',hk] <;> ring
  have c (t : ℝ) (ht : H≤t) : k*flow L H k s W t=s*rho L H W t := by
    rw [rho_charge hL hH ht]; exact current_constraint hL hH ht hk small
  have e : flow L H k s W=ᶠ[𝓝 r] (fun t=>s*rho L H W t/k) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    apply (eq_div_iff hk).2; linarith only [c t ht.le]
  refine ⟨q,(((q.const_mul s).div_const k).congr_of_eventuallyEq e).congr_deriv ?_,c r hr.le⟩
  field_simp [hk]; ring

/-- The radial boundary obstruction is nontrivial: both metric sources
are zero while the response (the r⁻⁴ term) is nonzero. -/
theorem UV_metric_mode {L H k : ℝ} (hL : 0<L) (hH : 0<H) (small : |momentum2 L H k|<1/64) :
    let W := branch _ small
    timePot L H W 0=0 ∧ spacePot L H k W 0=0 ∧
    ∃c : ℝ,c<0 ∧ Tendsto (fun x=>timePot L H W x/x^4) (𝓝[>] 0) (𝓝 c) := by
  let W := branch _ small
  have e := mode_endpoints small
  have q : 3/4≤Q W zero := by change 3/4≤Q W zero; rw [Q_integral]; exact e.2.2.2
  refine ⟨(genuine_sources_zero L H k W).1,(genuine_sources_zero L H k W).2,-(L^5/H^4)*(Q W zero/4),?_,normalizable_UV L H W⟩
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by linarith)

#print axioms physical_vector_equations
#print axioms UV_metric_mode
end AdS5CFT4.Gauge.VectorShear
