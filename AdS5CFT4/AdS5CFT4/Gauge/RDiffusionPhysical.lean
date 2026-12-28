import AdS5CFT4.Gauge.RDiffusionBranch
import AdS5CFT4.Gauge.RMaxwell

/-! # The actual diffusion mode in Maxwell potentials and original fluxes
Reconstruct the source-free EF potentials by integrating their radial
electric fields from the UV. A_z is not replaced by the shear-gravity
connection: Maxwell's metric contractions use different radial weights.
The full bulk Maxwell equation and nonzero boundary charge are exposed. -/
noncomputable section
namespace AdS5CFT4.Gauge.RDiff
open Complex Filter Set MeasureTheory AdS5CFT4.Moduli.Black
open BulkSound (S extn ext_val ext_cont primitive primitive_exact)
open ShearVolterra (Seg)
open scoped Topology
def charge (l p:ℂ) (x:ℝ):=1-∫t in x..1,extn (W l p) t
def momentTo (X:S) (x:ℝ):=∫t in (0:ℝ)..x,(t:ℂ)*extn X t
def source (l p:ℂ) (x:ℝ):= -momentTo (flux l p) x
theorem q_at (l p:ℂ) (x:Seg) : charge l p x=Q l p x := by
  change 1-_=1+primitive _ x;rw [primitive_exact];ring
theorem mD (X:S) (x:ℝ):HasDerivAt (momentTo X) ((x:ℂ)*extn X x) x:=by
  have C:=continuous_ofReal.mul (ext_cont X)
  exact intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=x) (C.intervalIntegrable _ _) (C.stronglyMeasurableAtFilter ..) C.continuousAt
theorem qD (l p:ℂ) (x:ℝ):HasDerivAt (charge l p) (extn (W l p) x) x:=by
  have C:=ext_cont (W l p)
  have l:=intervalIntegral.integral_hasDerivAt_left (a:=x) (b:=1) (C.intervalIntegrable _ _) (C.stronglyMeasurableAtFilter ..) C.continuousAt
  apply ((hasDerivAt_const x (1:ℂ)).sub l).congr_deriv;ring

theorem compact_mode {l p:ℂ} (h:regular l p) (e:ev l p=0) (x:Seg):
    source l p x=((x:ℝ):ℂ)*(l*charge l p x-(1-((x:ℝ):ℂ)^4)*extn (W l p) x) ∧
    HasDerivAt (source l p) (-((x:ℝ):ℂ)*(l*extn (W l p) x+p*charge l p x)) (x:ℝ) := by
  constructor
  · rw [q_at,ext_val,radial h,e,mul_zero,zero_sub];rfl
  · apply (mD (flux l p) x).neg.congr_deriv;rw [q_at,ext_val,ext_val];change -(_*(l*_+p*_))=_;ring

def pDim (L H:ℝ) (k:ℂ):=k^2*(L:ℂ)^4/(H:ℂ)^2
def sDim (L H:ℝ) (l:ℂ):=(H:ℂ)*l/(L:ℂ)^2
def av (L H g2:ℝ) (l p:ℂ) (r:ℝ):= -(g2:ℂ)*(L:ℂ)^3/(H:ℂ)^2*momentTo (Q l p) (H/r)
def az (L H g2:ℝ) (k l p:ℂ) (r:ℝ):= -(g2:ℂ)*L/(I*k*(H:ℂ))*momentTo (W l p) (H/r)
def electric (L H g2:ℝ) (k l p:ℂ) (r:ℝ):=sDim L H l*az L H g2 k l p r-I*k*av L H g2 l p r
private theorem potlim (H:ℝ) (c:ℂ) (X:S) :
    Tendsto (fun r:ℝ=>c*momentTo X (H/r)) atTop (𝓝 0):=by
  have t:Tendsto (fun r:ℝ=>H/r) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have a:Tendsto (fun r:ℝ=>momentTo X (H/r)) atTop (𝓝 (momentTo X 0)):=(mD X 0).continuousAt.tendsto.comp t
  have b:= (tendsto_const_nhds (x:=c)).mul a
  rw [show momentTo X 0=0 by simp [momentTo],mul_zero] at b
  exact b
theorem pot_UV {L H g2:ℝ} (k l p:ℂ):Tendsto (av L H g2 l p) atTop (𝓝 0) ∧ Tendsto (az L H g2 k l p) atTop (𝓝 0):=
  ⟨potlim H _ _,potlim H _ _⟩
theorem m_linear (l p:ℂ) (x:ℝ):momentTo (flux l p) x=l*momentTo (W l p) x+p*momentTo (Q l p) x:=by
  have C (c:ℂ) (X:S):Continuous (fun t:ℝ=>c*((t:ℂ)*extn X t)):=continuous_const.mul (continuous_ofReal.mul (ext_cont X))
  unfold momentTo
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add ((C _ _).intervalIntegrable _ _) ((C _ _).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr;intro t _;change (t:ℂ)*(l*extn (W l p) t+p*extn (Q l p) t)=_;ring
theorem electric_src {L H:ℝ} (hL:0<L) (hH:0<H) (g2:ℝ) {k:ℂ} (nk:k≠0) (l:ℂ) (r:ℝ):
    I*k*L*electric L H g2 k l (pDim L H k) r=g2*source l (pDim L H k) (H/r) := by
  unfold electric av az sDim source;rw [m_linear]
  unfold pDim; field_simp [I_ne_zero,nk,ofReal_ne_zero.mpr hL.ne',ofReal_ne_zero.mpr hH.ne'];ring_nf;simp [I_sq];ring
#print axioms compact_mode
#print axioms electric_src
end AdS5CFT4.Gauge.RDiff
