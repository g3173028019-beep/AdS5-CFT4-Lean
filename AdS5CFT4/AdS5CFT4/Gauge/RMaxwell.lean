import AdS5CFT4.Gauge.HotShearAction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # Neutral D3 brane: genuine R-current radial momentum from Maxwell theory
The Maxwell normalization is −(4g₅²)⁻¹∫√−g F². The boundary current is
−√−g Fʳᵘ/g₅². The metric and its determinant are shared with the independently
solved D3 black brane. Charge and longitudinal flux are recomputed here:
Maxwell carries radial weights r³ and r, not the Einstein shear weights r⁵,r³.
Charge is normalized by the supplied U(1) generator, not a probe D7 flavour. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrent
open Complex AdS5CFT4.Moduli.Black Ix

def two (a b e:ℂ) : Ix→Ix→ℂ
  | .r,.v=>a | .v,.r=> -a | .r,.x i=>if i=0 then b else 0
  | .x i,.r=>if i=0 then -b else 0 | .v,.x i=>if i=0 then e else 0
  | .x i,.v=>if i=0 then -e else 0 | _,_=>0
def sigma5 (v:Ix→ℂ):=v .v+v .r+∑i:Fin 3,v (.x i)

def braneJet (L u F:ℝ):HotShear.Jet:=⟨u,L,F,0,0,0,0,0,0⟩
def density (L g2 u F:ℝ) (a b e:ℂ) (i j:Ix) :=
  ((Real.sqrt (-((HotShear.metricBlock (braneJet L u F)).det))/g2:ℝ):ℂ)*
    sigma5 (fun k=>sigma5 fun l=>(inverse L u F i k:ℂ)*(inverse L u F j l:ℂ)*two a b e k l)

theorem maxwell_rows {L u:ℝ} (hL:0<L) (hu:0<u) (g2 F:ℝ) (a b e:ℂ) :
    -density L g2 u F a b e r v=((u/L)^3/g2:ℝ)*a ∧
    -density L g2 u F a b e r (x 0)= -((u/L/g2:ℝ):ℂ)*(e+F*b) ∧
    density L g2 u F a b e v (x 0)=((u/L/g2:ℝ):ℂ)*b := by
  have V:=HotShear.volume_det (braneJet L u F) hL hu
  change Real.sqrt (-((HotShear.metricBlock (braneJet L u F)).det))=(u/L)^3 at V
  have l:(L:ℂ)≠0:=ofReal_ne_zero.mpr hL.ne';have n:(u:ℂ)≠0:=ofReal_ne_zero.mpr hu.ne'
  refine ⟨?_,?_,?_⟩ <;> simp [density,V,sigma5,inverse,two] <;> push_cast <;> field_simp [l,n] <;> ring

def potential (μ H r:ℝ):=μ*(1-(H/r)^2)
def chi (L H g2:ℝ):=2*H^2/(g2*L^3)
def sigmaDC (L H g2:ℝ):=H/(g2*L)
def diffusion (L H:ℝ):=L^2/(2*H)

private theorem xd (H:ℝ) {r:ℝ} (pr:0<r):HasDerivAt (fun s:ℝ=>H/s) (-H/r^2) r:=by
  apply ((hasDerivAt_const r H).fun_div (hasDerivAt_id' r) pr.ne').congr_deriv;ring
theorem potential_d (μ H:ℝ) {r:ℝ} (pr:0<r) : HasDerivAt (potential μ H) (2*μ*H^2/r^3) r:=by
  apply (((hasDerivAt_const r (1:ℝ)).sub ((xd H pr).pow 2)).const_mul μ).congr_deriv
  change μ*(0-2*(H/r)^(2-1)*(-H/r^2))=2*μ*H^2/r^3
  norm_num1;field_simp [pr.ne'] <;> ring

open Filter
open scoped Topology
/-- Exact regular Dirichlet solution, not a thermodynamic input for χ. -/
theorem static_charge {L H:ℝ} (hL:0<L) (hH:0<H) (μ g2:ℝ) :
    potential μ H H=0 ∧ Tendsto (potential μ H) atTop (𝓝 μ) ∧
    ∀r:ℝ,H≤r→ -density L g2 r (lapse L H r) ((deriv (potential μ H) r:ℝ):ℂ) 0 0 .r .v = ((chi L H g2*μ:ℝ):ℂ) := by
  have t:Tendsto (fun r:ℝ=>H/r) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  refine ⟨by simp [potential,hH.ne'],?_,?_⟩
  · unfold potential
    simpa using (tendsto_const_nhds (x:=μ)).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub (t.pow 2))
  · intro r hr;have pr:=hH.trans_le hr
    rw [(maxwell_rows hL pr ..).1,(potential_d μ H pr).deriv]
    unfold chi;push_cast;field_simp [ofReal_ne_zero.mpr hL.ne',ofReal_ne_zero.mpr pr.ne'] <;> ring

/-- The unique radial-independent density in χ is measured upon varying μ. -/
theorem susceptibility (L H g2 μ:ℝ) :
    HasDerivAt (fun s:ℝ=>chi L H g2*s) (chi L H g2) μ:=by simpa using (hasDerivAt_id' μ).const_mul (chi L H g2)

#print axioms maxwell_rows
#print axioms static_charge
end AdS5CFT4.Gauge.RCurrent
