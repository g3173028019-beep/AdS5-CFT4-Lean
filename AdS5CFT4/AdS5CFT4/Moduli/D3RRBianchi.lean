import AdS5CFT4.Moduli.D3RRHodge
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Exterior derivative of the actual five-volume forms. Components
vary in a curved chart: their densities are *not* pretended constant.
Each metric volume is a top form on its own factor, and the actual
exterior derivative commutes with its pullback to the 10d product. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB.RR
open Matrix Set
open scoped Topology
set_option maxRecDepth 3000
abbrev FChart:=Fin 5→ℝ
abbrev PChart:=FChart×FChart
def volCoord : FChart [⋀^Fin 5]→L[ℝ] ℝ :=
  { (Matrix.detRowAlternating : FChart [⋀^Fin 5]→ₗ[ℝ] ℝ) with
    cont:=by change Continuous (fun v:Matrix (Fin 5) (Fin 5) ℝ↦v.det); fun_prop }
def sector (p:PChart→L[ℝ] FChart) (d:FChart→ℝ) (x:PChart) :
    PChart [⋀^Fin 5]→L[ℝ] ℝ := d (p x) • volCoord.compContinuousLinearMap p

theorem no_sixform (w:FChart [⋀^Fin 6]→L[ℝ] ℝ) : w=0 := by
  ext v
  exact w.toAlternatingMap.map_linearDependent v (fun h↦by have c:=h.fintype_card_le_finrank; simp at c)

theorem sector_closed (p:PChart→L[ℝ] FChart) (d:FChart→ℝ) {x:PChart}
    (h:DifferentiableAt ℝ d (p x)) : extDeriv (sector p d) x=0 := by
  let frm:=fun y:FChart↦d y • volCoord
  have hfrm:DifferentiableAt ℝ frm (p x) := h.smul_const volCoord
  have eqn : sector p d=fun x↦(frm (p x)).compContinuousLinearMap (fderiv ℝ p x) := by
    funext u; ext v; simp [sector,frm]
  rw [eqn,extDeriv_pullback (r:=2) hfrm p.contDiff.contDiffAt (by norm_num),no_sixform (extDeriv frm (p x))]
  ext v; simp

def bulkProj : PChart→L[ℝ] FChart := ContinuousLinearMap.fst ℝ FChart FChart
def angularProj : PChart→L[ℝ] FChart := ContinuousLinearMap.snd ℝ FChart FChart
def localF5 (f:ℝ) (a b:FChart→ℝ) (x:PChart) :=
  f • (sector angularProj b x+(-1:ℝ) • sector bulkProj a x)

theorem RR_bianchi (f:ℝ) {a b:FChart→ℝ} {x:PChart}
    (ha:DifferentiableAt ℝ a x.1) (hb:DifferentiableAt ℝ b x.2) :
    extDeriv (localF5 f a b) x=0 := by
  have da : DifferentiableAt ℝ (sector bulkProj a) x :=
    (ha.comp x bulkProj.differentiableAt).smul_const _
  have db : DifferentiableAt ℝ (sector angularProj b) x :=
    (hb.comp x angularProj.differentiableAt).smul_const _
  change extDeriv (f • (sector angularProj b + (-1:ℝ) • sector bulkProj a)) x=0
  rw [extDeriv_smul,extDeriv_add db (da.const_smul _),extDeriv_smul,sector_closed bulkProj a ha,sector_closed angularProj b hb]
  simp

/-- Actual volume densities of the Poincaré AdS and round stereographic
charts (constant L), with the r=0 or coordinate-horizon limits excluded. -/
def adsDensity (L:ℝ) (x:FChart) := (L/x 4)^5
def stereographicDensity (L:ℝ) (y:FChart) := (2*L/(1+∑i,y i^2))^5
theorem chart_F5_closed (L f:ℝ) {x:PChart} (hz:0<x.1 4) :
    extDeriv (localF5 f (adsDensity L) (stereographicDensity L)) x=0 := by
  apply RR_bianchi
  · unfold adsDensity; fun_prop (disch:=exact hz.ne')
  · unfold stereographicDensity; fun_prop (disch:=positivity)

#print axioms RR_bianchi
#print axioms chart_F5_closed
end AdS5CFT4.Moduli.IIB.RR
