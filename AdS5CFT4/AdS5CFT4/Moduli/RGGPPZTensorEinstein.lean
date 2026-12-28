import AdS5CFT4.Moduli.RGGPPZTensorInnerProduct
import AdS5CFT4.Moduli.RGShearEinstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! Real timelike rest-frame tensor waves. They solve the actual
linearized traceless spatial Einstein difference, not an assumed
independent massless scalar field. Each n yields one genuine
source-free normalizable radial polarization. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.GPPZ.Tensor
open Real Filter Shear
open scoped Topology
def F(n:ℕ)(L u v:ℝ):ℝ:=radial n L u*cos (ω n L*v)
def FU(n:ℕ)(L u v:ℝ):ℝ:=radial1 n L u*cos (ω n L*v)
def FT(n:ℕ)(L u v:ℝ):ℝ:= -ω n L*radial n L u*sin (ω n L*v)
theorem first {L u:ℝ}(lp:0<L)(up:0<u)(v:ℝ)(n:ℕ):
    ShearJets (warp L) (D L) (F n L) (FU n L) (FT n L) u v:=by
  constructor
  · exact warp_jet lp up
  · exact (radial_jet n L u).mul_const _
  · apply ((((hasDerivAt_id v).const_mul (ω n L)).cos).const_mul (radial n L u)).congr_deriv
    unfold FT;simp only [id_eq];ring
theorem FUU(n:ℕ)(L u v:ℝ):
    HasDerivAt (fun x=>FU n L x v) (radial2 n L u*cos (ω n L*v)) u:=
  (radial1_jet n L u).mul_const _
theorem FTT(n:ℕ)(L u v:ℝ):
    HasDerivAt (FT n L u) (-(ω n L)^2*radial n L u*cos (ω n L*v)) v:=by
  apply ((((hasDerivAt_id v).const_mul (ω n L)).sin).const_mul (-ω n L*radial n L u)).congr_deriv
  simp only [id_eq];ring
theorem true_TT_mode {L u:ℝ}(lp:0<L)(up:0<u)(v:ℝ)(n:ℕ):
    deriv (realDifference (warp L) (F n L) u v) 0=0:=by
  have U:∀ᶠ x in 𝓝 u,ShearJets (warp L) (D L) (F n L) (FU n L) (FT n L) x v:=
    (eventually_gt_nhds up).mono (fun x hx=>first lp hx v n)
  have T:∀ᶠ y in 𝓝 v,ShearJets (warp L) (D L) (F n L) (FU n L) (FT n L) u y:=
    Eventually.of_forall (fun y=>first lp up y n)
  apply (TT_equation (first lp up v n) U T (D_jet lp up) (FUU n L u v) (FTT n L u v)).mpr
  unfold FU
  linear_combination cos (ω n L*v)*actual_radial_equation lp up n
theorem physical_mass(n:ℕ){L:ℝ}(lp:0<L):ω n L^2*L^2=4*((n:ℝ)+2)^2:=by
  unfold ω;field_simp [lp.ne'] <;>ring
#print axioms true_TT_mode
#print axioms physical_mass
end AdS5CFT4.Moduli.RGWall.GPPZ.Tensor
