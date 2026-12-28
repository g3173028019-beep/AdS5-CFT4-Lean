import AdS5CFT4.Moduli.D3MagneticBianchi
import AdS5CFT4.Moduli.D3WarpEinstein

/-! Classical five-form Bianchi throughout the nonspherical D3
source-free patch. The electric field is d of the actual four-potential;
the angular/cartesian magnetic term is the pullback of −i_gradH vol₆. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi
open Matrix Set Real
open scoped Topology BigOperators
set_option maxRecDepth 5000
abbrev C4:=Fin 4→ℝ
abbrev X:=C4×C6
def world:X→L[ℝ] C4:=ContinuousLinearMap.fst ℝ C4 C6
def perp:X→L[ℝ] C6:=ContinuousLinearMap.snd ℝ C4 C6
abbrev vol4:=chartVolume 4
variable {K:ℕ} (h:ℝ) (P:Fin K→D3Transverse) (Q:Fin K→ℝ)
def Hc (y:C6):ℝ := multiWarp h P Q (WithLp.toLp 2 y)
theorem Hc_expr (y:C6) : Hc h P Q y=h+∑a,Q a/(∑j,(y j-P a j)^2)^2 := by
  unfold Hc multiWarp; congr 1; apply Finset.sum_congr rfl; intro a _
  rw [←show 2*2=4 by decide,pow_mul,←transverseSq_norm]; rfl
theorem Hc_smooth {y:C6} (reg:∀a,WithLp.toLp 2 y≠P a) : ContDiffAt ℝ 2 (Hc h P Q) y := by
  simp_rw [funext (Hc_expr h P Q)]
  apply contDiffAt_const.add
  apply ContDiffAt.sum; intro a _
  have nz:(∑j,(y j-P a j)^2)≠0 := (transverseSq_pos (sub_ne_zero.mpr (reg a))).ne'
  apply ContDiffAt.div contDiffAt_const
  · apply ContDiffAt.pow; apply ContDiffAt.sum; intro j _; fun_prop
  · exact pow_ne_zero 2 nz

def potential4 (x:X) := (-(Hc h P Q x.2)⁻¹) • vol4.compContinuousLinearMap world
def magTen (x:X):X [⋀^Fin 5]→L[ℝ] ℝ := (magForm (physGrad P Q) x.2).compContinuousLinearMap perp
def RRfive (x:X) := extDeriv (potential4 h P Q) x+magTen P Q x

theorem genuine_bianchi {x:X} (reg:∀a,WithLp.toLp 2 x.2≠P a) (pos:0<Hc h P Q x.2):
    extDeriv (RRfive h P Q) x=0 := by
  have pd:ContDiffAt ℝ 2 (potential4 h P Q) x := by
    exact (((Hc_smooth h P Q reg).comp x perp.contDiff.contDiffAt).inv pos.ne').neg.smul contDiffAt_const
  have ed:DifferentiableAt ℝ (extDeriv (potential4 h P Q)) x := by
    apply (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X ℝ).differentiableAt.comp
    exact (pd.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have md:DifferentiableAt ℝ (magForm (physGrad P Q)) x.2 :=
    (vol6.curryLeft.differentiableAt.comp x.2 (physGrad_diff P Q reg)).neg
  let pull:(C6 [⋀^Fin 5]→L[ℝ] ℝ)→L[ℝ] (X [⋀^Fin 5]→L[ℝ] ℝ) := ContinuousAlternatingMap.compContinuousLinearMapCLM perp
  have mten:DifferentiableAt ℝ (magTen P Q) x :=
    pull.differentiableAt.comp x (md.comp x perp.differentiableAt)
  have eq:magTen P Q=fun x↦(magForm (physGrad P Q) (perp x)).compContinuousLinearMap (fderiv ℝ perp x) := by
    funext x; rw [perp.fderiv]; rfl
  change extDeriv (extDeriv (potential4 h P Q)+magTen P Q) x=0
  rw [extDeriv_add ed mten,extDeriv_extDeriv_apply pd (by norm_num),eq,
    extDeriv_pullback (f:=(perp : X→C6)) (r:=2) md perp.contDiff.contDiffAt (by norm_num),show extDeriv (magForm (physGrad P Q)) (perp x)=0 from physical_mag_closed P Q reg]
  ext v; simp

#print axioms genuine_bianchi
end AdS5CFT4.Moduli.Multi
