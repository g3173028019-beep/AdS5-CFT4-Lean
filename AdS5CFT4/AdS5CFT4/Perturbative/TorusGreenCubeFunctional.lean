import AdS5CFT4.Perturbative.TorusGreenL4Bridge
import Mathlib.MeasureTheory.Function.Holder
/-! Genuine continuous cubic integral functional on L4, using the
actual torus probability measure and Hölder multiplication 4×4→2,
followed by the 2×2→1 continuous integration pairing. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Complex MeasureTheory Filter Finset
open scoped ENNReal UpperHalfPlane Topology

local instance : ENNReal.HolderTriple (4:ℝ≥0∞) 4 2 where
  inv_add_inv_eq_inv := by
    rw [←two_mul,show (4:ℝ≥0∞)=2*2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ←mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]

def cellMul4 : Lp ℂ 4 cell →L[ℂ] Lp ℂ 4 cell →L[ℂ] Lp ℂ 2 cell:=
  (ContinuousLinearMap.mul ℂ ℂ).holderL cell 4 4 2

def cellPair : Lp ℂ 2 cell →L[ℂ] Lp ℂ 2 cell →L[ℂ] ℂ:=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing cell 2 2

def cubeF(f:Lp ℂ 4 cell)(g:Lp ℂ 2 cell):ℂ:=cellPair (cellMul4 f f) g

theorem cellMul4_ae(f g:Lp ℂ 4 cell):
    (cellMul4 f g:ℝ×ℝ→ℂ)=ᵐ[cell] fun x=>f x*g x:=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder f g

theorem cellPair_integral(f g:Lp ℂ 2 cell):
    cellPair f g=∫ x,f x*g x ∂cell:=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing_eq_integral f g

theorem cubeF_integral(f:Lp ℂ 4 cell)(g:Lp ℂ 2 cell)(hfg:(f:ℝ×ℝ→ℂ)=ᵐ[cell] g):
    cubeF f g=∫ x,(f x)^3 ∂cell:=by
  rw [cubeF,cellPair_integral]
  apply integral_congr_ae
  filter_upwards [cellMul4_ae f f,hfg] with x hx h
  rw [hx,←h]
  ring

theorem green_cube_integrable(z:ℍ):Integrable (fun x=>(green z x)^3) cell:=by
  have H:MemLp (fun x=>cellMul4 (green4 z) (green4 z) x*green z x) 1 cell:=
    (ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1 (Lp.memLp _) (Lp.memLp _)
  apply (memLp_one_iff_integrable.mp H).congr
  filter_upwards [cellMul4_ae (green4 z) (green4 z),green4_ae z] with x hx hz
  rw [hx,hz]
  ring

theorem green_cube_measured(z:ℍ):
    (∫ x,(green z x)^3 ∂cell)=cubeF (green4 z) (green z):=by
  rw [cubeF_integral _ _ (green4_ae z)]
  apply integral_congr_ae
  filter_upwards [green4_ae z] with x hx
  rw [hx]

#print axioms green_cube_integrable
#print axioms green_cube_measured
end AdS5CFT4.Perturbative.Torus
