import AdS5CFT4.Localization.D5Wrapped
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! # The Wilson D3 geometry, not the rotating sphere giant
The Euclidean AdS₅ hyperboloid splits into a Lorentzian embedding
three-plane and a Euclidean three-plane. The resulting H²×S² leaves
give both warp factors directly; the electric matrix is given after
Lorentzian continuation, as in the fixed-charge Routhian. -/
open Real MeasureTheory Matrix Set
open scoped Matrix BigOperators
noncomputable section
namespace AdS5CFT4.Localization.WilsonD3

abbrev V := Fin 3 → ℝ
def hdot (x y : V) := -x 0*y 0+x 1*y 1+x 2*y 2
def sdot (x y : V) := x 0*y 0+x 1*y 1+x 2*y 2
def amb (x y : V × V) := hdot x.1 y.1+sdot x.2 y.2

def embed (u : ℝ) (x n : V) : V × V := (cosh u • x,sinh u • n)
def tangent (u du : ℝ) (x n v w : V) : V × V :=
  ((du*sinh u) • x+cosh u • v,(du*cosh u) • n+sinh u • w)

theorem embedded_derivative {u : ℝ → ℝ} {X Y : ℝ → V} {t du : ℝ} {v w : V}
    (hu : HasDerivAt u du t) (hx : HasDerivAt X v t) (hn : HasDerivAt Y w t) :
    HasDerivAt (fun s ↦ embed (u s) (X s) (Y s)) (tangent (u t) du (X t) (Y t) v w) t := by
  have l := (((Real.hasDerivAt_cosh (u t)).comp t hu).smul hx).prodMk
    (((Real.hasDerivAt_sinh (u t)).comp t hu).smul hn)
  convert l using 1 <;> simp [tangent,embed,Function.comp_def,add_comm,mul_comm]

private theorem hlin (a b : ℝ) (x y : V) : hdot (a • x+b • y) (a • x+b • y)=
    a^2*hdot x x+2*a*b*hdot x y+b^2*hdot y y := by simp [hdot];ring
private theorem slin (a b : ℝ) (x y : V) : sdot (a • x+b • y) (a • x+b • y)=
    a^2*sdot x x+2*a*b*sdot x y+b^2*sdot y y := by simp [sdot];ring

theorem hyperboloid (u : ℝ) {x n : V} (hx : hdot x x= -1) (hn : sdot n n=1) :
    amb (embed u x n) (embed u x n)= -1 := by
  have l := hlin (cosh u) 0 x x;have r := slin (sinh u) 0 n n
  simp [hx] at l;simp [hn] at r
  unfold amb embed;simp only;rw [l,r];nlinarith [cosh_sq_sub_sinh_sq u]

theorem induced (u du : ℝ) {x n v w : V} (hx : hdot x x= -1) (hn : sdot n n=1)
    (hv : hdot x v=0) (hw : sdot n w=0) : amb (tangent u du x n v w) (tangent u du x n v w)=
      du^2+cosh u^2*hdot v v+sinh u^2*sdot w w := by
  unfold amb tangent;simp only;rw [hlin,slin,hx,hn,hv,hw]
  linear_combination du^2*(cosh_sq_sub_sinh_sq u)

def electric (a b u E : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-a*cosh u^2,E;-E,b*cosh u^2]
def sphere (u θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![sinh u^2,sinh u^2*sin θ^2]
def wrapped (a b u θ E : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (electric a b u E) 0 0 (sphere u θ)

theorem determinant (a b u θ E : ℝ) :
  -(wrapped a b u θ E).det=(a*b*cosh u^4-E^2)*sinh u^4*sin θ^2 := by
  rw [wrapped,Matrix.det_fromBlocks_zero₂₁,electric,Matrix.det_fin_two,sphere,Matrix.det_diagonal]
  simp [Fin.prod_univ_succ];ring

def sphereArea : ℝ := (∫ θ in (0:ℝ)..π,sin θ)*(∫ _ in (0:ℝ)..(2*π),(1:ℝ))
theorem sphere_area : sphereArea=4*π := by simp [sphereArea,integral_sin];ring
def scale (L gs α : ℝ) := L^4*sphereArea/((2*π)^3*gs*α^2)
theorem calibrated_scale {L gs α r : ℝ} (hg : 0<gs) (hα : 0<α) (hr : 0<r)
    (N : ℕ) (flux : AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N) :
    scale L gs α=2*N/π := by
  have R := (AdS5CFT4.Moduli.quantized_flux_iff_charge hg hr 1 (L^4) N).mp flux
  rw [scale,sphere_area];field_simp
  linear_combination (norm:=ring_nf) 4*R
#print axioms induced
#print axioms calibrated_scale
end AdS5CFT4.Localization.WilsonD3
