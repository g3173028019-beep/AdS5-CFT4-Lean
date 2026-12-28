import AdS5CFT4.Localization.SurfaceBendingGram
/-! Physical Poincare-coordinate determinant and C4 volume before
removing the common z^-3 factor. No unphysical change of source. -/
noncomputable section
open Real Matrix Finset
namespace AdS5CFT4.Localization.SurfaceBending
def coordGrad(κ ε:ℝ)(v:Fin 4→ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ)(i:Fin 4):Fin 7→ℝ:=
  vel κ ε (fun a↦P a i) v (fun j↦if i=j then 1 else 0)
theorem frame_scale(κ ε:ℝ)(v:Fin 4→ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ)(i:Fin 4)(a:Fin 7):
    rawGrad κ ε v P i a=scale (v 2) i*coordGrad κ ε v P i a:=by
  fin_cases a <;> simp [rawGrad,coordGrad,vel,frame] <;>
    split_ifs <;>ring
def coordinateGram(κ ε:ℝ)(v:Fin 4→ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
  fun i j↦SurfaceProbe.metric (v 2) (coordGrad κ ε v P i) (coordGrad κ ε v P j)
theorem scaled_gram(κ ε:ℝ)(v:Fin 4→ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ)(Z:v 2≠0):
    diagonal (scale (v 2))*coordinateGram κ ε v P*diagonal (scale (v 2))=
      gram κ ε (fluct (v 2) (v 3) P):=by
  ext i j
  rw [←physical_gram κ ε v P Z i j]
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,coordinateGram,SurfaceProbe.metric,frame_scale]
  ring
theorem diag_det(z:ℝ):(diagonal (scale z)).det=z^3:=by
  rw [Matrix.det_diagonal]
  simp [Fin.prod_univ_four,scale]
  ring
theorem coordinate_det(κ ε:ℝ)(v:Fin 4→ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ)(Z:v 2≠0):
    (coordinateGram κ ε v P).det=radial κ ε (fluct (v 2) (v 3) P)/(v 2)^6:=by
  have H:=congrArg Matrix.det (scaled_gram κ ε v P Z)
  rw [Matrix.det_mul,Matrix.det_mul,diag_det] at H
  unfold radial
  field_simp [Z]
  linear_combination H
def Ccoordinate(κ ε:ℝ)(v:Fin 4→ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ):ℝ:=
  (coordGrad κ ε v P 2 2*coordGrad κ ε v P 3 3-
   coordGrad κ ε v P 2 3*coordGrad κ ε v P 3 2)/(v 2)^4
theorem C_rescaling(κ ε:ℝ)(v:Fin 4→ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ)(Z:v 2≠0):
    Ccoordinate κ ε v P=
      ((rawGrad κ ε v P 2 2*rawGrad κ ε v P 3 3-
        rawGrad κ ε v P 2 3*rawGrad κ ε v P 3 2)/(v 2)^2)/(v 2)^3:=by
  simp [Ccoordinate,frame_scale,scale]
  field_simp [Z] <;>ring
#print axioms coordinate_det
#print axioms C_rescaling
end AdS5CFT4.Localization.SurfaceBending
