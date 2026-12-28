import AdS5CFT4.Localization.SurfaceBendingPhysical
/-! Actual gradient variation of the earlier DBI−WZ Hessian in the
two Cartesian bending fields, with orientation d(U_z,U_φ).
This extracts the z/φ momenta prior to using commuting mixed jets. -/
noncomputable section
open Real Matrix
namespace AdS5CFT4.Localization.SurfaceBending
def rotate90(u:Fin 2→ℝ):Fin 2→ℝ:=![-u 1,u 0]
def vdot(u v:Fin 2→ℝ):ℝ:=u 0*v 0+u 1*v 1
def column(p:Matrix (Fin 2) (Fin 4) ℝ)(i:Fin 4):Fin 2→ℝ:=fun a↦p a i
def momentum(κ z:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ)(j:Fin 4):Fin 2→ℝ:=
  if j=2 then fun a↦(p a 2+rotate90 (column p 3) a/z)/(c κ*z^3)
  else if j=3 then fun a↦(p a 3/z^2-rotate90 (column p 2) a/z)/(c κ*z^3)
  else fun a↦p a j/z^3
theorem quadratic_jet(κ z ε:ℝ)(Z:0<z)(p q:Matrix (Fin 2) (Fin 4) ℝ):
    normalizedHess κ z (p+ε•q)/2=normalizedHess κ z p/2+
      ε*(∑j:Fin 4,vdot (momentum κ z p j) (column q j))+
      ε^2*normalizedHess κ z q/2:=by
  have C:0<c κ:=by unfold c;positivity
  unfold normalizedHess momentum vdot rotate90 column wedge dotcol
  simp [Fin.sum_univ_four,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp [Z.ne',C.ne'] <;>ring
theorem actual_gradient_variation (κ z:ℝ)(Z:0<z)(p q:Matrix (Fin 2) (Fin 4) ℝ):
    HasDerivAt (fun ε:ℝ↦normalizedHess κ z (p+ε•q)/2)
      (∑j:Fin 4,vdot (momentum κ z p j) (column q j)) 0:=by
  have E:(fun ε:ℝ↦normalizedHess κ z (p+ε•q)/2)=fun ε↦normalizedHess κ z p/2+
      ε*(∑j:Fin 4,vdot (momentum κ z p j) (column q j))+ε^2*normalizedHess κ z q/2:=
      funext fun ε↦quadratic_jet κ z ε Z p q
  rw [E]
  have H:=hasDerivAt_id (0:ℝ)
  convert ((H.mul_const (∑j:Fin 4,vdot (momentum κ z p j) (column q j))).const_add
    (normalizedHess κ z p/2)).fun_add (((H.pow 2).mul_const (normalizedHess κ z q)).div_const 2) using 1 <;>
    norm_num [Pi.pow_apply]
#print axioms actual_gradient_variation
end AdS5CFT4.Localization.SurfaceBending
