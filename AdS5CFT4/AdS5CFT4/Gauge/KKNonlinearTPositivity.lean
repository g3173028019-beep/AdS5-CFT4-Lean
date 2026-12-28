import AdS5CFT4.Gauge.KKNonlinearTVolume
/-! The arbitrary positive scalar uplift defines a genuine
positive internal metric, not merely a formal square root of
a determinant. Actual positive inverse and injective tangent
frame carry the original T quadratic form to the fibre.
-/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix Real
open scoped BigOperators

theorem positiveScalar_inverse(Ts:Mat)(hn:Ts.det≠0)(hp:positiveScalar Ts):positiveScalar Ts⁻¹:=by
  intro w hw
  let v:=action Ts⁻¹ w
  have E:action Ts v=w:=by
    unfold v
    rw [←action_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn)]
    unfold action
    simp
  have vn:v≠0:=by
    intro h
    rw [h] at E
    unfold action at E
    simp at E
    exact hw E.symm
  calc dot w (action Ts⁻¹ w)=dot (action Ts v) v:=by rw [E]
       _=dot v (action Ts v):=dot_comm _ _
       _>0:=hp v vn

def liftTangent(y:Vec)(V:T→Vec)(u:T→ℝ):Vec:=action (fullFrame y V) (Fin.cases 0 u)
theorem liftTangent_injective(y:Vec)(V:T→Vec)(hf:orthFrame y V){u:T→ℝ}(hu:u≠0):
    liftTangent y V u≠0:=by
  intro h
  have J:=congrArg (action ((fullFrame y V)ᵀ)) h
  unfold liftTangent at J
  rw [←action_mul,hf] at J
  unfold action at J
  simp only [Matrix.one_mulVec,Matrix.mulVec_zero] at J
  have H:u=0:=by
    funext i
    exact congrFun J i.succ
  exact hu H

theorem actual_tangent_minor_quadratic(Ts:Mat)(y:Vec)(V:T→Vec)(u:T→ℝ):
    u ⬝ᵥ ((tangentMinor Ts y V)*ᵥu)=
      dot (liftTangent y V u) (action Ts⁻¹ (liftTangent y V u)):=by
  let z:Vec:=Fin.cases 0 u
  let O:=fullFrame y V
  let M:=Oᵀ*Ts⁻¹*O
  have H:z ⬝ᵥ M*ᵥz=u ⬝ᵥ ((tangentMinor Ts y V)*ᵥu):=by
    unfold z dotProduct Matrix.mulVec
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero,Fin.cases_succ,zero_mul,zero_add]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero,Fin.cases_succ,mul_zero,zero_add]
    rfl
  rw [←H]
  change z ⬝ᵥ M*ᵥz=(O*ᵥz) ⬝ᵥ (Ts⁻¹*ᵥ(O*ᵥz))
  unfold M
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec]
  apply Matrix.dotProduct_comm

theorem actual_warped_fibre_positive(Ts:Mat)(hT:Ts.det=1)(hp:positiveScalar Ts)
    (y:Vec)(hy:unit y)(V:T→Vec)(hf:orthFrame y V){L:ℝ}(hL:0<L)(u:T→ℝ)(hu:u≠0):
    0<u ⬝ᵥ ((warpedFibre Ts y V L)*ᵥu):=by
  have H:0<u ⬝ᵥ ((tangentMinor Ts y V)*ᵥu):=by
    rw [actual_tangent_minor_quadratic]
    exact positiveScalar_inverse Ts (by rw [hT];norm_num) hp _ (liftTangent_injective y V hf hu)
  unfold warpedFibre
  rw [Matrix.smul_mulVec,Matrix.dotProduct_smul]
  exact mul_pos (by positivity [delta_pos Ts hp y hy]) H
#print axioms positiveScalar_inverse
#print axioms actual_tangent_minor_quadratic
#print axioms actual_warped_fibre_positive
end AdS5CFT4.Gauge.KKNonAbelian
