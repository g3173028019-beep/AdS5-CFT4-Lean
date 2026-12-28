import AdS5CFT4.Perturbative.DualHiggsSCT

/-! Physical infinitesimal extended dual conformal generator obtained
from the verified finite SCT, not an imposed PDE. Sign here corresponds
to I∘translation(+t v)∘I. Source 0908.0684 Eq.(28) up to this sign.
A true derivative of the integral along the mass-changing orbit vanishes.
Contrasting the two mass derivatives proves non-closure of a generic
fixed common-mass slice (before any m→0 limit). -/
noncomputable section
namespace AdS5CFT4.Perturbative.Dual.Higgs
open Real Filter
open scoped Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false

def pathDen(a:Region)(v:E4)(t:ℝ):ℝ:=1+2*t*(inner ℝ a.1 v)+t^2*‖v‖^2*radius a

theorem path_den_eq(a:Region)(v:E4)(t:ℝ):sctDen (t•v) a=pathDen a v t:=by
  unfold sctDen pathDen
  rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem denominator_deriv(a:Region)(v:E4):
    HasDerivAt (pathDen a v) (2*(inner ℝ a.1 v)) 0:=by
  unfold pathDen
  have H:=(((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (inner ℝ a.1 v)).const_add 1
  have Q:=(((hasDerivAt_id (0:ℝ)).pow 2).mul_const (‖v‖^2)).mul_const (radius a)
  convert H.add Q using 1
  · funext t
    rfl
  · simp

theorem mass_derivative(a:Region)(M:a.2≠0)(v:E4):
    HasDerivAt (fun t:ℝ=>(sct (t•v) a).2) (-2*(inner ℝ a.1 v)*a.2) 0:=by
  have E:(fun t:ℝ=>(sct (t•v) a).2)=(fun t=>a.2/pathDen a v t):=by
    funext t
    rw [actual_sct_mass _ _ M,path_den_eq]
  rw [E]
  have P:pathDen a v 0≠0:=by norm_num [pathDen]
  have D:HasDerivAt (fun t:ℝ=>a.2/pathDen a v t)
      ((0*pathDen a v 0-a.2*(2*(inner ℝ a.1 v)))/pathDen a v 0^2) 0:=
    (hasDerivAt_const 0 a.2).div (denominator_deriv a v) P
  convert D using 1
  norm_num [pathDen]
  ring

set_option synthInstance.maxHeartbeats 80000 in
theorem location_derivative(a:Region)(M:a.2≠0)(v:E4):
    HasDerivAt (fun t:ℝ=>(sct (t•v) a).1)
      (radius a•v-(2*(inner ℝ a.1 v))•a.1) 0:=by
  have E:(fun t:ℝ=>(sct (t•v) a).1)=
      (fun t=>(pathDen a v t)⁻¹•(a.1+(t*radius a)•v)):=by
    funext t
    rw [actual_sct_position _ _ M,path_den_eq,smul_smul,mul_comm t]
  rw [E]
  have P:pathDen a v 0≠0:=by norm_num [pathDen]
  have C:HasDerivAt (fun t:ℝ=>a.1+(t*radius a)•v) (radius a•v) 0:=by
    convert (hasDerivAt_const (0:ℝ) a.1).add
      (((hasDerivAt_id (0:ℝ)).mul_const (radius a)).smul_const v) using 1
    · funext t;rfl
    · simp
  have D:HasDerivAt (fun t:ℝ=>(pathDen a v t)⁻¹)
      (-(2*(inner ℝ a.1 v))/(pathDen a v 0)^2) 0:=(denominator_deriv a v).inv P
  convert D.smul C using 1
  simp [pathDen,sub_eq_add_neg,neg_smul]

theorem true_orbit_ward(q:Quad)(M:∀i,(q i).2≠0)(v:E4):
    HasDerivAt (fun t:ℝ=>value (sct (t•v) ∘ q)) 0 0:=by
  have E:(fun t:ℝ=>value (sct (t•v) ∘ q))=(fun _ :ℝ=>value q):=by
    funext t
    exact actual_sct_value _ _ M
  rw [E]
  exact hasDerivAt_const _ _

theorem same_mass_nonclosed(a b:Region)(M:a.2≠0)(E:b.2=a.2)(N:a.1≠b.1):
    ∃t:ℝ,(sct (t•(a.1-b.1)) a).2≠(sct (t•(a.1-b.1)) b).2:=by
  let v:=a.1-b.1
  have Mb:b.2≠0:=by rw [E];exact M
  have D:HasDerivAt (fun t:ℝ=>(sct (t•v) a).2-(sct (t•v) b).2)
      (-2*a.2*‖v‖^2) 0:=by
    have Q:(inner ℝ a.1 v)-(inner ℝ b.1 v)=‖v‖^2:=by
      rw [←inner_sub_left,real_inner_self_eq_norm_sq]
    convert (mass_derivative a M v).sub (mass_derivative b Mb v) using 1
    rw [E,←Q]
    ring
  by_contra H
  push_neg at H
  have Z:(fun t:ℝ=>(sct (t•v) a).2-(sct (t•v) b).2)=(fun _:ℝ=>0):=by
    funext t
    exact sub_eq_zero.mpr (H t)
  rw [Z] at D
  have C:(-2*a.2*‖v‖^2)=0:=D.unique (hasDerivAt_const _ _)
  exact (mul_ne_zero (mul_ne_zero (by norm_num) M)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr N)))) C

#print axioms true_orbit_ward
#print axioms location_derivative
#print axioms same_mass_nonclosed
end AdS5CFT4.Perturbative.Dual.Higgs
