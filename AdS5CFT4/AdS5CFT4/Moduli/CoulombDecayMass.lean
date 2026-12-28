import AdS5CFT4.Moduli.CoulombStaticScalarCharge
import AdS5CFT4.Moduli.MultiCenterString
/-! Threshold kinematics of the actual massive color roots (a,c)
and possible two-particle channels (a,b),(b,c). Equality of their
positive W masses occurs precisely on a straight ordered segment
of the six-dimensional Cartan vacuum. -/
noncomputable section
namespace AdS5CFT4.Moduli.StaticForce
open Finset
open scoped BigOperators

def point {N:ℕ}(x:Positions N)(a:Fin N):D3Transverse:=scalarCoordinates (x a)

def between(A B C:D3Transverse):Prop:=
  ∃ t:ℝ,0<t ∧ t<1 ∧ B=A+t•(C-A)

theorem norm_point_mass {N:ℕ}{g:ℝ}(gp:0<g)(x:Positions N)(a b:Fin N):
    physicalMass g x a b=g*‖point x b-point x a‖:=by
  rw [physical_mass_exact gp,←scalar_distance_sq x a b]
  exact congrArg (g*·) (Real.sqrt_sq (norm_nonneg _))

theorem root_add {N:ℕ}(a b c:Fin N)(g:ℝ):
    photonCharge g a b+photonCharge g b c=photonCharge g a c:=by
  ext i
  simp only [Pi.add_apply,photonCharge,root]
  ring

theorem mass_triangle {N:ℕ}{g:ℝ}(gp:0<g)(x:Positions N)(a b c:Fin N):
    physicalMass g x a c≤physicalMass g x a b+physicalMass g x b c:=by
  simp_rw [norm_point_mass gp]
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ gp.le
  rw [show point x c-point x a=(point x b-point x a)+(point x c-point x b) by abel]
  exact norm_add_le _ _

theorem ordered_segment_equality {A B C:D3Transverse}(ab:A≠B)(bc:B≠C):
    ‖C-A‖=‖B-A‖+‖C-B‖ ↔ between A B C:=by
  let u:=B-A
  let v:=C-B
  have Up:0<‖u‖:=norm_pos_iff.mpr (sub_ne_zero.mpr ab.symm)
  have Vp:0<‖v‖:=norm_pos_iff.mpr (sub_ne_zero.mpr bc.symm)
  have dc: C-A=u+v:=by dsimp [u,v];abel
  constructor
  · intro H
    have eq:‖v‖•u=‖u‖•v:=norm_add_eq_iff_real.mp (by simpa only [dc] using H)
    let S:=‖u‖+‖v‖
    have Sp:0<S:=add_pos Up Vp
    let t:=‖u‖/S
    have tp:0<t:=div_pos Up Sp
    have t1:t<1:=(div_lt_one Sp).mpr (lt_add_of_pos_right _ Vp)
    have E:S•u=‖u‖•(u+v):=by dsimp [S];rw [add_smul,smul_add,eq]
    have F:u=t•(u+v):=by
      calc
        _=S⁻¹•(S•u):=by rw [smul_smul,inv_mul_cancel₀ Sp.ne',one_smul]
        _=_:=by rw [E,smul_smul];congr 1;dsimp [t];ring
    refine ⟨t,tp,t1,?_⟩
    rw [dc,←F]
    dsimp [u];abel
  · rintro ⟨t,tp,t1,E⟩
    have U:B-A=t•(C-A):=by rw [E];abel
    have V:C-B=(1-t)•(C-A):=by rw [E,sub_smul,one_smul];abel
    rw [U,V,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos tp,abs_of_pos (sub_pos.mpr t1)]
    ring

theorem mass_equality_iff_segment {N:ℕ}{g:ℝ}(gp:0<g)(x:Positions N){a b c:Fin N}
    (ab:point x a≠point x b)(bc:point x b≠point x c):
    physicalMass g x a c=physicalMass g x a b+physicalMass g x b c ↔
      between (point x a) (point x b) (point x c):=by
  simp_rw [norm_point_mass gp]
  rw [←mul_add,mul_right_inj' gp.ne']
  exact ordered_segment_equality ab bc

theorem mass_strict_off_segment {N:ℕ}{g:ℝ}(gp:0<g)(x:Positions N){a b c:Fin N}
    (ab:point x a≠point x b)(bc:point x b≠point x c)
    (off:¬between (point x a) (point x b) (point x c)):
    physicalMass g x a c<physicalMass g x a b+physicalMass g x b c:=
  lt_of_le_of_ne (mass_triangle gp x a b c) (fun E=>off ((mass_equality_iff_segment gp x ab bc).mp E))

#print axioms root_add
#print axioms mass_triangle
#print axioms mass_equality_iff_segment
#print axioms mass_strict_off_segment
end AdS5CFT4.Moduli.StaticForce
