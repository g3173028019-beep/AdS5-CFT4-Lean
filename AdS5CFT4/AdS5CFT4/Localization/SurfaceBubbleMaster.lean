import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! Gomis–Matsuura arXiv:0704.1657v3 (3.4), the actual single
surface-bubbling source function. u=|x−x_i|², a=y_i>0. The analytic
IIB metric reduction is physical input; signs and derivatives here
are independently computed, not asserted. -/
namespace AdS5CFT4.Localization.SurfaceBubble
open Real

def bigA (a u y:ℝ) := u+y^2+a^2
def disc (a u y:ℝ) := (bigA a u y)^2-4*a^2*y^2
noncomputable def root (a u y:ℝ) := Real.sqrt (disc a u y)
noncomputable def source (a u y:ℝ) := bigA a u y/(2*root a u y)-1/2
noncomputable def conn (a u y:ℝ) := (bigA a u y-2*a^2)/(2*root a u y)-1/2

theorem disc_factor (a u y:ℝ) :
    disc a u y=(u+(y-a)^2)*(u+(y+a)^2) := by unfold disc bigA;ring

theorem root_pos {a u y:ℝ} (hd:0<disc a u y) : 0<root a u y :=
  Real.sqrt_pos.mpr hd

theorem root_sq {a u y:ℝ} (hd:0<disc a u y) : root a u y^2=disc a u y :=
  Real.sq_sqrt hd.le

theorem disc_pos {a u y:ℝ} (ha:0<a) (hu:0≤u) (hy:0<y)
    (h:0<u+(y-a)^2) : 0<disc a u y := by
  rw [disc_factor]
  exact mul_pos h (by positivity)

theorem source_positive {a u y:ℝ} (ha:0<a) (hu:0≤u) (hy:0<y)
    (hd:0<disc a u y) : 0<source a u y := by
  have hR := root_pos hd
  have hR2 := root_sq hd
  have hA : 0<bigA a u y := by unfold bigA;positivity
  have hlt : root a u y<bigA a u y := by
    have hD : 0<4*a^2*y^2 := by positivity
    unfold disc at hR2
    nlinarith
  unfold source
  apply sub_pos.mpr
  apply (lt_div_iff₀ (by positivity : 0<2*root a u y)).2
  linarith

theorem source_boundary {a u:ℝ} (ha:0<a) (hu:0≤u) : source a u 0=0 := by
  have hA : 0<bigA a u 0 := by unfold bigA;positivity
  unfold source root disc
  simp only [pow_two, mul_zero,sub_zero]
  -- The square at y=0 has the positive square root A.
  have H : Real.sqrt (bigA a u 0*bigA a u 0)=bigA a u 0 := by
    rw [←pow_two,Real.sqrt_sq hA.le]
  rw [H]
  field_simp [ne_of_gt hA]
  ring

theorem root_u {a u y:ℝ} (hd:0<disc a u y) :
    HasDerivAt (fun v:ℝ=>root a v y) (bigA a u y/root a u y) u := by
  have D : HasDerivAt (fun v:ℝ=>bigA a v y) 1 u := by
    simpa [bigA,add_assoc] using (((hasDerivAt_id u).add_const (y^2)).add_const (a^2))
  have H:=((D.pow 2).sub_const (4*a^2*y^2)).sqrt (ne_of_gt hd)
  convert H using 1
  · exact rfl
  · change bigA a u y/root a u y = _
    simp only [Nat.reduceSub,Nat.cast_ofNat,pow_one,mul_one,Pi.pow_apply,Pi.sub_apply,id_eq]
    change bigA a u y/root a u y = (2*bigA a u y)/(2*root a u y)
    field_simp [ne_of_gt (root_pos hd)]

theorem root_y {a u y:ℝ} (hd:0<disc a u y) :
    HasDerivAt (fun v:ℝ=>root a u v) (2*y*(bigA a u y-2*a^2)/root a u y) y := by
  have A : HasDerivAt (fun v:ℝ=>bigA a u v) (2*y) y := by
    simpa [bigA] using ((((hasDerivAt_id y).pow 2).const_add u).add_const (a^2))
  have B := ((hasDerivAt_id y).pow 2).const_mul (4*a^2)
  have H:=((A.pow 2).sub B).sqrt (ne_of_gt hd)
  convert H using 1
  · exact rfl
  · change 2*y*(bigA a u y-2*a^2)/root a u y=_
    simp only [Nat.reduceSub,Nat.cast_ofNat,pow_one,mul_one,Pi.pow_apply,Pi.sub_apply,id_eq]
    change 2*y*(bigA a u y-2*a^2)/root a u y=(2*bigA a u y*(2*y)-4*a^2*(2*y))/(2*root a u y)
    field_simp [ne_of_gt (root_pos hd)]
    ring

#print axioms source_positive
#print axioms root_u
#print axioms root_y
end AdS5CFT4.Localization.SurfaceBubble
