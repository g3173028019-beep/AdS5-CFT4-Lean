import AdS5CFT4.Localization.VWCP2Shadow

/-! Full physical normalization 3/η³ in the SO(3) conventions of
arXiv:2004.14387v3 (3.1)-(3.6). Holomorphic class-number and η
factors enter only by their ordinary real Cauchy--Riemann condition.
No modular transformation or class-number formula assumed proven. -/
namespace AdS5CFT4.Localization.VWCP2
open Complex Real

noncomputable def physicalZ (h η:ℝ→ℝ→ℂ) (s x y:ℝ) :=
  3*(h x y+completion s x y)/(η x y)^3

noncomputable def barD (F:ℝ→ℝ→ℂ) (x y:ℝ) :=
  (deriv (fun t:ℝ=>F t y) x+Complex.I*deriv (F x) y)/2

theorem physical_barD {h η:ℝ→ℝ→ℂ} {s x y:ℝ} {hx hy ex ey:ℂ}
    (Y:0<y) (he:η x y≠0)
    (H1:HasDerivAt (fun t:ℝ=>h t y) hx x)
    (H2:HasDerivAt (h x) hy y)
    (E1:HasDerivAt (fun t:ℝ=>η t y) ex x)
    (E2:HasDerivAt (η x) ey y)
    (hCR:hx+Complex.I*hy=0) (eCR:ex+Complex.I*ey=0) :
    barD (physicalZ h η s) x y=
      (3/(η x y)^3)*barD (completion s) x y := by
  have DX := (((H1.add (actual_x_sum s x Y)).const_mul 3).div (E1.pow 3) (pow_ne_zero _ he))
  have DY := (((H2.add (actual_y_sum s x Y)).const_mul 3).div (E2.pow 3) (pow_ne_zero _ he))
  change HasDerivAt (fun t:ℝ=>3*(h t y+completion s t y)/(η t y)^3)
    ((3*(hx+dxCompletion s x y)*(η x y)^3-
      3*(h x y+completion s x y)*(3*(η x y)^2*ex))/((η x y)^3)^2) x at DX
  change HasDerivAt (fun t:ℝ=>3*(h x t+completion s x t)/(η x t)^3)
    ((3*(hy+dyCompletion s x y)*(η x y)^3-
      3*(h x y+completion s x y)*(3*(η x y)^2*ey))/((η x y)^3)^2) y at DY
  unfold barD
  rw [(actual_x_sum s x Y).deriv,(actual_y_sum s x Y).deriv]
  rw [show (fun t:ℝ=>physicalZ h η s t y)=(fun t:ℝ=> (3*(h t y+completion s t y))/(η t y)^3) from rfl]
  rw [show physicalZ h η s x=(fun t:ℝ=>(3*(h x t+completion s x t))/(η x t)^3) from rfl]
  rw [DX.deriv,DY.deriv]
  field_simp [he]
  linear_combination (η x y)*hCR-
    3*(h x y+completion s x y)*eCR

theorem physical_CP2_shadow {h η:ℝ→ℝ→ℂ} {s x y:ℝ} {hx hy ex ey:ℂ}
    (Y:0<y) (he:η x y≠0)
    (H1:HasDerivAt (fun t:ℝ=>h t y) hx x)
    (H2:HasDerivAt (h x) hy y)
    (E1:HasDerivAt (fun t:ℝ=>η t y) ex x)
    (E2:HasDerivAt (η x) ey y)
    (hCR:hx+Complex.I*hy=0) (eCR:ex+Complex.I*ey=0) :
    barD (physicalZ h η s) x y*((y^(3/2:ℝ):ℝ):ℂ)=
      3*thetaShadow s x y/(16*(Real.pi:ℂ)*Complex.I*(η x y)^3) := by
  rw [physical_barD Y he H1 H2 E1 E2 hCR eCR,mul_assoc]
  unfold barD
  rw [CP2_physical_shadow s x Y]
  ring

#print axioms physical_CP2_shadow
end AdS5CFT4.Localization.VWCP2
