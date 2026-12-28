import AdS5CFT4.Perturbative.NarainWindingAction
import AdS5CFT4.Perturbative.TorusGSOTheta

/-! True absolute summability of the compact-boson winding
and momentum-winding lattices, not a formal interchange.
k=R²/α' is dimensionless and positive. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Narain
open Complex Real Filter

def gaussian(c:ℝ)(n:ℤ):ℝ:=Real.exp (-Real.pi*c*(n:ℝ)^2)

theorem gaussian_summable {c:ℝ}(hc:0<c):Summable (gaussian c):=by
  have h:0<((c:ℂ)*I).im:=by simpa [Complex.mul_im] using hc
  have H:=GSO.one3_abs h
  have E(n:ℤ):‖GSO.one3 ((c:ℂ)*I) n‖=gaussian c n:=by
    unfold GSO.one3 gaussian
    rw [Complex.norm_exp]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.intCast_re,Complex.intCast_im,zero_mul,mul_zero,
      zero_add,add_zero,one_mul,mul_one,sub_zero,zero_sub,pow_two]
    <;>ring
  simpa only [E] using H

def normControl(x y:ℝ):ℝ:=2+(1+2*x^2)/y^2

theorem normControl_pos(x y:ℝ):0<normControl x y:=by
  unfold normControl
  positivity

theorem winding_norm_control(x y:ℝ)(hy:0<y)(m n:ℤ):
    (m:ℝ)^2+(n:ℝ)^2≤normControl x y*windingQuadratic x y m n:=by
  have M:(m:ℝ)^2≤windingQuadratic x y m n/y^2:=by
    rw [le_div_iff₀ (sq_pos_of_pos hy)]
    unfold windingQuadratic
    nlinarith [sq_nonneg ((n:ℝ)-(m:ℝ)*x)]
  have N:(n:ℝ)^2≤2*((n:ℝ)-(m:ℝ)*x)^2+2*x^2*(m:ℝ)^2:=by
    nlinarith [sq_nonneg ((n:ℝ)-2*(m:ℝ)*x)]
  have Q:((n:ℝ)-(m:ℝ)*x)^2≤windingQuadratic x y m n:=by
    unfold windingQuadratic
    exact le_add_of_nonneg_right (sq_nonneg _)
  have K:=mul_le_mul_of_nonneg_left M (show 0≤1+2*x^2 by positivity)
  have P:=mul_le_mul_of_nonneg_left Q (show (0:ℝ)≤2 by norm_num)
  unfold normControl
  calc
    _ ≤ 2*((n:ℝ)-(m:ℝ)*x)^2+(1+2*x^2)*(m:ℝ)^2:=by linarith
    _ ≤ 2*windingQuadratic x y m n+(1+2*x^2)*(windingQuadratic x y m n/y^2):=add_le_add P K
    _ = _ :=by ring

def windWeight(k x y:ℝ)(z:ℤ×ℤ):ℂ:=
  cexp (-(Real.pi:ℂ)*(k/y:ℝ)*(windingQuadratic x y z.1 z.2:ℝ))

def hamWeight(k x y:ℝ)(z:ℤ×ℤ):ℂ:=
  cexp ((-Real.pi*y*(k*(z.1:ℝ)^2+(z.2:ℝ)^2/k):ℝ)+
    2*(Real.pi:ℂ)*I*(x:ℂ)*(z.1:ℂ)*(z.2:ℂ))

theorem wind_norm(k x y:ℝ)(z:ℤ×ℤ):
    ‖windWeight k x y z‖=Real.exp (-Real.pi*(k/y)*windingQuadratic x y z.1 z.2):=by
  unfold windWeight
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im]

theorem wind_abs {k x y:ℝ}(hk:0<k)(hy:0<y):
    Summable (fun z:ℤ×ℤ=>‖windWeight k x y z‖):=by
  let c:=k/y/normControl x y
  have C:0<c:=div_pos (div_pos hk hy) (normControl_pos x y)
  have G:=gaussian_summable C
  refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) ?_
      (G.mul_of_nonneg G (fun _=>Real.exp_nonneg _) (fun _=>Real.exp_nonneg _))
  intro z
  rw [wind_norm,gaussian,gaussian,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have H:=winding_norm_control x y hy z.1 z.2
  have J:=mul_le_mul_of_nonneg_left H (show 0≤Real.pi*c by positivity)
  have M:Real.pi*c*normControl x y=Real.pi*(k/y):=by
    dsimp [c]
    field_simp [ne_of_gt (normControl_pos x y)]
  rw [←mul_assoc,M] at J
  linarith

theorem ham_norm(k x y:ℝ)(z:ℤ×ℤ):
    ‖hamWeight k x y z‖=gaussian (y*k) z.1*gaussian (y/k) z.2:=by
  unfold hamWeight gaussian
  rw [Complex.norm_exp,←Real.exp_add]
  congr 1
  simp [pow_two,Complex.mul_re,Complex.mul_im]
  ring

theorem ham_abs {k x y:ℝ}(hk:0<k)(hy:0<y):
    Summable (fun z:ℤ×ℤ=>‖hamWeight k x y z‖):=by
  simp_rw [ham_norm]
  exact (gaussian_summable (mul_pos hy hk)).mul_of_nonneg (gaussian_summable (div_pos hy hk))
    (fun _=>Real.exp_nonneg _) (fun _=>Real.exp_nonneg _)

#print axioms wind_abs
#print axioms ham_abs
end AdS5CFT4.Perturbative.Narain
