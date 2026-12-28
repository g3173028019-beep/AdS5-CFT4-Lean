import Mathlib

/-! Generalized Maldacena-Wilson cusp scalar ladder limit,
Correa–Henn–Maldacena–Sever arXiv:1203.1019v2 §3, Eq.(39–43).
The physical large-imaginary-internal-angle scaling and
planar scalar ladder selection are source inputs. Derive
the actual rung in radial logarithmic time from the
Euclidean spacetime ray distances and original ds dt
weights. κ=λhat/π². -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspLadder
open Real

def rayL(T:ℝ):Fin 2→ℝ:=![exp T,0]
def rayR(φ S:ℝ):Fin 2→ℝ:=![-exp S*cos φ,exp S*sin φ]
def distanceSq(φ T S:ℝ):ℝ:=∑i:Fin 2,(rayL T i-rayR φ S i)^2

theorem radial_dist(φ T S:ℝ):
    distanceSq φ T S=exp T^2+exp S^2+2*exp T*exp S*cos φ:=by
  simp [distanceSq,rayL,rayR,Fin.sum_univ_two]
  linear_combination exp S^2*(Real.sin_sq_add_cos_sq φ)

theorem cylinder_distance(φ T S:ℝ):
    distanceSq φ T S=2*exp T*exp S*(cosh (T-S)+cos φ):=by
  rw [radial_dist,Real.cosh_eq]
  simp only [Real.exp_sub,Real.exp_neg]
  field_simp [(exp_pos T).ne',(exp_pos S).ne'] <;>ring

theorem cylinder_den_pos(φ x:ℝ)(A: -1<cos φ):0<cosh x+cos φ:=by
  linarith [Real.one_le_cosh x]

theorem actual_rung(κ φ T S:ℝ)(A: -1<cos φ):
    κ/4*exp T*exp S/distanceSq φ T S=
      κ/(8*(cosh (T-S)+cos φ)):=by
  rw [cylinder_distance]
  field_simp [(exp_pos T).ne',(exp_pos S).ne',(cylinder_den_pos φ _ A).ne'] <;>ring

def kernel(κ φ:ℝ)(z:ℝ×ℝ):ℝ:=κ/(8*(cosh (z.1-z.2)+cos φ))

theorem kernel_cont(κ φ:ℝ)(A: -1<cos φ):Continuous (kernel κ φ):=by
  unfold kernel
  have C : Continuous (fun z:ℝ×ℝ=>cosh (z.1-z.2)+cos φ) :=
    (Real.continuous_cosh.comp (continuous_fst.sub continuous_snd)).add continuous_const
  exact continuous_const.div (C.const_mul 8) (fun z=>mul_ne_zero (by norm_num : (8:ℝ)≠0) (cylinder_den_pos φ _ A).ne')

theorem rung_bound(κ φ:ℝ)(K:0≤κ)(A: -1<cos φ)(z:ℝ×ℝ):
    0≤kernel κ φ z ∧ kernel κ φ z≤κ/(8*(1+cos φ)):=by
  have H:=cylinder_den_pos φ (z.1-z.2) A
  unfold kernel
  constructor
  · positivity
  · apply div_le_div_of_nonneg_left K (by linarith) (by linarith [Real.one_le_cosh (z.1-z.2)])

theorem zeroAngle_rung(κ T S:ℝ):
    kernel κ 0 (T,S)=κ/(16*cosh ((T-S)/2)^2):=by
  unfold kernel
  rw [Real.cos_zero]
  have J(x:ℝ):cosh (2*x)+1=2*cosh x^2:=by
    rw [Real.cosh_two_mul]
    linarith [Real.cosh_sq_sub_sinh_sq x]
  have C:cosh (T-S)+1=2*cosh ((T-S)/2)^2:=by
    convert J ((T-S)/2) using 2 <;>ring
  rw [C]
  ring

#print axioms actual_rung
#print axioms rung_bound
#print axioms zeroAngle_rung
end AdS5CFT4.Perturbative.CuspLadder
