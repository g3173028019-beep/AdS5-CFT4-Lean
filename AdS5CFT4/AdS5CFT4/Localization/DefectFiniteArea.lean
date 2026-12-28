import AdS5CFT4.Localization.DefectFiniteLoop
/-! # Actual area derivatives of the finite-rank Wilson loop
Area a is measured from the equator A=2π. The localization input
effective coupling is z(a)=z(1−a²/(4π²)). This file differentiates
the true SU(N) Laguerre observable at a=0, including the fourth
derivative and the center subtraction, rather than using a formal
Taylor prescription. -/
open Real
noncomputable section
namespace AdS5CFT4.Localization.DefectFiniteArea
open DefectFiniteLoop
def Z (z a:ℝ):ℝ:=z*(1-a^2/(4*π^2))
def v (z a:ℝ):ℝ:= -z*a/(2*π^2)
def b (z:ℝ):ℝ:= -z/(2*π^2)
def area (N:ℕ)(z a:ℝ):ℝ:=W N 0 (Z z a)
theorem Zderiv(z a:ℝ):HasDerivAt (Z z) (v z a) a:=by
  unfold Z v
  convert ((hasDerivAt_const (𝕜:=ℝ) a (1:ℝ)).sub (((hasDerivAt_id a).pow 2).div_const (4*π^2))).const_mul z using 1 <;> simp <;> ring
theorem vderiv(z a:ℝ):HasDerivAt (v z) (b z) a:=by
  unfold v b
  convert ((hasDerivAt_id a).const_mul (-z)).div_const (2*π^2) using 1 <;> simp <;> ring
theorem actual_area {N:ℕ}(N0:0< N){z a:ℝ}(H:0≤z)(A:|a|≤2*π):
    area N z a=circleSU N (4*(N:ℝ)*Z z a):=by
  have Q:= (sq_le_sq₀ (abs_nonneg a) (by positivity :0≤2*π)).mpr A
  rw [sq_abs] at Q
  apply actual N0
  unfold Z
  have V:a^2/(4*π^2)≤1:=(div_le_iff₀ (by positivity)).mpr (by nlinarith only [Q])
  exact mul_nonneg H (sub_nonneg.mpr V)
theorem compD(N n:ℕ)(z a:ℝ):
    HasDerivAt (fun x ↦W N n (Z z x)) (W N (n+1) (Z z a)*v z a) a:=
      (derivative N n (Z z a)).comp a (Zderiv z a)
def D1(N:ℕ)(z a:ℝ):ℝ:=W N 1 (Z z a)*v z a
def D2(N:ℕ)(z a:ℝ):ℝ:=W N 2 (Z z a)*(v z a)^2+W N 1 (Z z a)*b z
def D3(N:ℕ)(z a:ℝ):ℝ:=W N 3 (Z z a)*(v z a)^3+3*W N 2 (Z z a)*v z a*b z
def D4(N:ℕ)(z a:ℝ):ℝ:=W N 4 (Z z a)*(v z a)^4+6*W N 3 (Z z a)*(v z a)^2*b z+3*W N 2 (Z z a)*(b z)^2
theorem D1_check(N:ℕ)(z a:ℝ):HasDerivAt (area N z) (D1 N z a) a:=compD N 0 z a
theorem D2_check(N:ℕ)(z a:ℝ):HasDerivAt (D1 N z) (D2 N z a) a:=by
  unfold D1 D2
  convert (compD N 1 z a).mul (vderiv z a) using 1 <;>ring
theorem D3_check(N:ℕ)(z a:ℝ):HasDerivAt (D2 N z) (D3 N z a) a:=by
  unfold D2 D3
  convert ((compD N 2 z a).fun_mul ((vderiv z a).fun_pow 2)).add ((compD N 1 z a).mul_const (b z)) using 1 <;> (try simp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply]) <;> ring
theorem D4_check(N:ℕ)(z a:ℝ):HasDerivAt (D3 N z) (D4 N z a) a:=by
  unfold D3 D4
  convert ((compD N 3 z a).fun_mul ((vderiv z a).fun_pow 3)).add (((compD N 2 z a).fun_mul (vderiv z a)).const_mul (3*b z)) using 1
  all_goals
    try funext t
    norm_num only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] <;> ring
theorem area1(N:ℕ)(z:ℝ):iteratedDeriv 1 (area N z)=D1 N z:=by
  rw [iteratedDeriv_one];exact funext (fun a ↦(D1_check N z a).deriv)
theorem area2(N:ℕ)(z:ℝ):iteratedDeriv 2 (area N z)=D2 N z:=by
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,area1];exact funext (fun a ↦(D2_check N z a).deriv)
theorem area3(N:ℕ)(z:ℝ):iteratedDeriv 3 (area N z)=D3 N z:=by
  rw [show (3:ℕ)=2+1 by decide,iteratedDeriv_succ,area2];exact funext (fun a ↦(D3_check N z a).deriv)
theorem area4(N:ℕ)(z:ℝ):iteratedDeriv 4 (area N z)=D4 N z:=by
  rw [show (4:ℕ)=3+1 by decide,iteratedDeriv_succ,area3];exact funext (fun a ↦(D4_check N z a).deriv)
theorem area2_zero(N:ℕ)(z:ℝ):iteratedDeriv 2 (area N z) 0= -z/(2*π^2)*W N 1 z:=by
  rw [area2];simp [D2,Z,v,b];ring
theorem area4_zero(N:ℕ)(z:ℝ):iteratedDeriv 4 (area N z) 0=3*z^2/(4*π^4)*W N 2 z:=by
  rw [area4];simp [D4,Z,v,b];ring
#print axioms actual_area
#print axioms area2_zero
#print axioms area4_zero
end AdS5CFT4.Localization.DefectFiniteArea
