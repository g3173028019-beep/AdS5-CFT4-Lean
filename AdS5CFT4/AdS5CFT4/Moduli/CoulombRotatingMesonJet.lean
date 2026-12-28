import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! arXiv:1607.05305v2, (3.2)--(3.6), original classical rotating
open F1 near the finite radial flavour-brane cap. Same local geometry
as hep-th/0304032. In dimensionless conformal gauge t=τ, angle=τ,
ρ=ρ(s), z=z(s), chosen physical metric z⁻²(-dt²+dρ²+ρ²dθ²+dz²),
the original Polyakov density is below (overall constant immaterial).
The conformal constraint, smooth dependence of the ODE family and
local implicit-function endpoint ρ'=0 are precise classical inputs.
No all-radius boundary value or flavour backreaction theorem. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombRotatingMeson
open Real Filter Set
open scoped Topology

def polyakov (r z p q:ℝ):ℝ:=(p^2+q^2+1-r^2)/z^2

theorem actual_partials (r p q:ℝ){z:ℝ}(zp:0<z):
 HasDerivAt (fun x=>polyakov x z p q) (-2*r/z^2) r ∧
 HasDerivAt (fun x=>polyakov r x p q) (-2*(p^2+q^2+1-r^2)/z^3) z ∧
 HasDerivAt (fun x=>polyakov r z x q) (2*p/z^2) p ∧
 HasDerivAt (fun x=>polyakov r z p x) (2*q/z^2) q:=by
 refine ⟨?_,?_,?_,?_⟩
 · have H:=((hasDerivAt_const r (p^2+q^2+1)).sub ((hasDerivAt_id r).pow 2)).div_const (z^2)
   convert H using 1 <;> first | (funext x; simp [polyakov,Pi.pow_apply] <;> ring) | (simp [polyakov,Pi.pow_apply] <;> ring)
 · have H:=(hasDerivAt_const z (p^2+q^2+1-r^2)).div ((hasDerivAt_id z).pow 2) (pow_ne_zero _ zp.ne')
   apply H.congr_deriv
   simp
   field_simp [zp.ne'] <;> ring
 · have H:=((((hasDerivAt_id p).pow 2).add_const (q^2+1-r^2))).div_const (z^2)
   convert H using 1 <;> first | (funext x; simp [polyakov,Pi.pow_apply] <;> ring) | (simp [polyakov,Pi.pow_apply] <;> ring)
 · have H:=((((hasDerivAt_id q).pow 2).add_const (p^2+1-r^2))).div_const (z^2)
   convert H using 1 <;> first | (funext x; simp [polyakov,Pi.pow_apply] <;> ring) | (simp [polyakov,Pi.pow_apply] <;> ring)

def momentum(z p:ℝ):ℝ:=2*p/z^2

theorem actual_momentum_jet {z p:ℝ→ℝ}{s z1 p1:ℝ}(zp:0<z s)
 (Z:HasDerivAt z z1 s)(P:HasDerivAt p p1 s):
 HasDerivAt (fun t=>momentum (z t) (p t)) (2*p1/(z s)^2-4*p s*z1/(z s)^3) s:=by
 have H:=(P.const_mul 2).div (Z.pow 2) (pow_ne_zero _ zp.ne')
 apply H.congr_deriv
 simp only [Nat.cast_ofNat,Pi.pow_apply,Nat.reduceSub,pow_one]
 field_simp [zp.ne'] <;> ring

/-- Euler rows of the actual Polyakov action above, with the selected
conformal-gauge null constraint. No NG gauge singularity. -/
theorem actual_reduced_EL {r z p q a b:ℝ}(zp:0<z)
 (C:p^2+q^2=1-r^2)
 (A:2*a/z^2-4*p*q/z^3= -2*r/z^2)
 (B:2*b/z^2-4*q^2/z^3= -2*(p^2+q^2+1-r^2)/z^3):
 a+r=2*q*p/z ∧ b= -2*p^2/z:=by
 constructor
 · field_simp [zp.ne'] at A ⊢
   nlinarith only [A]
 · field_simp [zp.ne'] at B ⊢
   nlinarith only [B,C]

/-- Write z=Z u, ε=Z⁻², actual dimensionless central depth Z>0. -/
theorem actual_scaled_EL {Z u us p r a b:ℝ}(Zp:0<Z)(up:0<u)
 (A:a+r=2*(Z*us)*p/(Z*u))(B:Z*b= -2*p^2/(Z*u)):
 a+r=2*us*p/u ∧ b= -2*(Z^2)⁻¹*p^2/u:=by
 constructor
 · rw [A];field_simp [Zp.ne',up.ne'] <;> ring
 · apply (mul_right_cancel₀ Zp.ne')
   calc
    b*Z= -2*p^2/(Z*u):=by rw [mul_comm,B]
    _=(-2*(Z^2)⁻¹*p^2/u)*Z:=by field_simp [Zp.ne',up.ne'] <;> ring

/-- Actual derivative in ε at ε=0 of the scaled u'' row. A smooth
ODE solution with u_0=1 and ρ'_0=cos s supplies the two derivative
premises; mixed derivatives commute in that classical smooth family. -/
theorem actual_u_parameter {u p:ℝ→ℝ}{u1 p1 s:ℝ}(U0:u 0=1)(P0:p 0=cos s)
 (U:HasDerivAt u u1 0)(P:HasDerivAt p p1 0):
 HasDerivAt (fun e:ℝ=> -2*e*(p e)^2/u e) (-2*cos s^2) 0:=by
 have H:=((((hasDerivAt_id (0:ℝ)).const_mul (-2)).mul (P.pow 2)).div U (by rw [U0];norm_num))
 convert H using 1 <;> first | (funext e; simp [Pi.mul_apply,Pi.pow_apply,Pi.div_apply,Pi.sub_apply] <;> ring) | (simp [U0,P0,Pi.mul_apply,Pi.pow_apply] <;> ring)

/-- Actual derivative in ε of ρ''=−ρ+2u_sρ'/u. -/
theorem actual_r_parameter {u v p r:ℝ→ℝ}{u1 v1 p1 r1 s:ℝ}
 (U0:u 0=1)(V0:v 0=0)(P0:p 0=cos s)
 (U:HasDerivAt u u1 0)(V:HasDerivAt v v1 0)
 (P:HasDerivAt p p1 0)(R:HasDerivAt r r1 0):
 HasDerivAt (fun e=>2*(v e)*p e/u e-r e) (-r1+2*v1*cos s) 0:=by
 have H:=((((V.mul P).const_mul 2).div U (by rw [U0];norm_num)).sub R)
 convert H using 1 <;> first | (funext e; simp [Pi.mul_apply,Pi.pow_apply,Pi.div_apply,Pi.sub_apply] <;> ring) | (simp [U0,V0,P0,Pi.mul_apply,Pi.pow_apply] <;> ring)

/-- The explicit first ε variation of the regular flat IVP. -/
def U(s:ℝ):ℝ:= -(s^2+sin s^2)/2
def U1(s:ℝ):ℝ:= -s-sin s*cos s
def R(s:ℝ):ℝ:= -(1/2)*s^2*sin s-(1/4)*s*cos s+(1/4)*sin s*cos s^2
def R1(s:ℝ):ℝ:= -(3/4)*s*sin s-(1/2)*s^2*cos s-(3/4)*sin s^2*cos s

theorem actual_U_jet(s:ℝ):HasDerivAt U (U1 s) s:=by
 have H:=(((hasDerivAt_id s).pow 2).add ((hasDerivAt_sin s).pow 2)).const_mul (-1/2:ℝ)
 convert H using 1 <;> first | (funext x; simp [U,Pi.pow_apply,Pi.add_apply];ring) | (simp [U1,Pi.pow_apply];ring)

theorem actual_U1_jet(s:ℝ):HasDerivAt U1 (-2*cos s^2) s:=by
 have H:=(hasDerivAt_id s).neg.sub ((hasDerivAt_sin s).mul (hasDerivAt_cos s))
 convert H using 1 <;> first | (rfl) | (nlinarith [Real.sin_sq_add_cos_sq s])

theorem actual_R_jet(s:ℝ):HasDerivAt R (R1 s) s:=by
 have I:=hasDerivAt_id s;have S:=hasDerivAt_sin s;have C:=hasDerivAt_cos s
 have H:=((((I.pow 2).mul S).const_mul (-1/2:ℝ)).sub ((I.mul C).const_mul (1/4:ℝ))).add
   ((S.mul (C.pow 2)).const_mul (1/4:ℝ))
 convert H using 1
 · funext x; simp [R,Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply];ring
 · simp [R1,Pi.pow_apply]; nlinarith only [congrArg (fun x:ℝ=>cos s*x) (Real.sin_sq_add_cos_sq s)]

theorem actual_R1_jet(s:ℝ):HasDerivAt R1 (-R s+2*U1 s*cos s) s:=by
 have I:=hasDerivAt_id s;have S:=hasDerivAt_sin s;have C:=hasDerivAt_cos s
 have H:=(((I.mul S).const_mul (-3/4:ℝ)).sub (((I.pow 2).mul C).const_mul (1/2:ℝ))).sub
   ((((S.pow 2).mul C)).const_mul (3/4:ℝ))
 convert H using 1
 · funext x; simp [R1,Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply];ring
 · simp [R,R1,U1,Pi.pow_apply]; nlinarith only [congrArg (fun x:ℝ=>sin s*x) (Real.sin_sq_add_cos_sq s)]

theorem actual_initial : U 0=0 ∧ U1 0=0 ∧ R 0=0 ∧ R1 0=0:=by norm_num [U,U1,R,R1]

theorem actual_endpoint : U (π/2)= -(π^2/8+1/2) ∧ R1 (π/2)= -3*π/8:=by
 constructor <;> simp [U,R1,Real.sin_pi_div_two,Real.cos_pi_div_two] <;> ring

/-- Endpoint smooth-dependence premise: u_e(ε)=u(ε,s_e(ε)),
ρ'_ε(s_e)=0 around s_e(0)=π/2 by local IFT, and u_s(0,s)=0.
Thus u'_e(0)=U(π/2) (the true linearized IVP above, using ordinary
ODE uniqueness). This proves the coefficient of Z(Z−z_D7) exactly. -/
theorem actual_depth_coefficient (ue:ℝ→ℝ)(E0:ue 0=1)
 (E:HasDerivAt ue (U (π/2)) 0):
 Tendsto (fun e:ℝ=>(1-ue e)/e) (𝓝[>] 0) (𝓝 (π^2/8+1/2)):=by
 have E':HasDerivAt ue (-(π^2/8+1/2)) 0 := by simpa only [actual_endpoint.1] using E
 have H:=(hasDerivAt_const (0:ℝ) (1:ℝ)).sub E'
 have T:=H.tendsto_slope_zero_right
 simpa [E0,actual_endpoint.1,div_eq_mul_inv,mul_comm] using T

#print axioms actual_partials
#print axioms actual_momentum_jet
#print axioms actual_reduced_EL
#print axioms actual_u_parameter
#print axioms actual_r_parameter
#print axioms actual_U1_jet
#print axioms actual_R1_jet
#print axioms actual_endpoint
#print axioms actual_depth_coefficient
end AdS5CFT4.Moduli.CoulombRotatingMeson
