import AdS5CFT4.Localization.MassLocalWeak
import AdS5CFT4.Localization.MassLocalMovingPrimary
import AdS5CFT4.Localization.MatrixLoop
/-! # A finite-N mixed integrated coefficient from a separate loop Ward
The degree-one matrix polynomial vector field differentiates the true
Vandermonde and the degree-zero field differentiates the center. This
yields an exact all-rank traceless radial identity without dividing by
an eigenvalue gap. Any normal-ordered primary of charge J whose Euler
lower-degree residue is orthogonal has the universal first mass
coefficient 24 N J ζ(3) times its measured squared norm.
-/
noncomputable section
open Real Filter Finset MvPolynomial
open scoped Topology
namespace AdS5CFT4.Localization.MassLocal
open MatrixStein MatrixLoop MatrixVectorField MassKernel

theorem radial_loop{N:ℕ}(r:Poly N):
    W (T N 2*r)=(N:ℝ)^2*W r+W (MatrixVectorField.V 1 r):=by
  rw [loop N 1 r]
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceSub,T_zero,←map_mul,W_add,W_Cmul]
  ring

theorem center_loop{N:ℕ}(r:Poly N)(H:MatrixVectorField.V 0 r=0):
    W ((T N 1)^2*r)=(N:ℝ)*W r:=by
  rw [pow_two,mul_assoc,loop N 0 (T N 1*r)]
  simp only [sum_range_zero,zero_mul,zero_add,v_mul,H,mul_zero,add_zero,v_T,
    Nat.reduceSub,zero_add,pow_one,one_mul,T_zero,W_Cmul]
  norm_num [W_Cmul]
  rw [←map_natCast (C (R:=ℝ) (σ:=Fin N)) N,W_Cmul]

theorem radial_traceless_loop{N:ℕ}(N0:0<N)(r:Poly N)(H:MatrixVectorField.V 0 r=0):
    W (ChiralQuadratic.poly N*r)=ChiralQuadratic.d N*W r+W (MatrixVectorField.V 1 r):=by
  unfold ChiralQuadratic.poly ChiralQuadratic.c ChiralQuadratic.d
  rw [add_mul,mul_assoc,W_add,W_Cmul,radial_loop,center_loop r H]
  have P:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  field_simp [P] <;> ring

theorem W_sub{N:ℕ}(a b:Poly N):W (a-b)=W a-W b:=by
  rw [show a-b=a+C (-1:ℝ)*b by simp [sub_eq_add_neg], W_add,W_Cmul]
  ring

theorem normal_euler{N J:ℕ}(p:Poly N)(H:W (p*(MatrixVectorField.V 1 p-C (J:ℝ)*p))=0):
    W (MatrixVectorField.V 1 (p*p))=2*(J:ℝ)*W (p*p):=by
  rw [mul_sub,←mul_assoc,mul_comm p (C (J:ℝ)),mul_assoc,W_sub,W_Cmul] at H
  rw [v_mul,W_add,mul_comm (MatrixVectorField.V 1 p) p]
  linarith only [H]

theorem actual_charge_coefficient{N J:ℕ}(N0:0<N)(p:Poly N)
    (neutral:MatrixVectorField.V 0 p=0)(normalEuler:W (p*(MatrixVectorField.V 1 p-C (J:ℝ)*p))=0):
    Tendsto (fun s:ℝ↦localCurvature (p*p) s/s^2) (𝓝[≠] 0)
      (𝓝 (24*N*(J:ℝ)*MassKernel.moment 3*W (p*p))):=by
  have H:=weak_local_covariance N0 (p*p)
  rw [mul_comm (p*p),radial_traceless_loop N0 (p*p) (by rw [v_mul,neutral,zero_mul,mul_zero,add_zero]),
    normal_euler p normalEuler] at H
  convert H using 1
  ring

variable{ι:Type*}[Fintype ι][DecidableEq ι]

/-- Coefficient for the genuinely moving orthogonalized primary, with
finite-rank lower block and all mass derivatives taken before the limit. -/
theorem moving_charge_coefficient{N J:ℕ}(N0:0<N)(B:ι→Poly N)(p:Poly N)
    (O:∀s i,cross B p s 0 i=0)(D:∀s,(gram B s 0).det≠0)
    (neutral:MatrixVectorField.V 0 p=0)(normalEuler:W (p*(MatrixVectorField.V 1 p-C (J:ℝ)*p))=0):
    Tendsto (fun s:ℝ↦deriv (deriv (fun m↦
      localMoment (primary B p s m*primary B p s m) s m)) 0/s^2) (𝓝[≠] 0)
      (𝓝 (24*N*(J:ℝ)*MassKernel.moment 3*W (p*p))):=by
  simp_rw [(primary_actual_second B p _ (O _) (D _)).deriv]
  exact actual_charge_coefficient N0 p neutral normalEuler

#print axioms radial_traceless_loop
#print axioms actual_charge_coefficient
#print axioms moving_charge_coefficient
end AdS5CFT4.Localization.MassLocal
