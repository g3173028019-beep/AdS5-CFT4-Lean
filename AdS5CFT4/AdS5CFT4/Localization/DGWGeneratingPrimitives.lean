import AdS5CFT4.Localization.DGWGeneratingChart
/-! # Real endpoint primitives after the DGW change of variables
The ordinary even kernel and the distinct inverse-root weight have
actual finite-endpoint antiderivatives. The odd component of the
original chart measure vanishes by reflected interval integration,
not by a formal odd-integrand assumption on a nonsymmetric domain.
-/
noncomputable section
open Real MeasureTheory Set
namespace AdS5CFT4.Localization.DGWGeneratingAlgebra
def R(z u:ℝ):ℝ:= -u+4*u^3/3-z*u^5/3
def R1(z u:ℝ):ℝ:= -1+4*u^2-5*z*u^4/3
def prim(z u:ℝ):ℝ:=R z u*(K z u)^(-5/2:ℝ)
def primW(z u:ℝ):ℝ:= -u*(1-u^2)^(3/2:ℝ)*(K z u)^(-5/2:ℝ)

theorem K_D(z u:ℝ):HasDerivAt (K z) (-2*z*u) u:=by
  have I:=hasDerivAt_id' u
  apply (((I.pow 2).const_mul z).const_sub 1).congr_deriv
  ring
theorem R_D(z u:ℝ):HasDerivAt (R z) (R1 z u) u:=by
  have I:=hasDerivAt_id' u
  have E:=((I.fun_neg).fun_add (((I.pow 3).const_mul 4).div_const 3)).fun_sub (((I.pow 5).const_mul z).div_const 3)
  apply E.congr_deriv
  unfold R1
  ring
theorem prim_D{z u:ℝ}(H:0<K z u):
    HasDerivAt (prim z) (kernel z u) u:=by
  have W0:HasDerivAt (fun x↦(K z x)^(-5/2:ℝ)) ((-2*z*u)*(-5/2)*(K z u)^(-5/2-1:ℝ)) u:=
    (K_D z u).rpow_const (Or.inl H.ne')
  apply ((R_D z u).fun_mul W0).congr_deriv
  unfold kernel
  rw [show (-5/2-1:ℝ)= -7/2 by ring,show (-5/2:ℝ)=(-7/2)+1 by ring,Real.rpow_add H,Real.rpow_one]
  unfold R R1 M K
  ring
theorem primW_D{z u:ℝ}(H:0<K z u)(U:0<1-u^2):
    HasDerivAt (primW z) (weighted z u) u:=by
  have I:=hasDerivAt_id' u
  have D1:HasDerivAt (fun x:ℝ↦1-x^2) (-2*u) u:=by
    apply ((I.pow 2).const_sub 1).congr_deriv
    ring
  have D2:HasDerivAt (fun x:ℝ↦(1-x^2)^(3/2:ℝ)) ((-2*u)*(3/2)*(1-u^2)^(3/2-1:ℝ)) u:=
    D1.rpow_const (Or.inl U.ne')
  have D3:HasDerivAt (fun x↦(K z x)^(-5/2:ℝ)) ((-2*z*u)*(-5/2)*(K z u)^(-5/2-1:ℝ)) u:=
    (K_D z u).rpow_const (Or.inl H.ne')
  apply (((I.fun_neg).fun_mul D2).fun_mul D3).congr_deriv
  unfold weighted kernel
  rw [sqrt_eq_rpow,show (3/2-1:ℝ)=1/2 by ring,show (-5/2-1:ℝ)= -7/2 by ring,
    show (3/2:ℝ)=1/2+1 by ring,Real.rpow_add U,Real.rpow_one]
  rw [show (-5/2:ℝ)=(-7/2)+1 by ring,Real.rpow_add H,Real.rpow_one]
  unfold M K
  ring

theorem kernel_cont{z:ℝ}(Z:0≤z)(Z1:z<1):ContinuousOn (kernel z) (Icc (-1:ℝ) 1):=by
  intro u U
  have H:=K_pos Z Z1 U
  have Kc:ContinuousAt (K z) u:=by unfold K;fun_prop
  have Wc:ContinuousAt (fun x↦(K z x)^(-7/2:ℝ)) u:=Kc.rpow_const (Or.inl H.ne')
  have Mc:ContinuousAt (M z) u:=by unfold M;fun_prop
  exact (Mc.mul Wc).continuousWithinAt
theorem weight_cont{z:ℝ}(Z:0≤z)(Z1:z<1):ContinuousOn (weighted z) (Icc (-1:ℝ) 1):=by
  apply ContinuousOn.mul _ (kernel_cont Z Z1)
  fun_prop
theorem prim_cont{z:ℝ}(Z:0≤z)(Z1:z<1):ContinuousOn (prim z) (Icc (-1:ℝ) 1):=by
  intro u U
  exact (prim_D (K_pos Z Z1 U)).continuousAt.continuousWithinAt
theorem primW_cont{z:ℝ}(Z:0≤z)(Z1:z<1):ContinuousOn (primW z) (Icc (-1:ℝ) 1):=by
  intro u U
  have H:=K_pos Z Z1 U
  have Kc:ContinuousAt (K z) u:=by unfold K;fun_prop
  have Wc:ContinuousAt (fun x↦(K z x)^(-5/2:ℝ)) u:=Kc.rpow_const (Or.inl H.ne')
  have V:ContinuousAt (fun x:ℝ↦(1-x^2)^(3/2:ℝ)) u:=
    (by fun_prop : ContinuousAt (fun x:ℝ↦1-x^2) u).rpow_const (Or.inr (by norm_num))
  exact ((continuousAt_id.fun_neg.mul V).mul Wc).continuousWithinAt
theorem eval_kernel{z:ℝ}(Z:0≤z)(Z1:z<1):
    (∫u in (-1:ℝ)..1,kernel z u)=2/3*(A z)^(-3/2:ℝ):=by
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f:=prim z) (f':=kernel z) (by norm_num : (-1:ℝ)≤1) (prim_cont Z Z1)
      (fun u U↦prim_D (K_pos Z Z1 ⟨U.1.le,U.2.le⟩))
      ((kernel_cont Z Z1).intervalIntegrable_of_Icc (by norm_num))
  rw [E]
  have H:0<A z:=by unfold A;linarith
  have Q:K z 1=A z:=by unfold K A;ring
  have S:K z (-1)=A z:=by unfold K A;ring
  have J:R z 1=A z/3:=by unfold R A;ring
  have L:R z (-1)= -(A z/3):=by unfold R A;ring
  unfold prim;rw [Q,S,J,L]
  rw [show (-3/2:ℝ)=(-5/2)+1 by ring,Real.rpow_add H,Real.rpow_one]
  ring
theorem eval_weighted{z:ℝ}(Z:0≤z)(Z1:z<1):
    (∫u in (-1:ℝ)..1,weighted z u)=0:=by
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f:=primW z) (f':=weighted z) (by norm_num : (-1:ℝ)≤1) (primW_cont Z Z1)
      (fun u U↦primW_D (K_pos Z Z1 ⟨U.1.le,U.2.le⟩)
        (by nlinarith [mul_pos (show 0<u+1 by linarith [U.1]) (show 0<1-u by linarith [U.2])]))
      ((weight_cont Z Z1).intervalIntegrable_of_Icc (by norm_num))
  rw [E]
  norm_num [primW,Real.zero_rpow (by norm_num : (3/2:ℝ)≠0)]
theorem odd_vanish{z:ℝ}(Z:0≤z)(Z1:z<1):
    (∫u in (-1:ℝ)..1,u*kernel z u)=0:=by
  have H:=intervalIntegral.integral_comp_neg (f:=fun u↦u*kernel z u) (a:=(-1:ℝ)) (b:=1)
  have E:(fun u↦(-u)*kernel z (-u))=fun u:ℝ↦ -(u*kernel z u):=by
    funext u
    have N:kernel z (-u)=kernel z u:=by unfold kernel M K;ring_nf
    rw [N];ring
  rw [E,intervalIntegral.integral_neg] at H
  norm_num at H
  linarith
#print axioms prim_D
#print axioms primW_D
#print axioms eval_kernel
#print axioms eval_weighted
#print axioms odd_vanish
end AdS5CFT4.Localization.DGWGeneratingAlgebra
