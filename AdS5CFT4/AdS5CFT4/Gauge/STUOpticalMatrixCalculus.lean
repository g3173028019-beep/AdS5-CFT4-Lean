import AdS5CFT4.Gauge.STUOpticalMatrixStatic
/-! Finite physical 3×3 matrix calculus for the static transfer:
actual derivative of the inverse and of a matrix applied to a
varying vector. No assumption that the matrices commute. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUOptical
open Real Complex Matrix Set Finset
open scoped BigOperators
abbrev CMat:=Matrix I I ℂ
abbrev CVector:=I→ℂ
def cmat(M:Mat):CMat:=fun i j=>(M i j:ℂ)
theorem cmat_mul(M N:Mat):cmat (M*N)=cmat M*cmat N:=by
  ext i j
  simp [cmat,Matrix.mul_apply]
theorem cmat_one:cmat (1:Mat)=1:=by
  ext i j;by_cases H:i=j <;>simp [cmat,Matrix.one_apply,H]
theorem cmat_transpose(M:Mat):cmat Mᵀ=(cmat M)ᵀ:=rfl
theorem cmat_inv(P:Params){u:ℝ}(hu:u∈Set.Icc 0 1):
    cmat (S P u)*cmat (Sinv P u)=1 ∧ cmat (Sinv P u)*cmat (S P u)=1:=by
  rw [←cmat_mul,←cmat_mul,(both_inverse P hu).1,(both_inverse P hu).2,cmat_one];exact ⟨rfl,rfl⟩
theorem matVec_jet{M:ℝ→CMat}{MD:CMat}{Y:ℝ→CVector}{YD:CVector}{u:ℝ}
    (A:∀i j,HasDerivAt (fun t=>M t i j) (MD i j) u)
    (B:∀j,HasDerivAt (fun t=>Y t j) (YD j) u)(i:I):
    HasDerivAt (fun t=>(M t *ᵥ Y t) i) ((MD*ᵥY u+M u*ᵥ YD) i) u:=by
  have E:=(((A i 0).fun_mul (B 0)).add ((A i 1).fun_mul (B 1))).add ((A i 2).fun_mul (B 2))
  unfold Matrix.mulVec dotProduct
  simp only [Fin.sum_univ_three,Pi.add_apply]
  apply E.congr_deriv
  ring
def vD(P:Params)(u:ℝ)(i:I):ℝ:=b P i*P.h^2*u/(Hb P u i)^2
def denD(P:Params)(u:ℝ):ℝ:= -∑i:I,b P i*vD P u i
theorem den_jet(P:Params)(u:ℝ):HasDerivAt (den P) (denD P u) u:=by
  unfold den denD vD
  simp only [Fin.sum_univ_three]
  exact ((((v_jet P u 0).const_mul (b P 0)).add ((v_jet P u 1).const_mul (b P 1))).add
    ((v_jet P u 2).const_mul (b P 2))).const_sub 1
def SinvD(P:Params)(u:ℝ):Mat:=fun i j=>(vD P u i*b P j*den P u-v P u i*b P j*denD P u)/(den P u)^2
theorem Sinv_jet(P:Params){u:ℝ}(hu:u∈Set.Icc 0 1)(i j:I):
    HasDerivAt (fun t=>Sinv P t i j) (SinvD P u i j) u:=by
  unfold Sinv SinvD vD
  convert ((((v_jet P u i).mul_const (b P j)).div (den_jet P u)
    (den_pos P hu).ne').const_add ((1:Mat) i j)) using 1 <;> first | rfl | ring
def Kmat(P:Params)(u:ℝ):CMat:=Matrix.diagonal (fun i=>(STURCurrentMode.K P.Q P.h u i:ℂ))
def alphamat(P:Params)(u:ℝ):CMat:=Matrix.diagonal (fun i=>(STURCurrentMode.α P.Q P.h u i:ℂ))
def massmat(P:Params)(u:ℝ):CMat:=fun i j=>(mass P.Q P.h u*b P i*b P j:ℝ)
def Sflux(P:Params)(u:ℝ):CMat:=Kmat P u*cmat (SD P u)
theorem Sflux_entries(P:Params)(u:ℝ)(i j:I):
    Sflux P u i j=(STURCurrentMode.K P.Q P.h u i*SD P u i j:ℝ):=by
  unfold Sflux Kmat
  rw [Matrix.diagonal_mul]
  simp [cmat]
theorem Sflux_jet(P:Params){u:ℝ}(hu:0<u)(i j:I):
    HasDerivAt (fun t=>Sflux P t i j) ((massmat P u*cmat (S P u)) i j) u:=by
  have A:((massmat P u*cmat (S P u)) i j)=
      (mass P.Q P.h u*b P i*(∑l:I,b P l*S P u l j):ℝ):=by
    rw [Matrix.mul_apply]
    simp [massmat,cmat,Fin.sum_univ_three]
    ring
  simp_rw [Sflux_entries]
  rw [A]
  exact (actual_static_equation P hu i j).ofReal_comp
theorem K_symm(P:Params){u:ℝ}(hu:0<u):
    (cmat (S P u))ᵀ*Kmat P u*cmat (SD P u)=
    (cmat (SD P u))ᵀ*Kmat P u*cmat (S P u):=by
  ext i j
  unfold Kmat
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,cmat] -- use the two weighted sums
  exact_mod_cast actual_static_symmetry P hu i j
theorem alpha_read(P:Params){u:ℝ}(hu:0<u)(i:I):STURCurrentMode.α P.Q P.h u i=weightBar P u i/u:=by
  rw [weightBar_actual,←STURCurrentMode.αbar_actual P.Q P.h hu.ne' i]
  field_simp [hu.ne']
theorem alpha_symm(P:Params){u:ℝ}(hu:0<u):
    (cmat (S P u))ᵀ*alphamat P u*cmat (SD P u)=
    (cmat (SD P u))ᵀ*alphamat P u*cmat (S P u):=by
  ext i j
  have L(l:I):S P u l i*STURCurrentMode.α P.Q P.h u l*SD P u l j=
      (S P u l i*weightBar P u l*SD P u l j)/u:=by rw [alpha_read P hu];ring
  have R(l:I):SD P u l i*STURCurrentMode.α P.Q P.h u l*S P u l j=
      (SD P u l i*weightBar P u l*S P u l j)/u:=by rw [alpha_read P hu];ring
  unfold alphamat
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,cmat]
  have E:=weighted_static_symmetry P u i j
  exact_mod_cast (show ∑l:I,S P u l i*STURCurrentMode.α P.Q P.h u l*SD P u l j=
      ∑l:I,SD P u l i*STURCurrentMode.α P.Q P.h u l*S P u l j by
    simp_rw [L,R,←Finset.sum_div];rw [E])
theorem transformed_alpha(P:Params){u:ℝ}(hu:0<u):
    (cmat (S P u))ᵀ*alphamat P u*cmat (S P u)=((u:ℂ)⁻¹)•cmat (Abar P u):=by
  ext i j
  unfold alphamat
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,cmat,Matrix.smul_apply,smul_eq_mul]
  rw [Abar_entries]
  have H(l:I):S P u l i*STURCurrentMode.α P.Q P.h u l*S P u l j=
      (S P u l i*weightBar P u l*S P u l j)/u:=by rw [alpha_read P hu];ring
  simp only [←Complex.ofReal_mul,←Complex.ofReal_sum]
  simp_rw [H]
  rw [←Finset.sum_div]
  push_cast;ring
theorem transformed_K(P:Params){u:ℝ}(hu:0<u):
    (cmat (S P u))ᵀ*Kmat P u*cmat (S P u)=
      ((black P.Q P.h u:ℂ)/(u:ℂ))•cmat (Abar P u):=by
  ext i j
  unfold Kmat
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,cmat,Matrix.smul_apply,smul_eq_mul]
  rw [Abar_entries]
  have H(l:I):S P u l i*STURCurrentMode.K P.Q P.h u l*S P u l j=
      black P.Q P.h u/u*(S P u l i*weightBar P u l*S P u l j):=by rw [K_read P hu];ring
  simp only [←Complex.ofReal_mul,←Complex.ofReal_sum]
  simp_rw [H,←Finset.mul_sum]
  push_cast
  rfl
#print axioms Sflux_jet
#print axioms K_symm
#print axioms alpha_symm
#print axioms transformed_alpha
end AdS5CFT4.Gauge.STUOptical
