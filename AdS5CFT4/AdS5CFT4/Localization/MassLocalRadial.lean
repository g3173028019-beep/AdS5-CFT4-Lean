import AdS5CFT4.Localization.MassLocalEuler
/-! # Traceless Cartan radial moments from the original matrix loop equation
For Q=Tr(A₀²), center differentiation is zero and Euler weight is two.
Thus its true Cartan Weyl moments obey χ²_(N²−1) recurrence without
assuming an independent eigenvalue measure or importing an unproved
radial change of variables. This supplies actual higher charge examples.
-/
noncomputable section
open Real Finset MvPolynomial
namespace AdS5CFT4.Localization.MassLocal
open MatrixStein MatrixLoop MatrixVectorField ChiralQuadratic

abbrev Qp(N:ℕ):Poly N:=ChiralQuadratic.poly N

theorem eul_add{N:ℕ}(k:ℕ)(a b:Poly N):MatrixVectorField.V k (a+b)=MatrixVectorField.V k a+MatrixVectorField.V k b:=by
  simp only [MatrixVectorField.V,map_add,mul_add,sum_add_distrib]
theorem eul_C{N:ℕ}(k:ℕ)(a:ℝ):MatrixVectorField.V k (C a:Poly N)=0:=by
  simp [MatrixVectorField.V,pderiv_C]
theorem eul_Cmul{N:ℕ}(k:ℕ)(a:ℝ)(p:Poly N):
    MatrixVectorField.V k (C a*p)=C a*MatrixVectorField.V k p:=by
  rw [v_mul,eul_C,zero_mul,zero_add]

theorem eul_Q_zero{N:ℕ}(N0:0<N):MatrixVectorField.V 0 (Qp N)=0:=by
  unfold Qp ChiralQuadratic.poly ChiralQuadratic.c
  rw [eul_add,eul_Cmul,pow_two,v_mul,v_T,v_T]
  change (2:Poly N)*T N 1+C (-(1/(N:ℝ)))*((1:Poly N)*T N 0*T N 1+T N 1*((1:Poly N)*T N 0))=0
  rw [T_zero]
  have H:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  have I:(C (-(1/(N:ℝ))):Poly N)*C (N:ℝ)=-1:=by
    rw [←map_mul,show -(1/(N:ℝ))*(N:ℝ)= -1 by field_simp [H],map_neg,map_one]
  calc
    _=2*T N 1+2*((C (-(1/(N:ℝ))):Poly N)*C (N:ℝ))*T N 1:=by ring
    _=0:=by rw [I];ring

theorem eul_Q_one(N:ℕ):MatrixVectorField.V 1 (Qp N)=C 2*Qp N:=by
  unfold Qp ChiralQuadratic.poly
  rw [eul_add,eul_Cmul,pow_two,v_mul,v_T,v_T]
  rw [show (C (2:ℝ):Poly N)=2 from map_ofNat _ _]
  norm_num
  ring

theorem eul_power_zero{N:ℕ}(N0:0<N)(k:ℕ):MatrixVectorField.V 0 ((Qp N)^k)=0:=by
  induction k with
  | zero => simp [v_one]
  | succ k ih => rw [pow_succ,v_mul,ih,eul_Q_zero N0,zero_mul,mul_zero,add_zero]

theorem eul_power_one(N k:ℕ):MatrixVectorField.V 1 ((Qp N)^k)=C (2*(k:ℝ))*(Qp N)^k:=by
  induction k with
  | zero=>simp [v_one]
  | succ k ih=>
    rw [pow_succ,v_mul,ih,eul_Q_one]
    push_cast
    simp only [mul_add,map_add,map_mul,map_one]
    ring

theorem true_radial_recurrence{N:ℕ}(N0:0<N)(k:ℕ):
    W ((Qp N)^(k+1))=(d N+2*k)*W ((Qp N)^k):=by
  rw [pow_succ',radial_traceless_loop N0 ((Qp N)^k) (eul_power_zero N0 k),eul_power_one,W_Cmul]
  ring

theorem radial_moments{N:ℕ}(N0:0<N):
    W (Qp N)=d N ∧ W ((Qp N)^2)=d N*(d N+2) ∧
    W ((Qp N)^3)=d N*(d N+2)*(d N+4) ∧ W ((Qp N)^4)=d N*(d N+2)*(d N+4)*(d N+6):=by
  have A:=true_radial_recurrence N0 0
  norm_num [W_one] at A
  have B:=true_radial_recurrence N0 1
  norm_num only [Nat.cast_one,pow_one] at B
  have C0:=true_radial_recurrence N0 2
  have D:=true_radial_recurrence N0 3
  refine ⟨A,?_,?_,?_⟩ <;> norm_num at B C0 D ⊢
  · rw [B,A]
    ring
  · rw [C0,B,A]
    ring
  · rw [D,C0,B,A]
    ring

#print axioms true_radial_recurrence
#print axioms radial_moments
end AdS5CFT4.Localization.MassLocal
