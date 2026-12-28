import AdS5CFT4.Localization.MassLocalRadial
/-! # Explicit charge-four radial primary with true lower mixing
This is the selected double-trace (Tr φ²)² tower, not a claim that
all charge-four primaries equal the single-particle trace. Subtract
both true lower sphere operators, compute their nondegenerate Gram
matrix and the measured norm independently, and then take the mass
curvature of the genuinely moving primary.
-/
noncomputable section
open Real Filter Finset Matrix MvPolynomial
open scoped Topology Matrix
namespace AdS5CFT4.Localization.MassLocal
open MatrixStein ChiralQuadratic

def p4(N:ℕ):Poly N:=(Qp N)^2+C (-(2*(d N+2)))*Qp N+C (d N*(d N+2))*1

def lower4(N:ℕ)(i:Fin 2):Poly N:=if i=0 then 1 else Qp N

theorem p4_orthogonal{N:ℕ}(N0:0<N):
    W (p4 N)=0 ∧ W (p4 N*Qp N)=0:=by
  obtain ⟨A,B,C0,D⟩:=radial_moments N0
  constructor
  · unfold p4
    rw [W_add,W_add,W_Cmul,W_Cmul,W_one,A,B]
    ring
  · have E:p4 N*Qp N=(Qp N)^3+C (-(2*(d N+2)))*(Qp N)^2+C (d N*(d N+2))*Qp N:=by
      unfold p4;ring
    rw [E,W_add,W_add,W_Cmul,W_Cmul,A,B,C0]
    ring

theorem p4_norm{N:ℕ}(N0:0<N):W (p4 N*p4 N)=8*d N*(d N+2):=by
  obtain ⟨A,B,C0,D⟩:=radial_moments N0
  obtain ⟨E,F⟩:=p4_orthogonal N0
  have X:p4 N*p4 N=p4 N*(Qp N)^2+C (-(2*(d N+2)))*(p4 N*Qp N)+C (d N*(d N+2))*p4 N:=by
    unfold p4
    ring
  have Y:p4 N*(Qp N)^2=(Qp N)^4+C (-(2*(d N+2)))*(Qp N)^3+C (d N*(d N+2))*(Qp N)^2:=by
    unfold p4;ring
  rw [X,W_add,W_add,W_Cmul,W_Cmul,E,F,mul_zero,mul_zero,add_zero,add_zero,Y,W_add,W_add,W_Cmul,W_Cmul,B,C0,D]
  ring

theorem p4_center{N:ℕ}(N0:0<N):MatrixVectorField.V 0 (p4 N)=0:=by
  unfold p4
  rw [eul_add,eul_add,eul_Cmul,eul_Cmul,eul_power_zero N0 2,eul_Q_zero N0,MatrixVectorField.v_one]
  simp

theorem p4_euler_residue(N:ℕ):
    MatrixVectorField.V 1 (p4 N)-C (4:ℝ)*p4 N=C (4*(d N+2))*Qp N+C (-(4*d N*(d N+2)))*1:=by
  conv_lhs => unfold p4
  rw [eul_add,eul_add,eul_Cmul,eul_Cmul,eul_power_one N 2,eul_Q_one,MatrixVectorField.v_one]
  norm_num
  simp only [map_mul,map_add,map_neg,map_ofNat]
  ring

theorem p4_normalEuler{N:ℕ}(N0:0<N):
    W (p4 N*(MatrixVectorField.V 1 (p4 N)-C (4:ℝ)*p4 N))=0:=by
  obtain ⟨E,F⟩:=p4_orthogonal N0
  rw [p4_euler_residue]
  have X:p4 N*(C (4*(d N+2))*Qp N+C (-(4*d N*(d N+2)))*1)=
    C (4*(d N+2))*(p4 N*Qp N)+C (-(4*d N*(d N+2)))*p4 N:=by ring
  rw [X,W_add,W_Cmul,W_Cmul,E,F,mul_zero,mul_zero,add_zero]

theorem lower4_orthogonal{N:ℕ}(N0:0<N)(s:ℝ)(i:Fin 2):
    cross (lower4 N) (p4 N) s 0 i=0:=by
  rw [cross,localMoment_zero,measured_read]
  fin_cases i
  · simpa [lower4] using (p4_orthogonal N0).1
  · simpa [lower4,mul_comm (p4 N) (Qp N)] using (p4_orthogonal N0).2

theorem lower4_det{N:ℕ}(N0:0<N)(s:ℝ):(gram (lower4 N) s 0).det=2*d N:=by
  obtain ⟨A,B,C0,D⟩:=radial_moments N0
  rw [Matrix.det_fin_two]
  simp [gram,lower4,localMoment_zero,measured_read,W_one,A,←pow_two,B]
  ring

theorem lower4_det_nonzero{N:ℕ}(N2:2≤N)(s:ℝ):(gram (lower4 N) s 0).det≠0:=by
  rw [lower4_det (by omega:0<N)]
  have H:(2:ℝ)≤N:=by exact_mod_cast N2
  unfold d
  have P:0<(N:ℝ)^2-1:=by nlinarith
  positivity

theorem actual_charge_four{N:ℕ}(N2:2≤N):
    Tendsto (fun s:ℝ↦deriv (deriv (fun m↦localMoment
      (primary (lower4 N) (p4 N) s m*primary (lower4 N) (p4 N) s m) s m)) 0/s^2)
      (𝓝[≠] 0) (𝓝 (768*N*MassKernel.moment 3*d N*(d N+2))):=by
  have N0:0<N:=by omega
  have O:=moving_charge_coefficient (J:=4) N0 (lower4 N) (p4 N)
    (lower4_orthogonal N0) (lower4_det_nonzero N2) (p4_center N0) (p4_normalEuler N0)
  rw [p4_norm N0] at O
  convert O using 1
  norm_num
  ring

#print axioms p4_norm
#print axioms lower4_det
#print axioms actual_charge_four
end AdS5CFT4.Localization.MassLocal
