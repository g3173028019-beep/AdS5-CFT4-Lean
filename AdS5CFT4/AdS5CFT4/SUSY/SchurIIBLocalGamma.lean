import AdS5CFT4.SUSY.SchurS5Connection
/-! The oriented local AdS5 and S5 tangent Clifford factors used in
the linear dilatino equation. At the real north pole x=e₀, the ordered
S5 tangent frame is e₁,…,e₅. Intrinsic skew Clifford becomes the
Hermitian Euclidean factor τ=i c on the positive half. Lorentz time
uses -i times the first Euclidean gamma (mostly plus convention). -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.IIBSpin
open SphereSpin SchurKK
abbrev M:=SchurKK.Mat
def scaleA(j:Fin 5):ℂ:=if j=0 then -Complex.I else 1
def ga(j:Fin 5):M:=scaleA j • Γ j
def τ(j:Fin 5):M:=Fin.lastCases (-Γ 0) (fun i=>Complex.I • (Γ 0*Γ i.succ)) j
lemma τ_last:τ (Fin.last 4)= -Γ 0:=by exact Fin.lastCases_last
lemma τ_cast(i:Fin 4):τ i.castSucc=Complex.I • (Γ 0*Γ i.succ):=by simp [τ]
def north:Vec:=axis 0
def upper(A:Mat6):M:=A.submatrix Sum.inl Sum.inl
theorem τ_north(j:Fin 5):
 τ j = upper (Complex.I • c north (axis j.succ)):=by
 rw [north,c,slash_axis,slash_axis]
 rw [show (0:Fin 6)=(0:Fin 5).castSucc from rfl,gamma_cast]
 refine Fin.lastCases ?_ (fun i=>?_) j
 · rw [τ_last,show (Fin.last 4).succ=Fin.last 5 from rfl,gamma_last]
   ext a b; simp [upper,lift,sixth,Matrix.fromBlocks_multiply,←mul_assoc,Complex.I_mul_I]
 · rw [τ_cast,show i.castSucc.succ=i.succ.castSucc from rfl,gamma_cast]
   ext a b; simp [upper,lift,Matrix.fromBlocks_multiply]
lemma euclid_volume:Γ 0*Γ 1*Γ 2*Γ 3*Γ 4= -(1:M):=by
 simp [Γ,radial,off,fourth,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one,
      Matrix.fromBlocks_neg,sig,pauli,smul_mul_assoc,mul_smul_comm,smul_smul]
 ext a b
 rcases a with a|a <;>rcases b with b|b <;>fin_cases a <;>fin_cases b <;>
  norm_num [Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,Complex.I_mul_I]
theorem ga_cliff(i j:Fin 5):
 ga i*ga j+ga j*ga i=if i=j then (if i=0 then (-2:ℂ) else 2) • (1:M) else 0:=by
 simp only [ga,smul_mul_assoc,mul_smul_comm,smul_smul]
 rw [mul_comm (scaleA j) (scaleA i),←smul_add,SchurKK.gamma_cliff]
 by_cases H:i=j
 · subst j;rw [if_pos rfl,smul_smul]
   by_cases E:i=0 <;>simp [scaleA,E,Complex.I_mul_I,mul_assoc,←mul_assoc]
 · simp [H]
lemma τ_pair (i j:Fin 4):
 τ i.castSucc*τ j.castSucc=Γ i.succ*Γ j.succ:=by
 have H: i.succ≠(0:Fin 5):=Fin.succ_ne_zero i
 rw [τ_cast,τ_cast,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I]
 rw [show (Γ 0*Γ i.succ)*(Γ 0*Γ j.succ)=Γ 0*(Γ i.succ*Γ 0)*Γ j.succ by noncomm_ring,
     SchurKK.gamma_anti H,mul_neg,←mul_assoc,SchurKK.gamma_square,one_mul,neg_mul,neg_smul,one_smul,neg_neg]
theorem ga_volume:ga 0*ga 1*ga 2*ga 3*ga 4=Complex.I • (1:M):=by
 have H0:ga 0=(-Complex.I) • Γ 0:=by simp [ga,scaleA]
 have H1:ga 1=Γ 1:=by simp [ga,scaleA]
 have H2:ga 2=Γ 2:=by simp [ga,scaleA]
 have H3:ga 3=Γ 3:=by simp [ga,scaleA]
 have H4:ga 4=Γ 4:=by simp [ga,scaleA]
 rw [H0,H1,H2,H3,H4]
 rw [neg_smul,neg_mul,neg_mul,neg_mul,neg_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,euclid_volume,smul_neg,neg_neg]
theorem tau_volume:τ 0*τ 1*τ 2*τ 3*τ 4=1:=by
 have H01:τ 0*τ 1=Γ 1*Γ 2:=τ_pair (0:Fin 4) (1:Fin 4)
 have H23:τ 2*τ 3=Γ 3*Γ 4:=τ_pair (2:Fin 4) (3:Fin 4)
 have H4:τ 4= -Γ 0:=τ_last
 rw [show τ 0*τ 1*τ 2*τ 3*τ 4=(τ 0*τ 1)*(τ 2*τ 3)*τ 4 by noncomm_ring,H01,H23,H4,mul_neg]
 have P(i j:Fin 4):(Γ i.succ*Γ j.succ)*Γ 0=Γ 0*(Γ i.succ*Γ j.succ):=by
  rw [mul_assoc,SchurKK.gamma_anti (Fin.succ_ne_zero j),mul_neg,←mul_assoc,
      SchurKK.gamma_anti (Fin.succ_ne_zero i),neg_mul,neg_neg,mul_assoc]
 have E:(Γ 1*Γ 2)*(Γ 3*Γ 4)*Γ 0=Γ 0*Γ 1*Γ 2*Γ 3*Γ 4:=by
  rw [mul_assoc,show (Γ 3*Γ 4)*Γ 0=Γ 0*(Γ 3*Γ 4) from P 2 3,
      ←mul_assoc,show (Γ 1*Γ 2)*Γ 0=Γ 0*(Γ 1*Γ 2) from P 0 1]
  noncomm_ring
 rw [E,euclid_volume,neg_neg]
theorem tau_cliff(i j:Fin 5):
 τ i*τ j+τ j*τ i=if i=j then (2:ℂ) • (1:M) else 0:=by
 refine Fin.lastCases ?_ (fun i=>?_) i <;>refine Fin.lastCases ?_ (fun j=>?_) j
 · rw [τ_last,if_pos rfl];simp [SchurKK.gamma_square,two_smul]
 · rw [τ_last,τ_cast,if_neg (Ne.symm (Fin.castSucc_ne_last j))]
   have E:Γ 0*(Γ 0*Γ j.succ)=Γ j.succ:=by rw [←mul_assoc,SchurKK.gamma_square,one_mul]
   have F:Γ 0*Γ j.succ*Γ 0= -Γ j.succ:=by rw [mul_assoc,SchurKK.gamma_anti (Fin.succ_ne_zero j),mul_neg,←mul_assoc,SchurKK.gamma_square,one_mul]
   simp [neg_mul,mul_neg,mul_smul_comm,smul_mul_assoc,E,F]
 · rw [add_comm,τ_last,τ_cast,if_neg (Fin.castSucc_ne_last i)]
   have E:Γ 0*(Γ 0*Γ i.succ)=Γ i.succ:=by rw [←mul_assoc,SchurKK.gamma_square,one_mul]
   have F:Γ 0*Γ i.succ*Γ 0= -Γ i.succ:=by rw [mul_assoc,SchurKK.gamma_anti (Fin.succ_ne_zero i),mul_neg,←mul_assoc,SchurKK.gamma_square,one_mul]
   simp [neg_mul,mul_neg,mul_smul_comm,smul_mul_assoc,E,F]
 · rw [τ_pair,τ_pair,SchurKK.gamma_cliff]
   simp
#print axioms tau_cliff
#print axioms τ_north
#print axioms ga_cliff
#print axioms ga_volume
#print axioms tau_volume
end AdS5CFT4.SUSY.IIBSpin
