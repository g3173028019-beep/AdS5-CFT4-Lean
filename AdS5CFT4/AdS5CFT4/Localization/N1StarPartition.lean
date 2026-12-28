import AdS5CFT4.Localization.N1StarVacuum
import Mathlib.Data.Matrix.Block
/-! # Actual block vacua and finite-rank critical values
Use a dependent finite index of block labels and actual internal
color indices. Each block can have arbitrary positive integer
dimension. Every such partition gives a genuine stationary
zero-classical-energy traceless vacuum, with superpotential value
the sum of finite-spin critical values. This is an existence
construction for all partitions, not a classification of all orbits
or a quantum vacuum count.
-/
noncomputable section
open Matrix Finset
namespace AdS5CFT4.Localization.N1StarPartition
open N1StarVacuum
variable {ι:Type*}[Fintype ι][DecidableEq ι]
variable (d:ι→ℕ)
abbrev Idx:=Σi:ι,Fin (d i)
abbrev BlockMat:=Matrix (Idx d) (Idx d) ℂ
abbrev BlockFamily:=∀i:ι,RankJumpNahm.M (d i)
def block(A:BlockFamily d):BlockMat d:=Matrix.blockDiagonal' A
theorem block_add(A B:BlockFamily d):block d (fun i↦A i+B i)=block d A+block d B:=
  Matrix.blockDiagonal'_add A B
theorem block_sub(A B:BlockFamily d):block d (fun i↦A i-B i)=block d A-block d B:=
  Matrix.blockDiagonal'_sub A B
theorem block_mul(A B:BlockFamily d):block d (fun i↦A i*B i)=block d A*block d B:=
  Matrix.blockDiagonal'_mul A B
theorem block_smul(c:ℂ)(A:BlockFamily d):block d (fun i↦c • A i)=c • block d A:=
  Matrix.blockDiagonal'_smul c A
theorem block_adj(A:BlockFamily d):block d (fun i↦(A i)ᴴ)=(block d A)ᴴ:=
  (Matrix.blockDiagonal'_conjTranspose A).symm
theorem block_zero:block d (fun i↦(0:RankJumpNahm.M (d i)))=0:=
  Matrix.blockDiagonal'_zero
theorem block_trace(A:BlockFamily d):trace (block d A)=∑i:ι,trace (A i):=
  Matrix.trace_blockDiagonal' A
def X(c:ℂ):BlockFamily d:=fun i↦chiral c (RankJumpNahm.X (d i))
def Y(c:ℂ):BlockFamily d:=fun i↦chiral c (RankJumpNahm.Y (d i))
def Z(c:ℂ):BlockFamily d:=fun i↦chiral c (RankJumpNahm.Z (d i))
theorem exact_F(c:ℂ)(A B C:BlockFamily d):
    N1StarPotential.F c (block d A) (block d B) (block d C)=
      block d (fun i↦N1StarPotential.F c (A i) (B i) (C i)):=by
  unfold N1StarPotential.F BetaSuperpotential.comm
  rw [←block_mul,←block_mul,←block_sub,←block_smul,←block_add]
theorem exact_D(A B C:BlockFamily d):
    BetaSuperpotential.D (block d A) (block d B) (block d C)=block d (fun i↦BetaSuperpotential.D (A i) (B i) (C i)):=by
  unfold BetaSuperpotential.D BetaSuperpotential.comm
  simp only [←block_adj,←block_mul,←block_sub,←block_add]
theorem literal_partition_vacuum(c:ℂ):
    N1StarPotential.energy c (block d (X d c)) (block d (Y d c)) (block d (Z d c))=0:=by
  apply (N1StarPotential.zero_energy _ _ _ _).mpr
  rw [exact_F,exact_F,exact_F,exact_D]
  have H(i:ι):N1StarPotential.F c (X d c i) (Y d c i) (Z d c i)=0 ∧
    N1StarPotential.F c (Y d c i) (Z d c i) (X d c i)=0 ∧
    N1StarPotential.F c (Z d c i) (X d c i) (Y d c i)=0 ∧
    BetaSuperpotential.D (X d c i) (Y d c i) (Z d c i)=0:=
    (N1StarPotential.zero_energy _ _ _ _).mp (actual_vacuum (d i) c)
  simp_rw [(H _).1,(H _).2.1,(H _).2.2.1,(H _).2.2.2,block_zero];tauto
theorem all_traceless(c:ℂ):
    trace (block d (X d c))=0 ∧trace (block d (Y d c))=0 ∧trace (block d (Z d c))=0:=by
  simp [block_trace,X,Y,Z,x_trace,y_trace,z_trace]
theorem actual_W(c:ℂ)(A B C:BlockFamily d):
    N1StarPotential.W c (block d A) (block d B) (block d C)=
      ∑i:ι,N1StarPotential.W c (A i) (B i) (C i):=by
  unfold N1StarPotential.W BetaSuperpotential.W
  simp only [←block_mul,←block_smul,←block_sub,block_trace]
  simp only [sum_add_distrib,←mul_sum,←sum_mul]
theorem partition_value(c:ℂ):
    N1StarPotential.W c (block d (X d c)) (block d (Y d c)) (block d (Z d c))=
    ∑i:ι,-c^3*(d i:ℂ)*((d i:ℂ)^2-1)/24:=by
  rw [actual_W];simp only [X,Y,Z,critical_value]
theorem true_color:Fintype.card (Idx d)=∑i:ι,d i:=by
  rw [Fintype.card_sigma];simp
#print axioms literal_partition_vacuum
#print axioms all_traceless
#print axioms partition_value
#print axioms true_color
end AdS5CFT4.Localization.N1StarPartition
