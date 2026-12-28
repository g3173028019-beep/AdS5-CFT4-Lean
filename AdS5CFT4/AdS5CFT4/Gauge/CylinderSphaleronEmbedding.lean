import AdS5CFT4.Gauge.CylinderSphaleronTopology
import AdS5CFT4.Localization.RankJumpMoment
/-! Finite-d genuine su(2) spin-(d−1)/2 embedding, not the
fundamental trace silently multiplied by a guessed large-d factor.
The actual finite raising/lowering matrices and moments are reused
from RankJumpNahm. -/
noncomputable section
namespace AdS5CFT4.Gauge.CylinderSphaleron.Embedding
open Matrix Complex Real
open scoped Matrix
open AdS5CFT4.Localization.RankJumpNahm (XY YZ ZX casimir)
abbrev M(d:ℕ):=Matrix (Fin d) (Fin d) ℂ
def J(d:ℕ)(i:Fin 3):M d :=(2:ℂ) • (![AdS5CFT4.Localization.RankJumpNahm.X d, AdS5CFT4.Localization.RankJumpNahm.Y d, AdS5CFT4.Localization.RankJumpNahm.Z d]:Fin 3→M d) i
def index(d:ℕ):ℝ:=(d:ℝ)*((d:ℝ)^2-1)/6
theorem comm_cycle(d:ℕ)(i:Fin 3):
    AdS5CFT4.Localization.RankJumpNahm.comm (J d (cyc1 i)) (J d (cyc2 i))=(2*Complex.I) • J d i:=by
  have S(A B:M d):AdS5CFT4.Localization.RankJumpNahm.comm ((2:ℂ) • A) ((2:ℂ) • B)=(4:ℂ) • AdS5CFT4.Localization.RankJumpNahm.comm A B:=by
    unfold AdS5CFT4.Localization.RankJumpNahm.comm
    rw [smul_mul_smul,smul_mul_smul,←smul_sub]
    norm_num
  fin_cases i
  · change AdS5CFT4.Localization.RankJumpNahm.comm ((2:ℂ) • AdS5CFT4.Localization.RankJumpNahm.Y d) ((2:ℂ) • AdS5CFT4.Localization.RankJumpNahm.Z d)=
       (2*Complex.I) • ((2:ℂ) • AdS5CFT4.Localization.RankJumpNahm.X d)
    rw [S,YZ,smul_smul,smul_smul]
    congr 1
    ring
  · change AdS5CFT4.Localization.RankJumpNahm.comm ((2:ℂ) • AdS5CFT4.Localization.RankJumpNahm.Z d) ((2:ℂ) • AdS5CFT4.Localization.RankJumpNahm.X d)=
       (2*Complex.I) • ((2:ℂ) • AdS5CFT4.Localization.RankJumpNahm.Y d)
    rw [S,ZX,smul_smul,smul_smul]
    congr 1
    ring
  · change AdS5CFT4.Localization.RankJumpNahm.comm ((2:ℂ) • AdS5CFT4.Localization.RankJumpNahm.X d) ((2:ℂ) • AdS5CFT4.Localization.RankJumpNahm.Y d)=
       (2*Complex.I) • ((2:ℂ) • AdS5CFT4.Localization.RankJumpNahm.Z d)
    rw [S,XY,smul_smul,smul_smul]
    congr 1
    ring
private theorem actual_trace_sum(d:ℕ):
    (∑i:Fin 3,(J d i*J d i).trace)=((6*index d:ℝ):ℂ):=by
  have H:=AdS5CFT4.Localization.RankJumpMoment.color d
  rw [AdS5CFT4.Localization.RankJumpMoment.centered] at H
  have S(A:M d):(((2:ℂ) • A)*((2:ℂ) • A)).trace=4*(A*A).trace:=by
    rw [smul_mul_smul,Matrix.trace_smul];norm_num [smul_eq_mul]
  change _=_
  simp [J,Fin.sum_univ_three,S]
  unfold index
  simp only [Matrix.trace_add] at H
  push_cast at *
  linear_combination 4*H
private theorem trace_cycle_comm(A B C:M d):
    (A*AdS5CFT4.Localization.RankJumpNahm.comm B C).trace=(B*AdS5CFT4.Localization.RankJumpNahm.comm C A).trace:=by
  unfold AdS5CFT4.Localization.RankJumpNahm.comm
  rw [mul_sub,mul_sub,Matrix.trace_sub,Matrix.trace_sub,←mul_assoc,←mul_assoc,←mul_assoc,←mul_assoc,
    Matrix.trace_mul_cycle A B C,Matrix.trace_mul_cycle A C B,Matrix.trace_mul_cycle C A B]
theorem trace_square(d:ℕ)(i:Fin 3):(J d i*J d i).trace=((2*index d:ℝ):ℂ):=by
  have C (i:Fin 3):AdS5CFT4.Localization.RankJumpNahm.comm (J d (cyc1 i)) (J d (cyc2 i))=(2*Complex.I) • J d i:=comm_cycle d i
  have E:=trace_cycle_comm (J d 0) (J d 1) (J d 2)
  have F:=trace_cycle_comm (J d 1) (J d 2) (J d 0)
  have H0:AdS5CFT4.Localization.RankJumpNahm.comm (J d 1) (J d 2)=(2*Complex.I) • J d 0:=C 0
  have H1:AdS5CFT4.Localization.RankJumpNahm.comm (J d 2) (J d 0)=(2*Complex.I) • J d 1:=C 1
  have H2:AdS5CFT4.Localization.RankJumpNahm.comm (J d 0) (J d 1)=(2*Complex.I) • J d 2:=C 2
  rw [H0,H1,mul_smul_comm,mul_smul_comm,Matrix.trace_smul,Matrix.trace_smul] at E
  rw [H1,H2,mul_smul_comm,mul_smul_comm,Matrix.trace_smul,Matrix.trace_smul] at F
  have U:(2*Complex.I)≠0:=by simp
  have E0:=(mul_left_cancel₀ U) E
  have F0:=(mul_left_cancel₀ U) F
  have T:=actual_trace_sum d
  simp only [Fin.sum_univ_three] at T
  push_cast at *
  fin_cases i
  · change (J d 0*J d 0).trace=2*(index d:ℂ)
    linear_combination T/3+2*E0/3+F0/3
  · change (J d 1*J d 1).trace=2*(index d:ℂ)
    linear_combination T/3-E0/3+F0/3
  · change (J d 2*J d 2).trace=2*(index d:ℂ)
    linear_combination T/3-E0/3-2*F0/3
#print axioms comm_cycle
#print axioms trace_square
end AdS5CFT4.Gauge.CylinderSphaleron.Embedding
