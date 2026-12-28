import AdS5CFT4.SUSY.SchurAdS3Twist
import Mathlib.LinearAlgebra.Matrix.Trace
/-! Non-Abelian one-sided shifted Chern--Simons density on the actual
three-coordinate slice, orientation 012; Bonetti--Rastelli (3.63)--(3.66).
The cyclic-trace decomposition is the common mathematical mechanism
from the earlier 4/3 opposite-level BF transgression, without importing
its ABJM-specific vacuum dependencies. No divergence is silently dropped. -/
noncomputable section
namespace AdS5CFT4.SUSY.SchurBulk
open Matrix
abbrev Col(n:ℕ):=Matrix (Fin n) (Fin n) ℂ
abbrev One(n:ℕ):=Fin 3→Col n
abbrev Jet(n:ℕ):=Fin 3→Fin 3→Col n
def cyc(f:Fin 3→Fin 3→Fin 3→ℂ):ℂ:=f 0 1 2+f 1 2 0+f 2 0 1
def pair {n:ℕ}(A B:Col n):ℂ:=trace (A*B)
def cm {n:ℕ}(A B:Col n):Col n:=A*B-B*A
def alt {n:ℕ}(A B C:Col n):ℂ:=pair A (cm B C)
theorem pair_swap {n:ℕ}(A B:Col n):pair A B=pair B A:=trace_mul_comm _ _
lemma pair_l {n:ℕ}(A B C:Col n):pair (A+B) C=pair A C+pair B C:=by simp [pair,add_mul]
lemma pair_r {n:ℕ}(A B C:Col n):pair A (B+C)=pair A B+pair A C:=by simp [pair,mul_add]
lemma pair_sl {n:ℕ}(A B C:Col n):pair (A-B) C=pair A C-pair B C:=by simp [pair,sub_mul]
lemma pair_sr {n:ℕ}(A B C:Col n):pair A (B-C)=pair A B-pair A C:=by simp [pair,mul_sub]
lemma alt_cyclic {n:ℕ}(A B C:Col n):alt A B C=alt B C A:=by
 unfold alt cm pair;rw [mul_sub,mul_sub,trace_sub,trace_sub]
 rw [←mul_assoc,←mul_assoc,←mul_assoc,←mul_assoc]
 rw [trace_mul_cycle A B C,trace_mul_cycle A C B,trace_mul_cycle C A B]
lemma alt_cyclic2 {n:ℕ}(A B C:Col n):alt A B C=alt C A B:=(alt_cyclic A B C).trans (alt_cyclic B C A)
lemma alt_skew {n:ℕ}(A B C:Col n):alt A B C= -alt A C B:=by unfold alt cm;rw [pair_sr,pair_sr];ring
lemma alt_l {n:ℕ}(A B C D:Col n):alt (A+B) C D=alt A C D+alt B C D:=pair_l _ _ _
lemma alt_m {n:ℕ}(A B C D:Col n):alt A (B+C) D=alt A B D+alt A C D:=by
 unfold alt cm;simp [add_mul,mul_add,pair_sr,pair_r];ring
lemma alt_r {n:ℕ}(A B C D:Col n):alt A B (C+D)=alt A B C+alt A B D:=by
 unfold alt cm;simp [add_mul,mul_add,pair_sr,pair_r];ring
def curl {n:ℕ}(D:Jet n)(i j:Fin 3):Col n:=D i j-D j i
def curvature {n:ℕ}(A:One n)(D:Jet n)(i j:Fin 3):Col n:=curl D i j+cm (A i) (A j)
def linearCS {n:ℕ}(A:One n)(D:Jet n):ℂ:=cyc fun i j k=>pair (A i) (curl D j k)
def cubicCS {n:ℕ}(A:One n):ℂ:=2*alt (A 0) (A 1) (A 2)
def CS {n:ℕ}(A:One n)(D:Jet n):ℂ:=linearCS A D+cubicCS A
def BF {n:ℕ}(P A:One n)(DA:Jet n):ℂ:=cyc fun i j k=>pair (P i) (curvature A DA j k)
def covPhi {n:ℕ}(A P:One n)(DP:Jet n):ℂ:=
 cyc fun i j k=>pair (P i) (curl DP j k+cm (A j) (P k)-cm (A k) (P j))
def boundary {n:ℕ}(A P:One n)(DA DP:Jet n):ℂ:=
 cyc fun i j k=>pair (DP i j) (A k)+pair (P j) (DA i k)-
 pair (DP i k) (A j)-pair (P k) (DA i j)
theorem actual_boundary {n:ℕ}(A P:One n)(DA DP:Jet n):
 boundary A P DA DP=linearCS A DP-linearCS P DA:=by
 unfold boundary linearCS curl cyc
 simp only [pair_sr,pair_sl,pair_swap];ring
theorem actual_lin_shift {n:ℕ}(A P:One n)(DA DP:Jet n):
 linearCS (A+P) (DA+DP)=linearCS A DA+linearCS A DP+linearCS P DA+linearCS P DP:=by
 unfold linearCS cyc curl
 simp only [Pi.add_apply,pair_l,pair_r,pair_sr];ring
def mix1 {n:ℕ}(A P:One n):ℂ:=cyc fun i j k=>alt (P i) (A j) (A k)
def mix2 {n:ℕ}(A P:One n):ℂ:=cyc fun i j k=>alt (A i) (P j) (P k)
theorem actual_cubic_shift {n:ℕ}(A P:One n):
 cubicCS (A+P)=cubicCS A+cubicCS P+2*mix1 A P+2*mix2 A P:=by
 simp only [cubicCS,mix1,mix2,cyc,Pi.add_apply,alt_l,alt_m,alt_r,alt_cyclic,alt_cyclic2];ring
theorem actual_BF {n:ℕ}(A P:One n)(DA:Jet n):BF P A DA=linearCS P DA+mix1 A P:=by
 simp only [BF,linearCS,mix1,cyc,curvature,pair_r,alt];ring
lemma pair_alt {n:ℕ}(X Y Z:Col n):pair X (cm Y Z)=alt X Y Z:=rfl
theorem actual_cov {n:ℕ}(A P:One n)(DP:Jet n):covPhi A P DP=linearCS P DP+2*mix2 A P:=by
 unfold covPhi linearCS mix2 cyc
 simp only [pair_sr,pair_r,pair_alt]
 have e1:=alt_cyclic (P 0) (A 1) (P 2)
 have e2:=alt_cyclic (P 1) (A 2) (P 0)
 have e3:=alt_cyclic (P 2) (A 0) (P 1)
 rw [e1,e2,e3]
 have q1:alt (P 0) (A 2) (P 1)= -alt (A 2) (P 0) (P 1):=by rw [alt_cyclic,alt_skew]
 have q2:alt (P 1) (A 0) (P 2)= -alt (A 0) (P 1) (P 2):=by rw [alt_cyclic,alt_skew]
 have q3:alt (P 2) (A 1) (P 0)= -alt (A 1) (P 2) (P 0):=by rw [alt_cyclic,alt_skew]
 rw [q1,q2,q3];ring
/-- The literal full one-sided shift includes the local boundary density
calculated by the product rule for d tr(P∧A). -/
theorem physical_transgression {n:ℕ}(A P:One n)(DA DP:Jet n):
 CS (A+P) (DA+DP)=CS A DA+covPhi A P DP+cubicCS P+2*BF P A DA+boundary A P DA DP:=by
 unfold CS
 rw [actual_lin_shift,actual_cubic_shift,actual_cov,actual_BF,actual_boundary];ring
#print axioms actual_boundary
#print axioms physical_transgression
end AdS5CFT4.SUSY.SchurBulk
