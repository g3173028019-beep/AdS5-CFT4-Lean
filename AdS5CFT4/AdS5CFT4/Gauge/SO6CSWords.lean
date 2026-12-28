import AdS5CFT4.Gauge.SO6CSCurvature
/-! Actual trace of the 5-dimensional exterior volume coefficient.
Words retain the order of noncommuting matrices. Cyclic trace is combined
with the sign of the corresponding *coordinate* permutation, rather than
assuming an ungraded or graded trace relation. All rotations of five
individual slots are even, including block rotations of degrees 1 and 2. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6CS
open Matrix
open scoped BigOperators

def trAlt(f:Perm→Mat):ℂ:=alt (fun σ=>(f σ).trace)
theorem trAlt_add(f g:Perm→Mat):trAlt (fun σ=>f σ+g σ)=trAlt f+trAlt g:=by
  simp only [trAlt,Matrix.trace_add,alt_add]
theorem trAlt_sub(f g:Perm→Mat):trAlt (fun σ=>f σ-g σ)=trAlt f-trAlt g:=by
  simp only [trAlt,Matrix.trace_sub,alt_sub]
theorem trAlt_smul(a:ℂ)(f:Perm→Mat):trAlt (fun σ=>a•f σ)=a*trAlt f:=by
  simp only [trAlt,Matrix.trace_smul]
  exact alt_smul a (fun σ=>(f σ).trace)
theorem trAlt_zero:trAlt (fun _=>0)=0:=by simp [trAlt,alt]
theorem trace_reindex(f g:Perm→Mat)(τ:Perm)
    (h:∀σ,(f (σ*τ)).trace=(g σ).trace):
    trAlt g=eps τ*trAlt f:=by
  have E:=alt_reindex (fun σ=>(f σ).trace) τ
  simp only [h,smul_eq_mul] at E
  exact E

def rot2:Perm:=cyc5*cyc5
def rot3:Perm:=rot2*cyc5
def rot4:Perm:=rot3*cyc5
theorem rot2_values:rot2 0=2∧rot2 1=3∧rot2 2=4∧rot2 3=0∧rot2 4=1:=by decide
theorem rot3_values:rot3 0=3∧rot3 1=4∧rot3 2=0∧rot3 3=1∧rot3 4=2:=by decide
theorem rot4_values:rot4 0=4∧rot4 1=0∧rot4 2=1∧rot4 3=2∧rot4 4=3:=by decide
theorem rot2_sign:eps rot2=1:=by simp [rot2,eps_mul,cyc5_sign]
theorem rot3_sign:eps rot3=1:=by simp [rot3,eps_mul,cyc5_sign,rot2_sign]
theorem rot4_sign:eps rot4=1:=by simp [rot4,eps_mul,cyc5_sign,rot3_sign]
theorem trace_rotate(f g:Perm→Mat)(τ:Perm)(p:eps τ=1)
    (h:∀σ,(f (σ*τ)).trace=(g σ).trace):trAlt g=trAlt f:=by
  rw [trace_reindex f g τ h,p,one_mul]

def w122(A:One)(P Q:Two):ℂ:=trAlt (fun σ=>A (σ 0)*P (σ 1) (σ 2)*Q (σ 3) (σ 4))
def w212(P:Two)(A:One)(Q:Two):ℂ:=trAlt (fun σ=>P (σ 0) (σ 1)*A (σ 2)*Q (σ 3) (σ 4))
def w221(P Q:Two)(A:One):ℂ:=trAlt (fun σ=>P (σ 0) (σ 1)*Q (σ 2) (σ 3)*A (σ 4))
def w1112(A B C:One)(P:Two):ℂ:=trAlt (fun σ=>A (σ 0)*B (σ 1)*C (σ 2)*P (σ 3) (σ 4))
def w1121(A B:One)(P:Two)(C:One):ℂ:=trAlt (fun σ=>A (σ 0)*B (σ 1)*P (σ 2) (σ 3)*C (σ 4))
def w1211(A:One)(P:Two)(B C:One):ℂ:=trAlt (fun σ=>A (σ 0)*P (σ 1) (σ 2)*B (σ 3)*C (σ 4))
def w2111(P:Two)(A B C:One):ℂ:=trAlt (fun σ=>P (σ 0) (σ 1)*A (σ 2)*B (σ 3)*C (σ 4))
def w5(A B C D E:One):ℂ:=trAlt (fun σ=>A (σ 0)*B (σ 1)*C (σ 2)*D (σ 3)*E (σ 4))

theorem w212_cycle(P:Two)(A:One)(Q:Two):w212 P A Q=w122 A Q P:=by
  unfold w212 w122
  apply trace_rotate _ _ rot2 rot2_sign
  intro σ
  obtain ⟨r0,r1,r2,r3,r4⟩:=rot2_values
  simp only [Equiv.Perm.mul_apply,r0,r1,r2,r3,r4]
  exact Matrix.trace_mul_cycle _ _ _
theorem w221_cycle(P Q:Two)(A:One):w221 P Q A=w122 A P Q:=by
  unfold w221 w122
  apply trace_rotate _ _ rot4 rot4_sign
  intro σ
  obtain ⟨r0,r1,r2,r3,r4⟩:=rot4_values
  simp only [Equiv.Perm.mul_apply,r0,r1,r2,r3,r4]
  exact (Matrix.trace_mul_cycle _ _ _).symm

theorem w1112_move(A B C:One)(P:Two):w1112 A B C P=w1121 B C P A:=by
  unfold w1112 w1121
  apply trace_rotate _ _ cyc5 cyc5_sign
  intro σ
  obtain ⟨r0,r1,r2,r3,r4⟩:=cyc5_values
  simp only [Equiv.Perm.mul_apply,r0,r1,r2,r3,r4]
  rw [Matrix.trace_mul_comm (B (σ 1)*C (σ 2)*P (σ 3) (σ 4)) (A (σ 0))]
  simp only [Matrix.mul_assoc]
theorem w1112_move2(A B C:One)(P:Two):w1112 A B C P=w1211 C P A B:=by
  unfold w1112 w1211
  apply trace_rotate _ _ rot2 rot2_sign
  intro σ
  obtain ⟨r0,r1,r2,r3,r4⟩:=rot2_values
  simp only [Equiv.Perm.mul_apply,r0,r1,r2,r3,r4]
  rw [Matrix.mul_assoc (C (σ 2)*P (σ 3) (σ 4)) (A (σ 0)) (B (σ 1)),
    Matrix.trace_mul_comm (C (σ 2)*P (σ 3) (σ 4))]
  simp only [Matrix.mul_assoc]
theorem w2111_move(P:Two)(A B C:One):w2111 P A B C=w1211 C P A B:=by
  unfold w2111 w1211
  apply trace_rotate _ _ rot4 rot4_sign
  intro σ
  obtain ⟨r0,r1,r2,r3,r4⟩:=rot4_values
  simp only [Equiv.Perm.mul_apply,r0,r1,r2,r3,r4]
  rw [show C (σ 4)*P (σ 0) (σ 1)*A (σ 2)*B (σ 3)=
    C (σ 4)*(P (σ 0) (σ 1)*A (σ 2)*B (σ 3)) by simp only [Matrix.mul_assoc]]
  exact Matrix.trace_mul_comm _ _
theorem w1211_move(A:One)(P:Two)(B C:One):w1211 A P B C=w1121 C A P B:=by
  unfold w1211 w1121
  apply trace_rotate _ _ rot4 rot4_sign
  intro σ
  obtain ⟨r0,r1,r2,r3,r4⟩:=rot4_values
  simp only [Equiv.Perm.mul_apply,r0,r1,r2,r3,r4]
  rw [show C (σ 4)*A (σ 0)*P (σ 1) (σ 2)*B (σ 3)=
    C (σ 4)*(A (σ 0)*P (σ 1) (σ 2)*B (σ 3)) by simp only [Matrix.mul_assoc]]
  exact Matrix.trace_mul_comm _ _
theorem w1121_move(A B:One)(P:Two)(C:One):w1121 A B P C=w1112 C A B P:=by
  unfold w1121 w1112
  apply trace_rotate _ _ rot4 rot4_sign
  intro σ
  obtain ⟨r0,r1,r2,r3,r4⟩:=rot4_values
  simp only [Equiv.Perm.mul_apply,r0,r1,r2,r3,r4]
  rw [show C (σ 4)*A (σ 0)*B (σ 1)*P (σ 2) (σ 3)=
    C (σ 4)*(A (σ 0)*B (σ 1)*P (σ 2) (σ 3)) by simp only [Matrix.mul_assoc]]
  exact Matrix.trace_mul_comm _ _
theorem w5_cycle(A B C D E:One):w5 A B C D E=w5 E A B C D:=by
  unfold w5
  apply trace_rotate _ _ rot4 rot4_sign
  intro σ
  obtain ⟨r0,r1,r2,r3,r4⟩:=rot4_values
  simp only [Equiv.Perm.mul_apply,r0,r1,r2,r3,r4]
  rw [show E (σ 4)*A (σ 0)*B (σ 1)*C (σ 2)*D (σ 3)=
    E (σ 4)*(A (σ 0)*B (σ 1)*C (σ 2)*D (σ 3)) by simp only [Matrix.mul_assoc]]
  exact Matrix.trace_mul_comm _ _
#print axioms w212_cycle
#print axioms w1121_move
#print axioms w5_cycle
end AdS5CFT4.Gauge.SO6CS
