import AdS5CFT4.Protected.CartanFluxMinors
/-! # All five-form slots of the two-angle/three-Cartan sheet
The retained vector coframe Dµ is evaluated on arbitrary spatial tangents.
The determinant of the induced three legs, not only one convenient north-pole
test, gives the normalized spatial magnetic term on the open hemisphere patch. -/
noncomputable section
namespace AdS5CFT4.Protected.CartanFlux
open Matrix BigOperators
attribute [local irreducible] Matrix.detRowAlternating
abbrev M3:=Matrix (Fin 3) (Fin 3) ℝ
def coVel (y sp sq:ℝ) (v:Fin 3→ℝ):V:=fun i=>v 0*D4 y i+v 1*dP sp i+v 2*dQ sq i
def lift3 (J:M3):R6:=
  !![1,0,0,0,0,0; 0,1,0,0,0,0; 0,0,J 0 0,J 0 1,J 0 2,0;
     0,0,J 1 0,J 1 1,J 1 2,0;0,0,J 2 0,J 2 1,J 2 2,0;0,0,0,0,0,1]
lemma lift3_det (J:M3):(lift3 J).det=J.det:=by
  let A:=lift3 J
  let B:=A.submatrix Fin.succ (0:Fin 6).succAbove
  let C:=B.submatrix Fin.succ (0:Fin 5).succAbove
  have H:A.det=B.det:=by rw [pop A 0 1 (by intro i;fin_cases i <;> rfl)];norm_num [B]
  have K:B.det=C.det:=by rw [pop B 0 1 (by intro i;fin_cases i <;> rfl)];norm_num [C]
  have d:C.submatrix (3:Fin 4).succAbove (3:Fin 4).succAbove=J:=by
    ext i j;fin_cases i <;> fin_cases j <;> rfl
  have row (k:Fin 4):C 3 k=if k=3 then 1 else 0:=by fin_cases k <;> rfl
  change A.det=_;rw [H,K,Matrix.det_succ_row C 3,Finset.sum_eq_single (3:Fin 4),d]
  · rw [row];norm_num
  · intro k _ e;rw [row,if_neg e];simp
  · simp
lemma tangent_matrix (a b:V) (y sp sq:ℝ) (z:V) (J:M3):
    Matrix.of ![a,b,coVel y sp sq (J 0),coVel y sp sq (J 1),coVel y sp sq (J 2),z]=
      lift3 J*Matrix.of ![a,b,D4 y,dP sp,dQ sq,z]:=by
  ext i j;fin_cases i <;> simp [lift3,coVel,Matrix.mul_apply,Fin.sum_univ_succ,add_assoc] 
theorem pull_three (a b:V) (y sp sq:ℝ) (z:V) (J:M3):
    sourceContraction a b (coVel y sp sq (J 0)) (coVel y sp sq (J 1))
      (coVel y sp sq (J 2)) z=J.det*sourceContraction a b (D4 y) (dP sp) (dQ sq) z:=by
  rw [contraction,contraction,alt,alt,tangent_matrix,det_mul,lift3_det]
theorem real_three {p q:ℝ} (s:p^2+q^2<1) (u:ℝ) (J:M3):
    let sp:=deriv (fun x=>north x q) p
    let sq:=deriv (fun x=>north p x) q
    sourceContraction unit34a unit34b (coVel (u*north p q) sp sq (J 0))
      (coVel (u*north p q) sp sq (J 1)) (coVel (u*north p q) sp sq (J 2)) (mu p q (north p q))=J.det*u ∧
    sourceContraction unit56a unit56b (coVel (u*north p q) sp sq (J 0))
      (coVel (u*north p q) sp sq (J 1)) (coVel (u*north p q) sp sq (J 2)) (mu p q (north p q))=0:=by
  dsimp only;constructor
  · rw [pull_three,real_patch s]
  · rw [pull_three,contraction,(oriented_minor ..).2,mul_zero]
/-- Original magnetic volume piece (4) has identically zero columns 3 and 4.
It does not acquire an overlooked dA contribution after differentiating. -/
theorem pure_magnetic {p q s y sp sq:ℝ} (J:Fin 5→Fin 3→ℝ):
    (Matrix.of ![coVel y sp sq (J 0),coVel y sp sq (J 1),coVel y sp sq (J 2),
      coVel y sp sq (J 3),coVel y sp sq (J 4),mu p q s]).det=0:=by
  apply Matrix.det_eq_zero_of_column_eq_zero (2:Fin 6);intro i;fin_cases i <;> simp [coVel,D4,dP,dQ,mu]
end AdS5CFT4.Protected.CartanFlux
#print axioms AdS5CFT4.Protected.CartanFlux.real_three
#print axioms AdS5CFT4.Protected.CartanFlux.pure_magnetic
