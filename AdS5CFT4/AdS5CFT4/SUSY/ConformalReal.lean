import AdS5CFT4.SUSY.ConformalPfaffian
import AdS5CFT4.SUSY.ScalarIsometry
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The indefinite real six of SU(2,2)
The same complex six as for SU(4) acquires a different conjugation and
quadratic form. We prove preservation by every determinant-one signature
(2,2) matrix, not just selected generators. No compact-to-noncompact
physical identification is made. -/
noncomputable section
namespace AdS5CFT4.SUSY.ProjectiveSix
open scoped Matrix
open AdS5CFT4.SUSY.Scalar

def sign4 : Fin 4 → ℂ := ![1,1,-1,-1]
def H4 : FourByFour := Matrix.diagonal sign4
def bar (M : FourByFour) : FourByFour := M.map (starRingEnd ℂ)
def Special22 (A : FourByFour) := Aᴴ*H4*A=H4 ∧ A.det=1
def Reality22 (M : FourByFour) := M.transpose= -M ∧ sharp M=H4*bar M*H4

theorem bar_mul (A B : FourByFour) : bar (A*B)=bar A*bar B := Matrix.map_mul
theorem bar_transpose (A : FourByFour) : bar A.transpose=Aᴴ := rfl
theorem bar_adjoint (A : FourByFour) : bar Aᴴ=A.transpose := by
  ext; simp [bar,Matrix.conjTranspose_apply]
theorem bar_H4 : bar H4=H4 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bar,H4,sign4,Matrix.diagonal_apply]

theorem preserve_reality {A M : FourByFour} (ha : Special22 A) (hm : Reality22 M) :
    Reality22 (transform A M) := by
  refine ⟨transform_skew _ _ hm.1,?_⟩
  have conjmetric : A.transpose*H4*bar A=H4 := by
    have t:=congrArg bar ha.1
    simpa only [bar_mul,bar_adjoint,bar_H4] using t
  have e₁ : A.transpose * sharp (transform A M) * A=sharp M := by
    rw [sharp_congruence _ _ hm.1,ha.2,one_smul]
  have e₂ : A.transpose*(H4*bar (transform A M)*H4)*A=sharp M := by
    calc
      _ = (A.transpose*H4*bar A)*bar M*(Aᴴ*H4*A) := by
        simp only [transform,bar_mul,bar_transpose,Matrix.mul_assoc]
      _ = sharp M := by rw [conjmetric,ha.1,hm.2]
  have hA : IsUnit A.det := ha.2 ▸ isUnit_one
  have hT : IsUnit A.transpose.det := by rw [Matrix.det_transpose]; exact hA
  have e := congrArg (fun K : FourByFour ↦ A.transpose⁻¹*K*A⁻¹) (e₁.trans e₂.symm)
  simp only [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hT,Matrix.one_mul,
    Matrix.mul_nonsing_inv_cancel_right _ _ hA] at e
  exact e

/-- Compact-frame coordinates. Two of the complex coordinate-plane signs in
the complementary-conjugate equations are the opposite of Scalar.pack. -/
def pack22 (z : Three) : FourByFour := !![
  0,z 0,z 1,z 2;
  -z 0,0,-star (z 2),star (z 1);
  -z 1,star (z 2),0,star (z 0);
  -z 2,-star (z 1),-star (z 0),0]

theorem pack22_real (z : Three) : Reality22 (pack22 z) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pack22,sharp,H4,sign4,bar,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.transpose_apply]

theorem read_pack22 (z : Three) : readThree (pack22 z)=z := by funext i; fin_cases i <;> rfl

theorem reconstruct22 {M : FourByFour} (h : Reality22 M) : pack22 (readThree M)=M := by
  have ent (i j : Fin 4) := congrFun (congrFun h.2 i) j
  have a := ent 0 1; have b := ent 0 2; have c := ent 0 3
  simp [sharp,H4,sign4,bar,Matrix.diagonal_mul,Matrix.mul_diagonal] at a b c
  have diag (i : Fin 4) : M i i=0 := by linear_combination (1/2:ℂ)*skew_reverses h.1 i i
  ext i j; fin_cases i <;> fin_cases j <;> simp [pack22,readThree,diag,
    skew_reverses h.1 0 1,skew_reverses h.1 0 2,skew_reverses h.1 0 3,
    skew_reverses h.1 1 2,skew_reverses h.1 1 3,skew_reverses h.1 2 3,a,b,c]

def action22 (A : FourByFour) (z : Three) : Three := readThree (transform A (pack22 z))

theorem genuine_action {A : FourByFour} (ha : Special22 A) (z : Three) :
    pack22 (action22 A z)=transform A (pack22 z) := reconstruct22 (preserve_reality ha (pack22_real z))

def signature24 (z : Three) : ℝ := Complex.normSq (z 0)-Complex.normSq (z 1)-Complex.normSq (z 2)
theorem pf_real22 (z : Three) : (pf (pack22 z)).re=signature24 z := by
  simp [pf,pack22,signature24,Complex.normSq_apply,Complex.mul_re,Complex.star_def]
  ring

theorem isometry22 {A : FourByFour} (ha : Special22 A) (z : Three) :
    signature24 (action22 A z)=signature24 z := by
  rw [← pf_real22,genuine_action ha,transform_pf _ _ (pack22_real z).1,ha.2,one_mul,pf_real22]

#print axioms preserve_reality
#print axioms genuine_action
#print axioms isometry22
end AdS5CFT4.SUSY.ProjectiveSix
