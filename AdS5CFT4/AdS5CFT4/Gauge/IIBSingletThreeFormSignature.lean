import AdS5CFT4.Gauge.IIBSingletThreeFormStress
import AdS5CFT4.Gauge.IIBUniversalEinstein
/-! The full three-form contraction is Lorentzian, not a positive
definite Euclidean norm. In a genuine orthonormal frame a purely
spatial real three-form has nonnegative full norm, and zero iff
the form vanishes. The time-containing components have the
opposite sign. This checks exactly the restricted no-flux condition
used by the nonlinear frozen-radius obstruction. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct.ThreeForm
open Matrix Real
open scoped BigOperators
open AdS5CFT4.Gauge.IIBProduct (I M)
open AdS5CFT4.Moduli.IIB

def eta(i:I):ℝ:=if i=0 then -1 else 1
def diagEta:M:=Matrix.diagonal eta

theorem eta_sq(i:I):eta i*eta i=1:=by unfold eta;split_ifs <;>norm_num
theorem diagEta_inv:diagEta⁻¹=diagEta:=by
  apply Matrix.inv_eq_right_inv
  rw [diagEta,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h:i=j <;>simp [Matrix.diagonal_apply,Matrix.one_apply,h,eta_sq]

theorem true_orthonormal_raising(H:Form3 I)(a i j:I):
    twoRaise diagEta H a i j=eta i*eta j*H a i j:=by
  unfold twoRaise
  rw [diagEta_inv]
  simp [diagEta,Matrix.diagonal_apply,ite_mul,mul_ite,Finset.sum_ite_eq',eq_comm]

theorem true_orthonormal_norm(H F:Form3 I):
    fullNorm diagEta H F=∑i:I,∑j:I,∑k:I,eta i*eta j*eta k*H i j k*F i j k:=by
  unfold fullNorm
  rw [diagEta_inv]
  have K(i:I):(∑j:I,diagEta i j*contraction diagEta H F i j)=eta i*contraction diagEta H F i i:=by
    simp [diagEta,Matrix.diagonal_apply,ite_mul,Finset.sum_ite_eq']
  simp_rw [K]
  unfold contraction
  simp_rw [true_orthonormal_raising]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro k _
  ring

def purelySpatial(H:Form3 I):Prop:=∀i j k:I,(i=0∨j=0∨k=0)→H i j k=0

theorem spatial_norm_squares(H:Form3 I)(hs:purelySpatial H):
    fullNorm diagEta H H=∑i:I,∑j:I,∑k:I,H i j k^2:=by
  rw [true_orthonormal_norm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro k _
  by_cases a:i=0
  · rw [hs i j k (Or.inl a)];ring
  by_cases b:j=0
  · rw [hs i j k (Or.inr (Or.inl b))];ring
  by_cases c:k=0
  · rw [hs i j k (Or.inr (Or.inr c))];ring
  simp [eta,a,b,c,pow_two]

theorem spatial_norm_nonneg(H:Form3 I)(hs:purelySpatial H):0≤fullNorm diagEta H H:=by
  rw [spatial_norm_squares H hs]
  exact Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _)))

theorem spatial_norm_zero_iff(H:Form3 I)(hs:purelySpatial H):fullNorm diagEta H H=0 ↔ H=0:=by
  rw [spatial_norm_squares H hs]
  constructor
  · intro h
    have h1:∀i:I,(∑j:I,∑k:I,H i j k^2)=0:=
      fun i=>(Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>Finset.sum_nonneg
        (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _)))).mp h i (Finset.mem_univ _)
    funext i j k
    have h2:∀j:I,(∑k:I,H i j k^2)=0:=fun j=>
      (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))).mp (h1 i) j (Finset.mem_univ _)
    have h3:H i j k^2=0:=(Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>sq_nonneg _)).mp
      (h2 j) k (Finset.mem_univ _)
    have J:H i j k*H i j k=0:=by simpa [pow_two] using h3
    simpa using J
  · rintro rfl;simp

theorem frozen_radius_spatial_zero(φ:ℝ)(H F:Form3 I)(hH:purelySpatial H)(hF:purelySpatial F):
    weightedNorm diagEta φ H F=0 ↔ H=0∧F=0:=by
  unfold weightedNorm
  have H0:=spatial_norm_nonneg H hH
  have F0:=spatial_norm_nonneg F hF
  have a:=exp_pos (-φ)
  have b:=exp_pos φ
  constructor
  · intro Q
    have H1:fullNorm diagEta H H=0:=by nlinarith
    have F1:fullNorm diagEta F F=0:=by nlinarith
    exact ⟨(spatial_norm_zero_iff H hH).mp H1,(spatial_norm_zero_iff F hF).mp F1⟩
  · rintro ⟨rfl,rfl⟩;simp [fullNorm,contraction]

#print axioms true_orthonormal_norm
#print axioms spatial_norm_zero_iff
#print axioms frozen_radius_spatial_zero
end AdS5CFT4.Gauge.IIBProduct.ThreeForm
