import AdS5CFT4.Localization.DGWThreeGaussianIBP
import AdS5CFT4.Localization.DGWRankExamples
import AdS5CFT4.Localization.DGWRankBorelDictionary
/-! # Actual SU(3) Borel rational kernel identity
The Gaussian moment recurrence is applied to the explicit
third-eigenvalue radial weight, not to a guessed Taylor series.
The result is the independently checked rank-three Jacobi kernel.
-/
noncomputable section
open Real MeasureTheory Set
namespace AdS5CFT4.Localization.DGWThreeIBP

theorem raise_den{Z:ℝ}(H:0<Z)(n m:ℕ):
    I Z n m=I Z n (m+1)+I Z (n+2) (m+1):=by
  unfold I
  rw [←integral_add' (integrable_w H n (m+1)) (integrable_w H (n+2) (m+1))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro r
  simp only [Pi.add_apply]
  unfold w
  rw [pow_succ,show r^(n+2)=r^n*r^2 by rw [pow_add]]
  field_simp [(den_pos r).ne',pow_ne_zero _ (den_pos r).ne']
  unfold den
  ring

def V3(Z:ℝ):ℝ:=DGWRankBorelDictionary.V 3 Z
theorem B3_square_integral(Z:ℝ):V3 Z=∫r:ℝ,e Z r*DGWRankPolynomial.B 3 (r^2):=by
  unfold V3 DGWRankBorelDictionary.V
  rw [show (fun t:ℝ↦DGWRankPolynomial.B 3 t/sqrt t*exp (-Z*t))=
    (fun t:ℝ↦(DGWRankPolynomial.B 3 t*exp (-Z*t))/sqrt t) by funext t;ring,
      DGWRankBorelDictionary.square_chart]
  have J:=integral_comp_abs (f:=fun r:ℝ↦e Z r*DGWRankPolynomial.B 3 (r^2))
  simp only [e,sq_abs] at J
  unfold e
  rw [J,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  ring

theorem B3_moment{Z:ℝ}(H:0<Z):
    V3 Z=36*I Z 2 7-198*I Z 4 7+252*I Z 6 7-198*I Z 8 7+36*I Z 10 7:=by
  rw [B3_square_integral]
  have E:(fun r:ℝ↦e Z r*DGWRankPolynomial.B 3 (r^2))=
    (fun r↦36*w Z 2 7 r-198*w Z 4 7 r+252*w Z 6 7 r-198*w Z 8 7 r+36*w Z 10 7 r):=by
    funext r
    rw [DGWRankExamples.B3]
    unfold w den
    field_simp
  rw [E]
  have A:Integrable (fun r↦36*w Z 2 7 r):=(integrable_w H _ _).const_mul _
  have B:Integrable (fun r↦198*w Z 4 7 r):=(integrable_w H _ _).const_mul _
  have C:Integrable (fun r↦252*w Z 6 7 r):=(integrable_w H _ _).const_mul _
  have D:Integrable (fun r↦198*w Z 8 7 r):=(integrable_w H _ _).const_mul _
  have F:Integrable (fun r↦36*w Z 10 7 r):=(integrable_w H _ _).const_mul _
  have J:=integral_add' (((A.sub B).add C).sub D) F
  change (∫r,36*w Z 2 7 r-198*w Z 4 7 r+252*w Z 6 7 r-198*w Z 8 7 r+36*w Z 10 7 r)=_ at J
  rw [J]
  try simp only [Pi.sub_apply,Pi.add_apply]
  have K:=integral_sub' ((A.sub B).add C) D
  change (∫r,36*w Z 2 7 r-198*w Z 4 7 r+252*w Z 6 7 r-198*w Z 8 7 r)=_ at K
  rw [K]
  try simp only [Pi.sub_apply,Pi.add_apply]
  have L:=integral_add' (A.sub B) C
  change (∫r,36*w Z 2 7 r-198*w Z 4 7 r+252*w Z 6 7 r)=_ at L
  rw [L]
  try simp only [Pi.sub_apply,Pi.add_apply]
  have M:=integral_sub' A B
  change (∫r,36*w Z 2 7 r-198*w Z 4 7 r)=_ at M
  rw [M]
  try simp only [Pi.sub_apply,Pi.add_apply]
  simp only [integral_const_mul,I]

theorem weighted_identity{Z:ℝ}(H:0<Z):
    12*Z*(Z^2/2*(I Z 8 4-I Z 10 4)-(3*Z/2)*(I Z 6 4-I Z 8 4)+
      (27/8)*(I Z 4 4-I Z 6 4))=2*V3 Z:=by
  rw [B3_moment H]
  have R0:=recurrence H 6 3
  have R1:=recurrence H 8 3
  have R2:=recurrence H 4 3
  have R3:=recurrence H 6 3
  have R4:=recurrence H 6 4
  have R5:=recurrence H 8 4
  have R6:=recurrence H 2 3
  have R7:=recurrence H 4 3
  have R8:=recurrence H 4 4
  have R9:=recurrence H 6 4
  have R10:=recurrence H 6 5
  have R11:=recurrence H 8 5
  have L0:=raise_den H 2 4
  have L1:=raise_den H 4 4
  have L2:=raise_den H 4 5
  have L3:=raise_den H 6 5
  have L4:=raise_den H 2 5
  have L5:=raise_den H 6 6
  have L6:=raise_den H 8 6
  have L7:=raise_den H 4 6
  have L8:=raise_den H 2 6
  norm_num at R0 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10 R11
  linear_combination (6:ℝ)*Z^2*R0 +
    (-6:ℝ)*Z^2*R1 +
    (3:ℝ)*Z^1*R2 +
    (-9:ℝ)*Z^1*R3 +
    (-24:ℝ)*Z^1*R4 +
    (24:ℝ)*Z^1*R5 +
    (48:ℝ)*R6 +
    (-72:ℝ)*R7 +
    (-96:ℝ)*R8 +
    (144:ℝ)*R9 +
    (120:ℝ)*R10 +
    (-120:ℝ)*R11 +
    (72:ℝ)*L0 +
    (-180:ℝ)*L1 +
    (-540:ℝ)*L2 +
    (612:ℝ)*L3 +
    (72:ℝ)*L4 +
    (972:ℝ)*L5 +
    (-648:ℝ)*L6 +
    (-468:ℝ)*L7 +
    (72:ℝ)*L8
#print axioms raise_den
#print axioms B3_moment
#print axioms weighted_identity
end AdS5CFT4.Localization.DGWThreeIBP
