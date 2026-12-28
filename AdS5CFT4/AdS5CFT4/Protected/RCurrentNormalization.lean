import AdS5CFT4.Protected.RCurrentFreeScalar
import AdS5CFT4.Protected.RCurrentWeylSpin
import AdS5CFT4.Protected.MaxwellSourceEquation
import AdS5CFT4.SUSY.ScalarReality
/-! # One independent finite-rank R-current normalization fixes the Maxwell kinetic term
Use the Hermitian SO(2) generator of unit complex-scalar charge, not the
differently normalized tr_fund(T²)=1/2 generator. Four chiral Weyl weights
(+,+,−,−)/2 act on the actual scalar antisymmetric six via TX+XTᵀ:
one complex scalar has charge 1 and the other four real scalars are neutral.
The vector is neutral. Nonrenormalization is not assumed about a path integral. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.RCurrent
open Real Matrix MaxwellSource
open scoped Matrix
def charge:Idx→ℝ:= ![1/2,1/2,-(1/2),-(1/2)]
def T:Matrix Idx Idx ℂ:=diagonal (fun i=>(charge i:ℂ))
def induced (S:Matrix Idx Idx ℂ):=T*S+S*T.transpose
def action (z:AdS5CFT4.SUSY.Scalar.Three):AdS5CFT4.SUSY.Scalar.Three:= ![Complex.I*z 0,0,0]

/-- Infinitesimal anti-Hermitian action iT on the actual three-complex-component scalar pack. -/
theorem scalar_charges (z:AdS5CFT4.SUSY.Scalar.Three):
    Complex.I • induced (AdS5CFT4.SUSY.Scalar.pack z)=AdS5CFT4.SUSY.Scalar.pack (action z):=by
  have A (X:Matrix Idx Idx ℂ) (i j:Idx) : induced X i j=(charge i:ℂ)*X i j+X i j*(charge j:ℂ):=by
    unfold induced T;rw [Matrix.diagonal_transpose,Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  ext i j;change Complex.I * induced _ i j=_
  rw [A];fin_cases i <;> fin_cases j <;>
    simp [induced,T,charge,AdS5CFT4.SUSY.Scalar.pack,action,Matrix.mul_apply,
      Matrix.transpose_apply,Matrix.diagonal_apply,Matrix.smul_apply,Fin.sum_univ_four,
      smul_eq_mul,map_mul] <;> push_cast <;> ring

theorem generator_index:(∑ i:Idx,(charge i)^2)=1:=by norm_num [charge,Fin.sum_univ_four]

theorem weyl_current {x:E4} (hx:x≠0) (i j:Idx):
    weylWick x i j=(((1/(2*π^4))*twoPoint x 0 i j:ℝ):ℂ):=by
  have D:(‖x‖:ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.mpr hx
  have P:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
  have N:(∑ k:Idx,(x k:ℂ)^2)=(‖x‖:ℂ)^2:=by exact_mod_cast (EuclideanSpace.real_norm_sq_eq x).symm
  rw [weylWick,trace_four,N];unfold twoPoint I2
  simp only [dist_zero_right,PiLp.zero_apply,sub_zero];push_cast;field_simp [D,P] <;> ring

def n4Wick (n:ℕ) (x:E4) (i j:Idx):ℂ:=∑ _:Fin n,((scalarWick x i j:ℂ)+∑ k:Idx,(charge k:ℂ)^2*weylWick x i j)
def freeCJ (n:ℕ):ℝ:=3*n/(4*π^4)
theorem true_free_total (n:ℕ) {x:E4} (hx:x≠0) (i j:Idx):
    n4Wick n x i j=((freeCJ n*twoPoint x 0 i j:ℝ):ℂ):=by
  unfold n4Wick;rw [scalar_current hx,weyl_current hx,←Finset.sum_mul]
  have H:(∑ k:Idx,(charge k:ℂ)^2)=1:=by exact_mod_cast generator_index
  rw [H];simp;unfold freeCJ;push_cast;ring

/-- In AdS-radius units and with a unit boundary coupling to this generator,
matching the *two* separately measured two-point coefficients fixes g₅²/L.
This is a calibration iff, not a derivation from ten-dimensional IIB. -/
theorem kinetic_calibration {n:ℕ} (hn:0<n) {κ:ℝ} (h:0<κ):
    (6/π^2)/κ=freeCJ n ↔ κ=8*π^2/n:=by
  have N:0<(n:ℝ):=by exact_mod_cast hn
  unfold freeCJ;field_simp [pi_ne_zero,N.ne',h.ne']
  constructor <;> intro H <;> nlinarith [sq_pos_of_pos pi_pos]

end AdS5CFT4.Protected.Witten.RCurrent
#print axioms AdS5CFT4.Protected.Witten.RCurrent.scalar_charges
#print axioms AdS5CFT4.Protected.Witten.RCurrent.true_free_total
#print axioms AdS5CFT4.Protected.Witten.RCurrent.kinetic_calibration
