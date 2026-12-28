import AdS5CFT4.Gauge.NonAbelianWilsonGauss
import AdS5CFT4.Gauge.GaugeDressingMetric
import AdS5CFT4.Gauge.GaugeDressingScalar

/-! Actual radial temporal variation of the selected canonical
SO6 Yang–Mills-plus-real-fundamental scalar action on the AdS5 metric
(at round scalar kinetic matrix). The original non-Abelian curl and
covariant scalar derivative are used; the kinetic metric factors
were verified earlier by original inverse/determinant. Transverse
velocities absent in this homogeneous subsector; potential/spatial
terms independent of A_t variation. Gauge coupling normalization or
full nonlinear IIB consistency not inferred here. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonAbelianWilson
open Matrix
open scoped Matrix.Norms.Operator

def electric (Bt At Atz B:M):M:=Bt-Atz-bracket At B
def dt (At:M)(φ vel:Vec6):Vec6:=vel-At*ᵥφ
def temporal (k w:ℝ)(E:M)(D:Vec6):ℝ:=k/2*pair E E+w/2*dotProduct D D

theorem pair_smul_left (c:ℝ)(P X:M):pair (c • P) X=c*pair P X:=by
  rw [pair,pair,smul_mul_assoc,trace_smul]
  simp
  ring
theorem pair_smul_right (c:ℝ)(P X:M):pair P (c • X)=c*pair P X:=by
  rw [pair_symm P _,pair_smul_left,pair_symm X P]
theorem pair_sub_right (P X Y:M):pair P (X-Y)=pair P X-pair P Y:=by
  rw [pair_symm P _,pair_sub_left,pair_symm X P,pair_symm Y P]

theorem shifted_electric (Bt At Atz B Λ dΛ:M)(ε:ℝ):
    electric Bt (At+ε • Λ) (Atz+ε • dΛ) B=
      electric Bt At Atz B-ε • (dΛ+bracket Λ B):=by
  unfold electric bracket
  simp only [Matrix.add_mul,Matrix.mul_add,smul_mul_assoc,mul_smul_comm,smul_add,smul_sub]
  abel

theorem shifted_dt (At Λ:M)(φ vel:Vec6)(ε:ℝ):
    dt (At+ε • Λ) φ vel=dt At φ vel-ε • (Λ*ᵥφ):=by
  simp [dt,Matrix.add_mulVec,Matrix.smul_mulVec]
  abel

theorem temporal_shift (k w:ℝ)(E J:M)(D χ:Vec6)(ε:ℝ):
    temporal k w (E-ε • J) (D-ε • χ)=
      temporal k w E D-ε*(pair (k • E) J+dotProduct (w • D) χ)+
        ε^2*(k/2*pair J J+w/2*dotProduct χ χ):=by
  unfold temporal
  simp only [pair_sub_left,pair_sub_right,pair_smul_left,pair_smul_right,
    sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,pair_symm J E,dotProduct_comm χ D]
  ring

theorem actual_temporal_source_variation (k w:ℝ)(Bt At Atz B Λ dΛ:M)(φ vel:Vec6):
    HasDerivAt (fun ε:ℝ=>temporal k w (electric Bt (At+ε • Λ) (Atz+ε • dΛ) B)
        (dt (At+ε • Λ) φ vel))
      (-(generator B (k • electric Bt At Atz B) Λ dΛ φ (w • dt At φ vel))) 0:=by
  simp_rw [shifted_electric,shifted_dt,temporal_shift]
  unfold generator
  have H:=(((hasDerivAt_id' (0:ℝ)).mul_const (-(pair (k • electric Bt At Atz B) (dΛ+bracket Λ B)+
    dotProduct (w • dt At φ vel) (Λ*ᵥφ)))).const_add
    (temporal k w (electric Bt At Atz B) (dt At φ vel))).fun_add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const
      (k/2*pair (dΛ+bracket Λ B) (dΛ+bracket Λ B)+w/2*dotProduct (Λ*ᵥφ) (Λ*ᵥφ)))
  convert H using 1 <;>simp [sub_eq_add_neg,mul_neg] <;> funext ε <;> ring

#print axioms shifted_electric
#print axioms temporal_shift
#print axioms actual_temporal_source_variation
end AdS5CFT4.Gauge.NonAbelianWilson
