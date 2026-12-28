import AdS5CFT4.Localization.LiftedSourceJet
import AdS5CFT4.Localization.InstantonChi
import AdS5CFT4.Localization.DInstantonProduct
/-! # Insert actual lifted ν̄ν fermions by sourcing the finite Berezin integral
With the HS normalization already in χ, an antisymmetric SO(6) bilinear
source v couples through χ(v)_{AB}. Differentiate the genuine finite
Gaussian over all 8(N−2) embedding modes. Only the common physical g_YM
normalization of sources is stripped; no angular insertion is assumed. -/
open Real Matrix Complex Finset
open scoped BigOperators ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.LiftedFermions
open AdS5CFT4.Moduli InstantonChi InstantonFermionicGaussian DInstantonProduct
theorem linear_chi (x v:D3Transverse) (t:ℝ):chi (x+t •v)=chi x+(t:ℂ) •chi v := by
  have lin (i j:Fin 6):pair (x+t •v) i j=pair x i j+(t:ℂ)*pair v i j := by
    simp [pair,PiLp.add_apply,PiLp.smul_apply];push_cast;ring
  ext i j;fin_cases i <;>fin_cases j <;>
    simp [chi,bounded,skew,lin,Matrix.smul_apply,Complex.conj_ofReal] <;>ring
def source (n:ℕ) (x v:D3Transverse) (t:ℝ):ℝ :=
  64^n*(∏_k:Fin n,gaussian (chi x+(t:ℂ) •chi v)).re
theorem polynomial (n:ℕ) (x v:D3Transverse):
    source n x v=LiftedSourceJet.P (2*n) (transverseSq x) (transverseDot x v) (transverseSq v) := by
  funext t
  rw [source,←linear_chi,←extra,saturated,Complex.ofReal_re]
  have W (y:D3Transverse):‖y‖^(4*n)=(transverseSq y)^(2*n) := by
    rw [transverseSq_norm,←pow_mul];congr 1;omega
  rw [W,sq_line];unfold LiftedSourceJet.P LiftedSourceJet.U
  field_simp <;>ring
def one (n:ℕ) (x v:D3Transverse):=deriv (source n x v) 0/source n x v 0
def two (n:ℕ) (x v:D3Transverse):=deriv (deriv (source n x v)) 0/source n x v 0
def traceless (n:ℕ) (x:D3Transverse) (ν:FiveSphere):=
  two n x ν.val-(∑i:Fin 6,two n x (transverseAxis i))/6
theorem one_value (n:ℕ) {x:D3Transverse} (h:x≠0) (v:D3Transverse):
    one n x v=4*n*transverseDot x v/transverseSq x := by
  have H:=(transverseSq_pos h).ne'
  rw [one,polynomial,LiftedSourceJet.one _ _ _ _ H];simp [LiftedSourceJet.P,LiftedSourceJet.U]
  field_simp [H] <;>ring
theorem two_value (n:ℕ) {x:D3Transverse} (h:x≠0) (v:D3Transverse):
    two n x v=4*n*transverseSq v/transverseSq x+
       (4*n*(4*n-2))*transverseDot x v^2/(transverseSq x)^2 := by
  have H:=(transverseSq_pos h).ne'
  rw [two,polynomial,LiftedSourceJet.two _ _ _ _ H];simp [LiftedSourceJet.P,LiftedSourceJet.U]
  field_simp [H] <;>ring
theorem two_traceless (n:ℕ) {x:D3Transverse} (h:x≠0) (ν:FiveSphere):
    traceless n x ν=(4*n*(4*n-2))*(transverseDot x ν.val^2-transverseSq x/6)/(transverseSq x)^2 := by
  have V:transverseSq ν.val=1:=unit_sq ν
  have A (i:Fin 6):transverseSq (transverseAxis i)=1:=by simp [transverseSq,transverseAxis,PiLp.toLp_apply,ite_pow]
  simp only [traceless,two_value n h,V,mul_one,A,dot_axis,Finset.sum_add_distrib,
    ←Finset.sum_div,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  change (_ + _)-(_+_*transverseSq x/_)/6=_
  field_simp [(transverseSq_pos h).ne'] <;>ring
#print axioms polynomial
#print axioms two_traceless
end AdS5CFT4.Localization.LiftedFermions
