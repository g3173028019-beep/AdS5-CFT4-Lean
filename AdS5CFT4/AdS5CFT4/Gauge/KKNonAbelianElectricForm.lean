import AdS5CFT4.Gauge.KKNonAbelianFourForm
/-! Original electric four-form projection and local Eq.(7)
coefficient, with explicit physical source convention. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators

def electric4(L:ℝ)(Z:Mat)(a b:Vec):ℝ:=
    -L^3/2*(∑i:I,∑j:I,Z i j*(a i*b j-a j*b i))

theorem matPair_sum(S:Mat)(a b:Vec):matPair S a b=∑i:I,∑j:I,S i j*(a i*b j):=by
  unfold matPair dot action Matrix.mulVec dotProduct
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem matPair_skew(S:Mat)(h:skew S)(a b:Vec):matPair S b a= -matPair S a b:=by
  have J:=skew_pair S h b a
  unfold matPair
  rw [dot_comm (action S b) a] at J
  exact J

theorem actual_electric_four_projection(L:ℝ)(Z:Mat)(hz:skew Z)(a b:Vec):
    electric4 L Z a b= -L^3*matPair Z a b:=by
  unfold electric4
  have J:(∑i:I,∑j:I,Z i j*(a i*b j-a j*b i))=matPair Z a b-matPair Z b a:=by
    rw [matPair_sum,matPair_sum]
    have P (i j:I):Z i j*(a i*b j-a j*b i)=Z i j*(a i*b j)-Z i j*(b i*a j):=by ring
    simp_rw [P,Finset.sum_sub_distrib]
  rw [J,matPair_skew Z hz a b]
  ring

theorem matPair_smul(t:ℝ)(Z:Mat)(a b:Vec):matPair (t•Z) a b=t*matPair Z a b:=by
  unfold matPair dot action Matrix.mulVec dotProduct
  simp_rw [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def fullYangMillsSlice(L:ℝ)(Z:Mat)(F:X→X→Mat)(μ ν ρ σ:X)(y a b:Vec):ℝ:=
    electric4 L Z a b+magnetic4 L F μ ν ρ σ y a b
def equation7(L:ℝ)(Z:Mat)(F:X→X→Mat)(μ ν ρ σ:X):Mat:=Z+L•CS4 F μ ν ρ σ
theorem actual_full_YM_projection(L:ℝ)(Z:Mat)(hz:skew Z)(F:X→X→Mat)(hf:∀μ ν,skew (F μ ν))
    (μ ν ρ σ:X)(y a b:Vec)(hy:unit y)(ha:tangent y a)(hb:tangent y b):
    fullYangMillsSlice L Z F μ ν ρ σ y a b= -L^3*matPair (equation7 L Z F μ ν ρ σ) a b:=by
  unfold fullYangMillsSlice equation7
  rw [actual_electric_four_projection L Z hz,actual_magnetic_four_projection L F hf μ ν ρ σ y a b hy ha hb,
    matPair_add,matPair_smul]
  ring

#print axioms actual_electric_four_projection
#print axioms actual_full_YM_projection
end AdS5CFT4.Gauge.KKNonAbelian
