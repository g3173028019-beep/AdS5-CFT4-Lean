import AdS5CFT4.SUSY.SuperTranslations
import AdS5CFT4.SUSY.ConformalGenerators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The same spacetime conformal transformations in twistor and AdS null-cone charts
A real Minkowski point x gives the H-isotropic graph [i X;1], X=σ(x). The
nilpotent P,K blocks of the previously computed Q,Q and S,S brackets act on
these two-planes. K uses the opposite Pauli matrix adj σ(b). Its change of
chart is precisely the AdS boundary change, including the exceptional locus. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super
open scoped Matrix
open AdS5CFT4.SUSY.Conformal

def sigma (x : Vec) : Bispinor := pauli ⟨x 0,x 1,x 2,x 3⟩
def barSigma (x : Vec) : Bispinor := (sigma x).adjugate

theorem sigma_herm (x : Vec) : (sigma x)ᴴ = sigma x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigma,pauli,Matrix.conjTranspose_apply,Complex.star_def,sub_eq_add_neg]

theorem sigma_add (x y : Vec) : sigma (x+y)=sigma x+sigma y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigma,pauli] <;> ring

theorem sigma_scale (r : ℝ) (x : Vec) : sigma (r • x)=(r:ℂ) • sigma x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigma,pauli,smul_eq_mul] <;> ring

theorem sigma_det (x : Vec) : (sigma x).det = -(dot x x:ℂ) := by
  rw [sigma,pauli_det]; simp [FourMomentum.square,dot,pow_two]

theorem bar_twice (x : Vec) : (barSigma x).adjugate=sigma x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [barSigma,Matrix.adjugate_fin_two]

theorem bar_det (x : Vec) : (barSigma x).det= -(dot x x:ℂ) := by
  rw [← sigma_det x]; simp [barSigma,Matrix.det_adjugate]

theorem bar_trace_pair (b x : Vec) : (barSigma b * sigma x).trace = -2*(dot b x:ℂ) := by
  apply Complex.ext <;>
    simp [barSigma,sigma,pauli,Matrix.adjugate_fin_two,Matrix.trace,Matrix.mul_apply,
      Fin.sum_univ_two,dot,Complex.mul_re,Complex.mul_im] <;> ring

def graph (X : Bispinor) : Matrix T4 S2 ℂ := Matrix.fromRows (Complex.I • X) 1

theorem graph_isotropic (x : Vec) : (graph (sigma x))ᴴ*H*graph (sigma x) = 0 := by
  simp [graph,H,Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromBlocks,Matrix.fromCols_mul_fromRows,Matrix.conjTranspose_smul,
    sigma_herm,Complex.star_def]

theorem translation_graph (a x : Vec) :
    ((1:TMat)+pTw (sigma a))*graph (sigma x)=graph (sigma (x+a)) := by
  rw [Matrix.add_mul,Matrix.one_mul,sigma_add]
  simp only [pTw,graph,Matrix.fromBlocks_mul_fromRows,Matrix.zero_mul,Matrix.mul_one,
    add_zero,zero_add,smul_add]
  ext (i|i) j <;> simp [Matrix.fromRows,Sum.elim]

def chartMatrix (b x : Vec) : Bispinor := 1-barSigma b * sigma x

theorem special_graph (b x : Vec) :
    ((1:TMat)+kTw (barSigma b))*graph (sigma x)=
      Matrix.fromRows (Complex.I • sigma x) (chartMatrix b x) := by
  rw [Matrix.add_mul,Matrix.one_mul]
  simp only [kTw,graph,Matrix.fromBlocks_mul_fromRows,Matrix.zero_mul,Matrix.mul_one,
    add_zero,zero_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,neg_one_smul]
  ext (i|i) j <;> simp [Matrix.fromRows,chartMatrix,Sum.elim,sub_eq_add_neg]

private theorem det_one_sub (M : Bispinor) : (1-M).det=1-M.trace+M.det := by
  simp [Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two,Matrix.one_apply]; ring

private theorem adj_one_sub (M : Bispinor) : (1-M).adjugate=1-M.adjugate := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two,Matrix.one_apply]

/-- Exactly the same obstruction in the 2×2 spinor graph chart and 6D cone chart. -/
theorem chart_det (b x : Vec) : (chartMatrix b x).det=(denominator b x:ℂ) := by
  rw [chartMatrix,det_one_sub,bar_trace_pair,Matrix.det_mul,bar_det,sigma_det]
  simp [denominator]; ring

theorem chart_numerator (b x : Vec) : sigma x*(chartMatrix b x).adjugate =
    sigma (x+dot x x • b) := by
  rw [chartMatrix,adj_one_sub,Matrix.mul_sub,Matrix.mul_one,Matrix.adjugate_mul_distrib,
    ← Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul,bar_twice,sigma_det,
    sigma_add,sigma_scale,neg_smul,sub_neg_eq_add]

/-- On its affine domain the twistor fractional action coincides with the
actual boundary action of the six-coordinate bulk isometry. No assertion is
made about gauge correlation functions from this kinematic intertwiner. -/
theorem special_twistor_is_boundary (b x : Vec) (h : denominator b x≠0) :
    sigma x * (chartMatrix b x)⁻¹ = sigma (patch (special b (boundary x))) := by
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.mul_smul,chart_numerator,chart_det,
    (boundary_special_chart b x).2 h,sigma_scale,Complex.ofReal_inv]

#print axioms graph_isotropic
#print axioms translation_graph
#print axioms special_twistor_is_boundary
end AdS5CFT4.SUSY.Super
