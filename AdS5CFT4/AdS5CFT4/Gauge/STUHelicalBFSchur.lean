import AdS5CFT4.Gauge.STUHelicalBFPositive
/-! The original helicity mass spectral parameter is not a symmetric
matrix eigenvalue: the metric row contains m² E⋅f. Eliminate that
actual row first, only for m²≤−a1/4. The resulting symmetric Schur
form is strictly increasing from the BF threshold; its positive
determinant is used together with both leading minors. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUHelicalBF
open Matrix
open scoped BigOperators
def bu(u k:ℝ):ℝ:=u+k^2
def schurMat(e:Vec)(u k:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  fun i j=>(if i=j then bu u k else 0)+k*S e i j+u/bu u k*(e i*e j)
def dot(e x:Vec):ℝ:=e 0*x 0+e 1*x 1+e 2*x 2
def canonicalTop(e x:Vec)(ell k z:ℝ)(i:Fin 3):ℝ:=
  (ell-k^2)*x i-k*∑j:Fin 3,S e i j*x j+e i*z
def canonicalBottom(e x:Vec)(ell k z:ℝ):ℝ:=
  ell*dot e x+(ell-k^2)*z

theorem bu_positive {u:ℝ}(U:1/4≤u)(k:ℝ):0<bu u k:=by unfold bu;nlinarith [sq_nonneg k]
theorem scaled_threshold(e:Vec)(k:ℝ)(i j:Fin 3):
    D e k i j=b k*schurMat e (1/4) k i j:=by
  have H:b k=bu (1/4) k:=by unfold b bu;ring
  rw [D,schurMat,←H]
  by_cases E:i=j <;> simp [E] <;> field_simp [(b_positive k).ne'] <;>ring

theorem threshold_quadratic(e x:Vec)(k:ℝ):
    quadratic (D e k) x=b k*quadratic (schurMat e (1/4) k) x:=by
  unfold quadratic
  simp_rw [scaled_threshold e k]
  simp only [Fin.sum_univ_three]
  ring

theorem actual_difference(e x:Vec)(u k:ℝ)(U:1/4≤u):
    quadratic (schurMat e u k) x=
      quadratic (schurMat e (1/4) k) x+(u-1/4)*normSq x+
      (k^2*(u-1/4)/(bu u k*b k))*(dot e x)^2:=by
  have H:bu (1/4) k=b k:=by unfold b bu;ring
  unfold quadratic schurMat
  simp only [Fin.sum_univ_three]
  rw [H]
  norm_num [dot,normSq]
  field_simp [(bu_positive U k).ne',(b_positive k).ne']
  unfold bu b
  ring

theorem schur_positive(e x:Vec)(u k:ℝ)(U:1/4≤u)
    (en:normSq e=2)(ep:∀i,0<gap e i)(xn:x≠fun _=>0):
    0<quadratic (schurMat e u k) x:=by
  have A:=threshold_positive e k x en ep xn
  rw [threshold_quadratic] at A
  have P:0<quadratic (schurMat e (1/4) k) x:=(mul_pos_iff_of_pos_left (b_positive k)).mp A
  rw [actual_difference e x u k U]
  have R:0≤u-1/4:=sub_nonneg.mpr U
  have X:0≤normSq x:=by unfold normSq;positivity
  have T:0≤k^2*(u-1/4)/(bu u k*b k):=
    div_nonneg (mul_nonneg (sq_nonneg _) R) (mul_pos (bu_positive U k) (b_positive k)).le
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg P (mul_nonneg R X))
    (mul_nonneg T (sq_nonneg _))

theorem schur_actual_row(e x:Vec)(u k z:ℝ)(U:1/4≤u)
    (B:canonicalBottom e x (-u) k z=0)(i:Fin 3):
    canonicalTop e x (-u) k z i= -(schurMat e u k*ᵥx) i:=by
  have H:bu u k≠0:=(bu_positive U k).ne'
  have Z:z= -u*dot e x/bu u k:=by
    apply (eq_div_iff H).mpr
    unfold canonicalBottom at B;unfold bu
    linear_combination -B
  rw [Z]
  fin_cases i <;> norm_num [canonicalTop,schurMat,S,mulVec,dotProduct,Fin.sum_univ_three,dot] <;>
    field_simp [H] <;> unfold bu <;> ring

theorem canonical_no_BF(e x:Vec)(u k z:ℝ)(U:1/4≤u)(en:normSq e=2)(ep:∀i,0<gap e i)
    (T:∀i,canonicalTop e x (-u) k z i=0)(B:canonicalBottom e x (-u) k z=0):
    x=(fun _=>0) ∧ z=0:=by
  have V:∀i,(schurMat e u k*ᵥx) i=0:=by
    intro i
    have A:=T i
    rw [schur_actual_row e x u k z U B i] at A
    exact neg_eq_zero.mp A
  have X:x=(fun _=>0):=by
    by_contra N
    have P:=schur_positive e x u k U en ep N
    unfold quadratic at P
    change 0<∑i:Fin 3,x i*(schurMat e u k*ᵥx) i at P
    simp_rw [V,mul_zero] at P
    simp at P
  refine ⟨X,?_⟩
  rw [X] at B
  norm_num [canonicalBottom,dot] at B
  rcases B with E|E
  · exact False.elim ((bu_positive U k).ne' (by unfold bu;linarith))
  · exact E

#print axioms schur_positive
#print axioms schur_actual_row
#print axioms canonical_no_BF
end AdS5CFT4.Gauge.STUHelicalBF
