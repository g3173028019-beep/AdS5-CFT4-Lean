import AdS5CFT4.Moduli.D5GaugeRankThree
/-! Physical local Lorentzian D5 DBI block with background electric
field and a selected separable internal one-form gauge fluctuation.
The mixed 2×4 part is p⊗k; the internal derivative is the
decomposable a∧b. Keep all mixed entries and contract the actual
inverse electric block before computing the internal determinant. -/
noncomputable section
namespace AdS5CFT4.Moduli.D5Thermal.GaugeMode
open Matrix
open scoped BigOperators
abbrev V2:=Fin 2→ℝ
abbrev M2:=Matrix (Fin 2) (Fin 2) ℝ
abbrev Full:=Matrix (Fin 2⊕Fin 4) (Fin 2⊕Fin 4) ℝ

def electric(f e:ℝ):M2:=!![-f,e;-e,f⁻¹]
def electricInv(f e:ℝ):M2:=((e^2-1)⁻¹) • !![f⁻¹,-e;e,-f]
def kinetic(f:ℝ)(p:V2):ℝ:=f*(p 1)^2-(p 0)^2/f
def outer(p:V2)(k:V4):Matrix (Fin 2) (Fin 4) ℝ:=vecMulVec p k

theorem actual_electric_det{f:ℝ}(hf:f≠0)(e:ℝ):(electric f e).det=e^2-1:=by
  rw [electric,Matrix.det_fin_two]
  simp
  field_simp
  ring

theorem actual_electric_inverse{f e:ℝ}(hf:f≠0)(he:1-e^2≠0):
    electric f e*electricInv f e=1 ∧ electricInv f e*electric f e=1:=by
  have E:e^2-1≠0:=by intro h;apply he;linarith
  constructor <;>ext i j <;>fin_cases i <;>fin_cases j <;>
    simp [electric,electricInv,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>
      field_simp [hf,E] <;>ring

theorem actual_electric_contraction{f e:ℝ}(hf:f≠0)(he:1-e^2≠0)(p:V2)(k:V4):
    (outer p k)ᵀ*electricInv f e*outer p k=(kinetic f p/(1-e^2)) • vecMulVec k k:=by
  have E:e^2-1≠0:=by intro h;apply he;linarith
  ext i j
  simp [outer,electricInv,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMulVec_apply,kinetic]
  field_simp [hf,E,he]
  ring

def dbiSix(f e R t amp:ℝ)(p:V2)(a b k:V4):Full:=
    fromBlocks (electric f e) (t • outer p k) ((-t) • (outer p k)ᵀ)
      ((R^2) • (1:M4)+(t*amp) • wedge a b)

def S(R amp t:ℝ)(a b:V4):ℝ:=1+t^2*(amp/R^2)^2*areaSq a b
def crossFactor(f R amp t:ℝ)(p:V2)(a b k:V4):ℝ:=
    t^2*(kinetic f p/R^2)*dot4 k k+
      t^4*(amp/R^2)^2*(kinetic f p/R^2)*gram3 a b k

theorem actual_schur_block{f e R:ℝ}(hf:f≠0)(he:1-e^2≠0)(hR:R≠0)(t amp:ℝ)(p:V2)(a b k:V4):
    ((R^2) • (1:M4)+(t*amp) • wedge a b)-
      ((-t) • (outer p k)ᵀ)*electricInv f e*(t • outer p k)=
    R^2 • ((1:M4)+(t*(amp/R^2)) • wedge a b+
      (t^2*(kinetic f p/(1-e^2)/R^2)) • vecMulVec k k):=by
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,actual_electric_contraction hf he,smul_add]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp [hR,he]
  ring

/-- Complete finite determinant in which dependence on the
original electric component has not been dropped: the
separation S,C permits a second exact fixed-charge Legendre
transform. -/
theorem actual_D5_gauge_det{f e R:ℝ}(hf:f≠0)(he:1-e^2≠0)(hR:R≠0)
    (t amp:ℝ)(p:V2)(a b k:V4):
    -(dbiSix f e R t amp p a b k).det=
      R^8*((1-e^2)*S R amp t a b+crossFactor f R amp t p a b k):=by
  letI:Invertible (electric f e):=⟨electricInv f e,(actual_electric_inverse hf he).2,
      (actual_electric_inverse hf he).1⟩
  have Ei:⅟(electric f e)=electricInv f e:=rfl
  rw [dbiSix,Matrix.det_fromBlocks₁₁,Ei,actual_schur_block hf he hR,
    Matrix.det_smul,Fintype.card_fin,true_rank_three_det,actual_electric_det hf]
  unfold S crossFactor
  field_simp [he,hR]
  ring

#print axioms actual_electric_inverse
#print axioms actual_electric_contraction
#print axioms actual_D5_gauge_det
end AdS5CFT4.Moduli.D5Thermal.GaugeMode
