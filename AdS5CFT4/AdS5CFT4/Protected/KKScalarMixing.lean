import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Linearized graviton/five-form scalar mixing on AdS₅ × S⁵
Primary input: S. Lee, S. Minwalla, M. Rangamani, N. Seiberg,
hep-th/9806074 v3, §3.3, (3.6), (3.9)-(3.12), https://arxiv.org/pdf/hep-th/9806074#page=8.
The input is the gauge-fixed *linearized* equations on the stipulated common-radius
background. They are not derived here from a full 10d action or from Yang–Mills.
For a scalar harmonic -∇²_S Y = λY at k≥2 the traceless-Hessian constraint is
nondegenerate. h is the internal metric trace, g the auxiliary trace h', b the
four-form-potential scalar. D = L²□_AdS. We verify elimination and field-level
diagonalization without assuming either mass formula. -/
noncomputable section
namespace AdS5CFT4.Protected.KK

def angular (k : ℝ) := k*(k+4)
def light (k : ℝ) := k*(k-4)
def heavy (k : ℝ) := (k+4)*(k+8)

section Fields
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Projected 10d Einstein/self-duality equations in the LMRS normalization, with the
angular eigenvalue separated. Applicability to k=0,1 is explicitly not asserted. -/
structure Linearized (D : E →ₗ[ℝ] E) (lam : ℝ) (h b g : E) : Prop where
  constraint : (1/2:ℝ) • g = (8/15:ℝ) • h
  form : D b = lam • b - (1/2:ℝ) • g + (4/3:ℝ) • h
  metric : D h = (lam+32) • h + (80*lam) • b + lam • (g - (16/15:ℝ) • h)

theorem reduced {D : E →ₗ[ℝ] E} {lam : ℝ} {h b g : E} (sol : Linearized D lam h b g) :
    g = (16/15:ℝ) • h ∧ D h = (lam+32) • h + (80*lam) • b ∧
    D b = (4/5:ℝ) • h + lam • b := by
  have hg : g = (16/15:ℝ) • h := calc
    g = (2:ℝ) • ((1/2:ℝ) • g) := by module
    _ = (16/15:ℝ) • h := by rw [sol.constraint]; module
  refine ⟨hg,?_,?_⟩
  · simpa [hg] using sol.metric
  · rw [sol.form,hg]; module

def sMode (k : ℝ) (h b : E) : E := (20*(k+2))⁻¹ • (h - (10*(k+4)) • b)
def tMode (k : ℝ) (h b : E) : E := (20*(k+2))⁻¹ • (h + (10*k) • b)

/-- Both independent field combinations obey Klein–Gordon equations. -/
theorem field_equations {D : E →ₗ[ℝ] E} {k : ℝ} {h b g : E}
    (sol : Linearized D (angular k) h b g) :
    D (sMode k h b) = light k • sMode k h b ∧
    D (tMode k h b) = heavy k • tMode k h b := by
  obtain ⟨_,hh,hb⟩ := reduced sol
  constructor
  · simp only [sMode, map_smul, map_sub, hh, hb, angular, light]
    module
  · simp only [tMode, map_smul, map_add, hh, hb, angular, heavy]
    module

end Fields

/-- Raw mass matrix in the *mixed* (h,b) variables. In particular k(k+4) alone is not
the mass of the chiral primary. -/
def massMatrix (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![angular k+32, 80*angular k; 4/5, angular k]
def modes (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![10*k,10*(k+4);-1,1]

theorem eigenbasis (k : ℝ) :
    massMatrix k * modes k = modes k * !![light k,0;0,heavy k] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [massMatrix,modes,angular,light,heavy,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem modes_det (k : ℝ) : (modes k).det = 20*(k+2) := by
  simp [modes, Matrix.det_fin_two]; ring

theorem characteristic (k x : ℝ) :
    (x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - massMatrix k).det =
      (x-light k)*(x-heavy k) := by
  simp [massMatrix,Matrix.det_fin_two,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
    angular,light,heavy]
  ring

theorem physical_spectrum (k : ℕ) (hk : 2 ≤ k) :
    (modes k).det ≠ 0 ∧ light k < heavy k ∧
    ∀ x : ℝ, (x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - massMatrix k).det=0 ↔
       x=light k ∨ x=heavy k := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨by rw [modes_det]; positivity, by unfold light heavy; nlinarith,?_⟩
  intro x
  rw [characteristic, mul_eq_zero, sub_eq_zero, sub_eq_zero]

end AdS5CFT4.Protected.KK
#print axioms AdS5CFT4.Protected.KK.reduced
#print axioms AdS5CFT4.Protected.KK.field_equations
#print axioms AdS5CFT4.Protected.KK.physical_spectrum
