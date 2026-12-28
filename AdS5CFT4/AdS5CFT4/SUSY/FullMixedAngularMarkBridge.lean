import AdS5CFT4.SUSY.FullMixedFlavorMatrixWard
import AdS5CFT4.SUSY.HarmonicIntegratedDensity
/-! Exact interface between the complete two-singleton angular
operator and finite-color marked H₂. Marked basis vectors are
actual physical pair occupations, with specified nonzero
normalization/phase. The finite marked span closure and the
identification of the actual pair generator with the graded
coproduct are explicit, not silently presumed for a cutoff. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarkedAngular
open FullMixed
open scoped Classical BigOperators
open Finset

structure Mark (K L:ℕ) where
  read : LPair K L→HarmonicPair.Occ
  injective : Function.Injective read
  scale : LPair K L→ℂ
  nonzero : ∀u,scale u≠0
  physical : ∀u,HarmonicPair.weightExp false (read u)=2 ∧ HarmonicPair.weightExp true (read u)=2

def vector {K L:ℕ} (M:Mark K L) (u:LPair K L) : HarmonicPair.PairFock :=
  M.scale u • HarmonicPair.basis (M.read u)

def dual {K L:ℕ} (M:Mark K L) (u:LPair K L) :
    HarmonicPair.PairFock→ₗ[ℂ]ℂ :=
  (M.scale u)⁻¹ • HarmonicPair.basis.coord (M.read u)

theorem dual_vector {K L:ℕ} (M:Mark K L) (u v:LPair K L) :
    dual M u (vector M v)=if u=v then 1 else 0 := by
  simp only [dual,vector,LinearMap.smul_apply,map_smul,smul_eq_mul,Module.Basis.coord_apply,
    Module.Basis.repr_self_apply]
  by_cases E:u=v
  · subst v
    simp [M.nonzero]
  · have H:M.read v≠M.read u:=fun H=>E (M.injective H).symm
    simp [E,H]

theorem actual_mark_phys {K L:ℕ} (M:Mark K L) (u:LPair K L) :
    HarmonicPair.physical (vector M u)=vector M u := by
  rw [vector,map_smul,HarmonicPair.physical_basis,if_pos (M.physical u)]

def matrixRead {K L:ℕ} (M:Mark K L) (A:HarmonicPair.PairOp) : PairDensity K L :=
  Matrix.of (fun u v=>dual M u (A (vector M v)))

/-- A finite mark is closed under A if every actual outgoing
state lies in the literal span of the marked physical vectors.
No numerical truncation of discarded components is accepted. -/
def closed {K L:ℕ} (M:Mark K L) (A:HarmonicPair.PairOp) : Prop :=
  ∀v:LPair K L,∃c:LPair K L→ℂ,A (vector M v)=∑u:LPair K L,c u • vector M u

theorem actual_closed_read {K L:ℕ} (M:Mark K L) (A:HarmonicPair.PairOp) (P:closed M A)
    (v:LPair K L) :
    A (vector M v)=∑u:LPair K L,matrixRead M A u v • vector M u := by
  obtain ⟨c,C⟩:=P v
  have H (u:LPair K L) : matrixRead M A u v=c u := by
    change dual M u (A (vector M v))=c u
    rw [C,map_sum]
    simp [map_smul,smul_eq_mul,dual_vector]
  rw [C]
  simp only [H]

theorem matrixRead_mul {K L:ℕ} (M:Mark K L) (A B:HarmonicPair.PairOp) (P:closed M B) :
    matrixRead M (A*B)=matrixRead M A*matrixRead M B := by
  ext u v
  change dual M u (A (B (vector M v)))=_
  rw [actual_closed_read M B P v]
  simp only [map_sum,map_smul,smul_eq_mul,Matrix.mul_apply,matrixRead,Matrix.of_apply]
  apply sum_congr rfl
  intro t _
  ring

theorem integrated_mark_commutes {K L:ℕ} (M:Mark K L) (i j:HarmonicPair.SI)
    (PH:closed M HarmonicPair.integratedH) (PG:closed M (HarmonicPair.totalE i j)) :
    matrixRead M (HarmonicPair.totalE i j)*matrixRead M HarmonicPair.integratedH=
      matrixRead M HarmonicPair.integratedH*matrixRead M (HarmonicPair.totalE i j) := by
  rw [←matrixRead_mul M _ _ PH,←matrixRead_mul M _ _ PG,HarmonicPair.integrated_global_bilinear]

theorem angular_finite_color_Ward {K L N:ℕ} (M:Mark K L) (i j:HarmonicPair.SI)
    (g:Label K L→Label K L→ℂ)
    (PH:closed M HarmonicPair.integratedH) (PG:closed M (HarmonicPair.totalE i j))
    (Gread:matrixRead M (HarmonicPair.totalE i j)=pairGenerator g)
    (P:spinEven (fun u v=>matrixRead M HarmonicPair.integratedH u v)) :
    comm (finiteLetterGenerator (N:=N) g) (Hlinear (matrixRead M HarmonicPair.integratedH))=0 := by
  apply actual_finite_flavor_symmetry g _ P
  have E:=integrated_mark_commutes M i j PH PG
  rwa [Gread] at E

#print axioms dual_vector
#print axioms actual_closed_read
#print axioms matrixRead_mul
#print axioms angular_finite_color_Ward
end AdS5CFT4.SUSY.MarkedAngular
