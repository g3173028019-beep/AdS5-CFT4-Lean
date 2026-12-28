import AdS5CFT4.SUSY.FullMixedFlavorPairMatrix
import AdS5CFT4.SUSY.FullMixedCharge
/-! Exact matrix criterion for the finite-color one-loop Ward
identity, with every graded sign already derived on Fock.
Linearity uses the original normal-ordered source; no fictitious
matrix on the redundant trace tags is used in this proof. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset Matrix
open scoped Classical BigOperators

abbrev PairDensity (K L:ℕ):=Matrix (LPair K L) (LPair K L) ℂ

def pairMat {K L:ℕ} (a b:Label K L) : PairDensity K L := Matrix.of (pairGen a b)
def variationMat {K L:ℕ} (a b:Label K L) (h:PairDensity K L) : PairDensity K L :=
  Matrix.of (densityVariation a b (fun u v=>h u v))

def pairGenerator {K L:ℕ} (g:Label K L→Label K L→ℂ) : PairDensity K L :=
  ∑a:Label K L,∑b:Label K L,g a b • pairMat a b

def pairCommutator {K L:ℕ} (g:Label K L→Label K L→ℂ) (h:PairDensity K L) : PairDensity K L :=
  pairGenerator g*h-h*pairGenerator g

lemma pair_elem_comm {K L:ℕ} (a b:Label K L) (h:PairDensity K L) :
    pairMat a b*h-h*pairMat a b=variationMat a b h := by
  ext u v
  simp only [pairMat,variationMat,Matrix.sub_apply,Matrix.mul_apply,Matrix.of_apply]
  exact (actual_pair_density_comm a b (fun w z=>h w z) u v).symm

lemma actual_pairCommutator {K L:ℕ} (g:Label K L→Label K L→ℂ) (h:PairDensity K L) :
    pairCommutator g h=∑a:Label K L,∑b:Label K L,g a b • variationMat a b h := by
  unfold pairCommutator pairGenerator
  simp only [sum_mul,mul_sum,Matrix.smul_mul,Matrix.mul_smul,←sum_sub_distrib,←smul_sub,pair_elem_comm]

def finiteLetterGenerator {K L N:ℕ} (g:Label K L→Label K L→ℂ) : Op K L N :=
  ∑a:Label K L,∑b:Label K L,g a b • flavorE a b

def Hlinear {K L N:ℕ} : PairDensity K L→ₗ[ℂ]Op K L N where
  toFun h:=H (fun u v=>h u v)
  map_add' h k:=by
    apply LinearMap.ext
    intro w
    simp only [H,coefficient,Matrix.add_apply,mul_add,add_mul,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.add_apply,add_smul,sum_add_distrib]
  map_smul' c h:=by
    apply LinearMap.ext
    intro w
    simp only [H,coefficient,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,
      LinearMap.sum_apply,LinearMap.smul_apply,smul_sum,smul_smul]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    congr 1
    ring

theorem actual_finite_flavor_ward {K L N:ℕ} (g:Label K L→Label K L→ℂ) (h:PairDensity K L) (P:spinEven (fun u v=>h u v)) :
    comm (finiteLetterGenerator (N:=N) g) (Hlinear h)=Hlinear (pairCommutator g h) := by
  unfold finiteLetterGenerator
  change comm (∑a:Label K L,∑b:Label K L,g a b • flavorE a b) (H (fun u v=>h u v))=_
  simp only [comm_sumL,comm_smulL]
  simp_rw [actual_flavor_H_covariance _ _ (fun u v=>h u v) P]
  rw [actual_pairCommutator]
  simp only [map_sum,map_smul]
  rfl

theorem actual_finite_flavor_symmetry {K L N:ℕ} (g:Label K L→Label K L→ℂ) (h:PairDensity K L)
    (P:spinEven (fun u v=>h u v)) (C:pairGenerator g*h=h*pairGenerator g) :
    comm (finiteLetterGenerator (N:=N) g) (Hlinear h)=0 := by
  rw [actual_finite_flavor_ward g h P]
  rw [pairCommutator,C,sub_self,map_zero]

#print axioms actual_pairCommutator
#print axioms actual_finite_flavor_ward
#print axioms actual_finite_flavor_symmetry
end AdS5CFT4.SUSY.FullMixed
