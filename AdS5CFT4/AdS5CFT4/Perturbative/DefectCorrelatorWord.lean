import AdS5CFT4.Perturbative.DefectCorrelatorSpinOne

/-! Genuine original marked-site one-contraction polynomial for
arbitrary positive length of condensed scalar single trace and
the length-two singlet Konishi primary. The normalized scalar
propagator p6(x,y) is a physical source (computed separately).
Both background distance factors are kept explicit before taking
the common convention absorbing x3/y3 into the source coefficient.
No statement about additional two-line contractions or loops. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectCorrelator
open Matrix Finset
open AdS5CFT4.Localization.RankJumpNahm (M comm)

theorem projector_smul(k:ℕ)(r:ℂ)(a:M k):
    spinOneProjector k (r•a)=r•spinOneProjector k a:=by
  unfold spinOneProjector
  rw [smul_sum]
  apply sum_congr rfl
  intro j _
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,smul_smul]
  congr 1
  ring

theorem comm_right_smul(k:ℕ)(r:ℂ)(a b:M k):
    comm a (r•b)=r•comm a b:=by
  unfold AdS5CFT4.Localization.RankJumpNahm.comm
  rw [Matrix.mul_smul,Matrix.smul_mul,smul_sub]

theorem hard_smul(k:ℕ)(p0 p6 r:ℂ)(i j:Fin 3)(a:M k):
    hardL1 k p0 p6 i j (r•a)=r•hardL1 k p0 p6 i j a:=by
  have E:(∑l:Fin 3,(-Complex.I*eps i j l)•
      comm (generator k l) (r•spinOneProjector k a))=
      r•(∑l:Fin 3,(-Complex.I*eps i j l)•
        comm (generator k l) (spinOneProjector k a)):=by
    rw [smul_sum]
    apply sum_congr rfl
    intro l _
    rw [comm_right_smul,smul_smul,smul_smul]
    congr 1
    ring
  unfold hardL1
  rw [projector_smul,E,smul_add]
  simp only [smul_smul]
  module

def classical(k:ℕ)(z:ℝ)(i:Fin 3):M k:=((z:ℂ)⁻¹)•generator k i

/-- The derivative of Tr sum_{I=1}^6 φ_I² at the background supplies
2 φ_j^cl for the three condensed flavors and zero for the rest.
Apply the original hard covariance to this actual source. -/
def K2source(k:ℕ)(p0 p6:ℂ)(y:ℝ)(i:Fin 3):M k:=
  ∑j:Fin 3,hardL1 k p0 p6 i j ((2/(y:ℂ))•generator k j)

theorem actual_K2source(k:ℕ)(K:2≤k)(p0 p6:ℂ)(y:ℝ)(i:Fin 3):
    K2source k p0 p6 y i=(2*p6/(y:ℂ))•generator k i:=by
  unfold K2source
  simp_rw [hard_smul]
  rw [←smul_sum,actual_collective_propagator k K p0 p6 i,smul_smul]
  congr 1
  ring

theorem actual_replacement(k:ℕ)(K:2≤k)(p0 p6:ℂ)(x y:ℝ)(hx:x≠0)(i:Fin 3):
    K2source k p0 p6 y i=(2*p6*(x:ℂ)/(y:ℂ))•classical k x i:=by
  rw [actual_K2source k K, classical,smul_smul]
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr hx]
  <;>ring

def product {k:ℕ}(T:Fin 3→M k):List (Fin 3)→M k
  | []=>1
  | i::w=>T i*product T w

/-- Literal one mark at any position of the original ordered product. -/
def markedProduct {k:ℕ}(T R:Fin 3→M k):List (Fin 3)→M k
  | []=>0
  | i::w=>R i*product T w+T i*markedProduct T R w

theorem actual_mark_length{k:ℕ}(T R:Fin 3→M k)(r:ℂ)(w:List (Fin 3))
    (S:∀i,R i=r•T i):
    markedProduct T R w=(((w.length:ℂ)*r):ℂ)•product T w:=by
  induction w with
  | nil=>simp [markedProduct,product]
  | cons i w ih=>
    rw [markedProduct,product,S,ih]
    simp only [Matrix.smul_mul,Matrix.mul_smul,List.length_cons,Nat.cast_succ]
    module

def treeWord(k:ℕ)(x:ℝ)(w:List (Fin 3)):ℂ:=(product (classical k x) w).trace
def oneContraction(k:ℕ)(p0 p6:ℂ)(x y:ℝ)(w:List (Fin 3)):ℂ:=
  (markedProduct (classical k x) (K2source k p0 p6 y) w).trace

theorem actual_one_contraction(k:ℕ)(K:2≤k)(p0 p6:ℂ)(x y:ℝ)(hx:x≠0)
    (w:List (Fin 3)):
    oneContraction k p0 p6 x y w=
      (2*(w.length:ℂ)*p6*(x:ℂ)/(y:ℂ))*treeWord k x w:=by
  unfold oneContraction treeWord
  rw [actual_mark_length _ _ _ _ (actual_replacement k K p0 p6 x y hx),
    Matrix.trace_smul,smul_eq_mul]
  ring

#print axioms actual_K2source
#print axioms actual_mark_length
#print axioms actual_one_contraction
end AdS5CFT4.Perturbative.DefectCorrelator
