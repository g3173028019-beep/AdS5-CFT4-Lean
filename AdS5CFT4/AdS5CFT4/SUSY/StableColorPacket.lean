import AdS5CFT4.SUSY.StableColorAdjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
/-! Finite coefficient packets collect every ordered marked word
of a single fixed length, with *positive* Euclidean coefficient
Gram. This is auxiliary Hilbert-Schmidt geometry, not an assumed
Fock Gram on formal trace labels. -/
noncomputable section
namespace AdS5CFT4.SUSY.StableColor
open FullMixed Matrix Finset
open scoped Classical BigOperators Matrix

abbrev Marks (K L m:ℕ) := Fin (m+2)→Label K L
abbrev Packet (K L N m:ℕ) := EuclideanSpace ℂ (Marks K L m × ColorWord N (m+2) × ColorWord N (m+2))

def packetMatrix {K L N m:ℕ} (c:Marks K L m) (P:Packet K L N m) : ColorTensor N (m+2) :=
  Matrix.of (fun x y=>P (c,x,y))

def packetCoord {K L N m:ℕ} (c:Marks K L m) : Packet K L N m→ₗ[ℂ]ColorTensor N (m+2) where
  toFun:=packetMatrix c
  map_add' P Q:=by ext x y;rfl
  map_smul' z P:=by ext x y;rfl

def packetRead {K L N m:ℕ} : Packet K L N m→ₗ[ℂ]Mix K L N :=
  ∑c:Marks K L m,(suRead c).comp (packetCoord c)

lemma packet_read_apply {K L N m:ℕ} (P:Packet K L N m) :
    packetRead P=∑c:Marks K L m,suRead c (packetMatrix c P) := by
  simp [packetRead,packetCoord]

def packetAction {K L N m:ℕ} (a b:Fin N) (P:Packet K L N m) : Packet K L N m :=
  WithLp.toLp 2 (fun c=>colorComm a b (packetMatrix c.1 P) c.2.1 c.2.2)

lemma packet_action_coord {K L N m:ℕ} (a b:Fin N) (P:Packet K L N m) (c:Marks K L m) :
    packetMatrix c (packetAction a b P)=colorComm a b (packetMatrix c P) := by
  ext x y;rfl

theorem packet_gauss {K L N m:ℕ} (a b:Fin N) (P:Packet K L N m) :
    packetRead (packetAction a b P)=G a b (packetRead P) := by
  simp only [packet_read_apply,packet_action_coord,map_sum,actual_gauss_tensor_read,colorComm]

lemma packet_inner_trace {K L N m:ℕ} (P Q:Packet K L N m) :
    inner ℂ P Q=∑c:Marks K L m,hs (packetMatrix c P) (packetMatrix c Q) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  rw [Fintype.sum_prod_type]
  simp only [hs,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,packetMatrix,Matrix.of_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  change Q (c,y,x)*star (P (c,y,x))=star (P (c,y,x))*Q (c,y,x)
  exact mul_comm _ _

theorem packet_action_adjoint {K L N m:ℕ} (a b:Fin N) (P Q:Packet K L N m) :
    inner ℂ (packetAction a b P) Q=inner ℂ P (packetAction b a Q) := by
  simp only [packet_inner_trace,packet_action_coord,colorComm_adjoint]

#print axioms packet_gauss
#print axioms packet_inner_trace
#print axioms packet_action_adjoint
end AdS5CFT4.SUSY.StableColor
