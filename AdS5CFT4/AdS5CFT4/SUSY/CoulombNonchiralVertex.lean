import AdS5CFT4.SUSY.Ward
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Four-derivative nonchiral Coulomb supervertex

Wang--Yin arXiv:1503.02077, Eq.(2.18), ψ-representation.
Four of the physical multiplying supercharges use λ, the other
four use tildeλ. The dual charges use the opposite Weyl spinors.
The full Ward identities of this literal exterior polynomial and
its selected four-photon/two-bottom-scalar component are checked.
Completeness of the classification of higher-point supervertices
is a separate physical input.
-/
noncomputable section
namespace AdS5CFT4.SUSY.CoulombNonchiral
open Ward Matrix BigOperators
open scoped Matrix
variable {n:ℕ}

def inSpin (u v:Fin n→ Weyl)(a:Fin 4):Fin n→ Weyl :=
  if a.val<2 then u else v
def outSpin (u v:Fin n→ Weyl)(a:Fin 4):Fin n→ Weyl :=
  if a.val<2 then v else u

def qMixed (u v:Fin n→ Weyl)(s:Fin 2)(a:Fin 4):LegVector n :=
  qVector (inSpin u v a) s a
def dMixed (u v:Fin n→ Weyl)(s:Fin 2)(a:Fin 4):Module.Dual ℂ (LegVector n) :=
  qDual (outSpin u v a) s a

def factors (u v:Fin n→ Weyl)(j:Fin 8):LegVector n :=
  qMixed u v (order.symm j).2 (order.symm j).1
def vertex (u v:Fin n→ Weyl):SuperPoly n:=
  ExteriorAlgebra.ιMulti ℂ 8 (factors u v)

lemma swapped_conserved (u v:Fin n→Weyl)(h:∀s a,totalP u v s a=0)(s a:Fin 2):
    totalP v u s a=0 := by
  have E:=h a s
  unfold totalP momentum at E ⊢
  simpa [mul_comm] using E

lemma actual_pair (u v:Fin n→ Weyl)(h:∀s a,totalP u v s a=0)
    (s t:Fin 2)(a b:Fin 4):
    dMixed u v t b (qMixed u v s a)=0 := by
  unfold dMixed qMixed
  rw [qDual_qVector]
  by_cases H:a=b
  · subst b
    by_cases L:a.val<2
    · simp [inSpin,outSpin,L,h]
    · simp [inSpin,outSpin,L,swapped_conserved u v h]
  · simp [H]

lemma contract_zero {V:Type*}[AddCommGroup V][Module ℂ V](f:Module.Dual ℂ V)
    {m:ℕ}(w:Fin m→V)(h:∀i,f (w i)=0):
    CliffordAlgebra.contractLeft f (ExteriorAlgebra.ιMulti ℂ m w)=0:=by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [ExteriorAlgebra.ιMulti_succ_apply,CliffordAlgebra.contractLeft_ι_mul,
      h 0,zero_smul,ih (Matrix.vecTail w) (fun j=>h j.succ),mul_zero,sub_zero]

theorem actual_Ward (u v:Fin n→ Weyl)(h:∀s a,totalP u v s a=0)
    (s:Fin 2)(a:Fin 4):
    ExteriorAlgebra.ι ℂ (qMixed u v s a)*vertex u v=0 ∧
    CliffordAlgebra.contractLeft (dMixed u v s a) (vertex u v)=0 := by
  constructor
  · have H:=ExteriorAlgebra.ι_mul_prod_list (R:=ℂ) (factors u v) (order (a,s))
    simpa only [factors,vertex,ExteriorAlgebra.ιMulti_apply,Equiv.symm_apply_apply] using H
  · apply contract_zero
    intro j
    exact actual_pair u v h _ _ _ _

def scaleVec (z:ℂ):LegVector n→ₗ[ℂ] LegVector n:=z • LinearMap.id

/-- Literal ψ phase: all four mixed creation variables have charge
+1; the physical scalar ψ vacuum has R-character z⁻² on each leg.
This convention is checked independently in ParticleHole. -/
def phase (z:ℂ)(p:SuperPoly n):SuperPoly n:=
  (z^(2*n))⁻¹ • ExteriorAlgebra.map (scaleVec z) p

theorem actual_weight (z:ℂ)(u v:Fin n→ Weyl):
    phase z (vertex u v)=((z^(2*n))⁻¹*z^8) • vertex u v := by
  unfold phase vertex
  rw [ExteriorAlgebra.map_apply_ιMulti]
  have H:(⇑(scaleVec z)∘factors u v) = (fun j=>z • factors u v j):=rfl
  rw [H,AlternatingMap.map_smul_univ,smul_smul]
  simp

theorem six_point_weight (z:ℂ)(hz:z≠0)(u v:Fin 6→ Weyl):
    phase z (vertex u v)=(z^4)⁻¹ • vertex u v := by
  have H:((z^(2*6:ℕ))⁻¹*z^8)=(z^4)⁻¹:=by
    norm_num
    field_simp [hz]
  rw [actual_weight,H]

#print axioms actual_Ward
#print axioms six_point_weight
end AdS5CFT4.SUSY.CoulombNonchiral
