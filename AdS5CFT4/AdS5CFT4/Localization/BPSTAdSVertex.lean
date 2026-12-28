import AdS5CFT4.Localization.BPSTDilatino
import AdS5CFT4.Localization.BPSTSpinConnection
import AdS5CFT4.Localization.BPSTSeparated
/-! # Compare the full local SU(2) sixteen-current tensor with the AdS spin vertex
Take the actual independent Dirac kernels as the rows of a sixteen-spinor
contact vertex. The equality below is stronger than matching a scalar
weight or a list of conformal dimensions. Absolute D-instanton coupling
and the microscopic 10d vertex normalization remain independent inputs. -/
open Real Matrix MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.BPSTAdSVertex
open AdS5CFT4.Protected.Witten BPSTContactBounds BPSTBerezin BPSTContact
def row : B→Fin 2 | .inl i=>i | .inr i=>i
def incoming (z:ℝ) (a:E4) (x:J→E4) (A:Fin 4) : Matrix B B ℂ :=
  fun b c ↦BPSTDiracGradient.kernel z (BPSTDictionary.q a (x (b,A))) (.inl (row b)) c
def vertex (z:ℝ) (a:E4) (x:J→E4) := top (Matrix.blockDiagonal (incoming z a x))
private theorem raw (z:ℝ) (a p:E4) :
    z^4/(BPSTConnection.D z (BPSTDictionary.q a p))^4=k z p a := by
  unfold BPSTConnection.D k;rw [BPSTDictionary.distance,dist_comm a p]
theorem legs {z:ℝ} (h:0<z) (a:E4) (x:J→E4) (A:Fin 4) :
    incoming z a x A=Matrix.diagonal (fun b ↦(k z (x (b,A)) a:ℂ))*factors z (fun j ↦a j) (fun i j ↦x i j) A := by
  ext b c;rw [Matrix.diagonal_mul];cases b with
  | inl i=>
    cases c with
    | inl j=>
      rw [incoming,row,(BPSTDilatino.upper_blocks h _ _ _).1,raw];simp [factors,four,Matrix.smul_apply,mul_assoc]
    | inr j=>
      rw [incoming,row,(BPSTDilatino.upper_blocks h _ _ _).2,raw];simp [factors,four,rows,lower,BPSTDictionary.q,PiLp.sub_apply,Matrix.smul_apply,div_eq_mul_inv,mul_assoc] <;>exact Or.inl (Or.inl rfl)
  | inr i=>
    cases c with
    | inl j=>
      rw [incoming,row,(BPSTDilatino.upper_blocks h _ _ _).1,raw];simp [factors,four,Matrix.smul_apply,mul_assoc]
    | inr j=>
      rw [incoming,row,(BPSTDilatino.upper_blocks h _ _ _).2,raw];simp [factors,four,rows,upper,BPSTDictionary.q,PiLp.sub_apply,Matrix.smul_apply,div_eq_mul_inv,mul_assoc] <;>exact Or.inl (Or.inl rfl)
theorem vertex_value {z:ℝ} (h:0<z) (a:E4) (x:J→E4) : vertex z a x=(product x z a:ℂ)*pol x := by
  rw [vertex,exterior_top,Matrix.det_blockDiagonal]
  simp_rw [legs h,Matrix.det_mul,Matrix.det_diagonal,factors,four_det (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h).ne'),translation]
  rw [Finset.prod_mul_distrib];unfold product pol;push_cast
  rw [Fintype.prod_prod_type_right]
theorem separated_vertex {x:J→E4} (inj:Function.Injective x) :
    (∫z in Ioi (0:ℝ), (∫a:E4,measuredInsert z a x)/(z^5:ℝ))=
    (48:ℂ)^16*(∫z in Ioi (0:ℝ), (∫a:E4,vertex z a x)/(z^5:ℝ)) ∧
    IntegrableOn (integrand x) (Ioi 0) := by
  obtain ⟨δ,d,hs⟩:=BPSTSeparated.scale inj
  refine ⟨?_,convergent d x hs⟩
  rw [←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioi;intro z hz
  have E (a:E4):measuredInsert z a x=(48:ℂ)^16*vertex z a x := by rw [measured hz,vertex_value hz];ring
  simp_rw [E,integral_const_mul];ring
#print axioms vertex_value
#print axioms separated_vertex
end AdS5CFT4.Localization.BPSTAdSVertex

