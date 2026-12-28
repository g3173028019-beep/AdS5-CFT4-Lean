import AdS5CFT4.Localization.SphereBridgeExponentialBound
import Mathlib.Analysis.Matrix.Spectrum
/-! # Genuine rank-one Hermitian source geometry
The physical real N²-dimensional colour inner product is exactly
the matrix trace bilinear form. The rank-one projectors of unit
complex vectors have norm one and overlap between zero and one.
This exposes the different fixed-rank strong-source slopes for same
and opposite signs in a positively correlated two-matrix Gaussian.
-/
noncomputable section
open Matrix Finset Complex
open scoped ComplexConjugate Matrix InnerProductSpace
namespace AdS5CFT4.Localization.SphereBridge
open AdS5CFT4.Protected.WickReal.Herm
def coordinateOf{N:ℕ}(X:MatN N)(e:Edge N):ℝ:=
    if e.1=e.2 then (X e.1 e.2).re else
    if e.1<e.2 then Real.sqrt 2*(X e.1 e.2).re else Real.sqrt 2*(X e.2 e.1).im
theorem material_inverse{N:ℕ}(X:MatN N)(H:X.IsHermitian):
    material (coordinateOf X)=X:=by
  have J(i j:Fin N):conj (X j i)=X i j:=by
    have E:=congrFun (congrFun H.eq i) j
    simpa only [Matrix.conjTranspose_apply,Complex.star_def] using E
  have S:((Real.sqrt 2:ℝ):ℂ)≠0:=by positivity
  ext i j
  rcases lt_trichotomy i j with K|K|K
  · simp only [material,coordinateOf,Prod.fst,Prod.snd,if_neg K.ne,if_neg K.ne',if_pos K,if_neg K.not_gt,
      Complex.ofReal_mul,s]
    calc _=(X i j).re+(X i j).im*Complex.I:=by field_simp <;> ring
      _=X i j:=Complex.re_add_im _
  · subst j
    have P:=congrArg Complex.im (J i i)
    rw [Complex.conj_im] at P
    simp only [material,coordinateOf,Prod.fst,Prod.snd,if_pos rfl]
    apply Complex.ext
    · simp
    · simp;linarith
  · simp only [material,coordinateOf,Prod.fst,Prod.snd,if_neg K.ne,if_neg K.ne',if_neg K.not_gt,if_pos K,s,Complex.ofReal_mul]
    calc _=(X j i).re-(X j i).im*Complex.I:=by field_simp <;> ring
      _=conj (X j i):=by apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
      _=X i j:=J i j
theorem material_add{N:ℕ}(u v:Edge N→ℝ):material (u+v)=material u+material v:=by
  ext i j
  rw [Matrix.add_apply]
  unfold material
  split_ifs <;>simp only [Pi.add_apply,Complex.ofReal_add] <;>ring
def realDot{N:ℕ}(u v:Edge N→ℝ):ℝ:=∑e,u e*v e
theorem trace_material_pair{N:ℕ}(u v:Edge N→ℝ):
    Matrix.trace (material u*material v)=(realDot u v:ℂ):=by
  have H:=actual_trace_square (u+v)
  rw [material_add,add_mul,mul_add,mul_add,Matrix.trace_add,Matrix.trace_add,Matrix.trace_add,
    Matrix.trace_mul_comm (material v) (material u),actual_trace_square,actual_trace_square] at H
  have E:(∑e:Edge N,(((u+v) e:ℝ):ℂ)^2)=(∑e:Edge N,(u e:ℂ)^2)+
      2*(∑e:Edge N,(u e:ℂ)*(v e:ℂ))+(∑e:Edge N,(v e:ℂ)^2):=by
    simp only [Pi.add_apply,Complex.ofReal_add,add_sq,sum_add_distrib,mul_assoc,←mul_sum]
  rw [E] at H
  unfold realDot
  push_cast
  linear_combination H/2
def projector{N:ℕ}(v:Fin N→ℂ):MatN N:=vecMulVec v (star v)
theorem projector_herm{N:ℕ}(v:Fin N→ℂ):(projector v).IsHermitian:=by
  ext i j
  simp [projector,vecMulVec_apply,conjTranspose_apply,Pi.star_apply,Complex.star_def]
  ring
def projectorCoord{N:ℕ}(v:Fin N→ℂ):Edge N→ℝ:=coordinateOf (projector v)
theorem projector_read{N:ℕ}(v:Fin N→ℂ):material (projectorCoord v)=projector v:=
  material_inverse _ (projector_herm v)
theorem trace_projector_pair{N:ℕ}(v w:Fin N→ℂ):
    Matrix.trace (projector v*projector w)=((‖dotProduct (star v) w‖^2:ℝ):ℂ):=by
  unfold projector
  rw [vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_smul,smul_eq_mul]
  have E:dotProduct v (star w)=conj (dotProduct (star v) w):=by
    unfold dotProduct
    simp only [map_sum,map_mul,Pi.star_apply,Complex.star_def,Complex.conj_conj]
  rw [E,Complex.mul_conj]
  rw [Complex.sq_norm]
theorem exact_projector_overlap{N:ℕ}(v w:Fin N→ℂ):
    realDot (projectorCoord v) (projectorCoord w)=‖dotProduct (star v) w‖^2:=by
  have H:=trace_material_pair (projectorCoord v) (projectorCoord w)
  rwa [projector_read,projector_read,trace_projector_pair,Complex.ofReal_inj,eq_comm] at H
theorem overlap_nonneg{N:ℕ}(v w:Fin N→ℂ):0≤realDot (projectorCoord v) (projectorCoord w):=by
  rw [exact_projector_overlap];positivity
theorem unit_projector_square{N:ℕ}(v:EuclideanSpace ℂ (Fin N))(V:‖v‖=1):
    realDot (projectorCoord v) (projectorCoord v)=1:=by
  rw [exact_projector_overlap,dotProduct_comm,←EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K,V]
  norm_num
theorem unit_projector_overlap{N:ℕ}(v w:EuclideanSpace ℂ (Fin N))(V:‖v‖=1)(W:‖w‖=1):
    0≤realDot (projectorCoord v) (projectorCoord w)∧realDot (projectorCoord v) (projectorCoord w)≤1:=by
  refine ⟨overlap_nonneg _ _,?_⟩
  rw [exact_projector_overlap,dotProduct_comm,←EuclideanSpace.inner_eq_star_dotProduct]
  have H:=norm_inner_le_norm (𝕜:=ℂ) v w
  rw [V,W,mul_one] at H
  nlinarith [norm_nonneg (inner ℂ v w)]
#print axioms material_inverse
#print axioms trace_material_pair
#print axioms exact_projector_overlap
#print axioms unit_projector_overlap
end AdS5CFT4.Localization.SphereBridge
