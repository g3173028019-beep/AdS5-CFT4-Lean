import AdS5CFT4.Perturbative.DualConformalInversion
/-! # Actual cyclic Parke–Taylor dual inversion weight.
Use the same two-spinor bracket as the independently checked MHV
Grassmann-component extraction. Tree normalization is a physical input;
the exact weight is proved, not guessed from the conformal answer.
No massless loop integral or anomalous delta-distribution transformation
is asserted here. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Dual
open Matrix Finset AdS5CFT4.SUSY
open scoped Matrix
def angle (u v:Weyl):ℂ:=u 0*v 1-u 1*v 0
theorem same_angle {n:ℕ} (u:Fin n→Weyl) (i j:Fin n):angle (u i) (u j)=Ward.bracket u i j:=rfl
theorem angle_mulVec (A:Mat) (u v:Weyl):angle (A*ᵥu) (A*ᵥv)=A.det*angle u v:=by
  simp [angle,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.det_fin_two]
  ring
theorem angle_smul (c:ℂ) (u v:Weyl):angle (c•u) v=c*angle u v:=by
  simp [angle,Pi.smul_apply,smul_eq_mul];ring
theorem adjacent_inversion {n:ℕ} (p:Polygon n) (H:∀i≤n,(p.x i).det≠0) (i:ℕ) (I:i<n):
    angle ((inversePolygon p H).u i) ((inversePolygon p H).u (i+1))=
      angle (p.u i) (p.u (i+1))/(p.x i).det:=by
  change angle (invU (p.x i) (p.u i)) (invU (p.x (i+1)) (p.u (i+1)))=_
  rw [spinor_scale (p.x i) (p.x (i+1)) (p.u i) (p.v i)
      (H i I.le) (H (i+1) (by omega)) (p.edge i I),angle_smul]
  unfold invU
  rw [angle_mulVec,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
  field_simp [H i I.le,H (i+1) (by omega)] <;>ring
def cyclicAngle {n:ℕ} (p:Polygon n):ℂ:=∏ i∈range n,angle (p.u i) (p.u (i+1))
def vertexWeight {n:ℕ} (p:Polygon n):ℂ:=∏ i∈range n,(p.x i).det
def PT {n:ℕ} (p:Polygon n):ℂ:=(cyclicAngle p)⁻¹
theorem cyclic_inversion {n:ℕ} (p:Polygon n) (H:∀i≤n,(p.x i).det≠0):
    cyclicAngle (inversePolygon p H)=cyclicAngle p/vertexWeight p:=by
  unfold cyclicAngle vertexWeight
  have E:(∏ i∈range n,angle ((inversePolygon p H).u i) ((inversePolygon p H).u (i+1)))=
      ∏ i∈range n,angle (p.u i) (p.u (i+1))/(p.x i).det:=by
    apply prod_congr rfl;intro i I;exact adjacent_inversion p H i (mem_range.mp I)
  rw [E]
  simp [div_eq_mul_inv,prod_mul_distrib,prod_inv_distrib]
theorem weight_nonzero {n:ℕ} (p:Polygon n) (H:∀i≤n,(p.x i).det≠0):vertexWeight p≠0:=by
  unfold vertexWeight
  exact prod_ne_zero_iff.mpr (fun i I=>H i (mem_range.mp I).le)
theorem true_PT_inversion {n:ℕ} (p:Polygon n) (H:∀i≤n,(p.x i).det≠0) (A:cyclicAngle p≠0):
    PT (inversePolygon p H)=vertexWeight p*PT p:=by
  unfold PT
  rw [cyclic_inversion p H]
  field_simp [A,weight_nonzero p H] <;>ring
end AdS5CFT4.Perturbative.Dual
#print axioms AdS5CFT4.Perturbative.Dual.adjacent_inversion
#print axioms AdS5CFT4.Perturbative.Dual.true_PT_inversion
