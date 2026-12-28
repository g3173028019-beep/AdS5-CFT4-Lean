import AdS5CFT4.Perturbative.MagnonCyclicActions

/-! Actual normalized scatter is a complex-linear map on the
original tensor amplitude space and exactly fixes the
highest boson state and its corresponding linear functional. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Intertwining
open Complex Finset
open scoped BigOperators ComplexConjugate

theorem gauge_add(a e:ℂ)(v w:Tensor):gauge a e (v+w)=gauge a e v+gauge a e w:=by
  funext x y
  simp only [gauge,Pi.add_apply]
  ring
theorem gauge_smul(a e c:ℂ)(v:Tensor):gauge a e (c•v)=c•gauge a e v:=by
  funext x y
  simp only [gauge,Pi.smul_apply,smul_eq_mul]
  ring
theorem scaleScatter_add(r:Channels)(z:ℂ)(v w:Tensor):scaledScatter r z (v+w)=scaledScatter r z v+scaledScatter r z w:=by
  funext x y
  rcases x with ⟨p,i⟩;rcases y with ⟨q,j⟩
  cases p <;>cases q <;>simp [scaledScatter,scatter,Pi.add_apply] <;>ring
theorem scaleScatter_smul(r:Channels)(z c:ℂ)(v:Tensor):scaledScatter r z (c•v)=c•scaledScatter r z v:=by
  funext x y
  rcases x with ⟨p,i⟩;rcases y with ⟨q,j⟩
  cases p <;>cases q <;>simp [scaledScatter,scatter,Pi.smul_apply,smul_eq_mul] <;>ring

theorem physical_add(g p q:ℝ)(v w:Tensor):
    normalizedPhysical g p q (v+w)=normalizedPhysical g p q v+normalizedPhysical g p q w:=by
  unfold normalizedPhysical scalarIntertwiner physicalScatter
  rw [gauge_add,scaleScatter_add,gauge_add]
theorem physical_smul(g p q:ℝ)(c:ℂ)(v:Tensor):
    normalizedPhysical g p q (c•v)=c•normalizedPhysical g p q v:=by
  unfold normalizedPhysical scalarIntertwiner physicalScatter
  rw [gauge_smul,scaleScatter_smul,gauge_smul]

theorem top_ket:ket (bos false) (bos false)=bb0:=rfl

theorem scatter_top_row(r:Channels)(w:Tensor):
    scatter r w (bos false) (bos false)=(r.a+r.b)*w (bos false) (bos false):=by
  simp [scatter,bos,eps]
  ring

theorem scatter_topket(r:Channels):
    scatter r (ket (bos false) (bos false))=(r.a+r.b)•ket (bos false) (bos false):=by
  funext x y
  rcases x with ⟨p,i⟩;rcases y with ⟨q,j⟩
  cases p <;>cases q <;>cases i <;>cases j <;>
    simp [scatter,ket,bos,eps,Pi.smul_apply,smul_eq_mul] <;>ring

theorem gauge_topket(a e:ℂ):
    gauge a e (ket (bos false) (bos false))=ket (bos false) (bos false):=by
  funext x y
  rcases x with ⟨p,i⟩;rcases y with ⟨q,j⟩
  cases p <;>cases q <;>cases i <;>cases j <;>simp [gauge,weight,ket,bos]

theorem norm_scatter_row(g u v c1 c2:ℂ)(N:normFactor g u v c1 c2 ≠0)(w:Tensor):
    normScatter g u v c1 c2 w (bos false) (bos false)=w (bos false) (bos false):=by
  unfold normScatter scaledScatter
  rw [scatter_top_row,normalization,←mul_assoc,inv_mul_cancel₀ N,one_mul]

theorem norm_scatter_ket(g u v c1 c2:ℂ)(N:normFactor g u v c1 c2 ≠0):
    normScatter g u v c1 c2 (ket (bos false) (bos false))=ket (bos false) (bos false):=by
  unfold normScatter scaledScatter
  rw [scatter_topket,normalization]
  funext x y
  simp only [Pi.smul_apply,smul_eq_mul,←mul_assoc,inv_mul_cancel₀ N,one_mul]

theorem gauge_toprow(a e:ℂ)(v:Tensor):
    gauge a e v (bos false) (bos false)=v (bos false) (bos false):=by
  change 1*1*v (bos false) (bos false)=_
  simp only [one_mul]

theorem top_row(g p q:ℝ)(N:normPhysical g p q≠0)(v:Tensor):
    normalizedPhysical g p q v (bos false) (bos false)=v (bos false) (bos false):=by
  have E:=congrArg (fun w:Tensor=>w (bos false) (bos false)) (normalized_gauge g p q v)
  change gauge (Ap g q) (Ap g p) (normalizedPhysical g p q v) (bos false) (bos false)=
    normScatter g (Up p) (Up q) (cp g p) (cp g q) (gauge (Ap g p) (Ap g q) v) (bos false) (bos false) at E
  rw [norm_scatter_row _ _ _ _ _ N _] at E
  rw [gauge_toprow,gauge_toprow] at E
  exact E

theorem actual_top_vector(g p q:ℝ)(N:normPhysical g p q≠0):
    normalizedPhysical g p q (ket (bos false) (bos false))=ket (bos false) (bos false):=by
  apply gauge_inject (Ap g q) (Ap g p) (aNZ g q) (aNZ g p)
  rw [normalized_gauge,gauge_topket,gauge_topket,norm_scatter_ket _ _ _ _ _ N]

theorem herm_top_left(v:Tensor):
    tensorHerm (ket (bos false) (bos false)) v=v (bos false) (bos false):=by
  simp [tensorHerm,ket,bos,Fintype.sum_prod_type,Fintype.sum_bool]

#print axioms physical_add
#print axioms actual_top_vector
#print axioms top_row
end AdS5CFT4.Perturbative.MagnonRep.Intertwining
