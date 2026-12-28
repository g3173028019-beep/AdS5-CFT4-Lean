import AdS5CFT4.Protected.PenroseSphereChart
/-! Actual surface-volume Jacobian of the round chart:
the rank-one transverse determinant exactly cancels the shrinking
phase metric. The induced Riemannian surface density is thus one. -/
noncomputable section
namespace AdS5CFT4.Protected.PenroseSphere
open Matrix Finset Real
set_option backward.isDefEq.respectTransparency false
abbrev I:=Fin 1⊕Fin 4
def phiRate(i:I):ℝ:=Sum.elim (fun _=>1) (fun _=>0) i
def vecRate(i:I):V:=Sum.elim (fun _ _=>0) (fun j=>Pi.single j 1) i
def metric(x:V)(φ:ℝ):Matrix I I ℝ:=fun i j=>
 ∑a,jet x (vecRate i) φ (phiRate i) a * jet x (vecRate j) φ (phiRate j) a

def transverse(x:V):Matrix (Fin 4) (Fin 4) ℝ:=
 1+(Matrix.replicateCol (Fin 1) (fun i=>x i/radial x)) *
   Matrix.replicateRow (Fin 1) x

theorem physical_metric(x:V)(φ:ℝ)(H:0<radial x):
 metric x φ=fromBlocks (Matrix.of (fun (_ _:Fin 1)=>radial x)) 0 0 (transverse x):=by
 ext i j
 simp only [metric,true_gram x _ _ φ _ _ H]
 cases i <;> cases j
 all_goals simp [vecRate,phiRate,transverse,dot,Pi.single_apply,Matrix.mul_apply,
   Matrix.one_apply,eq_comm,Finset.mul_sum,Finset.sum_mul,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,replicateCol,replicateRow] <;> (try split_ifs) <;> ring

theorem transverse_det(x:V)(H:0<radial x):
 (transverse x).det=1/radial x:=by
 unfold transverse
 rw [det_one_add_replicateCol_mul_replicateRow (ι:=Fin 1)]
 have R:dot x x=∑i:Fin 4,x i*x i:=rfl
 simp only [dotProduct,div_eq_mul_inv,←mul_assoc,←sum_mul,one_mul]
 change 1+dot x x*(radial x)⁻¹=(radial x)⁻¹
 unfold radial
 field_simp [show 1-dot x x≠0 from H.ne'] <;> ring

theorem chart_volume(x:V)(φ:ℝ)(H:0<radial x):
 (metric x φ).det=1:=by
 rw [physical_metric x φ H,Matrix.det_fromBlocks_zero₂₁,det_unique,
   transverse_det x H]
 change radial x*(1/radial x)=1
 field_simp [H.ne']

#print axioms physical_metric
#print axioms chart_volume
end AdS5CFT4.Protected.PenroseSphere
