import AdS5CFT4.Perturbative.SO6GaussCasimir
/-! # Gauge contact at actual multitrace length
The homogeneity in the finite-color normal-order identity is discharged
on every word by its genuine matrix multiplication. The coefficient
counts all scalar letters across independent trace factors. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SO6.Gauss
open MvPolynomial Matrix
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
theorem word_degree (w:List (Fin 6)) (i j:ι):(word w i j).IsHomogeneous w.length:=by
  induction w generalizing i j with
  | nil =>
    change ((1:Mat ι (Q ι)) i j).IsHomogeneous 0
    by_cases E:i=j <;>simp [Matrix.one_apply,E,isHomogeneous_one,isHomogeneous_zero]
  | cons a w ih =>
    change ((field a*word w : Mat ι (Q ι)) i j).IsHomogeneous (w.length+1)
    rw [Matrix.mul_apply,add_comm w.length 1]
    exact IsHomogeneous.sum _ _ _ (fun k _=>(isHomogeneous_X ℂ (a,i,k)).mul (ih k j))
theorem tr_degree (w:List (Fin 6)):(tr w:Q ι).IsHomogeneous w.length:=
  IsHomogeneous.sum _ _ _ (fun _ _=>word_degree ..)
def degree (W:List (List (Fin 6))):=(W.map List.length).sum
theorem multi_degree (W:List (List (Fin 6))):(multi W:Q ι).IsHomogeneous (degree W):=by
  induction W with
  | nil=>exact isHomogeneous_one _ _
  | cons w W ih=>exact (tr_degree w).mul ih
theorem gauss_contact_on_traces (W:List (List (Fin 6)))
    (φ:Q ι →+* ℂ) (T:∀s:Fin 6,φ (field s).trace=0):
    φ (∑a:ι,∑b:ι,normal (unit a b) (unit b a) (multi W))=
    -(2*(Fintype.card ι:ℂ)*(degree W:ℕ))*φ (multi W):=
  traceless_evaluation W _ (multi_degree W) φ T
end AdS5CFT4.Perturbative.SO6.Gauss
#print axioms AdS5CFT4.Perturbative.SO6.Gauss.gauss_contact_on_traces
