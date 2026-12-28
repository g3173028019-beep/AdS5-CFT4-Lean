import AdS5CFT4.Perturbative.QuarticAdjointCounts

/-! # All-rank squared adjoint symmetric trace in the matrix-unit pairing -/
noncomputable section
namespace AdS5CFT4.Perturbative.QuarticAdjoint
open Finset
open scoped BigOperators
variable {N : ℕ}
abbrev Tensor (N : ℕ) := Color N → Color N → ℂ

def pairing (F G : Tensor N) : ℂ :=
  ∑ i,∑ j,F i j*G j i

theorem pairing_add_left (F G H : Tensor N) :
    pairing (fun i j=>F i j+G i j) H=pairing F H+pairing G H := by
  simp only [pairing,add_mul,Finset.sum_add_distrib]

theorem pairing_add_right (F G H : Tensor N) :
    pairing F (fun i j=>G i j+H i j)=pairing F G+pairing F H := by
  simp only [pairing,mul_add,Finset.sum_add_distrib]

theorem pairing_scale_left (F G : Tensor N) (z : ℂ) :
    pairing (fun i j=>z*F i j) G=z*pairing F G := by
  simp only [pairing,mul_assoc,←Finset.mul_sum]

theorem pairing_scale_right (F G : Tensor N) (z : ℂ) :
    pairing F (fun i j=>z*G i j)=z*pairing F G := by
  unfold pairing
  simp_rw [show ∀ a b : ℂ,a*(z*b)=z*(a*b) from fun _ _=>by ring,←Finset.mul_sum]

def classTensor {a : ℕ} (p : Fin a→Slot→Slot) (i j : Color N) :=
  ∑ k,network (p k) i j

theorem class_tensor_pair {a b : ℕ} (p : Fin a→Slot→Slot) (q : Fin b→Slot→Slot) :
    pairing (classTensor (N:=N) p) (classTensor q)=classPair p q N := by
  unfold pairing classTensor classPair pairSum
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  calc
    (∑ i : Color N,∑ j : Color N,∑ k : Fin a,∑ l : Fin b,
      network (p k) i j*network (q l) j i) =
      ∑ i : Color N,∑ k : Fin a,∑ j : Color N,∑ l : Fin b,
        network (p k) i j*network (q l) j i := by
      apply Finset.sum_congr rfl;intro i _
      rw [Finset.sum_comm]
    _ = ∑ k : Fin a,∑ i : Color N,∑ j : Color N,∑ l : Fin b,
        network (p k) i j*network (q l) j i := Finset.sum_comm
    _ = ∑ k : Fin a,∑ i : Color N,∑ l : Fin b,∑ j : Color N,
        network (p k) i j*network (q l) j i := by
      apply Finset.sum_congr rfl;intro k _
      apply Finset.sum_congr rfl;intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl;intro k _
      rw [Finset.sum_comm]

theorem D_classTensor (N : ℕ) :
    colorD (N:=N) = fun i j=>(N:ℂ)/3*classTensor p4 i j+
      (-1:ℂ)*classTensor p31 i j+2*classTensor p22 i j := by
  funext i j
  rw [colorD_network]
  unfold classTensor
  ring

theorem actual_unit_contraction (N : ℕ) :
    pairing (colorD (N:=N)) colorD =
      (2/3:ℂ)*(N:ℂ)^2*((N:ℂ)^2-1)*((N:ℂ)^2+36) := by
  simp_rw [D_classTensor N]
  simp only [pairing_add_left,pairing_add_right,pairing_scale_left,pairing_scale_right,
    class_tensor_pair]
  rw [classPair_symmetric p31 p4,classPair_symmetric p22 p4,classPair_symmetric p22 p31]
  rw [class44,class431,class422,class3131,class3122,class2222]
  ring

#print axioms actual_unit_contraction
end AdS5CFT4.Perturbative.QuarticAdjoint
