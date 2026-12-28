import AdS5CFT4.Localization.SphereYMHeatZero
import Mathlib.Order.Fin.Basic

/-! # Compact U(N) heat labels and fundamental Wilson shift

The compact heat representation is used as in hep-th/9806037v3 Eqs.(3),(4),
namely irreducible characters with Weyl dimension and quadratic Casimir.
An overall representation-independent normalization / Casimir shift
cancels in the Wilson ratio. Here A = g_2d²(total area)/2, and the two
positive face times are α,β. The common lattice offset is −(N−1)/2.
-/
noncomputable section
open MeasureTheory Polynomial Finset Matrix Real Complex
namespace AdS5CFT4.Localization.SphereYMHeat

def rho (N : ℕ) (i : Fin N) : ℝ := (i.val:ℝ)-((N:ℝ)-1)/2
def offset (N : ℕ) : cartan N := fun _ ↦ -((N:ℝ)-1)/2
def label {N : ℕ} (m : Lattice N) : cartan N := fun i ↦ (m i:ℝ)+offset N i
def dominantToLabel {N : ℕ} (w : Lattice N) : Lattice N := fun i ↦ w i+(i.val:ℤ)
def labelToDominant {N : ℕ} (m : Lattice N) : Lattice N := fun i ↦ m i-(i.val:ℤ)

theorem dominant_iff_ordered {N : ℕ} (w : Lattice N) :
    Monotone w ↔ StrictMono (dominantToLabel w) := by
  constructor
  · intro H i j hij
    have E := H hij.le
    have F : (i.val:ℤ)<j.val := by exact_mod_cast hij
    change w i+(i.val:ℤ)<w j+(j.val:ℤ)
    omega
  · intro H
    cases N with
    | zero => intro i; exact Fin.elim0 i
    | succ N =>
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      have E := (Fin.strictMono_iff_lt_succ.mp H) i
      simp only [dominantToLabel,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one] at E
      omega

theorem weight_label_inverse {N : ℕ} (m : Lattice N) :
    dominantToLabel (labelToDominant m) = m := by funext i; simp [dominantToLabel,labelToDominant]

theorem label_weight_inverse {N : ℕ} (w : Lattice N) :
    labelToDominant (dominantToLabel w) = w := by funext i; simp [dominantToLabel,labelToDominant]

theorem label_actual {N : ℕ} (w : Lattice N) (i : Fin N) :
    label (dominantToLabel w) i = (w i:ℝ)+rho N i := by simp [label,dominantToLabel,rho,offset]; ring

def casimir {N : ℕ} (w : Lattice N) : ℝ :=
  (∑ i,(label (dominantToLabel w) i)^2) - ∑ i,(rho N i)^2

theorem casimir_original {N : ℕ} (w : Lattice N) :
    casimir w = ∑ i, ((w i:ℝ)^2+2*rho N i*(w i:ℝ)) := by
  simp only [casimir,label_actual,←sum_sub_distrib]
  apply sum_congr rfl; intro i _; ring

def raiseLabel {N : ℕ} (m : Lattice N) (j : Fin N) : Lattice N :=
  fun i ↦ m i + if i=j then 1 else 0

theorem pieri_collision {N : ℕ} {m : Lattice N} (M : StrictMono m) (j : Fin N)
    (F : ¬ StrictMono (raiseLabel m j)) :
    ¬ Function.Injective (raiseLabel m j) := by
  intro I
  apply F
  intro k l H
  have E : m k<m l := M H
  have Q : raiseLabel m j k ≤ raiseLabel m j l := by
    unfold raiseLabel
    split <;> split <;> omega
  exact lt_of_le_of_ne Q (fun K ↦ (ne_of_lt H) (I K))

theorem collision_weight_zero {N : ℕ} (m : Lattice N) (j : Fin N)
    (M : StrictMono m) (F : ¬StrictMono (raiseLabel m j)) :
    (Matrix.vandermonde (label (raiseLabel m j))).det = 0 := by
  apply Matrix.det_vandermonde_eq_zero_iff.mpr
  obtain ⟨i,k,h,eq⟩ : ∃ i k : Fin N,i≠k ∧ raiseLabel m j i = raiseLabel m j k := by
    have := pieri_collision M j F
    unfold Function.Injective at this
    push_neg at this
    obtain ⟨i,k,E,H⟩:=this
    exact ⟨i,k,H,E⟩
  exact ⟨i,k,by simp [label,offset,eq],h⟩

def energy {N : ℕ} (alpha beta : ℝ) (j : Fin N) (x : cartan N) : ℝ :=
  alpha*∑ i,(x i)^2 + beta*∑ i,(x i + singleSource j 1 i)^2

theorem energy_complete {N : ℕ} {alpha beta : ℝ} (A : alpha+beta≠0)
    (j : Fin N) (x : cartan N) :
    energy alpha beta j x = (alpha+beta)*∑ i,(x i+singleSource j (beta/(alpha+beta)) i)^2
        + alpha*beta/(alpha+beta) := by
  unfold energy
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
  have E : alpha*beta/(alpha+beta) = ∑ i : Fin N, (if i=j then alpha*beta/(alpha+beta) else 0) := by
    simp
  rw [E,←sum_add_distrib]
  apply sum_congr rfl; intro i _
  by_cases H:i=j
  · simp [singleSource,H]; field_simp [A]; ring
  · simp [singleSource,H]; ring

theorem energy_shift {N : ℕ} {alpha beta : ℝ} (A : alpha+beta≠0)
    (j : Fin N) (x : cartan N) :
    ((Matrix.vandermonde x).det *
      (Matrix.vandermonde (fun i ↦ x i+singleSource j 1 i)).det *
      Real.exp (-energy alpha beta j x):ℂ) =
     (Real.exp (-(alpha*beta/(alpha+beta))):ℂ) *
       (heatKernel (alpha+beta) (singleSource j (-beta/(alpha+beta)))
         (singleSource j (alpha/(alpha+beta)))
         (fun i ↦ x i+singleSource j (beta/(alpha+beta)) i):ℂ) := by
  rw [energy_complete A, heatKernel]
  norm_cast
  have R : (fun i ↦ x i + singleSource j (beta/(alpha+beta)) i +
          singleSource j (-beta/(alpha+beta)) i) = x := by
    funext i; by_cases H:i=j <;> simp [singleSource,H] <;> ring
  have S : (fun i ↦ x i + singleSource j (beta/(alpha+beta)) i +
          singleSource j (alpha/(alpha+beta)) i) = (fun i ↦ x i+singleSource j 1 i) := by
    funext i; by_cases H:i=j
    · simp [singleSource,H]; field_simp [A]; ring
    · simp [singleSource,H]
  rw [R,S,←Real.exp_sum,←Finset.mul_sum,neg_add,Real.exp_add]
  ring

def compactPartition (N : ℕ) (A : ℝ) : ℂ :=
  heatLattice A (0 : cartan N) 0 (offset N) / (N.factorial:ℂ)

def loopTerm {N : ℕ} (alpha beta : ℝ) (j : Fin N) (m : Lattice N) : ℂ :=
    ((Matrix.vandermonde (label m)).det *
      (Matrix.vandermonde (label (raiseLabel m j))).det *
      Real.exp (-energy alpha beta j (label m)):ℂ)

def compactWilson {N : ℕ} (alpha beta : ℝ) : ℂ :=
  (∑ j : Fin N, ∑' m : Lattice N, loopTerm alpha beta j m) /
    ((N:ℂ)*(N.factorial:ℂ)*compactPartition N (alpha+beta))

def shiftedOffset {N : ℕ} (alpha beta : ℝ) (j : Fin N) : cartan N :=
  fun i ↦ offset N i+singleSource j (beta/(alpha+beta)) i

theorem loopTerm_complete {N : ℕ} {alpha beta : ℝ} (H : alpha+beta≠0)
    (j : Fin N) (m : Lattice N) :
    loopTerm alpha beta j m = (Real.exp (-(alpha*beta/(alpha+beta))):ℂ) *
      (heatKernel (alpha+beta) (singleSource j (-beta/(alpha+beta)))
        (singleSource j (alpha/(alpha+beta)))
        (fun i ↦ shiftedOffset alpha beta j i+m i):ℂ) := by
  unfold loopTerm
  have C : label (raiseLabel m j) = fun i ↦ label m i+singleSource j 1 i := by
    funext i; by_cases H:i=j <;> simp [label,offset,raiseLabel,singleSource,H] <;> ring
  rw [C,energy_shift H]
  congr 3
  funext i
  simp only [label,shiftedOffset];ring

theorem loop_row {N : ℕ} {alpha beta : ℝ} (H : alpha+beta≠0) (j : Fin N) :
    (∑' m : Lattice N, loopTerm alpha beta j m) =
      (Real.exp (-(alpha*beta/(alpha+beta))):ℂ) *
      heatLattice (alpha+beta) (singleSource j (-beta/(alpha+beta)))
        (singleSource j (alpha/(alpha+beta))) (shiftedOffset alpha beta j) := by
  unfold heatLattice
  simp_rw [loopTerm_complete H,tsum_mul_left]

theorem wilson_complete {N : ℕ} {alpha beta : ℝ} (H : alpha+beta≠0) :
    compactWilson (N:=N) alpha beta =
      Real.exp (-(alpha*beta/(alpha+beta))) *
      (∑ j : Fin N, heatLattice (alpha+beta) (singleSource j (-beta/(alpha+beta)))
        (singleSource j (alpha/(alpha+beta))) (shiftedOffset alpha beta j)) /
      ((N:ℂ)*(N.factorial:ℂ)*compactPartition N (alpha+beta)) := by
  unfold compactWilson
  simp_rw [loop_row H,←Finset.mul_sum]

#print axioms dominant_iff_ordered
#print axioms collision_weight_zero
#print axioms casimir_original
#print axioms wilson_complete
end AdS5CFT4.Localization.SphereYMHeat
