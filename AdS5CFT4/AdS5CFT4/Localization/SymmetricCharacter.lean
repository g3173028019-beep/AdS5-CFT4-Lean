import AdS5CFT4.Localization.Center
import Mathlib.Data.Sym.Card
/-! # True finite-rank symmetric Wilson character (not a multiply-wound trace)
A basis of Symᵏ of the defining representation is indexed by unordered
multisets of k colours. Summing their *measured* Cartan exponents gives
the complete homogeneous character, including repeated labels with
their proper unit multiplicity. Positivity sandwiches it between the
true winding trace and that trace times the exact representation dimension. -/
open Real Set Filter MeasureTheory Finset
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.SymmetricCharacter

def occupation {N k : ℕ} (p : Sym (Fin N) k) (t : ℝ) : cartan N :=
  fun i ↦ (p.val.count i:ℝ)*t

def dim (N k : ℕ) := Fintype.card (Sym (Fin N) k)
def charU (N k : ℕ) (t : ℝ) :=
  (∑ p : Sym (Fin N) k,sourceIntegral (occupation p t))/partition N

theorem dimension (N k : ℕ) : dim N k=(N+k-1).choose k := by
  simp [dim,Sym.card_sym_eq_choose]

theorem counts {N k : ℕ} (p : Sym (Fin N) k) : ∑ i : Fin N,p.val.count i=k :=
  (Multiset.sum_count_eq_card (s:=univ) (m:=p.val) (fun _ _ ↦ mem_univ _)).trans p.prop

theorem weight_sum {N k : ℕ} (p : Sym (Fin N) k) (t : ℝ) : ∑ i,occupation p t i=(k:ℝ)*t := by
  simp only [occupation,←sum_mul,←Nat.cast_sum,counts]

theorem pure_weight {N k : ℕ} (i : Fin N) (t : ℝ) :
    occupation (Sym.replicate k i) t=singleSource i (k*t) := by
  ext j;change ((Sym.replicate k i).val.count j:ℝ)*t=_
  rw [Sym.val_replicate,Multiset.count_replicate];by_cases e : i=j <;> simp [singleSource,e,eq_comm]

private theorem source_nonnegative {N : ℕ} (s : cartan N) : 0≤sourceIntegral s := by
  unfold sourceIntegral;apply integral_nonneg;intro x
  unfold sourceWeight weylWeight;positivity

theorem trace_lower {N k : ℕ} (hn : 0<N) (hk : 0<k) (t : ℝ) :
    N*wilson N (k*t)≤charU N k t := by
  have n : (0:ℝ)<N := by exact_mod_cast hn
  let f : Fin N ↪ Sym (Fin N) k := ⟨Sym.replicate k,fun _ _ h ↦ (Sym.replicate_right_inj hk.ne').mp h⟩
  have s := sum_le_sum_of_subset_of_nonneg (s:=(univ:Finset (Fin N)).map f) (t:=univ) (Finset.subset_univ _)
    (f:=fun p : Sym (Fin N) k ↦ sourceIntegral (occupation p t)) (fun p _ _ ↦ source_nonnegative _)
  rw [Finset.sum_map] at s
  change ∑ i : Fin N,sourceIntegral (occupation (Sym.replicate k i) t)≤_ at s
  simp_rw [pure_weight] at s
  rw [wilson,charU,show (N:ℝ)*((∑ i : Fin N,sourceIntegral (singleSource i (k*t)))/(N*partition N))=
    (∑ i : Fin N,sourceIntegral (singleSource i (k*t)))/partition N by field_simp [(partition_pos N).ne']]
  exact div_le_div_of_nonneg_right s (partition_pos _).le

theorem one_bound {N k : ℕ} (hn : 0<N) (p : Sym (Fin N) k) (t : ℝ) (x : cartan N) :
    sourceWeight (occupation p t) x ≤ ∑ i : Fin N,sourceWeight (singleSource i (k*t)) x := by
  obtain ⟨i,_,M⟩ := Finset.exists_max_image (univ : Finset (Fin N)) (fun j ↦ t*x j)
    ⟨⟨0,hn⟩,mem_univ _⟩
  have P : (∑ j,occupation p t j*x j)≤k*t*x i := by
    calc
      _ = ∑ j : Fin N,(p.val.count j:ℝ)*(t*x j) := by unfold occupation;simp only [mul_assoc]
      _ ≤ ∑ j : Fin N,(p.val.count j:ℝ)*(t*x i) := sum_le_sum
        (fun j _ ↦ mul_le_mul_of_nonneg_left (M j (mem_univ _)) (Nat.cast_nonneg _))
      _ = _ := by rw [←Finset.sum_mul,←Nat.cast_sum,counts];ring
  have W : 0≤weylWeight x := sq_nonneg _
  calc
    _=weylWeight x*exp (∑ j,occupation p t j*x j) := by rw [sourceWeight,Real.exp_sum]
    _≤sourceWeight (singleSource i (k*t)) x := by rw [sourceWeight_single];exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr P) W
    _≤_ := single_le_sum (f:=fun j : Fin N ↦ sourceWeight (singleSource j (k*t)) x) (fun j _ ↦ by rw [sourceWeight_single];exact mul_nonneg W (exp_pos _).le) (Finset.mem_univ i)

theorem trace_upper {N k : ℕ} (hn : 0<N) (t : ℝ) :
    charU N k t ≤ (dim N k:ℝ)*(N*wilson N (k*t)) := by
  have n : (0:ℝ)<N := by exact_mod_cast hn
  let A := ∑ i : Fin N,sourceIntegral (singleSource i (k*t))
  have l (p : Sym (Fin N) k) : sourceIntegral (occupation p t)≤A := by
    have H := integral_mono (integrable_sourceWeight _) (integrable_finsetSum univ
      (fun i _ ↦ integrable_sourceWeight (singleSource i (k*t)))) (one_bound hn p t)
    change sourceIntegral (occupation p t) ≤ ∫ x,∑ i : Fin N,sourceWeight (singleSource i (k*t)) x ∂gaussianCartan N at H
    rw [integral_finsetSum _ (fun i _ ↦ integrable_sourceWeight (singleSource i (k*t)))] at H;exact H
  have K := sum_le_sum (s:=univ) (g:=fun _ : Sym (Fin N) k ↦ A) (fun p _ ↦ l p)
  rw [sum_const,card_univ,nsmul_eq_mul] at K
  have H := div_le_div_of_nonneg_right K (partition_pos N).le
  unfold charU wilson dim
  change _ ≤ _*((N:ℝ)*(A/(N*partition N)))
  exact H.trans_eq (by field_simp [(partition_pos N).ne'])
#print axioms trace_lower
#print axioms trace_upper
end AdS5CFT4.Localization.SymmetricCharacter
