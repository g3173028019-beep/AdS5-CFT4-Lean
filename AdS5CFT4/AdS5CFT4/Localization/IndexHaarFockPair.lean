import AdS5CFT4.Localization.IndexHaarFockWave

/-! Sesquilinear form on actual finite labeled Slater waves. The
determinant coefficient form is proved equal to true circular integration. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Complex Finset Finsupp MeasureTheory
open scoped ComplexConjugate
open SchurGas

noncomputable def pairRow {N:ℕ} (a:Tuple N) (G:State N) : ℂ :=
  conj (lift (fun b => conj ((overlap (intTuple a) (intTuple b)).det)) G)

noncomputable def pair {N:ℕ} (F G:State N) : ℂ :=
  lift (fun a => pairRow a G) F

@[simp] theorem pair_basis {N:ℕ} (a b:Tuple N) :
    pair (basis a) (basis b)=(overlap (intTuple a) (intTuple b)).det := by
  simp [pair,pairRow]

@[simp] theorem pair_zero_left {N:ℕ} (G:State N) : pair 0 G=0 := by simp [pair]
@[simp] theorem pair_zero_right {N:ℕ} (F:State N) : pair F 0=0 := by
  unfold pair
  have H : (fun a : Tuple N=>pairRow a (0:State N)) = fun _=>0 := by funext a; simp [pairRow]
  rw [H]; simp [lift,Finsupp.lsum_apply,Finsupp.sum,LinearMap.toSpanSingleton_apply]
@[simp] theorem pair_add_left {N:ℕ} (F H G:State N) : pair (F+H) G=pair F G+pair H G := by
  unfold pair; exact map_add _ _ _
@[simp] theorem pair_smul_left {N:ℕ} (c:ℂ) (F G:State N) : pair (c•F) G=c*pair F G := by
  unfold pair; exact map_smul _ _ _
@[simp] theorem pair_add_right {N:ℕ} (F G H:State N) : pair F (G+H)=pair F G+pair F H := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F J hF hJ => simp [hF,hJ]; ring
  | single a z =>
    rw [← Finsupp.smul_single_one]
    change pair (z•basis a) (G+H)=pair (z•basis a) G+pair (z•basis a) H
    simp only [pair_smul_left]
    simp only [pair,lift_basis,pairRow,map_add]
    ring
@[simp] theorem pair_smul_right {N:ℕ} (c:ℂ) (F G:State N) : pair F (c•G)=conj c*pair F G := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F H hF hH => simp [hF,hH,mul_add]
  | single a z =>
    rw [←Finsupp.smul_single_one]
    change pair (z•basis a) (c•G)=conj c*pair (z•basis a) G
    simp only [pair_smul_left]
    simp only [pair,lift_basis,pairRow,map_smul,smul_eq_mul,map_mul]
    ring

theorem mixed_state_i {N:ℕ} (F G:State N) :
    Integrable (fun x => evalWave x F*conj (evalWave x G)) (angles N) := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F H hF hH =>
    simp_rw [map_add,add_mul]
    exact hF.add hH
  | single a c =>
    rw [← Finsupp.smul_single_one]
    change Integrable (fun x=>evalWave x (c•basis a)*conj (evalWave x G)) _
    simp_rw [map_smul,smul_eq_mul,mul_assoc,eval_basis]
    apply Integrable.const_mul
    induction G using Finsupp.induction_linear with
    | zero => simp
    | add G H hG hH =>
      simp_rw [map_add,mul_add]
      exact hG.add hH
    | single b z =>
      rw [← Finsupp.smul_single_one]
      change Integrable (fun x=>slater (intTuple a) x*conj (evalWave x (z•basis b))) _
      simp_rw [map_smul,smul_eq_mul,map_mul,eval_basis]
      have he (x:Fin N→ℝ) : slater (intTuple a) x*(conj z*conj (slater (intTuple b) x)) =
          conj z*(slater (intTuple a) x*conj (slater (intTuple b) x)) := by ring
      simp_rw [he]
      exact (mixed_i _ _).const_mul _

theorem pair_integral_basis_left {N:ℕ} (a:Tuple N) (G:State N) :
    (∫ x,evalWave x (basis a)*conj (evalWave x G) ∂angles N)=(N.factorial:ℂ)*pair (basis a) G := by
  induction G using Finsupp.induction_linear with
  | zero => simp
  | add G H hG hH =>
    simp_rw [map_add,mul_add]
    rw [integral_add (mixed_state_i (basis a) G) (mixed_state_i (basis a) H),hG,hH,pair_add_right,mul_add]
  | single b z =>
    rw [← Finsupp.smul_single_one]
    change (∫x,evalWave x (basis a)*conj (evalWave x (z•basis b)) ∂angles N)=
      (N.factorial:ℂ)*pair (basis a) (z•basis b)
    simp only [pair_smul_right,pair_basis]
    simp_rw [map_smul,smul_eq_mul,map_mul,eval_basis]
    have he (x:Fin N→ℝ) : slater (intTuple a) x*(conj z*conj (slater (intTuple b) x)) =
        conj z*(slater (intTuple a) x*conj (slater (intTuple b) x)) := by ring
    simp_rw [he,integral_const_mul,actual_mixed]
    ring

theorem pair_integral {N:ℕ} (F G:State N) :
    (∫ x,evalWave x F*conj (evalWave x G) ∂angles N)=(N.factorial:ℂ)*pair F G := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F H hF hH =>
    simp_rw [map_add,add_mul]
    rw [integral_add (mixed_state_i F G) (mixed_state_i H G),hF,hH,pair_add_left,mul_add]
  | single a c =>
    rw [← Finsupp.smul_single_one]
    change (∫x,evalWave x (c•basis a)*conj (evalWave x G) ∂angles N)=
      (N.factorial:ℂ)*pair (c•basis a) G
    rw [pair_smul_left]
    simp_rw [map_smul,smul_eq_mul,mul_assoc,integral_const_mul]
    rw [pair_integral_basis_left]
    ring

theorem pair_wave_eq {N:ℕ} {F H:State N} (he : ∀ x,evalWave x F=evalWave x H) (G:State N) :
    pair F G=pair H G := by
  apply mul_left_cancel₀ (show (N.factorial:ℂ)≠0 by exact_mod_cast Nat.factorial_ne_zero N)
  rw [← pair_integral,← pair_integral]
  simp_rw [he]

theorem pair_conj {N:ℕ} (F G:State N) : conj (pair F G)=pair G F := by
  apply mul_left_cancel₀ (show (N.factorial:ℂ)≠0 by exact_mod_cast Nat.factorial_ne_zero N)
  calc
    _ = conj ((N.factorial:ℂ)*pair F G) := by simp
    _ = _ := by
      rw [← pair_integral,← pair_integral,← integral_conj]
      apply integral_congr_ae
      filter_upwards [] with x
      simp [mul_comm]

#print axioms pair_integral
#print axioms pair_conj
end AdS5CFT4.Localization.IndexHaarStable
