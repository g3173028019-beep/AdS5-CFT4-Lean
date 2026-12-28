import AdS5CFT4.SUSY.BMNTripleResonanceTerms
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Nonzero, absolutely convergent physical triple-trace resonance

Pair the literal integer middle modes. At b=3/2 and x=1/3
the first two positive-mode terms already have a strictly
positive sum, and every remaining term is nonnegative.
No cotangent-series or uncertain principal-value rule is used.
-/
noncomputable section
namespace AdS5CFT4.SUSY.BMNTripleResonance
open Real Filter
open scoped Topology BigOperators

def paired (k:ℕ) : ℝ :=
  core ((k:ℤ)+1) + core (-((k:ℤ)+1))

def tailTerm (k:ℕ) : ℝ :=
  ((k:ℝ)+1)^2*sin (π*((k:ℝ)+1)/3)^2 / ((((k:ℝ)+1)^2-9/4)^3)

theorem abs_core_le {m:ℤ} (hm: 3≤|(m:ℝ)|) :
    |core m|≤16/ |(m:ℝ)|^3 := by
  let x:ℝ := (m:ℝ)
  have xp : 0 < |x| := by dsimp [x];linarith
  have A : |x|/2≤|x-3/2| := by
    have T:=abs_sub_abs_le_abs_sub x (3/2:ℝ)
    rw [abs_of_nonneg (by norm_num : (0:ℝ)≤3/2)] at T
    dsimp [x] at *
    linarith
  have B : |x|/2≤|x+3/2| := by
    have T:=abs_sub_abs_le_abs_sub x (-3/2:ℝ)
    rw [abs_of_nonpos (by norm_num : (-3/2:ℝ)≤0),sub_neg_eq_add] at T
    rw [show (-3/2:ℝ) = -(3/2) by ring,sub_neg_eq_add] at T
    dsimp [x] at *
    linarith
  have denB:=mul_le_mul (pow_le_pow_left₀ (by positivity : 0≤|x|/2) A 3)
    B (by positivity : 0≤|x|/2) (pow_nonneg (abs_nonneg _) _)
  have sn := abs_sin_le_one (π*x/3)
  have F : |x| * |sin (π*x/3)|^2≤|x| := by
    calc
      _ ≤ |x| * 1^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) sn 2) (abs_nonneg _)
      _ = _ := by ring
  unfold core
  change |x*sin (π*x/3)^2/((x-3/2)^3*(x+3/2))| ≤ _
  rw [abs_div,abs_mul,abs_pow,abs_mul,abs_pow]
  calc
    _ ≤ |x|/(|x-3/2|^3* |x+3/2|) := div_le_div_of_nonneg_right F (by positivity)
    _ ≤ |x|/((|x|/2)^3*(|x|/2)) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) denB
    _ = 16/ |x|^3 := by field_simp [xp.ne'];ring

theorem core_positive_summable : Summable (fun m:ℕ=>core (m:ℤ)) := by
  have S:=(Real.summable_one_div_nat_pow (p:=3)).mpr (by norm_num)
  apply (S.mul_left 16).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (3:ℕ)] with m hm
  have M : (3:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  simpa [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ)≤(m:ℝ)),
    div_eq_mul_inv] using (abs_core_le (m:=(m:ℤ)) (by exact_mod_cast hm))

theorem core_negative_summable : Summable (fun m:ℕ=>core (-(m:ℤ))) := by
  have S:=(Real.summable_one_div_nat_pow (p:=3)).mpr (by norm_num)
  apply (S.mul_left 16).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (3:ℕ)] with m hm
  have M : (3:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  simpa [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ)≤(m:ℝ)),
    div_eq_mul_inv] using (abs_core_le (m:=-(m:ℤ)) (by simpa using M))

theorem core_summable : Summable core :=
  summable_int_iff_summable_nat_and_neg.mpr
    ⟨core_positive_summable,core_negative_summable⟩

theorem pair_read (k:ℕ) : paired k = 6*tailTerm k := by
  obtain ⟨P,Q⟩:=integer_regular ((k:ℤ)+1)
  let x:ℝ := (k:ℝ)+1
  have P' : x-3/2≠0 := by simpa [x] using P
  have Q' : x+3/2≠0 := by simpa [x] using Q
  have D : x^2-9/4≠0 := by
    rw [show x^2-9/4=(x-3/2)*(x+3/2) by ring]
    exact mul_ne_zero P' Q'
  unfold paired core tailTerm
  push_cast
  change x*sin (π*x/3)^2/((x-3/2)^3*(x+3/2))+
    (-x)*sin (π*(-x)/3)^2/(((-x)-3/2)^3*((-x)+3/2))=6*(x^2*sin (π*x/3)^2/(x^2-9/4)^3)
  rw [show π*(-x)/3= -(π*x/3) by ring,Real.sin_neg]
  rw [show -x-3/2= -(x+3/2) by ring,show -x+3/2= -(x-3/2) by ring]
  field_simp [P',Q',D] <;> ring

theorem paired_summable : Summable paired := by
  have A : Summable (fun m:ℕ=>core ((m:ℤ)+1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).mpr core_positive_summable
  have B : Summable (fun m:ℕ=>core (-((m:ℤ)+1))) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).mpr core_negative_summable
  exact A.add B

theorem actual_core_sum :
    (∑' m:ℤ,core m) = ∑' k:ℕ,paired k := by
  rw [tsum_int_eq_zero_add_tsum_pnat core_summable]
  have Z : core 0=0 := by simp [core]
  rw [Z,zero_add]
  have E1 : (∑' m:ℕ+,core (m:ℤ))=∑' m:ℕ,core ((m:ℤ)+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (tsum_pnat_eq_tsum_succ (f:=fun m:ℕ=>core (m:ℤ)))
  have E2 : (∑' m:ℕ+,core (-(m:ℤ)))=∑' m:ℕ,core (-((m:ℤ)+1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (tsum_pnat_eq_tsum_succ (f:=fun m:ℕ=>core (-(m:ℤ))))
  rw [E1,E2]
  have A : Summable (fun m:ℕ=>core ((m:ℤ)+1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).mpr core_positive_summable
  have B : Summable (fun m:ℕ=>core (-((m:ℤ)+1))) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).mpr core_negative_summable
  rw [←A.tsum_add B]
  rfl

theorem first_pair_positive : 0<paired 0+paired 1 := by
  have S1 : sin (π*(1:ℝ)/3)^2=3/4 := by simpa using Real.sq_sin_pi_div_three
  have S2 : sin (π*(2:ℝ)/3)^2=3/4 := by
    rw [show π*(2:ℝ)/3=π-π/3 by ring,Real.sin_pi_sub,Real.sq_sin_pi_div_three]
  rw [pair_read,pair_read]
  unfold tailTerm
  norm_num [S1,S2,Real.sq_sin_pi_div_three,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

theorem rest_nonnegative (k:ℕ) : 0≤paired (k+2) := by
  rw [pair_read]
  unfold tailTerm
  have B : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  have A : (3:ℝ)≤(↑(k+2):ℝ)+1 := by push_cast;linarith
  have D : 0 < ((↑(k+2):ℝ)+1)^2-9/4 := by nlinarith
  exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_nonneg D.le _))

theorem actual_core_positive : 0 < ∑' m:ℤ,core m := by
  rw [actual_core_sum,←paired_summable.sum_add_tsum_nat_add 2]
  rw [Finset.sum_range_succ,Finset.sum_range_one]
  exact add_pos_of_pos_of_nonneg first_pair_positive (tsum_nonneg rest_nonnegative)

#print axioms core_summable
#print axioms actual_core_positive
end AdS5CFT4.SUSY.BMNTripleResonance
