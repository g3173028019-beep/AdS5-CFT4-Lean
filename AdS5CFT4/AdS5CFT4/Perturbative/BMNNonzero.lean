import AdS5CFT4.Perturbative.BMNDiscreteMode
import AdS5CFT4.Perturbative.QuarticMixing

/-! # A finite-rank, traceless witness for the arbitrary-length BMN mode

Use X=Eᵢⱼ+Eⱼᵢ, Z=Eᵢᵢ−Eₖₖ for three distinct colors. The probe annihilates all
two-impurity traces with both gaps positive, and yields one at each collision
end. This prevents a formally correct eigenvalue on a secretly zero operator.
-/
namespace AdS5CFT4.Perturbative.BMN
open Matrix
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def probeX (i j : ι) : Mat ι ℂ := Matrix.single i j 1 + Matrix.single j i 1
noncomputable def probeZ (i k : ι) : Mat ι ℂ := Matrix.single i i 1 - Matrix.single k k 1

theorem probe_traceless (i j k : ι) (hij : i≠j) :
    (probeX i j).trace = 0 ∧ (probeZ i k).trace = 0 := by
  simp [probeX,probeZ,hij,hij.symm]

theorem value_append (X Z : Mat ι ℂ) (u v : Word) :
    valueWord X Z (u++v) = valueWord X Z u * valueWord X Z v := by
  induction u with
  | nil => simp [valueWord]
  | cons f u h => simp [h,valueWord,Matrix.mul_assoc]

theorem value_zs (X Z : Mat ι ℂ) (n : ℕ) : valueWord X Z (zs n)=Z^n := by
  induction n with
  | zero => simp [valueWord]
  | succ n ih => simp [zs_succ,valueWord,ih,pow_succ']

theorem eval_two (X Z : Mat ι ℂ) (r s : ℕ) :
    readAt X Z (two r s) = ((X*Z^r)*(X*Z^s)).trace := by
  rw [two,obs_at,twoWord,value_append]
  simp [valueWord,value_zs]

theorem probe_power (i j k : ι) (hij : i≠j) (hik : i≠k) (hjk : j≠k) (r : ℕ) :
    probeX i j * (probeZ i k)^(r+1) = Matrix.single j i (1:ℂ) := by
  induction r with
  | zero => simp [probeX,probeZ,add_mul,mul_sub,hij,hik,hjk,hij.symm]
  | succ n ih =>
    rw [pow_succ,←Matrix.mul_assoc,ih]
    simp [probeZ,mul_sub,hik]

theorem probe_two (i j k : ι) (hij : i≠j) (hik : i≠k) (hjk : j≠k) (r s : ℕ) :
    readAt (probeX i j) (probeZ i k) (two r s) =
      (if r=0 then 1 else 0) + (if s=0 then 1 else 0) := by
  rw [eval_two]
  cases r <;> cases s <;>
    simp only [probe_power i j k hij hik hjk,pow_zero,mul_one] <;>
    simp [probeX,mul_add,add_mul,hij,hij.symm]

theorem eval_mode (i j k : ι) (hij : i≠j) (hik : i≠k) (hjk : j≠k) (J : ℕ)
    (z : ℂ) (hz : z≠0) (hp : z^(J+1)=1) :
    readAt (probeX i j) (probeZ i k) (mode J z) = 2*(1+z⁻¹) := by
  simp only [mode,map_sum,map_mul,probe_two i j k hij hik hjk,mul_add,Finset.sum_add_distrib]
  simp only [readAt,MvPolynomial.eval_C,mul_ite, mul_one, mul_zero]
  have e (r : ℕ) (hr : r ∈ Finset.range (J+1)) : J-r=0 ↔ r=J := by
    have := Finset.mem_range.mp hr
    omega
  have hsum : (∑ r ∈ Finset.range (J+1), if J-r=0 then phase z r else 0) = phase z J := by
    apply Finset.sum_eq_single_of_mem J (Finset.mem_range.mpr (by omega)) ?_ |>.trans ?_
    · intro r hr h
      rw [if_neg (fun eq => h ((e r hr).mp eq))]
    · simp
  rw [hsum]
  simp
  have ha := (wave_neumann J z hz hp).2
  have hb := wave_period (J+1) z hz hp 0
  simp only [Nat.cast_add,Nat.cast_one,zero_add] at hb
  rw [←ha,hb]
  norm_num [phase]
  ring

/-- Any non-exceptional reciprocal Bethe pair gives a genuine nonzero trace
polynomial, even when the test fields are required to be traceless. The
exception z=-1 is a spurious, identically zero Bethe vector here. -/
theorem mode_nonzero (i j k : ι) (hij : i≠j) (hik : i≠k) (hjk : j≠k) (J : ℕ)
    (z : ℂ) (hz : z≠0) (hp : z^(J+1)=1) (hminus : z≠-1) : (mode J z : Pol ι ℂ) ≠ 0 := by
  intro h
  have a := eval_mode i j k hij hik hjk J z hz hp
  rw [h,map_zero] at a
  have b : 1+z⁻¹=0 := by linear_combination (-1/2:ℂ)*a
  field_simp [hz] at b
  exact hminus (by linear_combination b)

end AdS5CFT4.Perturbative.BMN
#print axioms AdS5CFT4.Perturbative.BMN.mode_nonzero
