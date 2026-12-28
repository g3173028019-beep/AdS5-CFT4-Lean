import AdS5CFT4.Perturbative.ReciprocityRationalStep
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! # Absolute finite-spin error bound by a genuine telescoping sequence.
No interchange of an asymptotic expansion with the infinite harmonic tail:
the residual and its sixth-order majorant difference are antitone sequences
with independently proved zero limits. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Reciprocity
open Real Filter
open scoped Topology
set_option linter.unusedSimpArgs false

def j (n:ℕ) : ℝ := (n:ℝ)+1/2
def centered (n:ℕ) : ℝ := (harmonic n:ℝ)-Real.eulerMascheroniConstant-Real.log (j n)
def residual (n:ℕ) : ℝ := centered n-approx (j n)
def envelope (n:ℕ) : ℝ := tail (j n)

theorem j_left (n:ℕ) : j n=((n:ℝ)+1)-1/2:=by unfold j;ring
theorem j_right (n:ℕ) : j (n+1)=((n:ℝ)+1)+1/2:=by unfold j;push_cast;ring

theorem centered_step (n:ℕ) :
    centered n-centered (n+1)=gap ((n:ℝ)+1) := by
  unfold centered gap
  rw [j_left n,j_right n,harmonic_succ]
  push_cast
  ring

theorem residual_step (n:ℕ) :
    0≤residual n-residual (n+1) ∧ residual n-residual (n+1)≤1/((n:ℝ)+1)^7 := by
  have E:residual n-residual (n+1)=gap ((n:ℝ)+1)-approxDiff ((n:ℝ)+1) := by
    unfold residual approxDiff
    rw [←j_left n,←j_right n,←centered_step n]
    ring
  rw [E]
  exact step_bound _ (by linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem envelope_step (n:ℕ) :
    1/((n:ℝ)+1)^7≤envelope n-envelope (n+1) := by
  unfold envelope
  rw [j_left n,j_right n]
  exact tail_step _ (by linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem j_atTop : Tendsto j atTop atTop := by
  change Tendsto (fun n:ℕ=>(n:ℝ)+1/2) atTop atTop
  exact tendsto_atTop_add_const_right atTop (1/2:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem centered_limit : Tendsto centered atTop (𝓝 0) := by
  have H:=Real.tendsto_harmonic_sub_log
  have L: Tendsto (fun n:ℕ=>Real.log (j n)-Real.log (n:ℝ)) atTop (𝓝 0):=by
    simpa [j,Function.comp_def] using (Real.tendsto_log_comp_add_sub_log (1/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have J:=(H.sub L).sub_const Real.eulerMascheroniConstant
  simpa using (J.congr (fun n=>by unfold centered;ring))

theorem inverse_j_limit : Tendsto (fun n=> (j n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp j_atTop

theorem approximate_limit : Tendsto (fun n=>approx (j n)) atTop (𝓝 0) := by
  have A:=((inverse_j_limit.pow 2).const_mul (1/24)).sub ((inverse_j_limit.pow 4).const_mul (7/960))
  simpa using A.congr (fun n=>by unfold approx;ring)

theorem residual_limit : Tendsto residual atTop (𝓝 0) := by
  change Tendsto (fun n=>centered n-approx (j n)) atTop (𝓝 0)
  simpa using centered_limit.sub approximate_limit

theorem envelope_limit : Tendsto envelope atTop (𝓝 0) := by
  change Tendsto (fun n=>1/(j n)^6) atTop (𝓝 0)
  simpa [one_div,inv_pow] using inverse_j_limit.pow 6

/-- Genuine two-term centered expansion, with a finite one-sided O(j⁻⁶)
error at every natural n, including n=0 (no asymptotic hypothesis left). -/
theorem centered_bound (n:ℕ) :
    0≤centered n-approx (j n) ∧ centered n-approx (j n)≤1/(j n)^6 := by
  have A:Antitone residual:=antitone_nat_of_succ_le (fun n=>sub_nonneg.mp (residual_step n).1)
  have B:Antitone (fun n=>envelope n-residual n):=by
    apply antitone_nat_of_succ_le
    intro k
    linarith [(residual_step k).2,envelope_step k]
  have L:Tendsto (fun n=>envelope n-residual n) atTop (𝓝 0):=by simpa using envelope_limit.sub residual_limit
  have a:0≤residual n:=A.le_of_tendsto residual_limit n
  have b:0≤envelope n-residual n:=B.le_of_tendsto L n
  exact ⟨a,sub_nonneg.mp b⟩

end AdS5CFT4.Perturbative.Reciprocity
#print axioms AdS5CFT4.Perturbative.Reciprocity.centered_bound
