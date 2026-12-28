import AdS5CFT4.Moduli.SphereChargedLetters
/-! Exact ordinary thermal charged letter sums. y=e^{-β/(2L)}
and γ=β μ_R/2, with twice-integer Cartan weights read from
the actual singleton. The charge fugacity is independent
of winding and there is no (-1)^F in the one-letter trace. -/
noncomputable section
namespace AdS5CFT4.Moduli.ChargedLetters
open Real Filter Set
open scoped Topology

def ZB(y γ:ℝ):ℝ:=∑' n,bosonShell y γ n
def ZF(y γ:ℝ):ℝ:=∑' n,fermionShell y γ n
def scalarTrace(y:ℝ):ℝ:=y^2*(1+y^2)/(1-y^2)^3
def vectorTrace(y:ℝ):ℝ:=(6*y^4-2*y^6)/(1-y^2)^3
def fermiTrace(y:ℝ):ℝ:=4*y^3/(1-y^2)^3

theorem scalar_shell_sum{y:ℝ}(hy:0≤y)(h1:y<1):
    HasSum (fun n:ℕ=>(n+1:ℝ)^2*y^2*(y^2)^n) (scalarTrace y):=by
  have R:‖y^2‖<1:=by simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg y)] using pow_lt_one₀ hy h1 (by decide:2≠0)
  have D:=(((hasSum_sq_mul_geometric_of_norm_lt_one R).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one R).mul_left 2)).add (hasSum_geometric_of_norm_lt_one R)).mul_right (y^2)
  convert D using 1
  · funext n;ring
  · unfold scalarTrace
    have Q:1-y^2≠0:=(sub_pos.mpr (pow_lt_one₀ hy h1 (by decide:2≠0))).ne'
    field_simp [Q] <;>ring

theorem vector_shell_sum{y:ℝ}(hy:0≤y)(h1:y<1):
    HasSum (fun n:ℕ=>2*(n+1:ℝ)*(n+3)*y^4*(y^2)^n) (vectorTrace y):=by
  have R:‖y^2‖<1:=by simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg y)] using pow_lt_one₀ hy h1 (by decide:2≠0)
  have D:=((((hasSum_sq_mul_geometric_of_norm_lt_one R).mul_left 2).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one R).mul_left 8)).add ((hasSum_geometric_of_norm_lt_one R).mul_left 6)).mul_right (y^4)
  convert D using 1
  · funext n;ring
  · unfold vectorTrace
    have Q:1-y^2≠0:=(sub_pos.mpr (pow_lt_one₀ hy h1 (by decide:2≠0))).ne'
    field_simp [Q] <;>ring

theorem fermion_shell_sum{y:ℝ}(hy:0≤y)(h1:y<1):
    HasSum (fun n:ℕ=>2*(n+1:ℝ)*(n+2)*y^3*(y^2)^n) (fermiTrace y):=by
  have R:‖y^2‖<1:=by simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg y)] using pow_lt_one₀ hy h1 (by decide:2≠0)
  have D:=((((hasSum_sq_mul_geometric_of_norm_lt_one R).mul_left 2).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one R).mul_left 6)).add ((hasSum_geometric_of_norm_lt_one R).mul_left 4)).mul_right (y^3)
  convert D using 1
  · funext n;ring
  · unfold fermiTrace
    have Q:1-y^2≠0:=(sub_pos.mpr (pow_lt_one₀ hy h1 (by decide:2≠0))).ne'
    field_simp [Q] <;>ring

theorem actual_charged_trace{y:ℝ}(hy:0≤y)(h1:y<1)(γ:ℝ):
    HasSum (bosonShell y γ) (weight2 γ*scalarTrace y+vectorTrace y) ∧
    HasSum (fermionShell y γ) (weight1 γ*fermiTrace y):=by
  constructor
  · have H:=((scalar_shell_sum hy h1).mul_left (weight2 γ)).add (vector_shell_sum hy h1)
    apply H.congr_fun
    intro n
    rw [(literal_charged_shells y γ n).1]
    ring
  · have H:=(fermion_shell_sum hy h1).mul_left (weight1 γ)
    apply H.congr_fun
    intro n
    rw [(literal_charged_shells y γ n).2]
    ring

theorem zero_charge_recovery{y:ℝ}(hy:0≤y)(h1:y<1):
    ZB y 0=Letters.ZB y ∧ ZF y 0=Letters.ZF y:=by
  obtain ⟨B,F⟩:=actual_charged_trace hy h1 0
  obtain ⟨B',F'⟩:=Letters.true_single_particle hy h1
  unfold ZB ZF Letters.ZB Letters.ZF
  rw [B.tsum_eq,F.tsum_eq,B'.tsum_eq,F'.tsum_eq]
  simp [weight2,weight1,scalarTrace,vectorTrace,fermiTrace]
  have Q:1-y^2≠0:=(sub_pos.mpr (pow_lt_one₀ hy h1 (by decide:2≠0))).ne'
  constructor <;>field_simp [Q] <;>ring

#print axioms actual_charged_trace
#print axioms zero_charge_recovery
end AdS5CFT4.Moduli.ChargedLetters
