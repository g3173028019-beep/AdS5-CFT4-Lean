import AdS5CFT4.Localization.ChiralEdgeLimit
/-! # Exact charge ladder of modified Bessel modes
The recurrence is derived from the absolutely convergent actual edge series
and includes its n=0 term, not postulated bulk-mode transport. -/
open Real Filter Finset Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ChiralBesselRecurrence
open ChiralEdgeLimit WilsonChiralBessel

def a (j k : ℕ) (u : ℝ) := u^k/((k.factorial:ℝ)*(k+j).factorial)
theorem summable_a (j : ℕ) {u : ℝ} (hu : 0≤u) : Summable (fun k ↦a j k u) := by
  apply (Real.summable_pow_div_factorial u).of_nonneg_of_le (fun k ↦by unfold a;positivity)
  intro k;unfold a
  apply div_le_div_of_nonneg_left (pow_nonneg hu k) (by positivity)
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.factorial_pos (k+j))
theorem shift (j n : ℕ) (u : ℝ) :
    a j (n+1) u-((j:ℝ)+1)*a (j+1) (n+1) u=u*a (j+2) n u := by
  unfold a
  rw [show n+1+j=n+j+1 by omega,show n+1+(j+1)=(n+j+1)+1 by omega,
    show n+(j+2)=(n+j+1)+1 by omega,Nat.factorial_succ n,Nat.factorial_succ (n+j+1)]
  push_cast
  rw [pow_succ]
  field_simp (disch := positivity) <;> ring

theorem recurrence (j : ℕ) {u : ℝ} (hu : 0≤u) :
    thick j u-((j:ℝ)+1)*thick (j+1) u=u*thick (j+2) u := by
  change (∑'n,a j n u)-((j:ℝ)+1)*(∑'n,a (j+1) n u)=u*(∑'n,a (j+2) n u)
  rw [←tsum_mul_left,←(summable_a j hu).tsum_sub ((summable_a (j+1) hu).mul_left ((j:ℝ)+1))]
  have S := (summable_a j hu).sub ((summable_a (j+1) hu).mul_left ((j:ℝ)+1))
  rw [S.tsum_eq_zero_add]
  simp only [Pi.sub_apply,shift,tsum_mul_left]
  have z : a j 0 u-((j:ℝ)+1)*a (j+1) 0 u=0 := by
    simp [a,Nat.factorial_succ];field_simp (disch := positivity) <;> ring
  rw [z,zero_add]

theorem mode_rec (m : ℕ) {u : ℝ} (hu : 0<u) :
    edgeI (m+2) u=edgeI m u-((m:ℝ)+1)/√u*edgeI (m+1) u := by
  have H:=recurrence m hu.le
  have p := (sqrt_pos.mpr hu).ne'
  calc
    _=(√u)^m*(u*thick (m+2) u) := by unfold edgeI;rw [pow_add,Real.sq_sqrt hu.le];ring
    _=(√u)^m*(thick m u-((m:ℝ)+1)*thick (m+1) u) := by rw [H]
    _=_ := by unfold edgeI;rw [pow_succ];field_simp [p] <;> ring

#print axioms mode_rec
end AdS5CFT4.Localization.ChiralBesselRecurrence

