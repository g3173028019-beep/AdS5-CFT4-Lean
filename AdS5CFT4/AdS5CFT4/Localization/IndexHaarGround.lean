import AdS5CFT4.Localization.IndexHaarSea
/-! Genuine U(N) normalized Weyl integral and arbitrary winding
second moment. The auxiliary anti-periodic Slater sea has the
same norm as the true ordinary periodic Vandermonde because
its common row phase is unit modulus. No thermal gas weights
are transferred to this index measure. -/
noncomputable section
open Complex Finset Matrix MeasureTheory
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.IndexHaar
open SchurGas
def vander {n:ℕ}(x:Fin n→ℝ):ℂ:=(vandermonde (fun i↦phase (x i))).det
def density{n:ℕ}(x:Fin n→ℝ):ℂ:=vander x*conj (vander x)/(n.factorial:ℂ)
def expect{n:ℕ}(F:(Fin n→ℝ)→ℂ):ℂ:=∫x,density x*F x ∂angles n
theorem sea_slater {n:ℕ}(x:Fin n→ℝ):slater (sea n) x=(∏i,orbit 0 (x i))*vander x:=by
  unfold slater vander
  have E:Matrix.of (fun i j:Fin n↦orbit (sea n j) (x i))=
      Matrix.of (fun i j:Fin n↦orbit 0 (x i)*(vandermonde (fun k↦phase (x k))) i j):=by
    ext i j
    simp only [Matrix.of_apply,Matrix.vandermonde_apply]
    rw [mul_comm,winding_shift]
    simp [sea]
  rw [E,det_mul_column]
theorem sea_phase_unit {n:ℕ}(x:Fin n→ℝ):(∏i,orbit 0 (x i))*conj (∏i,orbit 0 (x i))=1:=by
  rw [map_prod,←prod_mul_distrib]
  apply prod_eq_one;intro i _
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,orbit_norm];norm_num
theorem sea_measure {n:ℕ}(x:Fin n→ℝ):density x=slater (sea n) x*conj (slater (sea n) x)/(n.factorial:ℂ):=by
  rw [sea_slater,map_mul]
  unfold density
  rw [show ((∏i,orbit 0 (x i))*vander x)*((conj (∏i,orbit 0 (x i)))*conj (vander x))=
    ((∏i,orbit 0 (x i))*conj (∏i,orbit 0 (x i)))*(vander x*conj (vander x)) by ring,sea_phase_unit,one_mul]
theorem total_mass(n:ℕ):expect (fun _ :Fin n→ℝ↦(1:ℂ))=1:=by
  unfold expect
  simp_rw [mul_one,sea_measure,integral_div,actual_mixed,self_overlap,if_pos (sea_inj n)]
  field_simp [show (n.factorial:ℂ)≠0 by exact_mod_cast Nat.factorial_ne_zero n]
theorem actual_trace_variance(n d:ℕ)(D : 0 < d):
    expect (fun x:Fin n→ℝ↦holD d x*conj (holD d x))=(min n d:ℂ):=by
  unfold expect
  simp_rw [sea_measure]
  have E(x:Fin n→ℝ):slater (sea n) x*conj (slater (sea n) x)/(n.factorial:ℂ)*(holD d x*conj (holD d x))=
      (holD d x*slater (sea n) x)*conj (holD d x*slater (sea n) x)/(n.factorial:ℂ):=by rw [map_mul];ring
  simp_rw [E]
  rw [integral_div,actual_winding D (sea_inj n),exitsSea n d D]
  field_simp [show (n.factorial:ℂ)≠0 by exact_mod_cast Nat.factorial_ne_zero n]
#print axioms total_mass
#print axioms actual_trace_variance
end AdS5CFT4.Localization.IndexHaar
