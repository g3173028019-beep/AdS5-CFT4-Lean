import AdS5CFT4.Localization.GiantExpansionDictionary
/-! # Genuine leading finite-rank correction from one giant
At fixed 0<q<1, the entire m≥2 correction sum has an explicit
geometric majorant of order q^(2N+3). Hence the first giant term
is not only a formal first coefficient, but the controlled leading
finite-rank suppression of the actual protected Hilbert quotient.
-/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.GiantExpansionLeading
open GiantExpansionProduct GiantExpansionSeries GiantExpansionDictionary

theorem one_term(q:ℝ)(N:ℕ):term q N 1= -q^(N+1)/(1-q):=by
  simp [term,poch,tail,tri]
theorem two_tail_bound{q δ:ℝ}(Q:0≤q)(R:q<1)(D:0<δ)(P:∀k:ℕ,δ≤poch q k)(N m:ℕ):
    ‖term q N (m+2)‖≤q^(2*N+3)/δ*q^m:=by
  rw [Real.norm_eq_abs,abs_term Q R]
  have H: m+3≤tri (m+2):=by
    have A:=tri_ge (m+1)
    rw [show m+2=m+1+1 by omega,tri]
    omega
  have A:2*N+3+m≤N*(m+2)+tri (m+2):=by
    nlinarith only [H,Nat.zero_le (N*m)]
  calc _ ≤ q^(N*(m+2)+tri (m+2))/δ:=div_le_div_of_nonneg_left (pow_nonneg Q _) D (P (m+2))
       _ ≤ q^(2*N+3+m)/δ:=div_le_div_of_nonneg_right (pow_antitone Q R.le A) D.le
       _ = _ := by rw [pow_add];ring

theorem exact_remainder{q:ℝ}(Q:0≤q)(R:q<1)(N:ℕ):
    series q N-1+q^(N+1)/(1-q)=∑'m:ℕ,term q N (m+2):=by
  unfold series
  rw [(summable_term Q R N).tsum_eq_zero_add,zero_term,add_sub_cancel_left]
  have S:Summable (fun m:ℕ↦term q N (m+1)):=(summable_nat_add_iff 1).2 (summable_term Q R N)
  rw [S.tsum_eq_zero_add,zero_add,one_term]
  simp only [Nat.add_assoc]
  ring

theorem leading_bound{q:ℝ}(Q:0<q)(R:q<1):
    ∃δ:ℝ,0<δ∧∀N:ℕ,‖hilbert N q/hilbertInfinite q-1+q^(N+1)/(1-q)‖≤q^(2*N+3)/(δ*(1-q)):=by
  obtain ⟨δ,D,P⟩:=uniform_poch_lower Q.le R
  refine ⟨δ,D,?_⟩
  intro N
  rw [actual_giant_quotient Q.le R N,exact_remainder Q.le R]
  have G:Summable (fun m:ℕ↦q^(2*N+3)/δ*q^m):=(summable_geometric_of_lt_one Q.le R).mul_left _
  have E:=tsum_of_norm_bounded G.hasSum (two_tail_bound Q.le R D P N)
  rw [tsum_mul_left,tsum_geometric_of_lt_one Q.le R] at E
  exact E.trans_eq (by simp [div_eq_mul_inv,mul_inv_rev] <;> ring)
theorem actual_leading_limit{q:ℝ}(Q:0<q)(R:q<1):
    Tendsto (fun N:ℕ↦(hilbert N q/hilbertInfinite q-1)/q^(N+1)) atTop (𝓝 (-(1-q)⁻¹)) :=by
  obtain ⟨δ,D,P⟩:=leading_bound Q R
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _↦norm_nonneg _) (g:=fun N↦q^(N+2)/(δ*(1-q)))
  · intro N
    have Z:0<q^(N+1):=pow_pos Q _
    have E: (hilbert N q/hilbertInfinite q-1)/q^(N+1)-(-(1-q)⁻¹)=
      (hilbert N q/hilbertInfinite q-1+q^(N+1)/(1-q))/q^(N+1):=by
      field_simp [sub_ne_zero.mpr R.ne',Z.ne']
      <;>ring
    rw [E,norm_div,Real.norm_eq_abs (q^(N+1)),abs_of_pos Z]
    apply (div_le_div_of_nonneg_right (P N) Z.le).trans_eq
    rw [show 2*N+3=(N+2)+(N+1) by omega,pow_add]
    field_simp [D.ne',sub_ne_zero.mpr R.ne',Z.ne']
    <;>ring
  · have T:=((tendsto_pow_atTop_nhds_zero_of_lt_one Q.le R).const_mul (q^2)).div_const (δ*(1-q))
    simp only [mul_zero,zero_div] at T
    exact T.congr fun N↦by rw [pow_add,mul_comm (q^N)]
#print axioms leading_bound
#print axioms actual_leading_limit
end AdS5CFT4.Localization.GiantExpansionLeading
