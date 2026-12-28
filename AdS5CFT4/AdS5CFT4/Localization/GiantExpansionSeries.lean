import AdS5CFT4.Localization.GiantExpansionProduct
/-! # Absolutely convergent Euler giant series
For fixed 0≤q<1 define the signed correction with m maximal-charge
giants. Use the positive lower bound on every finite Pochhammer
denominator, establishing absolute summability and a quantitative
tail-in-rank limit. Its exact shift equation follows by summing
the true adjacent coefficient relation; no formal series
division or infinite product identity is assumed.
-/
noncomputable section
open Real Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.GiantExpansionSeries
open GiantExpansionProduct

def tri:ℕ→ℕ
  | 0=>0
  | n+1=>tri n+n+1
theorem tri_ge(n:ℕ):n≤tri n:=by induction n <;> simp [tri] <;> omega
theorem triangle(n:ℕ):2*tri n=n*(n+1):=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [tri]
    nlinarith only [ih]
def term(q:ℝ)(N m:ℕ):ℝ:=(-1:ℝ)^m*q^(N*m+tri m)/poch q m
def series(q:ℝ)(N:ℕ):ℝ:=∑'m:ℕ,term q N m

theorem zero_term(q:ℝ)(N:ℕ):term q N 0=1:=by simp [term,poch,tail,tri]
theorem abs_term{q:ℝ}(Q:0≤q)(R:q<1)(N m:ℕ):|term q N m|=q^(N*m+tri m)/poch q m:=by
  unfold term poch
  rw [abs_div,abs_mul,abs_pow,abs_of_nonneg (pow_nonneg Q _),abs_of_pos (tail_positive Q R 0 m)]
  norm_num
theorem pow_antitone{q:ℝ}(Q:0≤q)(R:q≤1){m n:ℕ}(H:m≤n):q^n≤q^m:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le H
  rw [pow_add]
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ Q R : q^k≤1) (pow_nonneg Q m)).trans_eq (mul_one _)
theorem term_bound{q δ:ℝ}(Q:0≤q)(R:q<1)(D:0<δ)(P:∀m:ℕ,δ≤poch q m)(N m:ℕ):
    ‖term q N m‖≤δ⁻¹*q^m:=by
  rw [Real.norm_eq_abs,abs_term Q R]
  have A:m≤N*m+tri m:=by have H:=tri_ge m;omega
  calc _ ≤ q^(N*m+tri m)/δ:=div_le_div_of_nonneg_left (pow_nonneg Q _) D (P m)
       _ ≤ q^m/δ:=div_le_div_of_nonneg_right (pow_antitone Q R.le A) D.le
       _ = _ := by ring
theorem summable_term{q:ℝ}(Q:0≤q)(R:q<1)(N:ℕ):Summable (term q N):=by
  obtain ⟨δ,D,P⟩:=uniform_poch_lower Q R
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one Q R).mul_left δ⁻¹) (term_bound Q R D P N)

theorem rank_shift(q:ℝ)(N m:ℕ):term q (N+1) m=q^m*term q N m:=by
  unfold term
  rw [show (N+1)*m+tri m=m+(N*m+tri m) by ring,pow_add]
  ring
theorem adjacent{q:ℝ}(Q:0≤q)(R:q<1)(N m:ℕ):
    (1-q^(m+1))*term q N (m+1)= -q^(N+1)*term q (N+1) m:=by
  unfold term poch
  rw [tail_succ,pow_succ (-1:ℝ),tri,show 0+m+1=m+1 by omega]
  have E:N*(m+1)+(tri m+m+1)=(N+1)*m+tri m+(N+1):=by ring
  rw [E,pow_add q ((N+1)*m+tri m) (N+1)]
  have H:(tail q 0 m)≠0:=(tail_positive Q R 0 m).ne'
  have J:(1-q^(m+1))≠0:=(sub_pos.mpr (pow_lt_one₀ Q R (by omega))).ne'
  rw [←div_div,mul_comm (1-q^(m+1)),div_mul_cancel₀ _ J]
  ring

theorem shift_equation{q:ℝ}(Q:0≤q)(R:q<1)(N:ℕ):
    series q N=(1-q^(N+1))*series q (N+1):=by
  have A:=summable_term Q R N
  have B:=summable_term Q R (N+1)
  have E:(fun m:ℕ↦term q N (m+1)-term q (N+1) (m+1))=
      (fun m:ℕ↦(-q^(N+1))*term q (N+1) m):=by
    funext m
    rw [rank_shift q N (m+1),show term q N (m+1)-q^(m+1)*term q N (m+1)=(1-q^(m+1))*term q N (m+1) by ring,adjacent Q R N]
  have T:=congrArg (fun f:ℕ→ℝ↦∑'m,f m) E
  have A':Summable (fun m:ℕ↦term q N (m+1)):=(summable_nat_add_iff 1).2 A
  have B':Summable (fun m:ℕ↦term q (N+1) (m+1)):=(summable_nat_add_iff 1).2 B
  rw [A'.tsum_sub B',B.tsum_mul_left] at T
  unfold series
  rw [A.tsum_eq_zero_add,B.tsum_eq_zero_add,zero_term,zero_term]
  rw [B.tsum_eq_zero_add,zero_term] at T
  linarith

theorem rank_tail_bound{q δ:ℝ}(Q:0≤q)(R:q<1)(D:0<δ)(P:∀m:ℕ,δ≤poch q m)(N m:ℕ):
    ‖term q N (m+1)‖≤(q^(N+1)/δ)*q^m:=by
  rw [Real.norm_eq_abs,abs_term Q R]
  have A:N+1+m≤N*(m+1)+tri (m+1):=by
    have A:=tri_ge (m+1)
    nlinarith only [A,Nat.zero_le (N*m)]
  calc _ ≤ q^(N*(m+1)+tri (m+1))/δ:=div_le_div_of_nonneg_left (pow_nonneg Q _) D (P (m+1))
       _ ≤ q^(N+1+m)/δ:=div_le_div_of_nonneg_right (pow_antitone Q R.le A) D.le
       _ = _ := by rw [pow_add];ring
theorem limit_series_one{q:ℝ}(Q:0≤q)(R:q<1):Tendsto (series q) atTop (𝓝 1):=by
  obtain ⟨δ,D,P⟩:=uniform_poch_lower Q R
  have B(N:ℕ):‖series q N-1‖≤(q^(N+1)/δ)/(1-q):=by
    unfold series
    rw [(summable_term Q R N).tsum_eq_zero_add,zero_term,add_sub_cancel_left]
    have A':Summable (fun m:ℕ↦term q N (m+1)):=(summable_nat_add_iff 1).2 (summable_term Q R N)
    have G:Summable (fun m:ℕ↦(q^(N+1)/δ)*q^m):=(summable_geometric_of_lt_one Q R).mul_left _
    have E:=tsum_of_norm_bounded G.hasSum (rank_tail_bound Q R D P N)
    rw [tsum_mul_left,tsum_geometric_of_lt_one Q R] at E
    exact E.trans_eq (by ring)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _↦norm_nonneg _) B
  have L:=(((tendsto_pow_atTop_nhds_zero_of_lt_one Q R).const_mul q).div_const δ).div_const (1-q)
  simp only [mul_zero,zero_div] at L
  exact L.congr fun k↦by rw [pow_succ,mul_comm (q^k)]
#print axioms summable_term
#print axioms shift_equation
#print axioms limit_series_one
end AdS5CFT4.Localization.GiantExpansionSeries
