import AdS5CFT4.Localization.GiantExpansionSeries
import AdS5CFT4.Protected.UnitaryTraceSector
/-! # Exact half-BPS giant graviton correction series
The actual U(N) single-flavour protected Hilbert sector (full measured
finite-rank matrix traces, not independent formal words) already has
its verified product Hilbert series. Use the genuinely convergent
Euler correction and its shift equation to derive both the infinite
rank Hilbert limit and the exact finite-rank quotient. The selected
maximal S5 giant D3 energy/charge is independently verified in
Protected.D3Hamiltonian.maximal (large historical closure not rebuilt here). The analytic continuation of the negative-charge giant
worldvolume index is an external physical identification in
Gaiotto--Lee arXiv:2109.02545; only its rational continuation is
computed here. No full SCI or 1/16-BPS giant expansion is claimed.
-/
noncomputable section
open Filter Real Finset
open scoped Topology
namespace AdS5CFT4.Localization.GiantExpansionDictionary
open GiantExpansionProduct GiantExpansionSeries

theorem telescope{q:ℝ}(Q:0≤q)(R:q<1)(N k:ℕ):
    series q N=tail q N k*series q (N+k):=by
  induction k with
  | zero=>simp [tail_zero]
  | succ k ih=>
    rw [ih,shift_equation Q R (N+k),tail_succ]
    simp only [Nat.add_succ]
    ring
theorem actual_tail_limit{q:ℝ}(Q:0≤q)(R:q<1)(N:ℕ):
    Tendsto (tail q N) atTop (𝓝 (series q N)):=by
  have K:Tendsto (fun k:ℕ↦N+k) atTop atTop:=by
    apply tendsto_atTop.2;intro j
    filter_upwards [eventually_ge_atTop j] with k K
    omega
  have T:=((limit_series_one Q R).comp K).sub_const 1
  rw [sub_self] at T
  have Tn:Tendsto (fun k:ℕ↦‖series q (N+k)-1‖) atTop (𝓝 0):=by simpa using T.norm
  -- Use the original series limit, not a separately postulated
  -- infinite product or a formal infinite q-Pochhammer.
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _↦norm_nonneg _)) _ Tn
  filter_upwards [] with k
  rw [telescope Q R N k,show tail q N k-tail q N k*series q (N+k)=
      -tail q N k*(series q (N+k)-1) by ring,Real.norm_eq_abs,abs_mul,abs_neg,
      abs_of_nonneg (tail_positive Q R N k).le]
  exact (mul_le_mul_of_nonneg_right (tail_le_one Q R N k) (abs_nonneg _)).trans_eq (by simp [Real.norm_eq_abs])
theorem positive_infinite{q:ℝ}(Q:0≤q)(R:q<1):0<series q 0:=by
  obtain ⟨δ,D,P⟩:=uniform_poch_lower Q R
  exact D.trans_le (ge_of_tendsto (actual_tail_limit Q R 0) (Eventually.of_forall P))

def hilbert(N:ℕ)(q:ℝ):ℝ:=∑'d:ℕ,(Module.finrank ℂ (Protected.TraceSector.Sector N d):ℝ)*q^d
def hilbertInfinite(q:ℝ):ℝ:=(series q 0)⁻¹
theorem measured_hilbert{q:ℝ}(Q:0≤q)(R:q<1)(N:ℕ):
    hilbert N q=(poch q N)⁻¹:=by
  rw [hilbert,Protected.TraceSector.hilbert_series N q Q R,poch,tail]
  simp [prod_inv_distrib]
theorem actual_infinite_limit{q:ℝ}(Q:0≤q)(R:q<1):
    Tendsto (fun N:ℕ↦hilbert N q) atTop (𝓝 (hilbertInfinite q)):=by
  have T:=(actual_tail_limit Q R 0).inv₀ (positive_infinite Q R).ne'
  apply T.congr
  intro N
  exact (measured_hilbert Q R N).symm

theorem actual_giant_quotient{q:ℝ}(Q:0≤q)(R:q<1)(N:ℕ):
    hilbert N q/hilbertInfinite q=series q N:=by
  rw [measured_hilbert Q R N,hilbertInfinite]
  have P:poch q N≠0:=(tail_positive Q R 0 N).ne'
  have S:series q 0≠0:=(positive_infinite Q R).ne'
  have E:series q 0=poch q N*series q N:=by
    simpa [poch] using telescope Q R 0 N
  rw [div_inv_eq_mul,E]
  field_simp [P]
  <;>ring

def rationalGiant(k:ℕ)(q:ℝ):ℝ:=(poch q k)⁻¹
theorem continuation{q:ℝ}(Q:0<q)(R:q<1)(m:ℕ):
    rationalGiant m q⁻¹=(-1:ℝ)^m*q^(tri m)/poch q m:=by
  induction m with
  | zero=>simp [rationalGiant,poch,tail,tri]
  | succ m ih=>
    have A:1-q^(m+1)≠0:=(sub_pos.mpr (pow_lt_one₀ Q.le R (by omega))).ne'
    have F:(1-(q⁻¹)^(m+1))⁻¹= -q^(m+1)/(1-q^(m+1)):=by
      rw [inv_pow]
      have E:q^(m+1)≠0:=pow_ne_zero _ Q.ne'
      have J:1-(q^(m+1))⁻¹= -(1-q^(m+1))/q^(m+1):=by
        apply (eq_div_iff E).2
        rw [sub_mul,one_mul,inv_mul_cancel₀ E]
        ring
      rw [J,inv_div,div_neg,neg_div]
    unfold rationalGiant poch at *
    rw [tail_succ,tail_succ,mul_inv_rev,ih,show 0+m+1=m+1 by omega,F,tri,pow_succ (-1:ℝ),show tri m+m+1=tri m+(m+1) by omega,pow_add q (tri m) (m+1)]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
theorem each_giant_term{q:ℝ}(Q:0<q)(R:q<1)(N m:ℕ):
    q^(m*N)*rationalGiant m q⁻¹=term q N m:=by
  rw [continuation Q R,term,show m*N=N*m by exact Nat.mul_comm _ _,pow_add]
  ring
theorem actual_expansion{q:ℝ}(Q:0<q)(R:q<1)(N:ℕ):
    Summable (fun m:ℕ↦q^(m*N)*rationalGiant m q⁻¹)∧
    hilbert N q/hilbertInfinite q=∑'m:ℕ,q^(m*N)*rationalGiant m q⁻¹:=by
  simp_rw [each_giant_term Q R]
  exact ⟨summable_term Q.le R N,actual_giant_quotient Q.le R N⟩

#print axioms actual_tail_limit
#print axioms actual_infinite_limit
#print axioms actual_giant_quotient
#print axioms actual_expansion
end AdS5CFT4.Localization.GiantExpansionDictionary
