import AdS5CFT4.Perturbative.GKPFermionTraceLower

/-! The measured nonnegative flux expansion also gives strict
all-frequency monotonicity, with an explicit physical slope floor. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Set MeasureTheory Filter
open scoped Topology Interval
open AdS5CFT4.Perturbative.StringLax.Ordered
set_option backward.isDefEq.respectTransparency false

theorem weighted_term_mono(p:Modulus)(s h k:ℝ)(H:0≤h)(K:h≤k)(v:Pair)
    (V:0≤v.1 ∧ 0≤v.2)(n:ℕ){x:ℝ}(X:0≤x):
    (term (weightedGen p s h) v n x).1≤(term (weightedGen p s k) v n x).1 ∧
    (term (weightedGen p s h) v n x).2≤(term (weightedGen p s k) v n x).2:=by
  induction n generalizing x with
  | zero=>exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    rw [(weighted_term_coords p s h v n x).1,(weighted_term_coords p s k v n x).1,
      (weighted_term_coords p s h v n x).2,(weighted_term_coords p s k v n x).2]
    have A:=fluxA_cont p s
    have B:=fluxB_cont p s h
    have C:=fluxB_cont p s k
    have Th:=continuous_term (weightedGen_cont p s h) v n
    have Tk:=continuous_term (weightedGen_cont p s k) v n
    constructor
    · apply intervalIntegral.integral_mono_on X ((A.mul Th.snd).intervalIntegrable _ _)
        ((A.mul Tk.snd).intervalIntegrable _ _)
      intro y Y
      exact mul_le_mul_of_nonneg_left (ih Y.1).2 (fluxA_pos p s y).le
    · apply intervalIntegral.integral_mono_on X ((B.mul Th.fst).intervalIntegrable _ _)
        ((C.mul Tk.fst).intervalIntegrable _ _)
      intro y Y
      have F:fluxB p s h y≤fluxB p s k y:=mul_le_mul_of_nonneg_right K (sq_nonneg _)
      exact mul_le_mul F (ih Y.1).1
        (weighted_term_nonneg p s h H v V n Y.1).1 (fluxB_nonneg p s k y (H.trans K))

theorem diag_diff_lower(p:Modulus)(s h k:ℝ)(H:0≤h)(K:h≤k)(v:Pair)
    (V:0≤v.1 ∧ 0≤v.2)(q:Pair→L[ℝ]ℝ)(Q:∀z:Pair,0≤z.1→0≤z.2→0≤q z)
    {x:ℝ}(X:0≤x):
    q (term (weightedGen p s k) v 2 x)-q (term (weightedGen p s h) v 2 x)≤
      q (T (weightedGen p s k) v x)-q (T (weightedGen p s h) v x):=by
  have Hs:=q.hasSum (weighted_summable p s h v X).hasSum
  have Ks:=q.hasSum (weighted_summable p s k v X).hasSum
  have D:=Ks.sub Hs
  have N(n:ℕ):0≤q (term (weightedGen p s k) v n x)-q (term (weightedGen p s h) v n x):=by
    rw [←map_sub]
    apply Q
    · exact sub_nonneg.mpr ((weighted_term_mono p s h k H K v V n X).1)
    · exact sub_nonneg.mpr ((weighted_term_mono p s h k H K v V n X).2)
  have Z:=D.summable.sum_le_tsum ({2}:Finset ℕ) (fun n _=>N n)
  rw [Finset.sum_singleton,D.tsum_eq] at Z
  exact Z

theorem actual_discriminant_increase(p:Modulus){s:ℝ}(S:s^2=1){h k:ℝ}(H:0≤h)(K:h≤k):
    (k-h)*(primitive p s (2*π)*(∫x in 0..2*π,zeroWave p s x^2))≤
      traceRead p s k-traceRead p s h:=by
  have A:=diag_diff_lower p s h k H K (1,0) (by norm_num) fstL
    (fun z h _=>h) (x:=2*π) (by positivity [pi_pos])
  have B:=diag_diff_lower p s h k H K (0,1) (by norm_num) sndL
    (fun z _ h=>h) (x:=2*π) (by positivity [pi_pos])
  have C:=second_term_trace p s k (2*π)
  have D:=second_term_trace p s h (2*π)
  rw [primA_actual,primB_actual] at C D
  simp only [trace_actual,actual_weighted_transfer p S]
  change (term (weightedGen p s k) (1,0) 2 (2*π)).1-(term (weightedGen p s h) (1,0) 2 (2*π)).1≤
    (T (weightedGen p s k) (1,0) (2*π)).1-(T (weightedGen p s h) (1,0) (2*π)).1 at A
  change (term (weightedGen p s k) (0,1) 2 (2*π)).2-(term (weightedGen p s h) (0,1) 2 (2*π)).2≤
    (T (weightedGen p s k) (0,1) (2*π)).2-(T (weightedGen p s h) (0,1) (2*π)).2 at B
  calc
    _ = (term (weightedGen p s k) (1,0) 2 (2*π)).1+
        (term (weightedGen p s k) (0,1) 2 (2*π)).2-
        ((term (weightedGen p s h) (1,0) 2 (2*π)).1+
        (term (weightedGen p s h) (0,1) 2 (2*π)).2):=by rw [C,D];ring
    _≤_:=by linarith [A,B]

theorem actual_discriminant_strictMono(p:Modulus){s:ℝ}(S:s^2=1):
    StrictMonoOn (traceRead p s) (Ici 0):=by
  intro h H k K hk
  have E:=actual_discriminant_increase p S H hk.le
  have P:=mul_pos (sub_pos.mpr hk) (trace_jet_positive p s)
  linarith

#print axioms weighted_term_mono
#print axioms actual_discriminant_increase
#print axioms actual_discriminant_strictMono
end AdS5CFT4.Perturbative.GKP.Lame
