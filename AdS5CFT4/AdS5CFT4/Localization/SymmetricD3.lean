import AdS5CFT4.Localization.SymmetricTracefree
import AdS5CFT4.Localization.WilsonD3Dictionary
/-! # A genuinely symmetric SU(N) Wilson loop reaches the D3 rate
At k_N/N→0, the representation entropy per colour vanishes, and the
pointwise positive-character comparison sandwiches the actual normalized
rank-k symmetric trace. Keeping κ>0 here requires growing coupling; this
is not a proof of symmetric/multiply-wound equality at fixed coupling
and nonzero k/N, nor of a nonperturbative string correction. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SymmetricCharacter
open CanonicalObservable HighWinding WilsonD3

theorem symmetric_window {κ : ℝ} (hκ : 0<κ) (k : ℕ → ℕ) (b : ℕ → ℝ)
    (charge : Tendsto (fun N ↦ kappa N (k N) (b N)) atTop (𝓝 κ))
    (fill0 : Tendsto (fun N ↦ filling N (k N)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ log (wilsonSym N (k N) (b N/(2*sqrt N)))/N) atTop (𝓝 (density κ)) := by
  have H := wound_matrix hκ k b charge
  have J : Tendsto (fun N : ℕ ↦ log (N:ℝ)/N) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop (1:ℝ) 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have A := J.add H
  simp only [zero_add] at A
  have L := A.sub (entropy_vanishes k fill0)
  simp only [sub_zero] at L
  have sandwich : ∀ᶠ N : ℕ in atTop,
      ((log (N:ℝ)/N+log (wilsonSU N (source N (k N) (b N)))/N)-log (dim N (k N):ℝ)/N
        ≤log (wilsonSym N (k N) (b N/(2*sqrt N)))/N) ∧
      log (wilsonSym N (k N) (b N/(2*sqrt N)))/N≤log (N:ℝ)/N+log (wilsonSU N (source N (k N) (b N)))/N := by
    filter_upwards [eventually_ge_atTop 1,charge.eventually (lt_mem_nhds hκ)] with N hn hc
    have kp : 0<k N := by
      by_contra! bad
      have e : k N=0 := by omega
      change 0<kappa N (k N) (b N) at hc;simp [e,kappa] at hc
    let t := b N/(2*sqrt N)
    let w := wilsonSU N (source N (k N) (b N))
    let g := wilsonSym N (k N) t
    have n : (0:ℝ)<N := by exact_mod_cast hn
    have d : (0:ℝ)<dim N (k N) := by exact_mod_cast dim_pos hn _
    have W : 0<w := by
      unfold w;rw [wilsonSU_factor _ hn,wilson_associated]
      exact mul_pos (exp_pos _) (div_pos (mul_pos (exp_pos _) (assoc_pos hn (sq_nonneg _))) n)
    have p : (N:ℝ)*w/(dim N (k N):ℝ)≤g ∧ g≤(N:ℝ)*w := by
      have B := physical_sandwich hn kp t
      rwa [show (k N:ℝ)*t=source N (k N) (b N) by unfold t source;ring] at B
    have G : 0<g := (div_pos (mul_pos n W) d).trans_le p.1
    have l := log_le_log (div_pos (mul_pos n W) d) p.1
    have a := log_le_log G p.2
    rw [log_div (mul_pos n W).ne' d.ne',log_mul n.ne' W.ne'] at l
    rw [log_mul n.ne' W.ne'] at a
    change _-_/N≤log g/N ∧ log g/N≤_/N+log w/N
    constructor
    · simpa only [sub_div,add_div] using div_le_div_of_nonneg_right l n.le
    · simpa only [add_div] using div_le_div_of_nonneg_right a n.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' L A (sandwich.mono fun _ h ↦ h.1) (sandwich.mono fun _ h ↦ h.2)

theorem strong_symmetric {κ : ℝ} (hκ : 0<κ) (k : ℕ → ℕ) (b : ℕ → ℝ)
    (high : Tendsto b atTop atTop) (charge : Tendsto (fun N ↦ kappa N (k N) (b N)) atTop (𝓝 κ)) :
    Tendsto (fun N : ℕ ↦ log (wilsonSym N (k N) (b N/(2*sqrt N)))/N) atTop (𝓝 (density κ)) := by
  apply symmetric_window hκ k b charge
  have F := (charge.const_mul 4).mul (tendsto_inv_atTop_zero.comp high)
  simp only [mul_zero] at F
  apply F.congr'
  filter_upwards [high.eventually_gt_atTop (0:ℝ)] with N h
  simp only [Function.comp_apply];unfold kappa filling;by_cases z : N=0
  · simp [z]
  · field_simp [h.ne',z]

#print axioms strong_symmetric
end AdS5CFT4.Localization.SymmetricCharacter
