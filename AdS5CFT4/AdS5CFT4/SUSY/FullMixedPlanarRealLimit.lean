import AdS5CFT4.SUSY.FullMixedStableSpectralLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
/-! No root-continuity black box: from literal characteristic
factorization, separating a point from every root gives a
strict lower bound on its characteristic evaluation. Combined
with the actual physical real-root condition at integer ranks
and the verified evaluation limit, this forces all planar
roots to be real and approached by physical finite-rank roots. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Polynomial Filter
open scoped Classical Topology
lemma product_root_lower (s:Multiset ℂ)(z:ℂ)(d:ℝ)(hd:0≤d)
    (H:∀r∈s,d≤‖z-r‖):
    d^s.card≤‖(s.map (fun r=>z-r)).prod‖ :=by
  induction s using Multiset.induction_on with
  | empty=>simp
  | cons a s IH=>
    rw [Multiset.card_cons,pow_succ,Multiset.map_cons,Multiset.prod_cons,norm_mul]
    rw [mul_comm (d^s.card)]
    exact mul_le_mul (H a (Multiset.mem_cons_self _ _))
      (IH (fun r R=>H r (Multiset.mem_cons_of_mem R))) (pow_nonneg hd _) (norm_nonneg _)

theorem monic_root_lower (p:ℂ[X])(M:p.Monic)(z:ℂ)(d:ℝ)(hd:0≤d)
    (H:∀r∈p.roots,d≤‖z-r‖):d^p.natDegree≤‖p.eval z‖:=by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic M,
    (IsAlgClosed.splits p).natDegree_eq_card_roots]
  exact product_root_lower p.roots z d hd H

theorem physical_eval_bound {K L m:ℕ}(h:LPair K L→LPair K L→ℂ)(HH:spinHerm h)(n:ℕ)(z:ℂ):
    |z.im|^(Module.finrank ℂ (StableQuot K L m))≤
      ‖(stableFamily (m:=m) h (rankSequence m n)).charpoly.eval z‖:=by
  let A:=stableFamily (m:=m) h (rankSequence m n)
  change |z.im|^(Module.finrank ℂ (StableQuot K L m))≤‖A.charpoly.eval z‖
  rw [←LinearMap.charpoly_natDegree A]
  apply monic_root_lower _ (LinearMap.charpoly_monic A) _ _ (abs_nonneg _)
  intro r hr
  have R:A.charpoly.IsRoot r:=(mem_roots (LinearMap.charpoly_monic A).ne_zero).mp hr
  have E:r.im=0:=physical_root_real (N:=m+2+n) (by omega) h HH r R
  have I:=Complex.abs_im_le_norm (z-r)
  simpa [Complex.sub_im,E] using I

theorem planar_root_real {K L m:ℕ}(h:LPair K L→LPair K L→ℂ)(HH:spinHerm h)(z:ℂ)
    (Z:(stablePlanarH (m:=m) h).charpoly.IsRoot z):z.im=0:=by
  have T: Tendsto (fun n:ℕ=>‖(stableFamily (m:=m) h (rankSequence m n)).charpoly.eval z‖)
      atTop (𝓝 0):=by
    have H:=(physical_eval_limit h z (m:=m)).norm
    change (stablePlanarH (m:=m) h).charpoly.eval z=0 at Z
    simpa [Z] using H
  have E:|z.im|^(Module.finrank ℂ (StableQuot K L m))≤0:=
    ge_of_tendsto' T (fun n=>physical_eval_bound h HH n z)
  by_contra H
  exact (not_lt_of_ge E) (pow_pos (abs_pos.mpr H) _)

/-- Each actual planar characteristic root is approached by at
least one actual real finite-rank root at every sufficiently
large physical integer rank. This does not label degenerate
branches or count multiplicities along the sequence. -/
theorem planar_root_approached {K L m:ℕ}(h:LPair K L→LPair K L→ℂ)(HH:spinHerm h)(z:ℂ)
    (Z:(stablePlanarH (m:=m) h).charpoly.IsRoot z)(δ:ℝ)(D:0<δ):
    ∀ᶠ n:ℕ in atTop,∃r:ℂ,(stableFamily (m:=m) h (rankSequence m n)).charpoly.IsRoot r∧
      r.im=0∧‖z-r‖<δ:=by
  have T: Tendsto (fun n:ℕ=>‖(stableFamily (m:=m) h (rankSequence m n)).charpoly.eval z‖)
      atTop (𝓝 0):=by
    have H:=(physical_eval_limit h z (m:=m)).norm
    change (stablePlanarH (m:=m) h).charpoly.eval z=0 at Z
    simpa [Z] using H
  have E:=T.eventually (gt_mem_nhds (pow_pos D (Module.finrank ℂ (StableQuot K L m))))
  filter_upwards [E] with n L
  let A:=stableFamily (m:=m) h (rankSequence m n)
  by_contra I
  have B:∀r∈A.charpoly.roots,δ≤‖z-r‖:=by
    intro r R
    have F:A.charpoly.IsRoot r:=(mem_roots (LinearMap.charpoly_monic A).ne_zero).mp R
    have Im:r.im=0:=physical_root_real (N:=m+2+n) (by omega) h HH r F
    exact not_lt.mp (fun W=>I ⟨r,F,Im,W⟩)
  have Q:=monic_root_lower A.charpoly (LinearMap.charpoly_monic A) z δ D.le B
  rw [LinearMap.charpoly_natDegree] at Q
  exact (not_lt_of_ge Q) L

#print axioms physical_eval_bound
#print axioms planar_root_real
#print axioms planar_root_approached
end AdS5CFT4.SUSY.FullMixed
