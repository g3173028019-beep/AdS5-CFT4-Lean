import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Preorder.Finite

/-! A genuine inverse of visible discrete radial energies.
Use the absolutely summable reference weights; the evolution
parameter is the positive radial time. Degenerate dimensions
and descendants are summed into one weight at each energy,
not separated by an unjustified spin/primary label. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialSpectralInverse
open Real Filter Set
open scoped Topology Classical

def laplace (f:ℝ→ℝ)(t:ℝ):ℝ:=∑'e,f e*exp (-t*e)

lemma actual_shift_laplace(f:ℝ→ℝ)(a t:ℝ):
    exp (t*a)*laplace f t=∑'e,f e*exp (-t*(e-a)):=by
  unfold laplace
  rw [←tsum_mul_left]
  apply tsum_congr
  intro e
  rw [←mul_assoc,mul_comm (exp (t*a)) (f e),mul_assoc,←exp_add]
  congr 2
  ring

theorem actual_lowest_limit(f:ℝ→ℝ)(a:ℝ)
    (S:Summable (fun e=>‖f e‖))(L:∀e<a,f e=0):
    Tendsto (fun t=>exp (t*a)*laplace f t) atTop (𝓝 (f a)):=by
  have point(e:ℝ):Tendsto (fun t:ℝ=>f e*exp (-t*(e-a))) atTop
      (𝓝 (if e=a then f a else 0)):=by
    rcases lt_trichotomy e a with H|H|H
    · simp [L e H,H.ne]
    · subst e
      simp
    · have T:Tendsto (fun t:ℝ=>exp (-t*(e-a))) atTop (𝓝 0):=by
        apply tendsto_exp_atBot.comp
        simpa only [id_eq,neg_mul,mul_neg,mul_comm] using (tendsto_id.const_mul_atTop_of_neg
          (show -(e-a)<0 by linarith))
      simpa [H.ne.symm] using T.const_mul (f e)
  have bound:∀ᶠ t in atTop,∀e:ℝ,‖f e*exp (-t*(e-a))‖≤‖f e‖:=by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht e
    by_cases H:e<a
    · simp [L e H]
    · rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr (le_of_not_gt H))))
  have D:=tendsto_tsum_of_dominated_convergence S point bound
  have E:(∑'e:ℝ,if e=a then f a else 0)=f a:=by
    rw [tsum_eq_single a (fun e he=>by simp [he])]
    simp
  rw [E] at D
  exact D.congr' (Eventually.of_forall (fun t=>(actual_shift_laplace f a t).symm))

/-- Actual lowest visible nonzero energy exists under the
explicit local finiteness hypothesis, even if infinitely
many higher levels are present. -/
theorem least_support(f:ℝ→ℝ)(finite:∀b:ℝ,{e:ℝ|e≤b ∧ f e≠0}.Finite)
    (N:∃e,f e≠0):∃a:ℝ,f a≠0 ∧ ∀e<a,f e=0:=by
  obtain ⟨b,hb⟩:=N
  obtain ⟨a,ha⟩:=(finite b).exists_minimal ⟨b,le_rfl,hb⟩
  refine ⟨a,ha.1.2,?_⟩
  intro e he
  by_contra E
  have P:e≤b:=he.le.trans ha.1.1
  have Q:=ha.2 (show e≤b ∧ f e≠0 from ⟨P,E⟩) he.le
  exact (not_le_of_gt he) Q

theorem laplace_difference(f g:ℝ→ℝ)
    (F:Summable fun e=>‖f e‖)(G:Summable fun e=>‖g e‖)
    (LF:∀e<0,f e=0)(LG:∀e<0,g e=0){t:ℝ}(ht:0≤t):
    laplace (fun e=>f e-g e) t=laplace f t-laplace g t:=by
  have A(h:ℝ→ℝ)(S:Summable fun e=>‖h e‖)(L:∀e<0,h e=0):
      Summable (fun e=>h e*exp (-t*e)):=by
    have M(e:ℝ):‖h e*exp (-t*e)‖≤‖h e‖:=by
      rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
      by_cases E:e<0
      · simp [L e E]
      · exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_not_gt E)))
    exact S.of_norm_bounded M
  unfold laplace
  simp_rw [sub_mul]
  exact (A f F LF).tsum_sub (A g G LG)

/-- Full injectivity of the measured discrete Laplace sum,
with no need to postulate a finite upper spectral cutoff. -/
theorem actual_laplace_injective(f g:ℝ→ℝ)
    (F:Summable fun e=>‖f e‖)(G:Summable fun e=>‖g e‖)
    (LF:∀e<0,f e=0)(LG:∀e<0,g e=0)
    (finiteF:∀b:ℝ,{e:ℝ|e≤b ∧ f e≠0}.Finite)
    (finiteG:∀b:ℝ,{e:ℝ|e≤b ∧ g e≠0}.Finite)
    (W:∀ᶠ t in atTop,laplace f t=laplace g t):f=g:=by
  by_contra N
  have NZ:∃e,f e-g e≠0:=by
    by_contra! H
    exact N (funext fun e=>sub_eq_zero.mp (H e))
  have finite:∀b:ℝ,{e:ℝ|e≤b ∧ f e-g e≠0}.Finite:=by
    intro b
    apply ((finiteF b).union (finiteG b)).subset
    intro e he
    rcases he with ⟨h,he⟩
    by_cases H:f e=0
    · exact Or.inr ⟨h,fun G=>he (by rw [H,G,sub_zero])⟩
    · exact Or.inl ⟨h,H⟩
  obtain ⟨a,A,L⟩:=least_support (fun e=>f e-g e) finite NZ
  have S:Summable (fun e=>‖f e-g e‖):=
    (F.add G).of_nonneg_of_le (fun e=>norm_nonneg _) (fun e=>norm_sub_le _ _)
  have T:=actual_lowest_limit (fun e=>f e-g e) a S L
  have Z:(fun t=>exp (t*a)*laplace (fun e=>f e-g e) t)=ᶠ[atTop] (fun _=>0):=by
    filter_upwards [W,eventually_ge_atTop (0:ℝ)] with t h ht
    rw [laplace_difference f g F G LF LG ht,h,sub_self,mul_zero]
  exact A (tendsto_nhds_unique T (tendsto_const_nhds.congr' Z.symm))

#print axioms actual_lowest_limit
#print axioms least_support
#print axioms actual_laplace_injective
end AdS5CFT4.SUSY.RadialSpectralInverse
