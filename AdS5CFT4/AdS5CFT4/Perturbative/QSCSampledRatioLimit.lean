import AdS5CFT4.Perturbative.QSCChebyshevSampling
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Lemmas

/-! Actual asymptotically dense collocation with
possibly approximate original transport samples.
No globally nonzero denominator or a priori bound on
the fitted proportionality constant is required: one
nonzero limit anchor determines that constant, and
the genuine growing Chebyshev grid recovers every
pointwise numerator equality. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Filter Set
open scoped Topology

variable {X:Type*} [TopologicalSpace X]

theorem convergent_cut_sample (F:X×ℝ→ℂ)(C:Continuous F)
    (x:ℕ→X)(p:X)(L:Tendsto x atTop (𝓝 p))(count:ℕ→ℕ)(N:Tendsto count atTop atTop)
    (s:ℝ)(j:∀n:ℕ,Fin (n+1))(J:Tendsto (fun n=>cutNode n (j n)) atTop (𝓝 s)):
    Tendsto (fun k=>F (x k,cutNode (count k) (j (count k)))) atTop (𝓝 (F (p,s))):=
  C.continuousAt.tendsto.comp (L.prodMk_nhds (J.comp N))

theorem approximate_cut_sample (F:X×ℝ→ℂ)(C:Continuous F)
    (x:ℕ→X)(p:X)(L:Tendsto x atTop (𝓝 p))(count:ℕ→ℕ)(N:Tendsto count atTop atTop)
    (s:ℝ)(j:∀n:ℕ,Fin (n+1))(J:Tendsto (fun n=>cutNode n (j n)) atTop (𝓝 s))
    (v:∀k:ℕ,Fin (count k+1)→ℂ)(ε:ℕ→ℝ)(T:Tendsto ε atTop (𝓝 0))
    (H:∀k i,‖v k i-F (x k,cutNode (count k) i)‖≤ε k):
    Tendsto (fun k=>v k (j (count k))) atTop (𝓝 (F (p,s))):=by
  let A:ℕ→ℂ:=fun k=>v k (j (count k))
  let B:ℕ→ℂ:=fun k=>F (x k,cutNode (count k) (j (count k)))
  have W:Tendsto (fun k=>A k-B k) atTop (𝓝 0):=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _=>norm_nonneg _) (fun k=>H k _) T)
  have B0:Tendsto B atTop (𝓝 (F (p,s))):=convergent_cut_sample F C x p L count N s j J
  have U:=W.add B0
  rw [zero_add] at U
  exact U.congr (fun k=>sub_add_cancel (A k) (B k))

theorem actual_sampled_ratio_limit(F B:X×ℝ→ℂ)(FC:Continuous F)(BC:Continuous B)
    (x:ℕ→X)(p:X)(L:Tendsto x atTop (𝓝 p))(count:ℕ→ℕ)(N:Tendsto count atTop atTop)
    (B0:∃s∈Icc (-1:ℝ) 1,B (p,s)≠0)
    (v w err:∀k:ℕ,Fin (count k+1)→ℂ)(α:ℕ→ℂ)
    (ε:ℕ→ℝ)(T:Tendsto ε atTop (𝓝 0))
    (FV:∀k i,‖v k i-F (x k,cutNode (count k) i)‖≤ε k)
    (BW:∀k i,‖w k i-B (x k,cutNode (count k) i)‖≤ε k)
    (RE:∀k i,‖err k i‖≤ε k)
    (Fit:∀k i,v k i=α k*w k i*(1+err k i)):
    ∃a:ℂ,Tendsto α atTop (𝓝 a) ∧ ∀s∈Icc (-1:ℝ) 1,F (p,s)=a*B (p,s):=by
  have sample(s:ℝ)(S:s∈Icc (-1:ℝ) 1):
      ∃j:∀n:ℕ,Fin (n+1),
        Tendsto (fun k=>v k (j (count k))) atTop (𝓝 (F (p,s))) ∧
        Tendsto (fun k=>w k (j (count k))) atTop (𝓝 (B (p,s))) ∧
        Tendsto (fun k=>err k (j (count k))) atTop (𝓝 0):=by
    obtain ⟨j,J⟩:=cutNode_sequence s S
    exact ⟨j,approximate_cut_sample F FC x p L count N s j J v ε T FV,
      approximate_cut_sample B BC x p L count N s j J w ε T BW,
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _=>norm_nonneg _) (fun k=>RE k _) T)⟩
  obtain ⟨s,S,Bs⟩:=B0
  obtain ⟨j,F0,W0,R0⟩:=sample s S
  let den:ℕ→ℂ:=fun k=>w k (j (count k))*(1+err k (j (count k)))
  have D:Tendsto den atTop (𝓝 (B (p,s))):=by
    have A:=W0.mul ((tendsto_const_nhds (x:=(1:ℂ))).add R0)
    rw [add_zero,mul_one] at A
    exact A
  let a:=F (p,s)/B (p,s)
  have A:Tendsto α atTop (𝓝 a):=by
    have V:=F0.div D Bs
    apply V.congr'
    filter_upwards [D.eventually_ne Bs] with k K
    change v k (j (count k))/den k=α k
    rw [Fit,mul_assoc]
    change α k*den k/den k=α k
    exact mul_div_cancel_right₀ _ K
  refine ⟨a,A,?_⟩
  intro t Ts
  obtain ⟨i,F1,W1,R1⟩:=sample t Ts
  have V: Tendsto (fun k=>α k*w k (i (count k))*(1+err k (i (count k)))) atTop (𝓝 (a*B (p,t))) :=by
    have K:=(A.mul W1).mul ((tendsto_const_nhds (x:=(1:ℂ))).add R1)
    rw [add_zero,mul_one] at K
    exact K
  exact tendsto_nhds_unique F1 (V.congr (fun k=>(Fit k _).symm))

#print axioms approximate_cut_sample
#print axioms actual_sampled_ratio_limit
end AdS5CFT4.Perturbative.QSC.MixedQ
