import AdS5CFT4.Localization.DGWGapGaussian
/-! The actual product Gaussian background has pairwise distinct
coordinates almost everywhere: every distinct gap is a literal
variance-two Gaussian. Thus collision-sensitive rational formulas
can be evaluated only on the regular full-measure locus. -/
noncomputable section
open Real ProbabilityTheory MeasureTheory Finset
open scoped NNReal
namespace AdS5CFT4.Localization.InverseGap
open DGWGapGaussian

theorem gap_ae{N:ℕ}(i j:Fin N)(H:i≠j):
    ∀ᵐx:cartan N ∂gaussianCartan N,x i≠x j:=by
  let a:Fin N→ℝ:=fun k↦if k=i then 1 else if k=j then -1 else 0
  have A(k:Fin N):a k^2=(if k=i then 1 else 0)+(if k=j then 1 else 0):=by
    by_cases E:k=i
    · subst k;norm_num [a,H]
    · by_cases F:k=j
      · subst k;norm_num [a,E,H]
      · simp [a,E,F]
  have S:(⟨∑k:Fin N,a k^2,by positivity⟩:ℝ≥0)=2:=by
    apply NNReal.eq
    change (∑k:Fin N,a k^2)=(2:ℝ)
    simp_rw [A,sum_add_distrib]
    norm_num
  have B(x:cartan N)(k:Fin N):a k*x k=((if k=i then x i else 0)-(if k=j then x j else 0)):=by
    by_cases E:k=i
    · subst k;simp [a,H]
    · by_cases F:k=j
      · subst k;simp [a,E,H]
      · simp [a,E,F]
  have E(x:cartan N):lin a x=x i-x j:=by
    unfold lin
    simp_rw [B,sum_sub_distrib]
    simp
  have L:(gaussianCartan N).map (fun x:cartan N↦x i-x j)=gaussianReal 0 2:=by
    have J:=lin_map a
    rw [S,funext E] at J
    exact J
  have P:∀ᵐz:ℝ ∂gaussianReal 0 2,z≠0:=by
    apply ae_iff.2
    apply gaussianReal_absolutelyContinuous (0:ℝ) (by norm_num:(2:ℝ≥0)≠0)
    simp
  rw [←L] at P
  have Q:∀ᵐx:cartan N ∂gaussianCartan N,x i-x j≠0:=
    (ae_map_iff (by fun_prop) (measurableSet_singleton (0:ℝ)).compl).1 P
  exact Q.mono (fun x Qx↦sub_ne_zero.mp Qx)

theorem regular_ae(N:ℕ):∀ᵐx:cartan N ∂gaussianCartan N,Function.Injective x:=by
  have A(i j:Fin N):∀ᵐx:cartan N ∂gaussianCartan N,i≠j→x i≠x j:=by
    by_cases H:i=j
    · exact Filter.Eventually.of_forall (fun x E↦(E H).elim)
    · exact (gap_ae i j H).mono (fun x E _↦E)
  have E:=ae_all_iff.2 (fun i:Fin N↦ae_all_iff.2 (A i))
  exact E.mono (fun x H i j E↦by by_contra! N;exact H i j N E)
#print axioms regular_ae
end AdS5CFT4.Localization.InverseGap
