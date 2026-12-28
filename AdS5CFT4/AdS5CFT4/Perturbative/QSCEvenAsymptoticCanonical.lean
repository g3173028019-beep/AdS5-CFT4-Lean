import AdS5CFT4.Perturbative.QSCEvenAsymptoticLimit

/-! A finite amplified limit of a genuine even analytic jet, at any
real exponent, is independent of the unbounded nonzero sequence.
At a positive exponent not an even nonnegative integer it vanishes;
at an even resonance it is the corresponding actual divided jet. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Transfer
open Complex Real Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem zero_amplified_limit(z:ℕ→ℂ)(W:Tendsto (fun n=>(z n)⁻¹) atTop (𝓝 0))
    (f:ℂ→ℂ)(F:ContinuousAt f 0):
    Tendsto (amplified z 0 f) atTop (𝓝 (f 0)):=by
  apply (F.tendsto.comp W).congr
  intro n
  simp [amplified]

theorem even_limit_common_bounded(z w:ℕ→ℂ)
    (Z:∀n,z n≠0)(W:∀n,w n≠0)
    (ZT:Tendsto (fun n=>(z n)⁻¹) atTop (𝓝 0))
    (WT:Tendsto (fun n=>(w n)⁻¹) atTop (𝓝 0))
    (k:ℕ)(e:ℝ)(E:e≤2*(k:ℝ))(f:ℂ→ℂ)(F:AnalyticAt ℂ f 0)(P:Function.Even f)
    (a b:ℂ)(A:Tendsto (amplified z e f) atTop (𝓝 a))
    (B:Tendsto (amplified w e f) atTop (𝓝 b)):a=b:=by
  induction k generalizing e f with
  | zero =>
    have H:e≤0:=by simpa using E
    rcases H.lt_or_eq with H|H
    · exact (tendsto_nhds_unique A (negative_amplified_zero z ZT e H f F.continuousAt)).trans
        (tendsto_nhds_unique (negative_amplified_zero w WT e H f F.continuousAt) B)
    · subst e
      exact (tendsto_nhds_unique A (zero_amplified_limit z ZT f F.continuousAt)).trans
        (tendsto_nhds_unique (zero_amplified_limit w WT f F.continuousAt) B)
  | succ k ih =>
    by_cases E0:0<e
    · obtain ⟨h,H,K,J⟩:=analytic_even_divide_two f F P
        (positive_amplified_constant_zero z ZT Z e E0 f F.continuousAt a A)
      rw [strip_even_amplified z Z e f h J] at A
      rw [strip_even_amplified w W e f h J] at B
      exact ih (e-2) (by push_cast at E;linarith) h H K A B
    · rcases (le_of_not_gt E0).lt_or_eq with E1|E1
      · exact (tendsto_nhds_unique A (negative_amplified_zero z ZT e E1 f F.continuousAt)).trans
          (tendsto_nhds_unique (negative_amplified_zero w WT e E1 f F.continuousAt) B)
      · subst e
        exact (tendsto_nhds_unique A (zero_amplified_limit z ZT f F.continuousAt)).trans
          (tendsto_nhds_unique (zero_amplified_limit w WT f F.continuousAt) B)

theorem even_limit_common(z w:ℕ→ℂ)
    (Z:∀n,z n≠0)(W:∀n,w n≠0)
    (ZT:Tendsto (fun n=>(z n)⁻¹) atTop (𝓝 0))
    (WT:Tendsto (fun n=>(w n)⁻¹) atTop (𝓝 0))
    (e:ℝ)(f:ℂ→ℂ)(F:AnalyticAt ℂ f 0)(P:Function.Even f)
    (a b:ℂ)(A:Tendsto (amplified z e f) atTop (𝓝 a))
    (B:Tendsto (amplified w e f) atTop (𝓝 b)):a=b:=by
  obtain ⟨k,K⟩:=exists_nat_ge e
  exact even_limit_common_bounded z w Z W ZT WT k e (by linarith [show 0≤(k:ℝ) by positivity])
    f F P a b A B

theorem even_limit_nonresonant_bounded(z:ℕ→ℂ)(Z:∀n,z n≠0)
    (ZT:Tendsto (fun n=>(z n)⁻¹) atTop (𝓝 0))(k:ℕ)(e:ℝ)(E:e≤2*(k:ℝ))
    (N:∀j:ℕ,e≠2*(j:ℝ))(f:ℂ→ℂ)(F:AnalyticAt ℂ f 0)(P:Function.Even f)
    (a:ℂ)(A:Tendsto (amplified z e f) atTop (𝓝 a)):a=0:=by
  induction k generalizing e f with
  | zero =>
    have H:e≤0:=by simpa using E
    have N0:e≠0:=by simpa using N 0
    exact tendsto_nhds_unique A (negative_amplified_zero z ZT e (lt_of_le_of_ne H N0) f F.continuousAt)
  | succ k ih =>
    by_cases E0:0<e
    · obtain ⟨h,H,K,J⟩:=analytic_even_divide_two f F P
        (positive_amplified_constant_zero z ZT Z e E0 f F.continuousAt a A)
      rw [strip_even_amplified z Z e f h J] at A
      apply ih (e-2) (by push_cast at E;linarith)
      · intro j J'
        exact N (j+1) (by push_cast;linarith)
      · exact H
      · exact K
      · exact A
    · have N0:e≠0:=by simpa using N 0
      exact tendsto_nhds_unique A
        (negative_amplified_zero z ZT e (lt_of_le_of_ne (le_of_not_gt E0) N0) f F.continuousAt)

theorem even_limit_nonresonant(z:ℕ→ℂ)(Z:∀n,z n≠0)
    (ZT:Tendsto (fun n=>(z n)⁻¹) atTop (𝓝 0))(e:ℝ)(N:∀j:ℕ,e≠2*(j:ℝ))
    (f:ℂ→ℂ)(F:AnalyticAt ℂ f 0)(P:Function.Even f)(a:ℂ)
    (A:Tendsto (amplified z e f) atTop (𝓝 a)):a=0:=by
  obtain ⟨k,K⟩:=exists_nat_ge e
  exact even_limit_nonresonant_bounded z Z ZT k e (by linarith [show 0≤(k:ℝ) by positivity]) N f F P a A

theorem even_limit_exact_resonance(z:ℕ→ℂ)(Z:∀n,z n≠0)
    (ZT:Tendsto (fun n=>(z n)⁻¹) atTop (𝓝 0))(k:ℕ)(f:ℂ→ℂ)
    (F:AnalyticAt ℂ f 0)(P:Function.Even f)(a:ℂ)
    (A:Tendsto (amplified z (2*(k:ℝ)) f) atTop (𝓝 a)):
    ∃h:ℂ→ℂ,AnalyticAt ℂ h 0∧Function.Even h∧(∀w,f w=w^(2*k)*h w)∧a=h 0:=by
  induction k generalizing f with
  | zero =>
    refine ⟨f,F,P,by simp,?_⟩
    simp only [Nat.cast_zero,mul_zero] at A
    exact tendsto_nhds_unique A (zero_amplified_limit z ZT f F.continuousAt)
  | succ k ih =>
    obtain ⟨h,H,K,J⟩:=analytic_even_divide_two f F P
      (positive_amplified_constant_zero z ZT Z _ (by positivity) f F.continuousAt a A)
    rw [strip_even_amplified z Z _ f h J,
      show 2*((k+1:ℕ):ℝ)-2=2*(k:ℝ) by push_cast;ring] at A
    obtain ⟨v,V,B,L,C⟩:=ih h H K A
    refine ⟨v,V,B,fun w=>?_,C⟩
    rw [J,L,←mul_assoc,←pow_add]
    rw [show 2+2*k=2*(k+1) by omega]

#print axioms even_limit_common
#print axioms even_limit_nonresonant
#print axioms even_limit_exact_resonance
end AdS5CFT4.Perturbative.QSC.Transfer
