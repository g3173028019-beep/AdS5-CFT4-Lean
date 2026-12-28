import AdS5CFT4.Localization.SchurGasSlaterMixture
import AdS5CFT4.Localization.SchurGasInfinite
/-! Common bounded holonomy insertion lemma for the true Schur
Fermi gas. A separately measured Slater diagonal insertion with
bounded occupation readout implies the full Fourier-gas identity
by actual finite mixture and dominated limit. This avoids copying
the fundamental insertion's calculation for each representation. -/
noncomputable section
open Complex MeasureTheory Filter Finset
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.SchurGas
variable {n:ℕ}(h:(Fin n→ℝ)→ℂ)(obs:(Fin n→ℤ)→ℝ)

def observedOccupation(r:ℝ)(a:Fin n→ℤ):ℝ:=occupation r a*obs a

theorem observed_mixture(r:ℝ)(s:Finset ℤ)(x:Fin n→ℝ):
    (n.factorial:ℂ)*(h x*finiteDensity n r s x)=
      ∑a:Fin n→s,occWeight (fun p:s=>(lambda r (p:ℤ):ℂ)) a*
      (h x*(slater (fun i=>(a i:ℤ)) x*conj (slater (fun i=>(a i:ℤ)) x))) :=by
  calc
    _= h x*((n.factorial:ℂ)*finiteDensity n r s x):=by ring
    _=_:=by
      unfold finiteDensity
      rw [actual_mixture,mul_sum]
      apply sum_congr rfl;intro a _
      simp only [Function.comp_def]
      ring

theorem observed_finite(r:ℝ)(s:Finset ℤ)
    (hi:∀a:Fin n→ℤ,Integrable (fun x=>h x*(slater a x*conj (slater a x))) (angles n))
    (hr:∀a:Fin n→ℤ,Function.Injective a→
      (∫x,h x*(slater a x*conj (slater a x)) ∂angles n)=(n.factorial:ℂ)*(obs a:ℂ)):
    (∫x,h x*finiteDensity n r s x ∂angles n)=
      ((∑a∈allowed n s,observedOccupation obs r a:ℝ):ℂ):=by
  classical
  have T (a:Fin n→s):Integrable
      (fun x=>occWeight (fun p:s=>(lambda r (p:ℤ):ℂ)) a*
        (h x*(slater (fun i=>(a i:ℤ)) x*conj (slater (fun i=>(a i:ℤ)) x)))) (angles n):=
    (hi _).const_mul _
  have H:=congrArg (fun f:(Fin n→ℝ)→ℂ=>∫x,f x ∂angles n)
    (funext (observed_mixture h r s))
  change (∫x,(n.factorial:ℂ)*(h x*finiteDensity n r s x) ∂angles n)=
      ∫x,∑a:Fin n→s,occWeight (fun p:s=>(lambda r (p:ℤ):ℂ)) a*
        (h x*(slater (fun i=>(a i:ℤ)) x*conj (slater (fun i=>(a i:ℤ)) x))) ∂angles n at H
  rw [integral_const_mul,integral_finsetSum _ (fun a _=>T a)] at H
  have F:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  apply mul_left_cancel₀ F
  rw [H,Complex.ofReal_sum,mul_sum]
  apply sum_bij (fun (a:Fin n→s) _ i=>(a i:ℤ))
  · intro a _
    exact Fintype.mem_piFinset.mpr (fun i=>(a i).property)
  · intro a _ b _ E
    funext i;apply Subtype.ext;exact congrFun E i
  · intro a A
    have J:=Fintype.mem_piFinset.mp A
    exact ⟨fun i=>⟨a i,J i⟩,mem_univ _,rfl⟩
  · intro a _
    rw [integral_const_mul]
    by_cases A:Function.Injective (fun i:Fin n=>(a i:ℤ))
    · rw [hr _ A]
      simp only [observedOccupation,occupation,if_pos A,occWeight,productWeight,
        Complex.ofReal_prod,Complex.ofReal_mul]
      ring
    · simp only [slater_absent _ A,map_zero,mul_zero,integral_zero,
        observedOccupation,occupation,if_neg A,zero_mul,Complex.ofReal_zero]

theorem observed_summable(r:ℝ)(R:0<r)(R1:r<1)(C:ℝ)
    (B:∀a,0≤obs a∧obs a≤C):Summable (observedOccupation obs r):=
  Summable.of_nonneg_of_le
    (fun a=>mul_nonneg (occupation_nonneg R a) (B a).1)
    (fun a=>mul_le_mul_of_nonneg_left (B a).2 (occupation_nonneg R a))
    ((occupation_summable n R R1).mul_right C)

theorem measured_observation(r:ℝ)(R:0<r)(R1:r<1)(C B:ℝ)
    (HB:∀x,‖h x‖≤B)(hc:Continuous h)
    (bound:∀a,0≤obs a∧obs a≤C)
    (hi:∀a:Fin n→ℤ,Integrable (fun x=>h x*(slater a x*conj (slater a x))) (angles n))
    (hr:∀a:Fin n→ℤ,Function.Injective a→
      (∫x,h x*(slater a x*conj (slater a x)) ∂angles n)=(n.factorial:ℂ)*(obs a:ℂ)):
    (∫x,h x*density n r x ∂angles n)=(∑'a:Fin n→ℤ,observedOccupation obs r a:ℝ):=by
  letI:IsFiniteMeasure (angles n):=by unfold angles;infer_instance
  have H:Tendsto (fun s:Finset ℤ=>∫x,h x*finiteDensity n r s x ∂angles n) atTop
      (𝓝 (∫x,h x*density n r x ∂angles n)):=by
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall (fun s=>hc.aestronglyMeasurable.mul (finite_integrable n r s).aestronglyMeasurable)
    · refine ⟨B*(n.factorial*(total r)^n),Eventually.of_forall (fun s=>Eventually.of_forall (fun x=>?_))⟩
      rw [norm_mul]
      exact mul_le_mul (HB x) (finite_bound n R R1 s x) (norm_nonneg _) ((norm_nonneg (h x)).trans (HB x))
    · exact Eventually.of_forall (fun x=>(density_limit n R R1 x).const_mul _)
  simp_rw [observed_finite h obs r _ hi hr] at H
  have J:=Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((observed_summable obs r R R1 C bound).hasSum.comp (allowed_tendsto n))
  exact tendsto_nhds_unique H J

#print axioms observed_finite
#print axioms measured_observation
end AdS5CFT4.Localization.SchurGas
