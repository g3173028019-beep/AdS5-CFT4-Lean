import AdS5CFT4.Localization.SchurGasOccupation
/-! # Actual infinite-mode canonical integral
The entire finite-rank determinant converges by pointwise Fourier
summation and a uniform determinant bound on the genuine probability
measure of the N angles. Absolute summability of injective
occupations was proved independently. Equating the two limits gives
the original canonical integral of the infinite Fourier gas.
-/
noncomputable section
open Complex MeasureTheory Filter Finset Matrix
open scoped Topology
namespace AdS5CFT4.Localization.SchurGas
def finiteDensity(n:ℕ)(r:ℝ)(s:Finset ℤ)(x:Fin n→ℝ):ℂ:=
  cutDensity (fun p:s↦(p:ℤ)) (fun p:s↦(lambda r (p:ℤ):ℂ)) x
def density(n:ℕ)(r:ℝ)(x:Fin n→ℝ):ℂ:=
  (Matrix.of (fun i j↦rho r (x i) (x j))).det
def canonical(n:ℕ)(r:ℝ):ℂ:=(∫x,density n r x ∂angles n)/(n.factorial:ℂ)
def spectralCanonical(n:ℕ)(r:ℝ):ℝ:=(∑'a:Fin n→ℤ,occupation r a)/n.factorial
theorem cut_entry(r:ℝ)(s:Finset ℤ)(x y:ℝ):
    cutKernel (fun p:s↦(p:ℤ)) (fun p:s↦(lambda r (p:ℤ):ℂ)) x y=
      ∑p∈s,fourierTerm r p x y:=by
  exact Finset.sum_coe_sort s (fun p↦fourierTerm r p x y)
theorem eps_norm{n:ℕ}(s:Equiv.Perm (Fin n)):‖eps s‖=1:=by
  have E:eps s*eps s=1:=by unfold eps;exact_mod_cast Int.isUnit_mul_self s.sign.isUnit
  have H:=congrArg norm E
  rw [norm_mul,norm_one] at H
  nlinarith [norm_nonneg (eps s)]
theorem det_bound{n:ℕ}(B:ℝ)(B0:0≤B)(M:Matrix (Fin n) (Fin n) ℂ)
    (H:∀i j,‖M i j‖≤B):‖M.det‖≤n.factorial*B^n:=by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤∑s:Equiv.Perm (Fin n),B^n:=by
       apply sum_le_sum;intro s _
       change ‖eps s*∏i,M (s i) i‖≤B^n
       rw [norm_mul,eps_norm,one_mul,norm_prod]
       calc _≤∏i:Fin n,B:=prod_le_prod₀ (fun i _↦norm_nonneg _) (fun i _↦H _ _)
            _=_:=by simp
    _=_:=by simp [Fintype.card_perm,nsmul_eq_mul]
theorem finite_bound(n:ℕ){r:ℝ}(R:0<r)(R1:r<1)(s:Finset ℤ)(x:Fin n→ℝ):
    ‖finiteDensity n r s x‖≤n.factorial*(total r)^n:=by
  unfold finiteDensity cutDensity
  apply det_bound _ (total_nonneg R) _
  intro i j
  rw [Matrix.of_apply,cut_entry]
  exact cut_bound R R1 s _ _
theorem full_bound(n:ℕ){r:ℝ}(R:0<r)(R1:r<1)(x:Fin n→ℝ):
    ‖density n r x‖≤n.factorial*(total r)^n:=by
  unfold density
  apply det_bound _ (total_nonneg R) _
  exact fun i j↦rho_bound R R1 _ _
theorem finite_integrable(n:ℕ)(r:ℝ)(s:Finset ℤ):
    Integrable (finiteDensity n r s) (angles n):=
  cut_i _ _ n
theorem density_limit(n:ℕ){r:ℝ}(R:0<r)(R1:r<1)(x:Fin n→ℝ):
    Tendsto (fun s:Finset ℤ↦finiteDensity n r s x) atTop (𝓝 (density n r x)):=by
  unfold finiteDensity cutDensity density
  simp only [Matrix.det_apply',Matrix.of_apply,cut_entry]
  apply tendsto_finsetSum
  intro p _
  apply Tendsto.const_mul
  apply tendsto_finsetProd
  intro i _
  exact (term_sum R R1 (x (p i)) (x i)).hasSum

theorem integral_limit(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    Tendsto (fun s:Finset ℤ↦∫x,finiteDensity n r s x ∂angles n) atTop
        (𝓝 (∫x,density n r x ∂angles n)):=by
  letI:IsFiniteMeasure (angles n):=by unfold angles;infer_instance
  exact tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall (fun s↦(finite_integrable n r s).aestronglyMeasurable))
    ⟨n.factorial*(total r)^n,Eventually.of_forall (fun s↦Eventually.of_forall (finite_bound n R R1 s))⟩
    (Eventually.of_forall (density_limit n R R1))
theorem finite_read(n:ℕ)(r:ℝ)(s:Finset ℤ):
    (∫x,finiteDensity n r s x ∂angles n)=
      ((∑a∈allowed n s,occupation r a:ℝ):ℂ):=by
  unfold finiteDensity
  rw [cut_integral _ Subtype.val_injective,subtype_sum]
  simp only [Complex.ofReal_sum]
theorem actual_canonical(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    canonical n r=(spectralCanonical n r:ℂ):=by
  have A:=integral_limit n R R1
  simp_rw [finite_read] at A
  have B:=Complex.continuous_ofReal.continuousAt.tendsto.comp (occupation_limit n R R1)
  have E:=tendsto_nhds_unique A B
  unfold canonical spectralCanonical
  rw [E,Complex.ofReal_div,Complex.ofReal_natCast]
theorem canonical_positive(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):0<spectralCanonical n r:=by
  let a:Fin n→ℤ:=fun i↦(i.val:ℤ)
  have A:Function.Injective a:=by
    intro i j H;apply Fin.ext
    change (i.val:ℤ)=(j.val:ℤ) at H
    exact_mod_cast H
  have B:0<occupation r a:=by
    unfold occupation;rw [if_pos A]
    exact Finset.prod_pos (fun i _↦positive R (a i))
  unfold spectralCanonical
  exact div_pos ((occupation_summable n R R1).tsum_pos (fun a↦occupation_nonneg R a) a B) (by positivity)
theorem full_integrable(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    Integrable (density n r) (angles n):=by
  by_contra H
  have E:=actual_canonical n R R1
  unfold canonical at E
  rw [integral_undef H,zero_div] at E
  exact (Complex.ofReal_ne_zero.mpr (canonical_positive n R R1).ne') E.symm
#print axioms density_limit
#print axioms full_integrable
#print axioms actual_canonical
end AdS5CFT4.Localization.SchurGas
