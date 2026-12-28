import AdS5CFT4.Localization.SchurGasDecoratedFinite
import AdS5CFT4.Localization.SchurGasInfinite
/-! # Actual full finite-N Schur Polyakov pair expectation
The original uncut Fourier gas with the actual fundamental and
conjugate characters. A true bounded-insertion dominated limit
connects finite Slater norms to an absolutely summable weighted
occupation sum. Normalize by the independently positive canonical
partition; the result is a real mean of the available-edge count.
Source physical defect identification arXiv:1510.02480 Eq.(1.12)
is external. No ensemble equivalence assumed.
-/
noncomputable section
open Complex MeasureTheory Filter Finset
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.SchurGas
def decoratedOccupation{n:ℕ}(r:ℝ)(a:Fin n→ℤ):ℝ:=occupation r a*(exits a)
def finiteDecorated(n:ℕ)(r:ℝ)(s:Finset ℤ)(x:Fin n→ℝ):ℂ:=pairHol x*finiteDensity n r s x
def fullDecorated(n:ℕ)(r:ℝ)(x:Fin n→ℝ):ℂ:=pairHol x*density n r x
def decoratedCanonical(n:ℕ)(r:ℝ):ℂ:=(∫x,fullDecorated n r x ∂angles n)/(n.factorial:ℂ)
def decoratedSpectral(n:ℕ)(r:ℝ):ℝ:=(∑'a:Fin n→ℤ,decoratedOccupation r a)/n.factorial
def lineRatio(n:ℕ)(r:ℝ):ℂ:=decoratedCanonical n r/canonical n r
def meanExits(n:ℕ)(r:ℝ):ℝ:=(∑'a:Fin n→ℤ,decoratedOccupation r a)/(∑'a:Fin n→ℤ,occupation r a)

theorem decorated_occ_bound(n:ℕ){r:ℝ}(R:0<r)(a:Fin n→ℤ):
    0≤decoratedOccupation r a ∧ decoratedOccupation r a≤occupation r a*n:=by
  unfold decoratedOccupation
  exact ⟨mul_nonneg (occupation_nonneg R a) (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left (by exact_mod_cast exits_bound a) (occupation_nonneg R a)⟩
theorem decorated_occ_sum(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    Summable (decoratedOccupation r : (Fin n→ℤ)→ℝ):=
  Summable.of_nonneg_of_le (fun a↦(decorated_occ_bound n R a).1) (fun a↦(decorated_occ_bound n R a).2)
    ((occupation_summable n R R1).mul_right (n:ℝ))
theorem decorated_occ_limit(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    Tendsto (fun s:Finset ℤ↦∑a∈allowed n s,decoratedOccupation r a) atTop
      (𝓝 (∑'a:Fin n→ℤ,decoratedOccupation r a)):=
  (decorated_occ_sum n R R1).hasSum.comp (allowed_tendsto n)

theorem phase_norm(x:ℝ):‖phase x‖=1:=by unfold phase;exact norm_exp_ofReal_mul_I _
theorem hol_norm{n:ℕ}(x:Fin n→ℝ):‖hol x‖≤n:=by
  unfold hol
  apply (norm_sum_le _ _).trans
  simp [phase_norm]
theorem pairHol_bound{n:ℕ}(x:Fin n→ℝ):‖pairHol x‖≤(n:ℝ)^2:=by
  unfold pairHol
  rw [norm_mul,Complex.norm_conj,pow_two]
  exact mul_le_mul (hol_norm x) (hol_norm x) (norm_nonneg _) (Nat.cast_nonneg _)
theorem finiteDeco_bound(n:ℕ){r:ℝ}(R:0<r)(R1:r<1)(s:Finset ℤ)(x:Fin n→ℝ):
    ‖finiteDecorated n r s x‖≤(n:ℝ)^2*(n.factorial*(total r)^n):=by
  unfold finiteDecorated
  rw [norm_mul]
  exact mul_le_mul (pairHol_bound x) (finite_bound n R R1 s x) (norm_nonneg _) (sq_nonneg _)
theorem fullDeco_bound(n:ℕ){r:ℝ}(R:0<r)(R1:r<1)(x:Fin n→ℝ):
    ‖fullDecorated n r x‖≤(n:ℝ)^2*(n.factorial*(total r)^n):=by
  unfold fullDecorated
  rw [norm_mul]
  exact mul_le_mul (pairHol_bound x) (full_bound n R R1 x) (norm_nonneg _) (sq_nonneg _)
theorem finiteDeco_i(n:ℕ)(r:ℝ)(s:Finset ℤ):
    Integrable (finiteDecorated n r s) (angles n):=decoratedCut_i _ _ n
theorem fullDeco_i(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    Integrable (fullDecorated n r) (angles n):=by
  letI:IsFiniteMeasure (angles n):=by unfold angles;infer_instance
  have H:Continuous (hol:(Fin n→ℝ)→ℂ):=by
    unfold hol;apply continuous_finsetSum;intro i _
    unfold phase;fun_prop
  have J:Continuous (pairHol:(Fin n→ℝ)→ℂ):=H.mul ((Complex.continuous_conj).comp H)
  apply Integrable.mono' (integrable_const _) (J.aestronglyMeasurable.mul (full_integrable n R R1).aestronglyMeasurable)
  exact Eventually.of_forall (fullDeco_bound n R R1)
theorem decorated_density_limit(n:ℕ){r:ℝ}(R:0<r)(R1:r<1)(x:Fin n→ℝ):
    Tendsto (fun s:Finset ℤ↦finiteDecorated n r s x) atTop (𝓝 (fullDecorated n r x)):=
  (density_limit n R R1 x).const_mul _
theorem decorated_integral_limit(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    Tendsto (fun s:Finset ℤ↦∫x,finiteDecorated n r s x ∂angles n) atTop
      (𝓝 (∫x,fullDecorated n r x ∂angles n)):=by
  letI:IsFiniteMeasure (angles n):=by unfold angles;infer_instance
  exact tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall (fun s↦(finiteDeco_i n r s).aestronglyMeasurable))
    ⟨(n:ℝ)^2*(n.factorial*(total r)^n),Eventually.of_forall (fun s↦Eventually.of_forall (finiteDeco_bound n R R1 s))⟩
    (Eventually.of_forall (decorated_density_limit n R R1))
theorem subtype_decorated_sum(n:ℕ)(r:ℝ)(s:Finset ℤ):
    (∑a:Fin n→s,if Function.Injective a then
      occWeight (fun p:s↦(lambda r (p:ℤ):ℂ)) a*(exits (fun i↦(a i:ℤ)):ℂ) else 0)=
      ∑a∈allowed n s,(decoratedOccupation r a:ℂ):=by
  classical
  apply Finset.sum_bij (fun a _ i↦(a i:ℤ))
  · intro a _
    apply Fintype.mem_piFinset.mpr
    intro i;exact (a i).property
  · intro a _ b _ E
    funext i;apply Subtype.ext;exact congrFun E i
  · intro a A
    have H:=Fintype.mem_piFinset.mp A
    exact ⟨fun i↦⟨a i,H i⟩,mem_univ _,rfl⟩
  · intro a _
    have E:Function.Injective a↔Function.Injective (fun i↦(a i:ℤ)):=by
      constructor
      · intro H;exact Subtype.val_injective.comp H
      · intro H i j J;exact H (congrArg Subtype.val J)
    unfold decoratedOccupation occupation
    by_cases H:Function.Injective a
    · simp [H,E.mp H,occWeight,productWeight,Complex.ofReal_prod,Complex.ofReal_mul]
    · have J:¬Function.Injective (fun i↦(a i:ℤ)):=fun A↦H (E.mpr A)
      simp [H,J]

theorem finiteDeco_read(n:ℕ)(r:ℝ)(s:Finset ℤ):
    (∫x,finiteDecorated n r s x ∂angles n)=
      ((∑a∈allowed n s,decoratedOccupation r a:ℝ):ℂ):=by
  change (∫x,decoratedDensity (fun p:s↦(p:ℤ)) (fun p:s↦(lambda r (p:ℤ):ℂ)) x ∂angles n)=_
  rw [decoratedCut_actual _ Subtype.val_injective]
  erw [subtype_decorated_sum]
  simp only [Complex.ofReal_sum]
theorem decorated_actual(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    decoratedCanonical n r=(decoratedSpectral n r:ℂ):=by
  have A:=decorated_integral_limit n R R1
  simp_rw [finiteDeco_read] at A
  have B:=Complex.continuous_ofReal.continuousAt.tendsto.comp (decorated_occ_limit n R R1)
  have E:=tendsto_nhds_unique A B
  unfold decoratedCanonical decoratedSpectral
  rw [E,Complex.ofReal_div,Complex.ofReal_natCast]
theorem actual_ratio(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    lineRatio n r=(meanExits n r:ℂ):=by
  unfold lineRatio meanExits
  rw [decorated_actual n R R1,actual_canonical n R R1]
  unfold decoratedSpectral spectralCanonical
  push_cast
  have N:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [N]
theorem mean_bound(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    0 ≤ meanExits n r ∧ meanExits n r≤n:=by
  have H:0<(∑'a:Fin n→ℤ,occupation r a):=by
    have J:=canonical_positive n R R1
    unfold spectralCanonical at J
    exact (div_pos_iff_of_pos_right (by positivity : 0<(n.factorial:ℝ))).mp J
  unfold meanExits
  refine ⟨div_nonneg (tsum_nonneg (fun a↦(decorated_occ_bound n R a).1)) H.le,
    (div_le_iff₀ H).mpr ?_⟩
  apply ((decorated_occ_sum n R R1).tsum_le_tsum (fun a↦(decorated_occ_bound n R a).2)
    ((occupation_summable n R R1).mul_right _)).trans_eq
  rw [tsum_mul_right];ring
#print axioms decorated_actual
#print axioms fullDeco_i
#print axioms actual_ratio
#print axioms mean_bound
end AdS5CFT4.Localization.SchurGas
