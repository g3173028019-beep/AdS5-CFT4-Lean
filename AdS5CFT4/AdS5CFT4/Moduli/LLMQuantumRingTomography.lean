import AdS5CFT4.Moduli.LLMQuantumBandMoment
import AdS5CFT4.Moduli.LLMRingInverse
import AdS4CFT3.D4FluxHalfBPSFermiSea
/-! In the actual finite-rank Bargmann projector, a union of
occupied oscillator intervals is one true Young state. Its
normalized unbounded radial moments have precisely the
macroscopic sharp-ring values. Finite-ring tomography therefore
uses independently measurable moments of these quantum sequences,
not a postulated geometric occupation density. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.QuantumMoments
open Real Filter Finset Set RingMoments AdS4CFT3.D4FluxHalfBPSFermiSea
open scoped Topology BigOperators
variable {N M:ℕ}

structure IntegerBands(N:ℕ) where
  a : Fin N→ℕ
  b : Fin N→ℕ
  width : ∀i,a i<b i
  apart : ∀i j,i≠j→b i≤a j ∨ b j≤a i

def realBands(A:IntegerBands N):Bands N where
  a i:=A.a i
  b i:=A.b i
  aNonneg i:=by positivity
  width i:=by exact_mod_cast A.width i
  apart i j H:=by
    rcases A.apart i j H with X|Y
    · exact Or.inl (by exact_mod_cast X)
    · exact Or.inr (by exact_mod_cast Y)

def micro(A:IntegerBands N)(m:ℕ):Finset ℕ:=Finset.univ.biUnion (fun i=>levels (A.a i) (A.b i) m)
def selectedYoung(S:Finset ℕ):GNO S.card:=unfill ⟨S.orderEmbOfFin rfl,(S.orderEmbOfFin rfl).strictMono⟩

theorem actual_levels(S:Finset ℕ):Finset.univ.image (fill (selectedYoung S)).val=S:=by
  rw [selectedYoung,fill_unfill]
  exact S.image_orderEmbOfFin_univ rfl

theorem micro_disjoint(A:IntegerBands N)(m:ℕ):
    (Set.univ:Set (Fin N)).PairwiseDisjoint (fun i=>levels (A.a i) (A.b i) m):=by
  intro i _ j _ NE
  apply Finset.disjoint_left.mpr
  intro n I J
  have A1: A.a i*m≤n ∧ n<A.b i*m:=(levels_mem _ _ _ _).mp I
  have A2: A.a j*m≤n ∧ n<A.b j*m:=(levels_mem _ _ _ _).mp J
  rcases A.apart i j NE with L|R
  · have E:=Nat.mul_le_mul_right m L
    omega
  · have E:=Nat.mul_le_mul_right m R
    omega

theorem actual_quantum_sum(A:IntegerBands N)(k:ℕ){m:ℕ}(M:0<m):
    scaledMoment (micro A m) k (m:ℝ)=
      ∑i,scaledMoment (levels (A.a i) (A.b i) m) k (m:ℝ):=by
  simp_rw [real_scaling _ _ (show 0<(m:ℝ) by exact_mod_cast M),measured_factorial]
  rw [micro,Finset.sum_biUnion (by simpa only [Finset.coe_univ] using micro_disjoint A m)]
  rw [Finset.sum_div]

theorem moment_limit(A:IntegerBands N)(k:ℕ):
    Tendsto (fun m:ℕ=>scaledMoment (micro A m) k (m:ℝ)) atTop
      (𝓝 (measured (realBands A) k/Real.pi)):=by
  have T:=tendsto_finsetSum (Finset.univ:Finset (Fin N))
    (fun i _=>actual_band_limit (k:=k) (A.width i).le)
  have E: (∑i,(((A.b i:ℝ)^(k+1)-(A.a i:ℝ)^(k+1))/(k+1)))=
      measured (realBands A) k/Real.pi:=by
    have F:=measured_formula (realBands A) k
    unfold readMoment at F
    change (k+1:ℝ)*measured (realBands A) k/Real.pi=
        ∑i,((A.b i:ℝ)^(k+1)-(A.a i:ℝ)^(k+1)) at F
    rw [←Finset.sum_div,←F]
    field_simp [pi_ne_zero]
  rw [E] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m M
  exact (actual_quantum_sum A k M).symm

theorem true_finite_young_moment(A:IntegerBands N)(k:ℕ):
    Tendsto (fun m:ℕ=>scaledMoment
      (Finset.univ.image (fill (selectedYoung (micro A m))).val) k (m:ℝ)) atTop
      (𝓝 (measured (realBands A) k/Real.pi)):=by
  simp_rw [actual_levels]
  exact moment_limit A k

/-- Equality of the selected macroscopic quantum radial observables
through order N+M-1 is enough to recover the true black sets. -/
theorem quantum_moment_tomography(A:IntegerBands N)(B:IntegerBands M)
    (obs:∀k<N+M,Tendsto (fun m:ℕ=>scaledMoment (micro A m) k (m:ℝ)-scaledMoment (micro B m) k (m:ℝ))
           atTop (𝓝 0)):
    black (realBands A)=black (realBands B):=by
  apply black_unique
  intro k K
  have T:=(moment_limit A k).sub (moment_limit B k)
  have E:=tendsto_nhds_unique T (obs k K)
  unfold readMoment
  linear_combination (k+1:ℝ)*E

#print axioms true_finite_young_moment
#print axioms quantum_moment_tomography
end AdS5CFT4.Moduli.LLM.QuantumMoments
