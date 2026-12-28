import AdS5CFT4.Moduli.VacuumCurves
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Which Hessian zero modes really integrate at a singular Coulomb
vacuum? The answer is the commuting cone inside the unbroken blocks,
modulo an actual unitary gauge tangent. Necessity uses only a derivative
at zero, not a postulated convergent Taylor series or a second derivative. -/
noncomputable section
namespace AdS5CFT4.Moduli
open Matrix Filter
open scoped Matrix Matrix.Norms.L2Operator Topology BigOperators

def IsVacuumVelocity {N : ℕ} (g : ℝ) (x : Positions N) (Y : Scalars N) : Prop :=
  ∃ F : ℝ → Scalars N, F 0 = diagonalScalars x ∧
    (∀ t, HermitianScalars (F t) ∧ scalarPotential g (F t) = 0) ∧
    ∀ I, HasDerivAt (fun t ↦ F t I) (Y I) 0

theorem vacuum_velocity_zero_hessian {N : ℕ} {g : ℝ} (hg : g ≠ 0) {x : Positions N}
    {Y : Scalars N} (v : IsVacuumVelocity g x Y) : quadraticCoefficient g x Y = 0 := by
  obtain ⟨F,f0,hF,dF⟩ := v
  have hbr (I J : Fin 6) : linearBracket x Y I J = 0 := by
    have h := ((dF I).mul (dF J)).sub ((dF J).mul (dF I))
    have z : (fun t ↦ F t I) * (fun t ↦ F t J) - (fun t ↦ F t J) * (fun t ↦ F t I) =
        (fun _ : ℝ ↦ (0 : Color N)) := funext fun t ↦ sub_eq_zero.mpr
          (((scalarPotential_zero_iff hg (hF t).1).mp (hF t).2) I J).eq
    rw [z] at h
    have e := h.unique (hasDerivAt_const 0 (0 : Color N))
    rw [f0] at e
    dsimp only [linearBracket,bracket]
    calc
      _ = (Y I * diagonalScalars x J + diagonalScalars x I * Y J) -
            (Y J * diagonalScalars x I + diagonalScalars x J * Y I) := by abel
      _ = 0 := e
  simp [quadraticCoefficient, hbr, frobeniusSq]

theorem gauged_velocity {N : ℕ} {x : Positions N} {K : Color N} (hK : K.IsHermitian)
    {F : ℝ → Scalars N} (f0 : F 0 = diagonalScalars x) {Y : Scalars N}
    (dF : ∀ I, HasDerivAt (fun t ↦ F t I) (Y I) 0) (I : Fin 6) :
    HasDerivAt (fun t ↦ conjugateFields (expGauge hK t) (F t) I)
      (gaugeVariation x K I + Y I) 0 := by
  have hu := expGauge_velocity hK
  have h := (hu.mul (dF I)).mul hu.star
  have hh : star (Complex.I • K) = -(Complex.I • K) := by
    rw [star_smul, show star K = K from hK.eq]
    simp
  convert h using 1
  · funext t
    rfl
  · simp only [Pi.mul_apply, expGauge_zero, star_one, hh, f0, one_mul, mul_one, mul_neg,
      smul_mul_assoc, mul_smul_comm, gaugeVariation, bracket, smul_sub]
    abel

private theorem diagonal_bracket_entry_zero {N : ℕ} (x : Positions N) (I : Fin 6)
    (M : Color N) (a b : Fin N) (hab : x a = x b) :
    bracket (diagonalScalars x I) M a b = 0 := by
  simp [bracket,diagonalScalars,Matrix.diagonal_mul,Matrix.mul_diagonal,hab,mul_comm]

/-- At a coincident block the commutator of the difference quotients of
an arbitrary commuting family vanishes entrywise at each parameter.
The background there is a scalar for *every* one of the six fields. -/
theorem block_slope_bracket {N : ℕ} (x : Positions N) (B : Scalars N)
    (comm : ∀ I J, Commute (B I) (B J)) (s : ℝ) (a b : Fin N) (hab : x a = x b)
    (I J : Fin 6) :
    bracket (s • (B I - diagonalScalars x I)) (s • (B J - diagonalScalars x J)) a b = 0 := by
  have hdec :
      bracket (B I - diagonalScalars x I) (B J - diagonalScalars x J) =
      bracket (B I) (B J) + bracket (diagonalScalars x J) (B I) -
        bracket (diagonalScalars x I) (B J) + bracket (diagonalScalars x I) (diagonalScalars x J) := by
    simp only [bracket, sub_mul, mul_sub]
    abel
  have scl (A C : Color N) : bracket (s • A) (s • C) = (s*s) • bracket A C := by
    simp only [bracket, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
  rw [scl, hdec]
  have hbr : bracket (B I) (B J) = 0 := sub_eq_zero.mpr (comm I J).eq
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, hbr, Matrix.zero_apply,
    diagonal_bracket_entry_zero x _ _ a b hab, add_zero, sub_zero, smul_zero]

/-- Once the velocity is supported in the unbroken blocks, a merely
differentiable curve of commuting vacua forces the residual blocks to
commute. A zero Hessian alone does not imply this. -/
theorem block_velocity_commutes {N : ℕ} {x : Positions N} {F : ℝ → Scalars N}
    (f0 : F 0 = diagonalScalars x) (hF : ∀ t I J, Commute (F t I) (F t J))
    {R : Scalars N} (dF : ∀ I, HasDerivAt (fun t ↦ F t I) (R I) 0)
    (block : ∀ I J, Commute (diagonalScalars x J) (R I)) (I J : Fin 6) :
    Commute (R I) (R J) := by
  apply sub_eq_zero.mp
  change bracket (R I) (R J) = 0
  let Q : ℝ → Scalars N := fun t i ↦ t⁻¹ • (F t i - diagonalScalars x i)
  have hq (i : Fin 6) : Tendsto (fun t ↦ Q t i) (𝓝[≠] 0) (𝓝 (R i)) := by
    simpa only [Q,zero_add,f0] using (dF i).tendsto_slope_zero
  have hm := ((hq I).mul (hq J)).sub ((hq J).mul (hq I))
  have hc (k : Fin 6) : Commute (diagonalScalars x k) (bracket (R I) (R J)) :=
    ((block I k).mul_right (block J k)).sub_right ((block J k).mul_right (block I k))
  ext a b
  by_cases hab : x a = x b
  · have lin : Continuous (fun A : Color N ↦ A a b) := (continuous_apply b).comp (continuous_apply a)
    have hh := lin.continuousAt.tendsto.comp hm
    change Tendsto (fun t ↦ bracket (Q t I) (Q t J) a b) _ (𝓝 (bracket (R I) (R J) a b)) at hh
    have he : (fun t ↦ bracket (Q t I) (Q t J) a b) = fun _ : ℝ ↦ (0:ℂ) :=
      funext fun t ↦ block_slope_bracket x (F t) (hF t) t⁻¹ a b hab I J
    rw [he] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  · exact (diagonal_centralizer_iff x _).mp hc a b hab

/-- Exact singular-stratum velocity cone for the **original** matrix
vacuum variety. Fully integrable modes are gauge motions plus six
pairwise commuting Hermitian residuals in the centralizer. -/
theorem integrable_velocity_iff {N : ℕ} {g : ℝ} (hg : g ≠ 0) (x : Positions N) {Y : Scalars N}
    (hY : HermitianScalars Y) :
    IsVacuumVelocity g x Y ↔ ∃ (K : Color N) (R : Scalars N), K.IsHermitian ∧
      HermitianScalars R ∧ (∀ I, Y I = gaugeVariation x K I + R I) ∧
      (∀ I J, Commute (diagonalScalars x J) (R I)) ∧ ∀ I J, Commute (R I) (R J) := by
  constructor
  · intro hv
    have h0 := vacuum_velocity_zero_hessian hg hv
    obtain ⟨F,f0,hF,dF⟩ := hv
    obtain ⟨K,R,hK,hR,split,block⟩ := physical_kernel_slice hg x hY h0
    refine ⟨K,R,hK,hR,split,block,?_⟩
    let G : ℝ → Scalars N := fun t ↦ conjugateFields (expGauge hK.neg t) (F t)
    have g0 : G 0 = diagonalScalars x := by
      funext i
      change (expGauge hK.neg 0).val * F 0 i * star (expGauge hK.neg 0).val = _
      simp [expGauge_zero,f0]
    have hG (t : ℝ) : ∀ I J, Commute (G t I) (G t J) := by
      apply (scalarPotential_zero_iff hg (hermitian_conjugateFields _ (hF t).1)).mp
      rw [scalarPotential_conjugate]
      exact (hF t).2
    have dG (i : Fin 6) : HasDerivAt (fun t ↦ G t i) (R i) 0 := by
      have h := gauged_velocity hK.neg f0 dF i
      have n : gaugeVariation x (-K) i = -gaugeVariation x K i := by
        simp only [gaugeVariation,bracket,neg_mul,mul_neg,sub_neg_eq_add,smul_add,
          smul_neg, smul_sub]
        abel
      simpa only [G,n,split i,neg_add_cancel_left] using h
    exact block_velocity_commutes g0 hG dG block
  · rintro ⟨K,R,hK,hR,split,block,comm⟩
    refine ⟨bentFields x hK R,bentFields_zero x hK R,fun t ↦ ⟨?_,?_⟩,fun I ↦ ?_⟩
    · exact hermitian_conjugateFields _ (shiftedScalars_hermitian x hR t)
    · rw [bentFields_exact_energy g x hK hR block, (scalarPotential_zero_iff hg hR).mpr comm, mul_zero]
    · rw [split]
      exact bentFields_velocity x hK R I

#print axioms integrable_velocity_iff
end AdS5CFT4.Moduli
