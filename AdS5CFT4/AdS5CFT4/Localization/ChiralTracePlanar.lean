import AdS5CFT4.Localization.ChiralFermiNorm
import AdS5CFT4.Localization.ChiralEdgeLimit
import AdS5CFT4.Localization.WilsonChiralMatched
/-! # The unit-normalized U(N) circle/single-trace susceptibility
The half-BPS trace variance is independently measured, not replaced by JN^J
at finite rank. Only after both finite-rank integrals are evaluated is the
strict fixed-charge, fixed-'t Hooft-coupling planar limit taken. -/
open Real MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.ChiralTracePlanar
open ChiralFermiNorm ChiralFermiEdge ChiralEdgeLimit ChiralExcitedGram

theorem shell (J n : ℕ) (f : ℕ→ℝ) : (∑i∈occupiedEdge (n+J) J,f i.val)=∑r : Fin J,f (n+r.val) := by
  rw [occupiedEdge,Finset.sum_filter,Fin.sum_univ_add]
  have left (i : Fin n) : ¬ n+J≤(i.castAdd J).val+J := by simp
  have right (i : Fin J) : n+J≤(Fin.natAdd n i).val+J := by simp
  simp only [left,ite_false,sum_const_zero,zero_add]
  apply sum_congr rfl;intro i _
  rw [if_pos (right i),Fin.val_natAdd]

theorem rising_binom (n J : ℕ) : rising n J=(J.factorial:ℝ)*((n+J).choose J:ℝ) := by
  have B := Nat.choose_mul_factorial_mul_factorial (n:=n+J) (k:=J) (by omega)
  rw [show n+J-J=n by omega] at B
  unfold rising
  apply (div_eq_iff (by positivity : (n.factorial:ℝ)≠0)).mpr
  exact_mod_cast (by rw [mul_comm J.factorial];exact B.symm : (n+J).factorial=J.factorial*(n+J).choose J*n.factorial)

theorem norm_limit (J : ℕ) :
    Tendsto (fun N : ℕ ↦squareNorm N J/(N:ℝ)^J) atTop (𝓝 J) := by
  apply (tendsto_add_atTop_iff_nat J).mp
  have E (r : Fin J) : Tendsto (fun n : ℕ ↦rising (n+r.val) J/(↑(n+J):ℝ)^J) atTop (𝓝 1) := by
    have H := ((single_limit J r.val 0 1).comp (tendsto_add_atTop_nat J)).const_mul (J.factorial:ℝ)
    simp only [Function.comp_apply,summand,pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul,zero_add,
      mul_one,div_one,one_div,inv_pow] at H
    convert H using 1
    · ext n;rw [rising_binom,show n+r.val+J=n+J+r.val by omega];ring
    · field_simp
  have T := tendsto_finsetSum univ (fun r _ ↦E r)
  have B (n : ℕ) : squareNorm (n+J) J=∑r : Fin J,rising (n+r.val) J := shell J n (fun i ↦rising i J)
  simpa only [B,Finset.sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using T

/-- N times the far-field OPE coefficient, stripping the boundary factor R^J/L^(2J).
Both the 1/N in the trace of the line and its inverse in this readout have cancelled. -/
def measured (N J : ℕ) (t : ℝ) :=
    ((∫x,powerPrimary N J x*(∑i,exp (t*x i)) ∂weylMeasure N)/partition N)/
      (√(squareNorm N J)*wilson N t)
def limitCoeff (J : ℕ) (u : ℝ) := √J*edgeI J u/besselRatio u

theorem all_charges {J : ℕ} (jpos : 0<J) {u : ℝ} (hu : 0≤u) :
    Tendsto (fun N : ℕ ↦measured N J (√(u/N))) atTop (𝓝 (limitCoeff J u)) := by
  have numerator : Tendsto (fun N : ℕ ↦
      (∑i∈occupiedEdge N J,transfer i J (√(u/N)))/(√(N:ℝ))^J) atTop (𝓝 ((J:ℝ)*edgeI J u)) := by
    apply (tendsto_add_atTop_iff_nat J).mp
    have T := tendsto_finsetSum univ (fun r : Fin J ↦fun _ ↦measured_edge J r.val hu)
    have B (n : ℕ) : (∑i∈occupiedEdge (n+J) J,transfer i J (√(u/(n+J:ℕ))))=
        ∑r : Fin J,transfer (n+r.val) J (√(u/(n+J:ℕ))) := shell J n (fun i ↦transfer i J _)
    simpa only [B,Finset.sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using T
  have H := numerator.div (((norm_limit J).sqrt).mul (wilson_planar_limit u hu))
    (mul_pos (sqrt_pos.mpr (by exact_mod_cast jpos)) (WilsonChiralMatched.bpos hu)).ne'
  have val : ((J:ℝ)*edgeI J u)/(√(J:ℝ)*besselRatio u)=limitCoeff J u := by
    unfold limitCoeff
    rw [←Real.sq_sqrt (Nat.cast_nonneg J)];simp [Real.sqrt_sq (Real.sqrt_nonneg _),pow_two]
    field_simp (disch := first | exact (WilsonChiralMatched.bpos hu).ne' | positivity)
    rw [Real.sq_sqrt (Nat.cast_nonneg J)];ring
  rw [val] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1] with N hn
  have hN : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hQ : 0≤squareNorm N J := sum_nonneg (fun i _ ↦by unfold rising;positivity)
  have sq (v : ℕ) : √((N:ℝ)^v)=(√(N:ℝ))^v := by
    induction v with
    | zero => simp
    | succ v ih => rw [pow_succ,pow_succ,Real.sqrt_mul (by positivity),ih]
  simp only [Pi.div_apply]
  rw [measured,measured_primary,Real.sqrt_div hQ,sq]
  have rs : (√(N:ℝ))^J≠0 := by positivity
  field_simp (disch := first | assumption | positivity) <;> ring

#print axioms measured_primary
#print axioms all_charges
end AdS5CFT4.Localization.ChiralTracePlanar

