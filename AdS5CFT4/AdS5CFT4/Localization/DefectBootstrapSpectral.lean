import AdS5CFT4.Localization.DefectBootstrapMeasure
/-! Analytic necessary bounds on the actual two-integral bootstrap
spectral cone. The physical integrated Ward relations (Appendix C)
and convergent OPE expansion are inputs; there is no independent
QSC spectrum assumed to have been solved. -/
noncomputable section
open Real Filter
namespace AdS5CFT4.Localization.DefectBootstrap

def spectral2(δ a:ℕ→ℝ):ℝ:=∑'i,a i*I2 (δ i)
def spectral1(δ a:ℕ→ℝ):ℝ:=∑'i,a i*(-I1 (δ i))

theorem I1_negative{Δ:ℝ}(D:1<Δ):I1 Δ<0:=by
  have A:=I2_positive D
  have B:=strict_integrated_cone D
  linarith

theorem coefficient_bounds(δ a:ℕ→ℝ)(D:∀i,1<δ i)(A:∀i,0 ≤ a i)
  (S1:Summable (fun i↦a i*(-I1 (δ i))))(S2:Summable (fun i↦a i*I2 (δ i)))(i:ℕ):
    a i ≤ spectral1 δ a/(-I1 (δ i)) ∧ a i ≤ spectral2 δ a/I2 (δ i):=by
  constructor
  · apply (le_div_iff₀ (neg_pos.mpr (I1_negative (D i)))).2
    exact S1.le_tsum i (fun j _↦mul_nonneg (A j) (neg_nonneg.mpr (I1_negative (D j)).le))
  · apply (le_div_iff₀ (I2_positive (D i))).2
    exact S2.le_tsum i (fun j _↦mul_nonneg (A j) (I2_positive (D j)).le)

theorem strict_spectral_cone(δ a:ℕ→ℝ)(D:∀i,1<δ i)(A:∀i,0 ≤ a i)
  (S1:Summable (fun i↦a i*(-I1 (δ i))))(S2:Summable (fun i↦a i*I2 (δ i)))
  (P:∃i,0<a i):
    0<spectral2 δ a ∧ 3*spectral2 δ a<spectral1 δ a:=by
  obtain ⟨i,U⟩:=P
  have M:0<a i*I2 (δ i):=mul_pos U (I2_positive (D i))
  have V:a i*I2 (δ i) ≤ spectral2 δ a:=S2.le_tsum i
    (fun j _↦mul_nonneg (A j) (I2_positive (D j)).le)
  refine ⟨M.trans_le V,?_⟩
  have S:=S1.sub (S2.mul_left 3)
  have H(j:ℕ):0 ≤ a j*(-I1 (δ j))-3*(a j*I2 (δ j)):=by
    have E:=mul_nonneg (A j) (sub_nonneg.mpr (strict_integrated_cone (D j)).le)
    linarith only [E]
  have L:0<a i*(-I1 (δ i))-3*(a i*I2 (δ i)):=by
    have E:=mul_pos U (sub_pos.mpr (strict_integrated_cone (D i)))
    linarith only [E]
  have Z:=S.le_tsum i (fun j _↦H j)
  have E:0<(∑' j, (a j*(-I1 (δ j))-3*(a j*I2 (δ j)))):=L.trans_le Z
  rw [Summable.tsum_sub S1 (S2.mul_left 3),tsum_mul_left] at E
  unfold spectral1 spectral2
  linarith

/-- Bind the actual symbols of C.2 and C.6: RHS1=−Σa I1,
RHS2=−Σa I2. These are necessary conditions without using any
particular numerical approximation to the long spectrum. -/
theorem physical_rhs_constraint (δ a:ℕ→ℝ)(D:∀i,1<δ i)(A:∀i,0 ≤ a i)
  (S1:Summable (fun i↦a i*(-I1 (δ i))))(S2:Summable (fun i↦a i*I2 (δ i)))
  (P:∃i,0<a i)(R1 R2:ℝ)(H1:R1=spectral1 δ a)(H2:R2= -spectral2 δ a):
    R2<0 ∧ -3*R2<R1 ∧ ∀i,a i ≤ R1/(-I1 (δ i)) ∧ a i ≤ (-R2)/I2 (δ i):=by
  rw [H1,H2]
  have E:=strict_spectral_cone δ a D A S1 S2 P
  refine ⟨by linarith [E.1],by linarith [E.2],?_⟩
  intro i
  simpa only [neg_neg] using coefficient_bounds δ a D A S1 S2 i
#print axioms physical_rhs_constraint
end AdS5CFT4.Localization.DefectBootstrap
