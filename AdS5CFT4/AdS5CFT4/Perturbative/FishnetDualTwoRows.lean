import AdS5CFT4.Perturbative.FishnetDualMoments

/-! Genuine width-two rectangle, with arbitrary length n=k+2.
Derive the two-row Hankel determinant from the actual dual integral
after proving absolute integrability of all terms on the original
unbounded product domain. Higher width and BMN/FT graph equivalence
are outside this selected independent check. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FishnetDual
open Real Set MeasureTheory Filter
set_option backward.isDefEq.respectTransparency false

def μ(σ:ℝ):Measure ℝ:=volume.restrict (Ioi |σ|)
local instance finiteRows(σ:ℝ):SFinite (μ σ):=by unfold μ;infer_instance
def pairWeight(σ φ:ℝ)(k:ℕ)(xy:ℝ×ℝ):ℝ:=
  row σ φ k xy.1*row σ φ k xy.2*(xy.1^2-xy.2^2)^2

def crossTerm(σ φ:ℝ)(k l:ℕ)(xy:ℝ×ℝ):ℝ:=row σ φ k xy.1*row σ φ l xy.2

theorem crossTerm_L1(σ φ:ℝ)(k l:ℕ):Integrable (crossTerm σ φ k l) ((μ σ).prod (μ σ)):=
  (actual_row_L1 σ φ k).mul_prod (actual_row_L1 σ φ l)

theorem row_step(σ φ:ℝ)(k:ℕ)(x:ℝ):
    row σ φ (k+1) x=row σ φ k x*(x^2-σ^2):=by
  unfold row
  rw [pow_succ]
  ring

theorem exact_pair_expand(σ φ:ℝ)(k:ℕ)(xy:ℝ×ℝ):
    pairWeight σ φ k xy=crossTerm σ φ (k+2) k xy+
      crossTerm σ φ k (k+2) xy-2*crossTerm σ φ (k+1) (k+1) xy:=by
  unfold pairWeight crossTerm
  rw [show k+2=k+1+1 by omega]
  repeat' rw [row_step]
  ring

theorem pairWeight_L1(σ φ:ℝ)(k:ℕ):Integrable (pairWeight σ φ k) ((μ σ).prod (μ σ)):=by
  apply (((crossTerm_L1 σ φ (k+2) k).add (crossTerm_L1 σ φ k (k+2))).sub
    ((crossTerm_L1 σ φ (k+1) (k+1)).const_mul 2)).congr
  exact ae_of_all _ (fun xy=>(exact_pair_expand σ φ k xy).symm)

theorem crossTerm_mass(σ φ:ℝ)(k l:ℕ):
    (∫xy,crossTerm σ φ k l xy ∂(μ σ).prod (μ σ))=moment σ φ k*moment σ φ l:=by
  unfold crossTerm moment μ
  rw [integral_prod_mul]

theorem pair_mass(σ φ:ℝ)(k:ℕ):
    (∫xy,pairWeight σ φ k xy ∂(μ σ).prod (μ σ))=
      2*(moment σ φ k*moment σ φ (k+2)-(moment σ φ (k+1))^2):=by
  simp_rw [exact_pair_expand]
  have A:Integrable (fun xy:ℝ×ℝ=>crossTerm σ φ (k+2) k xy+crossTerm σ φ k (k+2) xy) ((μ σ).prod (μ σ)):=(crossTerm_L1 σ φ (k+2) k).add (crossTerm_L1 σ φ k (k+2))
  rw [integral_sub A ((crossTerm_L1 σ φ (k+1) (k+1)).const_mul 2),
    integral_add (crossTerm_L1 σ φ (k+2) k) (crossTerm_L1 σ φ k (k+2)),
    integral_const_mul,crossTerm_mass,crossTerm_mass,crossTerm_mass]
  ring

theorem pair_nonneg_ae(σ φ:ℝ)(k:ℕ):0≤ᵐ[(μ σ).prod (μ σ)] pairWeight σ φ k:=by
  have A:∀ᵐxy ∂(μ σ).prod (μ σ),xy∈Ioi |σ| ×ˢ Ioi |σ|:=by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=|σ|))] with x H
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=|σ|))] with y J
    exact ⟨H,J⟩
  filter_upwards [A] with xy H
  change 0≤row σ φ k xy.1*row σ φ k xy.2*(xy.1^2-xy.2^2)^2
  exact mul_nonneg (mul_nonneg (physical_row_pos σ φ k H.1).le
    (physical_row_pos σ φ k H.2).le) (sq_nonneg _)

theorem subinterval_mass(σ:ℝ)(a:ℝ)(A:|σ|<a):μ σ (Icc a (a+1))=1:=by
  unfold μ
  rw [Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (show Icc a (a+1)⊆Ioi |σ| from fun x H=>A.trans_le H.1),
    Real.volume_Icc,show a+1-a=1 by ring,ENNReal.ofReal_one]

theorem pair_mass_positive(σ φ:ℝ)(k:ℕ):
    0<∫xy,pairWeight σ φ k xy ∂(μ σ).prod (μ σ):=by
  apply (integral_pos_iff_support_of_nonneg_ae (pair_nonneg_ae σ φ k) (pairWeight_L1 σ φ k)).2
  have H:Icc (|σ|+1) (|σ|+2) ×ˢ Icc (|σ|+3) (|σ|+4)⊆
      Function.support (pairWeight σ φ k):=by
    intro xy Y
    have X:|σ|<xy.1:=by linarith [Y.1.1]
    have Z:|σ|<xy.2:=by linarith [Y.2.1]
    have L:xy.1<xy.2:=by linarith [Y.1.2,Y.2.1]
    have N:xy.1^2-xy.2^2≠0:=by
      have S:0≤xy.1:=(abs_nonneg σ).trans X.le
      have :=pow_lt_pow_left₀ L S (by decide:2≠0)
      exact sub_ne_zero.mpr this.ne
    exact (mul_pos (mul_pos (physical_row_pos σ φ k X) (physical_row_pos σ φ k Z))
      (sq_pos_of_ne_zero N)).ne'
  have E:=measure_mono (μ:=(μ σ).prod (μ σ)) H
  rw [Measure.prod_prod,show |σ|+2=|σ|+1+1 by ring,show |σ|+4=|σ|+3+1 by ring,
    subinterval_mass σ _ (by linarith),subinterval_mass σ _ (by linarith),one_mul] at E
  exact lt_of_lt_of_le zero_lt_one E

def normRect(k:ℕ):ℝ:=((Nat.factorial k*Nat.factorial (k+1)*Nat.factorial (k+2)*Nat.factorial (k+3)):ℕ)
def dualRect(σ φ:ℝ)(k:ℕ):ℝ:=(∫xy,pairWeight σ φ k xy ∂(μ σ).prod (μ σ))/(8*normRect k)

theorem actual_two_row_hankel(σ φ:ℝ)(k:ℕ):
    dualRect σ φ k=(Matrix.det !![moment σ φ k,moment σ φ (k+1);
      moment σ φ (k+1),moment σ φ (k+2)])/(4*normRect k):=by
  unfold dualRect
  rw [pair_mass,Matrix.det_fin_two]
  simp
  ring

theorem actual_two_row_positive(σ φ:ℝ)(k:ℕ):0<dualRect σ φ k:=by
  unfold dualRect normRect
  apply div_pos (pair_mass_positive σ φ k)
  positivity

#print axioms pairWeight_L1
#print axioms actual_two_row_hankel
#print axioms actual_two_row_positive
end AdS5CFT4.Perturbative.FishnetDual
