import AdS5CFT4.Localization.SchurGasCanonicalEmpty
import AdS5CFT4.Localization.SchurGasGrandLimit
/-! # Canonical large-N line pair via genuine discrete edges
Keep r fixed in (0,1). Exact reflection and occupation detailed
balance pair the two canonical edges. Their sum telescopes, up
to a uniformly summable geometric remainder. The actual fixed
mode filled/edge-empty limit from CanonicalEmpty and dominated
series convergence give (1+q)/(1−q) at fixed rank ensemble
N→∞, not by pulling a grand-canonical function out of a contour.
Source arXiv:1510.02480 Eq.(3.5) is the comparison, not a hypothesis.
-/
noncomputable section
open Filter
open scoped Topology
namespace AdS5CFT4.Localization.SchurGas

def reflectMode:ℤ≃ℤ where
  toFun p:=1-p
  invFun p:=1-p
  left_inv p:=by ring
  right_inv p:=by ring
def reflectAssign(n:ℕ):(Fin n→ℤ)≃(Fin n→ℤ):=Equiv.arrowCongr (Equiv.refl _) reflectMode
theorem reflect_apply{n:ℕ}(a:Fin n→ℤ)(i:Fin n):reflectAssign n a i=1-a i:=rfl
theorem reflect_occ{n:ℕ}(r:ℝ)(a:Fin n→ℤ):
    occupation r (reflectAssign n a)=occupation r a:=by
  classical
  have H:Function.Injective (reflectAssign n a)↔Function.Injective a:=by
    constructor
    · intro H i j E;apply H;simp [reflect_apply,E]
    · intro H;exact reflectMode.injective.comp H
  unfold occupation
  by_cases A:Function.Injective a
  · rw [if_pos A,if_pos (H.mpr A)]
    unfold productWeight;apply Finset.prod_congr rfl
    intro i _;rw [reflect_apply,even_pair]
  · simp [A,show ¬Function.Injective (reflectAssign n a) from fun J↦A (H.mp J)]
theorem reflected_occupied{n:ℕ}(a:Fin n→ℤ)(p:ℤ):
    occupied (reflectAssign n a) (1-p)↔occupied a p:=by
  unfold occupied
  constructor
  · rintro ⟨i,I⟩
    rw [reflect_apply] at I
    exact ⟨i,by omega⟩
  · rintro ⟨i,I⟩;exact ⟨i,by rw [reflect_apply,I]⟩
theorem reflected_edge(n:ℕ)(r:ℝ)(p k:ℤ):
    edgeProb n r (1-p) (1-k)=edgeProb n r p k:=by
  unfold edgeProb
  rw [←(reflectAssign n).tsum_eq (fun a↦edgeEvent r a (1-p) (1-k))]
  simp_rw [edgeEvent,reflected_occupied,reflect_occ]

def positiveEdge(n:ℕ)(r:ℝ)(i:ℕ):ℝ:=edgeProb n r (↑(i+1):ℤ) (↑(i+2):ℤ)
def negativeEdge(n:ℕ)(r:ℝ)(i:ℕ):ℝ:=edgeProb n r (↑(i+2):ℤ) (↑(i+1):ℤ)
def positiveOcc(n:ℕ)(r:ℝ)(i:ℕ):ℝ:=occProb n r (↑(i+1):ℤ)
def correction(r:ℝ)(i:ℕ):ℝ:=2*r^2*(1+r^2)*(aLevel r i)^2/(1+(r^2)^2*(aLevel r i)^2)
theorem lambda_ratio{r:ℝ}(R:0<r)(i:ℕ):
    lambda r (↑(i+2):ℤ)/lambda r (↑(i+1):ℤ)=r^2*(1+(aLevel r i)^2)/(1+(r^2)^2*(aLevel r i)^2):=by
  have H:aLevel r i>0:=a_pos R i
  have E:lambda r (↑(i+1):ℤ)=aLevel r i/(1+(aLevel r i)^2):=by
    unfold lambda aLevel;rw [level_nat_succ,Nat.mul_comm 2 (2*i+1),pow_mul]
  have F:lambda r (↑(i+2):ℤ)=aLevel r (i+1)/(1+(aLevel r (i+1))^2):=by
    change lambda r (↑(i+1+1):ℤ)=_
    unfold lambda aLevel;rw [level_nat_succ,Nat.mul_comm 2 (2*(i+1)+1),pow_mul]
  rw [E,F,a_succ]
  field_simp [H.ne'] <;>ring
theorem canonical_pair_relation(n:ℕ){r:ℝ}(R:0<r)(R1:r<1)(i:ℕ):
    positiveEdge n r i+negativeEdge n r i=
      leading r*(positiveOcc n r i-positiveOcc n r (i+1))+correction r i*positiveEdge n r i:=by
  have H:=detailed_balance n R R1 (↑(i+1):ℤ) (↑(i+2):ℤ)
  have L:=positive R (↑(i+1):ℤ)
  have E:negativeEdge n r i=(lambda r (↑(i+2):ℤ)/lambda r (↑(i+1):ℤ))*positiveEdge n r i:=by
    unfold negativeEdge positiveEdge
    field_simp [L.ne'];linarith
  have T:=occupancy_difference n R R1 (↑(i+1):ℤ) (↑(i+2):ℤ)
  change positiveOcc n r i-positiveOcc n r (i+1)=positiveEdge n r i-negativeEdge n r i at T
  rw [T,E,lambda_ratio R]
  unfold correction leading
  have Q:1-r^2≠0:=by nlinarith
  field_simp [Q]
  ring
theorem correction_bound{r:ℝ}(R:0<r)(i:ℕ):
    0 ≤ correction r i ∧ correction r i≤ 2*r^2*(1+r^2)*(aLevel r i)^2:=by
  unfold correction
  exact ⟨by positivity,div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))⟩

theorem canonical_pair_read(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    meanExits n r=edgeProb n r 0 1+
      ∑'i:ℕ,(positiveEdge n r i+negativeEdge n r i):=by
  let f:ℤ→ℝ:=fun p↦edgeProb n r p (p+1)
  have S:Summable f:=edgeProb_adjacent_sum n R R1
  have A:Summable (fun i:ℕ↦f i):=S.comp_injective Int.ofNat_injective
  have B:Summable (fun i:ℕ↦f (-(↑i+1:ℤ))):=S.comp_injective (fun i j E↦by omega)
  rw [←mean_adjacent n R R1]
  change (∑'p:ℤ,f p)=_
  rw [←tsum_nat_add_neg_add_one S,Summable.tsum_add A B,
    ←A.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one,add_assoc]
  rw [←Summable.tsum_add ((summable_nat_add_iff 1).mpr A) B]
  have Z:f 0=edgeProb n r 0 1:=rfl
  have E:∀i:ℕ,f (↑(i+1):ℤ)+f (-(↑i+1:ℤ))=positiveEdge n r i+negativeEdge n r i:=by
    intro i
    unfold f positiveEdge negativeEdge
    rw [show (↑(i+1):ℤ)+1=(↑(i+2):ℤ) by push_cast;ring,
      ←reflected_edge n r (↑(i+2):ℤ) (↑(i+1):ℤ)]
    congr 2 <;>push_cast <;>ring
  change f 0+(∑'i:ℕ,(f (↑(i+1):ℤ)+f (-(↑i+1:ℤ))))=_
  rw [Z]
  simp_rw [E]

theorem posOcc_sum(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):Summable (positiveOcc n r):=
  (occProb_sum n R R1).comp_injective (fun i j E↦by omega)
theorem correction_sum{r:ℝ}(R:0<r)(R1:r<1):
    Summable (fun i:ℕ↦2*r^2*(1+r^2)*(aLevel r i)^2):=by
  apply Summable.mul_left
  refine Summable.of_nonneg_of_le (fun i↦sq_nonneg _) (fun i↦?_) (a_sum R R1)
  have H:aLevel r i≤ 1:=by unfold aLevel;exact pow_le_one₀ R.le R1.le
  nlinarith [mul_nonneg (a_pos R i).le (sub_nonneg.mpr H)]
theorem correction_prob_sum(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    Summable (fun i↦correction r i*positiveEdge n r i):=by
  refine Summable.of_nonneg_of_le (fun i↦mul_nonneg (correction_bound R i).1 (edge_nonneg n R R1 _ _)) (fun i↦?_) (correction_sum R R1)
  exact (mul_le_of_le_one_right (correction_bound R i).1 (edge_le_one n R R1 _ _)).trans (correction_bound R i).2
theorem canonical_full_telescope(n:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    meanExits n r=edgeProb n r 0 1+leading r*positiveOcc n r 0+
      ∑'i:ℕ,correction r i*positiveEdge n r i:=by
  rw [canonical_pair_read n R R1]
  simp_rw [canonical_pair_relation n R R1]
  have A:=posOcc_sum n R R1
  have B:Summable (fun i:ℕ↦positiveOcc n r (i+1)):=(summable_nat_add_iff 1).mpr A
  rw [Summable.tsum_add ((A.sub B).mul_left _) (correction_prob_sum n R R1),tsum_mul_left,Summable.tsum_sub A B]
  have E:=A.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at E
  have H:(∑'i:ℕ,positiveOcc n r i)-(∑'i:ℕ,positiveOcc n r (i+1))=positiveOcc n r 0:=by linarith
  rw [H,add_assoc]
theorem actual_canonical_line_largeN{r:ℝ}(R:0<r)(R1:r<1):
    Tendsto (fun n:ℕ↦meanExits n r) atTop (𝓝 (leading r)):=by
  have A:Tendsto (fun n:ℕ↦positiveOcc n r 0) atTop (𝓝 1):=fixed_occ_one R R1 1
  have B:=fixed_edge_zero R R1 0 1
  have C:Tendsto (fun n:ℕ↦∑'i:ℕ,correction r i*positiveEdge n r i) atTop (𝓝 0):=by
    have T:Tendsto (fun n:ℕ↦∑'i:ℕ,correction r i*positiveEdge n r i) atTop (𝓝 (∑'i:ℕ,(0:ℝ))):=by
      apply tendsto_tsum_of_dominated_convergence (correction_sum R R1)
      · intro i
        have H:Tendsto (fun n:ℕ↦positiveEdge n r i) atTop (𝓝 0):=fixed_edge_zero R R1 (↑(i+1):ℤ) (↑(i+2):ℤ)
        simpa only [mul_zero] using H.const_mul (correction r i)
      · exact Eventually.of_forall (fun n i↦by
          unfold positiveEdge
          rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (correction_bound R i).1 (edge_nonneg n R R1 _ _))]
          exact (mul_le_of_le_one_right (correction_bound R i).1 (edge_le_one n R R1 _ _)).trans (correction_bound R i).2)
    simpa using T
  simp_rw [canonical_full_telescope _ R R1]
  simpa using (B.add (A.const_mul (leading r))).add C
/-- Actual original normalized complex holonomy ratio, with the
real Schur nome and the separately supplied localization identification. -/
theorem measured_line_largeN{r:ℝ}(R:0<r)(R1:r<1):
    Tendsto (fun n:ℕ↦lineRatio n r) atTop (𝓝 ((leading r:ℝ):ℂ)):=by
  simp_rw [actual_ratio _ R R1]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp (actual_canonical_line_largeN R R1)
#print axioms measured_line_largeN
#print axioms canonical_full_telescope
#print axioms actual_canonical_line_largeN
end AdS5CFT4.Localization.SchurGas
