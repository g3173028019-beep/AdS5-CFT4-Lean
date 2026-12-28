import AdS5CFT4.Perturbative.SL2FiniteGPhaseCorrection

/-! Actual correction factor on the cyclic real momentum window. Uniform
physical charge radius gives a quantitative Lipschitz estimate, rather
than imposing a monotone SL(2) Bethe equation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real BES MagnonRep Set Filter
open scoped Topology

def extraNum(g p:ℝ):ℝ:=amplitude g p^2 * sin p
def extraDen(g p:ℝ):ℝ:=1+amplitude g p^2 * cos p
def extraCap(g:ℝ):ℝ:=ampCap g+1/4
def capSL2(g:ℝ):ℝ:=totalCap g+4*pairCap g+12*extraCap g

theorem capSL2_nonneg(g:ℝ):0 ≤ capSL2 g:=by
  have P:0 ≤ pairCap g:=tsum_nonneg (pairMajor_nonneg g)
  have T:=totalCap_nonneg g
  unfold capSL2 extraCap ampCap
  positivity

theorem amp_sq_le {g p:ℝ}(P:|amplitude g p| ≤ 1/2):amplitude g p^2 ≤ 1/4:=by
  nlinarith [mul_nonneg (sub_nonneg.mpr P) (add_nonneg (by norm_num:0 ≤ (1:ℝ)/2) (abs_nonneg (amplitude g p))),sq_abs (amplitude g p)]

theorem amp_sq_diff {g p q:ℝ}(P:|amplitude g p| ≤ 1/2)(Q:|amplitude g q| ≤ 1/2):
    |amplitude g p^2-amplitude g q^2| ≤ ampCap g*|p-q|:=by
  rw [sq_sub_sq,abs_mul]
  have E:|amplitude g p+amplitude g q| ≤ 1:=
    (abs_add_le _ _).trans (by linarith only [P,Q])
  have F:=mul_le_mul_of_nonneg_left E (abs_nonneg (amplitude g p-amplitude g q))
  rw [mul_one] at F
  rw [mul_comm];exact F.trans (amplitude_diff g p q)

theorem extra_product_diff(g p q:ℝ)(P:|amplitude g p| ≤ 1/2)(Q:|amplitude g q| ≤ 1/2)
    (a b:ℝ)(A:|a| ≤ 1)(B:|a-b| ≤ |p-q|):
    |amplitude g p^2*a-amplitude g q^2*b| ≤ extraCap g*|p-q|:=by
  rw [show amplitude g p^2*a-amplitude g q^2*b=
    (amplitude g p^2-amplitude g q^2)*a+amplitude g q^2*(a-b) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (amplitude g q))]
  have X:=mul_le_mul (amp_sq_diff P Q) A (abs_nonneg _) (by unfold ampCap; positivity)
  have Y:=mul_le_mul (amp_sq_le Q) B (abs_nonneg _) (by norm_num:0 ≤ (1:ℝ)/4)
  unfold extraCap
  nlinarith only [X,Y]

theorem extraNum_diff(g p q:ℝ)(P:|amplitude g p| ≤ 1/2)(Q:|amplitude g q| ≤ 1/2):
    |extraNum g p-extraNum g q| ≤ extraCap g*|p-q|:=
  extra_product_diff g p q P Q _ _ (abs_sin_le_one _) (abs_sin_sub_sin_le _ _)

theorem extraDen_diff(g p q:ℝ)(P:|amplitude g p| ≤ 1/2)(Q:|amplitude g q| ≤ 1/2):
    |extraDen g p-extraDen g q| ≤ extraCap g*|p-q|:=by
  unfold extraDen
  rw [add_sub_add_left_eq_sub]
  exact extra_product_diff g p q P Q _ _ (abs_cos_le_one _) (abs_cos_sub_cos_le _ _)

theorem extraNum_abs {g p:ℝ}(P:|amplitude g p| ≤ 1/2):|extraNum g p| ≤ 1/4:=by
  unfold extraNum
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul (amp_sq_le P) (abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem extraDen_lb {g p:ℝ}(P:|amplitude g p| ≤ 1/2):3/4 ≤ extraDen g p:=by
  have T:|amplitude g p^2*cos p| ≤ 1/4:=by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul (amp_sq_le P) (abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  unfold extraDen
  linarith [(abs_le.mp T).1]

theorem pairExtra_lip {g p q:ℝ}(P:|amplitude g p| ≤ 1/2)(Q:|amplitude g q| ≤ 1/2):
    |pairExtra g p-pairExtra g q| ≤ 12*extraCap g*|p-q|:=by
  change |4*arctan (extraNum g p/extraDen g p)-4*arctan (extraNum g q/extraDen g q)| ≤ _
  rw [←mul_sub,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<4)]
  have X (x:ℝ):extraNum g x/extraDen g x=(2*extraNum g x)/(2*extraDen g x):=by
    rw [mul_div_mul_left _ _ (by norm_num:(2:ℝ)≠0)]
  have A:=arctan_diff (extraNum g p/extraDen g p) (extraNum g q/extraDen g q)
  rw [X p,X q] at A
  have B:=quotient_diff_bound (a:=2*extraNum g p) (b:=2*extraNum g q)
    (show 1 ≤ 2*extraDen g p by linarith [extraDen_lb P]) (show 1 ≤ 2*extraDen g q by linarith [extraDen_lb Q])
  rw [←mul_sub,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2),←mul_sub,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2),
    abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)] at B
  have C:=extraNum_diff g p q P Q
  have D:=extraDen_diff g p q P Q
  have E:=mul_le_mul (show 2*|extraNum g q| ≤ 1/2 by linarith [extraNum_abs Q])
    (show 2*|extraDen g p-extraDen g q| ≤ 2*(extraCap g*|p-q|) by linarith)
    (by positivity) (by norm_num)
  rw [←X p,←X q] at A
  linarith [A.trans (show |extraNum g p/extraDen g p-extraNum g q/extraDen g q| ≤ 3*(extraCap g*|p-q|) by
    rw [X p,X q];linarith [B,C,E])]

theorem anglePairSL2_lip {g G p q:ℝ}(H:|g| ≤ G)(P:|p| ≤ radius G)(Q:|q| ≤ radius G):
    |anglePairSL2 g p-anglePairSL2 g q| ≤ capSL2 g*|p-q|:=by
  unfold anglePairSL2
  rw [add_sub_add_comm,sub_sub_sub_comm,←mul_sub]
  refine (abs_add_le _ _).trans ?_
  have A:|scatteringAngle g p-scatteringAngle g q-4*(theta g p (-p)-theta g q (-q))| ≤
    |scatteringAngle g p-scatteringAngle g q|+|4*(theta g p (-p)-theta g q (-q))|:=by
    rw [sub_eq_add_neg _ (4*(theta g p (-p)-theta g q (-q))),←abs_neg (4*(theta g p (-p)-theta g q (-q)))]
    exact abs_add_le _ _
  have B:|4*(theta g p (-p)-theta g q (-q))| ≤ 4*(pairCap g*|p-q|):=by
    rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ)<4)]
    exact mul_le_mul_of_nonneg_left (actual_pair_lipschitz H P Q) (by norm_num)
  exact (add_le_add (A.trans (add_le_add (scattering_lipschitz H P Q) B))
    (pairExtra_lip (amp_small_chart H P) (amp_small_chart H Q))).trans_eq (by unfold capSL2;ring)

#print axioms anglePairSL2_lip
end AdS5CFT4.Perturbative.BetheFiniteG
