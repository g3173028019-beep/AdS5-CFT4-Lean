import AdS5CFT4.Localization.LatitudeCylinderAngular
/-! # Regular positive-q factors of the refined N=4 Schur contour
Beccaria--Cabo-Bizet arXiv:2403.06509 Eq.(2.2), z=q^(1/2)u.
For fixed 0<q<1 and q<z<1 isolate the n=0 scalar pole; the
remaining ratios of true q-Pochhammer factors are nonsingular.
This file proves an absolute uniform logarithm bound and their
actual convergence to one as z approaches the scalar pole.
-/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.SchurFlavor
def logFactor(c:ℝ)(w:ℂ):ℝ:=Real.log ‖1-(c:ℂ)*w‖
theorem norm_factor_bounds{c:ℝ}(C:0≤c){w:ℂ}(W:‖w‖=1):
    1-c≤‖1-(c:ℂ)*w‖ ∧ ‖1-(c:ℂ)*w‖≤1+c:=by
  have E:‖(c:ℂ)*w‖=c:=by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg C,W,mul_one]
  have A:=norm_sub_norm_le (1:ℂ) ((c:ℂ)*w)
  have B:=norm_sub_le (1:ℂ) ((c:ℂ)*w)
  simpa only [norm_one,E] using And.intro A B
theorem log_factor_bound{c:ℝ}(C:0≤c)(C1:c<1){w:ℂ}(W:‖w‖=1):
    |logFactor c w|≤c/(1-c):=by
  obtain ⟨A,B⟩:=norm_factor_bounds C W
  set x:=‖1-(c:ℂ)*w‖
  have X:0<x:=lt_of_lt_of_le (by linarith) A
  have U:=Real.log_le_sub_one_of_pos X
  have L:=Real.log_le_sub_one_of_pos (inv_pos.mpr X)
  rw [Real.log_inv] at L
  have L':-Real.log x≤c/(1-c):=by
    have J:x⁻¹≤(1-c)⁻¹:=(inv_le_inv₀ X (by linarith)).mpr A
    calc _≤x⁻¹-1:=L
      _≤(1-c)⁻¹-1:=sub_le_sub_right J _
      _=_:=by field_simp;ring
  have U':Real.log x≤c/(1-c):=by
    have K:c≤c/(1-c):=(le_div_iff₀ (by linarith)).mpr (by nlinarith)
    linarith
  change |Real.log x|≤c/(1-c)
  exact abs_le.mpr ⟨by linarith,U'⟩
def qPower(q:ℝ)(n:ℕ):ℝ:=q^(n+1)
def regularTerm(q z:ℝ)(w:ℂ)(n:ℕ):ℝ:=
    2*logFactor (qPower q n) w-logFactor (z*qPower q n) w-logFactor (qPower q n/z) w
def regularLog(q z:ℝ)(w:ℂ):ℝ:=∑'n:ℕ,regularTerm q z w n
def regularBound(q r:ℝ)(n:ℕ):ℝ:=4*qPower q n/(r-q)
theorem qpower_pos{q:ℝ}(Q:0<q)(n:ℕ):0<qPower q n:=by unfold qPower;positivity
theorem qpower_le{q:ℝ}(Q:0<q)(Q1:q<1)(n:ℕ):qPower q n≤q:=by
  unfold qPower
  rw [pow_succ']
  exact mul_le_of_le_one_right Q.le (pow_le_one₀ Q.le Q1.le)
theorem log_factor_bound_uniform{q r c:ℝ}(Q:0<q)(R:q<r)(R1:r≤1)(n:ℕ)
    (C:0≤c)(U:c≤qPower q n/r){w:ℂ}(W:‖w‖=1):
    |logFactor c w|≤qPower q n/(r-q):=by
  have R0:0<r:=Q.trans R
  have Q1:q<1:=R.trans_le R1
  have C1:c<1:=U.trans_lt ((div_lt_iff₀ R0).mpr ((by simpa only [one_mul] using (qpower_le Q Q1 n).trans_lt R)))
  refine (log_factor_bound C C1 W).trans ?_
  apply (div_le_div_iff₀ (by linarith) (sub_pos.mpr R)).mpr
  have E:c*r≤qPower q n:=(le_div_iff₀ R0).mp U
  have K:=mul_le_mul_of_nonneg_left (qpower_le Q Q1 n) C
  nlinarith
theorem regular_term_bound{q r z:ℝ}(Q:0<q)(R:q<r)(Z:r≤z)(Z1:z≤1)
    {w:ℂ}(W:‖w‖=1)(n:ℕ):‖regularTerm q z w n‖≤regularBound q r n:=by
  have R0:0<r:=Q.trans R
  have Z0:0<z:=R0.trans_le Z
  have R1:r≤1:=Z.trans Z1
  have P:=qpower_pos Q n
  have T:qPower q n≤qPower q n/r:=(le_div_iff₀ R0).mpr (by nlinarith)
  have L:=log_factor_bound_uniform Q R R1 n P.le T W
  have M:=log_factor_bound_uniform Q R R1 n (mul_nonneg Z0.le P.le)
    ((mul_le_of_le_one_left P.le Z1).trans T) W
  have K:=log_factor_bound_uniform Q R R1 n (div_nonneg P.le Z0.le)
    (div_le_div_of_nonneg_left P.le R0 Z) W
  unfold regularTerm regularBound
  rw [mul_div_assoc]
  simp only [Real.norm_eq_abs,abs_le] at *
  refine ⟨by linarith [L.1,L.2,M.1,M.2,K.1,K.2],by linarith [L.1,L.2,M.1,M.2,K.1,K.2]⟩
theorem regular_bound_sum{q r:ℝ}(Q:0<q)(R:q<r)(R1:r≤1):Summable (regularBound q r):=by
  have H:=summable_geometric_of_lt_one Q.le (R.trans_le R1)
  unfold regularBound qPower
  simpa only [pow_succ,mul_assoc,mul_comm (4:ℝ)] using ((H.mul_right q).mul_left (4:ℝ)).div_const (r-q)
theorem regular_summable{q r z:ℝ}(Q:0<q)(R:q<r)(Z:r≤z)(Z1:z≤1){w:ℂ}(W:‖w‖=1):
    Summable (fun n↦‖regularTerm q z w n‖):=
  (regular_bound_sum Q R (Z.trans Z1)).of_nonneg_of_le (fun _↦norm_nonneg _) (regular_term_bound Q R Z Z1 W)
theorem regular_log_bound{q r z:ℝ}(Q:0<q)(R:q<r)(Z:r≤z)(Z1:z≤1){w:ℂ}(W:‖w‖=1):
    ‖regularLog q z w‖≤∑'n,regularBound q r n:=by
  exact (norm_tsum_le_tsum_norm (regular_summable Q R Z Z1 W)).trans
    ((regular_summable Q R Z Z1 W).tsum_le_tsum (regular_term_bound Q R Z Z1 W) (regular_bound_sum Q R (Z.trans Z1)))
theorem regular_term_at_one{q:ℝ}(Q:0<q)(Q1:q<1){w:ℂ}(W:‖w‖=1)(n:ℕ):
    Tendsto (fun z:ℝ↦regularTerm q z w n) (𝓝 1) (𝓝 0):=by
  have P:qPower q n<1:=(qpower_le Q Q1 n).trans_lt Q1
  have A:1-qPower q n≤‖1-(qPower q n:ℂ)*w‖:=(norm_factor_bounds (qpower_pos Q n).le W).1
  have H:‖1-(qPower q n:ℂ)*w‖≠0:=ne_of_gt (lt_of_lt_of_le (by linarith) A)
  have F:ContinuousAt (fun z:ℝ↦Real.log ‖1-(z*qPower q n:ℝ)*w‖) 1:=by
    have F0:ContinuousAt (fun z:ℝ↦‖1-(z*qPower q n:ℝ)*w‖) 1:=by fun_prop
    exact F0.log (by simpa using H)
  have G:ContinuousAt (fun z:ℝ↦Real.log ‖1-(qPower q n/z:ℝ)*w‖) 1:=by
    have G0:ContinuousAt (fun z:ℝ↦‖1-(qPower q n/z:ℝ)*w‖) 1:=by fun_prop (disch:=norm_num)
    exact G0.log (by simpa using H)
  unfold regularTerm logFactor
  have J:=((tendsto_const_nhds.sub F.tendsto).sub G.tendsto :
    Tendsto (fun z:ℝ↦2*Real.log ‖1-(qPower q n:ℂ)*w‖-Real.log ‖1-(z*qPower q n:ℝ)*w‖-
      Real.log ‖1-(qPower q n/z:ℝ)*w‖) (𝓝 1) (𝓝 _))
  simpa only [one_mul,div_one,show ∀a:ℝ,2*a-a-a=0 by intro a;ring] using J
theorem left_eventually{r:ℝ}(R:r<1):
    ∀ᶠz:ℝ in 𝓝[<] 1,r≤z ∧ z≤1:=by
  have H:∀ᶠz:ℝ in 𝓝 1,r<z:=lt_mem_nhds R
  filter_upwards [H.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z Z W
  exact ⟨Z.le,W.le⟩
theorem regular_at_pole{q:ℝ}(Q:0<q)(Q1:q<1){w:ℂ}(W:‖w‖=1):
    Tendsto (fun z:ℝ↦regularLog q z w) (𝓝[<] 1) (𝓝 0):=by
  let r:ℝ:=(q+1)/2
  have R:q<r:=by unfold r;linarith
  have R1:r<1:=by unfold r;linarith
  unfold regularLog
  have H:=tendsto_tsum_of_dominated_convergence (regular_bound_sum Q R R1.le)
    (fun n↦(regular_term_at_one Q Q1 W n).mono_left nhdsWithin_le_nhds)
    (show ∀ᶠz:ℝ in 𝓝[<] 1,∀n,‖regularTerm q z w n‖≤regularBound q r n by
      filter_upwards [left_eventually R1] with z Z n
      exact regular_term_bound Q R Z.1 Z.2 W n)
  simpa using H
#print axioms regular_term_bound
#print axioms regular_at_pole
end AdS5CFT4.Localization.SchurFlavor
