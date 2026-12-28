import AdS5CFT4.Localization.SchurGasGrandEdge
/-! # Rigorous discrete Fermi-edge telescope, no continuum approximation
For fixed q=r²∈(0,1), pair both genuine momentum edges of the
grand-line trace. Their difference from an exact telescoping
sequence is explicitly nonnegative with a summable geometric
bound of order κ⁻¹. This establishes the leading result of
arXiv:1510.02480 Eq.(3.5) on the grand side by a controlled
discrete method. It is not an ensemble-equivalence argument.
-/
noncomputable section
open Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.SchurGas
def leading(r:ℝ):ℝ:=(1+r^2)/(1-r^2)
def residual(r κ:ℝ)(n:ℕ):ℝ:=
  2*(1+r^2)*κ*aLevel r n/((κ+hLevel r n)*(κ+hLevel r (n+1)))
theorem a_succ(r:ℝ)(n:ℕ):aLevel r (n+1)=r^2*aLevel r n:=by
  unfold aLevel
  rw [show 2*(n+1)+1=2+(2*n+1) by omega,pow_add]

theorem generic_telescope{a q κ:ℝ}(A:0<a)(Q:0<q)(Q1:q<1)(C:0<κ):
    let h:=a+a⁻¹
    let k:=q*a+(q*a)⁻¹
    let u:=κ/(κ+h)
    let v:=κ/(κ+k)
    u*(1-v)+v*(1-u)=((1+q)/(1-q))*(u-v)+2*(1+q)*κ*a/((κ+h)*(κ+k)):=by
  dsimp
  have H:0<κ+(a+a⁻¹):=by positivity
  have K:0<κ+(q*a+(q*a)⁻¹):=by positivity
  have N:1-q≠0:=by linarith
  field_simp [A.ne',Q.ne',N,H.ne',K.ne']
  <;>ring
theorem pair_relation{r κ:ℝ}(R:0<r)(R1:r<1)(C:0<κ)(n:ℕ):
    pairEdge r κ n=leading r*(Rlevel r κ n-Rlevel r κ (n+1))+residual r κ n:=by
  have Q:0<r^2:=by positivity
  have Q1:r^2<1:=by nlinarith
  unfold pairEdge leading residual Rlevel hLevel
  rw [a_succ]
  exact generic_telescope (a_pos R n) Q Q1 C

theorem residual_bound{r κ:ℝ}(R:0<r)(C:0<κ)(n:ℕ):
    0 ≤ residual r κ n ∧ residual r κ n≤(2*(1+r^2)/κ)*aLevel r n:=by
  have H:=h_pos R n
  have K:=h_pos R (n+1)
  have A:=a_pos R n
  have B:κ^2≤(κ+hLevel r n)*(κ+hLevel r (n+1)):=by nlinarith [mul_nonneg H.le K.le]
  unfold residual
  refine ⟨by positivity,?_⟩
  apply (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos C) B).trans_eq
  field_simp [C.ne'] <;>ring

theorem a_sum{r:ℝ}(R:0<r)(R1:r<1):Summable (aLevel r):=by
  have H:Summable (fun n:ℕ↦(r^2)^n):=summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith)
  unfold aLevel
  simp_rw [pow_add,pow_mul,pow_one]
  exact H.mul_right r
theorem a_total{r:ℝ}(R:0<r)(R1:r<1):(∑'n:ℕ,aLevel r n)=r/(1-r^2):=by
  have Q1:r^2<1:=by nlinarith
  unfold aLevel
  simp_rw [pow_add,pow_mul,pow_one,tsum_mul_right,tsum_geometric_of_lt_one (sq_nonneg _) Q1]
  ring
theorem residual_sum{r κ:ℝ}(R:0<r)(R1:r<1)(C:0<κ):Summable (residual r κ):=
  Summable.of_nonneg_of_le (fun n↦(residual_bound R C n).1) (fun n↦(residual_bound R C n).2) ((a_sum R R1).mul_left _)
theorem residual_total{r κ:ℝ}(R:0<r)(R1:r<1)(C:0<κ):
    0≤(∑'n:ℕ,residual r κ n) ∧ 
      (∑'n:ℕ,residual r κ n)≤ 2*(1+r^2)*r/(κ*(1-r^2)):=by
  refine ⟨tsum_nonneg (fun n↦(residual_bound R C n).1),?_⟩
  apply ((residual_sum R R1 C).tsum_le_tsum (fun n↦(residual_bound R C n).2)
    ((a_sum R R1).mul_left _)).trans_eq
  rw [tsum_mul_left,a_total R R1]
  field_simp [C.ne',show 1-r^2≠0 by nlinarith] <;> ring

theorem level_telescope{r κ:ℝ}(R:0<r)(R1:r<1)(C:0<κ):
    (∑'n:ℕ,(Rlevel r κ n-Rlevel r κ (n+1)))=Rlevel r κ 0:=by
  have A:=level_summable R R1 C
  have B:Summable (fun n:ℕ↦Rlevel r κ (n+1)):=(summable_nat_add_iff 1).mpr A
  rw [Summable.tsum_sub A B]
  have E:=A.sum_add_tsum_nat_add 1
  simp only [sum_range_one] at E
  linarith
theorem full_telescope{r κ:ℝ}(R:0<r)(R1:r<1)(C:0<κ):
    grandLine r κ=Rlevel r κ 0*(1-Rlevel r κ 0)+leading r*Rlevel r κ 0+
      ∑'n:ℕ,residual r κ n:=by
  rw [paired_sum R R1 C]
  simp_rw [pair_relation R R1 C]
  have A:=level_summable R R1 C
  have B:Summable (fun n:ℕ↦Rlevel r κ (n+1)):=(summable_nat_add_iff 1).mpr A
  rw [Summable.tsum_add ((A.sub B).mul_left _) (residual_sum R R1 C),
     tsum_mul_left,level_telescope R R1 C]
  ring
def errorConstant(r:ℝ):ℝ:=(leading r+1)*hLevel r 0+2*(1+r^2)*r/(1-r^2)
theorem grand_error{r κ:ℝ}(R:0<r)(R1:r<1)(C:0<κ):
    |grandLine r κ-leading r|≤ errorConstant r/κ:=by
  have Q1:r^2<1:=by nlinarith
  have J:0<leading r:=by unfold leading;positivity
  have T:=h_pos R 0
  have G:0<Rlevel r κ 0:=by unfold Rlevel;positivity
  have L:Rlevel r κ 0≤ 1:=by unfold Rlevel;rw [div_le_iff₀ (by positivity)];nlinarith
  have E:1-Rlevel r κ 0≤ hLevel r 0/κ:=by
    have H:0<κ+hLevel r 0:=by positivity
    have A:1-Rlevel r κ 0=hLevel r 0/(κ+hLevel r 0):=by unfold Rlevel;field_simp [H.ne'];ring
    rw [A]
    exact div_le_div_of_nonneg_left T.le C (by linarith)
  have B:0≤ 1-Rlevel r κ 0:=sub_nonneg.mpr L
  have L0:Rlevel r κ 0*(1-Rlevel r κ 0)≤ hLevel r 0/κ:=
    (mul_le_of_le_one_left B L).trans E
  have L1:0≤ Rlevel r κ 0*(1-Rlevel r κ 0):=mul_nonneg G.le B
  have L2:leading r*(1-Rlevel r κ 0)≤ leading r*(hLevel r 0/κ):=
    mul_le_mul_of_nonneg_left E J.le
  have L3:0≤ leading r*(1-Rlevel r κ 0):=mul_nonneg J.le B
  have S:=residual_total R R1 C
  rw [full_telescope R R1 C,abs_le]
  have E':errorConstant r/κ=leading r*(hLevel r 0/κ)+hLevel r 0/κ+2*(1+r^2)*r/(κ*(1-r^2)):=by
    unfold errorConstant
    field_simp [C.ne',show 1-r^2≠0 by nlinarith] <;>ring
  rw [E']
  constructor <;> nlinarith [S.1,S.2]
theorem grand_strong{r:ℝ}(R:0<r)(R1:r<1):
    Tendsto (grandLine r) atTop (𝓝 (leading r)):=by
  have H:Tendsto (fun κ:ℝ↦errorConstant r/κ) atTop (𝓝 0):=by
    simp_rw [div_eq_mul_inv]
    simpa using (tendsto_inv_atTop_zero : Tendsto (fun κ:ℝ↦κ⁻¹) atTop (𝓝 0)).const_mul (errorConstant r)
  have E:Tendsto (fun κ↦grandLine r κ-leading r) atTop (𝓝 0):=by
    apply squeeze_zero_norm' _ H
    filter_upwards [eventually_gt_atTop (0:ℝ)] with κ C
    simpa only [Real.norm_eq_abs] using grand_error R R1 C
  have V:=E.add_const (leading r)
  simpa only [sub_add_cancel,zero_add] using V
#print axioms pair_relation
#print axioms grand_error
#print axioms grand_strong
end AdS5CFT4.Localization.SchurGas
