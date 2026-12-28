import AdS5CFT4.Localization.SchurGasHalfSums
/-! # Discrete grand-canonical Schur line Fermi-edge sum
Source arXiv:1510.02480 Eq.(3.2),(3.5): the fundamental pair
grand insertion is the explicit trace R−R R_+.
Verify the genuine summable discrete expression on both Fermi
edges, rather than replacing the sum with a continuum integral.
Its actual large-fugacity limit is checked in a later leaf;
the physical grand line identity and canonical ensemble limit
are kept distinct.
-/
noncomputable section
open Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.SchurGas
def fermi(r κ:ℝ)(p:ℤ):ℝ:=κ*lambda r p/(1+κ*lambda r p)
def edge(r κ:ℝ)(p:ℤ):ℝ:=fermi r κ p*(1-fermi r κ (p+1))
def grandLine(r κ:ℝ):ℝ:=∑'p:ℤ,edge r κ p
def aLevel(r:ℝ)(n:ℕ):ℝ:=r^(2*n+1)
def hLevel(r:ℝ)(n:ℕ):ℝ:=aLevel r n+(aLevel r n)⁻¹
def Rlevel(r κ:ℝ)(n:ℕ):ℝ:=κ/(κ+hLevel r n)
def pairEdge(r κ:ℝ)(n:ℕ):ℝ:=
  Rlevel r κ n*(1-Rlevel r κ (n+1))+Rlevel r κ (n+1)*(1-Rlevel r κ n)

theorem fermi_bounds{r κ:ℝ}(R:0<r)(C:0<κ)(p:ℤ):
    0≤ fermi r κ p ∧ fermi r κ p≤ 1 ∧ fermi r κ p≤ κ*lambda r p:=by
  have T:0<lambda r p:=positive R p
  have H:0<1+κ*lambda r p:=by positivity
  unfold fermi
  refine ⟨by positivity,(div_le_iff₀ H).mpr (by ring_nf;linarith),?_⟩
  exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))
theorem fermi_sym(r κ:ℝ)(p:ℤ):fermi r κ (1-p)=fermi r κ p:=by unfold fermi;rw [even_pair]
theorem a_pos{r:ℝ}(R:0<r)(n:ℕ):0<aLevel r n:=by unfold aLevel;positivity
theorem h_pos{r:ℝ}(R:0<r)(n:ℕ):0<hLevel r n:=by unfold hLevel;exact add_pos (a_pos R n) (inv_pos.mpr (a_pos R n))
theorem lambda_level{r:ℝ}(R:0<r)(n:ℕ):lambda r (↑(n+1):ℤ)=(hLevel r n)⁻¹:=by
  unfold lambda hLevel aLevel
  rw [level_nat_succ,show 2*(2*n+1)=(2*n+1)*2 by omega,pow_mul]
  -- Rewrite power order directly; use positive denominator and a=r^(2n+1).
  have H:0<r^(2*n+1):=by positivity
  have J:0<1+(r^(2*n+1))^2:=by positivity
  have K:0<r^(2*n+1)+(r^(2*n+1))⁻¹:=by positivity
  field_simp [H.ne',J.ne',K.ne'] <;>ring
theorem Rlevel_true{r κ:ℝ}(R:0<r)(C:0<κ)(n:ℕ):
    fermi r κ (↑(n+1):ℤ)=Rlevel r κ n:=by
  unfold fermi Rlevel
  rw [lambda_level R]
  have H:=h_pos R n
  have J:0<1+κ*(hLevel r n)⁻¹:=by positivity
  have K:0<κ+hLevel r n:=by positivity
  field_simp [H.ne',J.ne',K.ne'] <;>ring
theorem Rlevel_negative{r κ:ℝ}(R:0<r)(C:0<κ)(n:ℕ):
    fermi r κ (-(n:ℤ))=Rlevel r κ n:=by
  rw [←fermi_sym r κ (-(n:ℤ)),show 1- -(n:ℤ)= (↑(n+1):ℤ) by push_cast;ring,Rlevel_true R C]
theorem level_summable{r κ:ℝ}(R:0<r)(R1:r<1)(C:0<κ):
    Summable (Rlevel r κ):=by
  have A:Summable (fun n:ℕ↦aLevel r n):=by
    unfold aLevel;simp_rw [pow_add,pow_mul,pow_one]
    exact (summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith)).mul_right r
  refine Summable.of_nonneg_of_le (fun n↦div_nonneg C.le (add_pos C (h_pos R n)).le) (fun n↦?_) (A.mul_left κ)
  have H:=fermi_bounds R C (↑(n+1):ℤ)
  rw [←Rlevel_true R C]
  apply H.2.2.trans
  apply mul_le_mul_of_nonneg_left _ C.le
  exact (weight_bound R _).trans_eq (by rw [level_nat_succ,aLevel])
theorem edge_summable{r κ:ℝ}(R:0<r)(R1:r<1)(C:0<κ):Summable (edge r κ):=by
  refine Summable.of_nonneg_of_le ?_ ?_ ((weight_summable R R1).mul_left κ)
  · intro p
    exact mul_nonneg (fermi_bounds R C p).1 (sub_nonneg.mpr (fermi_bounds R C (p+1)).2.1)
  · intro p
    unfold edge
    exact (mul_le_of_le_one_right (fermi_bounds R C p).1 (by linarith [(fermi_bounds R C (p+1)).1])).trans (fermi_bounds R C p).2.2
theorem paired_sum{r κ:ℝ}(R:0<r)(R1:r<1)(C:0<κ):
    grandLine r κ=Rlevel r κ 0*(1-Rlevel r κ 0)+∑'n:ℕ,pairEdge r κ n:=by
  have S:=edge_summable R R1 C
  have P:Summable (fun n:ℕ↦edge r κ (n:ℤ)):=S.comp_injective Int.ofNat_injective
  have M:Summable (fun n:ℕ↦edge r κ (-(↑n+1:ℤ))):=
    S.comp_injective (fun i j E↦by omega)
  unfold grandLine
  rw [←tsum_nat_add_neg_add_one S,Summable.tsum_add P M]
  rw [←P.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one]
  rw [add_assoc,←Summable.tsum_add ((summable_nat_add_iff 1).mpr P) M]
  have Z:edge r κ 0=Rlevel r κ 0*(1-Rlevel r κ 0):=by
    have H0:=Rlevel_negative R C 0
    have H1:=Rlevel_true R C 0
    norm_num at H0 H1
    unfold edge
    norm_num
    rw [H0,H1]
  have E:∀n:ℕ,edge r κ (↑(n+1):ℤ)+edge r κ (-(↑n+1:ℤ))=pairEdge r κ n:=by
    intro n
    unfold edge pairEdge
    rw [show -(↑n+1:ℤ)= -(↑(n+1):ℤ) by push_cast;ring,Rlevel_true R C,Rlevel_negative R C,
      show (↑(n+1):ℤ)+1=(↑(n+1+1):ℤ) by push_cast;ring,
      show -(↑(n+1):ℤ)+1= -(n:ℤ) by push_cast;ring,
      Rlevel_true R C,Rlevel_negative R C]
  change edge r κ 0+(∑'n:ℕ,(edge r κ (↑(n+1):ℤ)+edge r κ (-(↑n+1:ℤ))))=_
  rw [Z]
  simp_rw [E]
#print axioms edge_summable
#print axioms paired_sum
end AdS5CFT4.Localization.SchurGas
