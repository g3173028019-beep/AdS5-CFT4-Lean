import AdS5CFT4.Perturbative.HubbardBoundWave
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Actual square summability on the relative integer line,
including both orientations and the coincident site exactly
once. BDS anomalous dimension uses the source normalization
g_RSS² E; set g_RSS=√2 g with our g²=λ/(16π²). -/
noncomputable section
namespace AdS5CFT4.Perturbative.Hubbard
open Real

theorem wave_geometric (r:ℝ)(j:ℤ):(wave r j)^2=(r^2)^j.natAbs:=by
  unfold wave;rw [←pow_mul,←pow_mul,mul_comm]

theorem wave_summable {r:ℝ}(R:0<r)(S:r<1):
    Summable (fun j:ℤ=>(wave r j)^2):=by
  simp only [wave_geometric,summable_int_iff_summable_nat_and_neg,Int.natAbs_neg,Int.natAbs_natCast]
  have H:Summable (fun n:ℕ=>(r^2)^n):=summable_geometric_of_lt_one (by positivity) (by nlinarith)
  exact ⟨H,H⟩

theorem actual_relative_norm {r:ℝ}(R:0<r)(S:r<1):
    ∑'j:ℤ,(wave r j)^2=(1+r^2)/(1-r^2):=by
  have H:Summable (fun n:ℕ=>(r^2)^n):=summable_geometric_of_lt_one (by positivity) (by nlinarith)
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun j=>by simp [wave]) (wave_summable R S)]
  rw [show (wave r 0)^2=1 by simp [wave]]
  have P:(∑'n:ℕ+,(wave r (n:ℤ))^2)= (r^2)*(1-r^2)⁻¹:=by
    simp only [wave_geometric,Int.natAbs_natCast]
    rw [tsum_pnat_eq_tsum_succ]
    simp_rw [pow_succ]
    rw [tsum_mul_right,tsum_geometric_of_lt_one (by positivity) (by nlinarith)]
    ring
  rw [P,show r^2*(1-r^2)⁻¹=r^2/(1-r^2) by rw [div_eq_mul_inv]]
  have T:1-r^2≠0:=by nlinarith
  apply (eq_div_iff T).2
  rw [nsmul_eq_mul,add_mul,one_mul,mul_assoc,div_mul_cancel₀ _ T]
  ring

theorem actual_bound_norm {b U:ℝ}(B:0<b)(V:0<U):
    Summable (fun j:ℤ=>‖bound b U j‖^2) ∧
      ∑'j:ℤ,‖bound b U j‖^2=(1+(rho b U)^2)/(1-(rho b U)^2):=by
  obtain ⟨R,S⟩:=rho_interval B V
  have E:∀j:ℤ,‖bound b U j‖^2=(wave (rho b U) j)^2:=by
    intro j
    unfold bound
    rw [Complex.norm_real,Real.norm_eq_abs, sq_abs]
  simp_rw [E]
  exact ⟨wave_summable R S,actual_relative_norm R S⟩

def rss_t(g:ℝ):ℝ:=1/(2*g)
def rss_U(g:ℝ):ℝ:=1/(2*g^2)
def bdsEnergy(g p:ℝ):ℝ:=sqrt (1+16*g^2*(sin (p/2))^2)-1

theorem measured_bds(g p:ℝ)(G:0<g):
    energy (hopping p (rss_t g)) (rss_U g)/(rss_U g)=bdsEnergy g p:=by
  let b:=hopping p (rss_t g)
  let U:=rss_U g
  have B:b=sin (p/2)/g:=by unfold b hopping rss_t;field_simp [G.ne']
  have V:0<U:=by unfold U rss_U; positivity
  have P:0≤gap b U/U:=by unfold gap;positivity
  have E:(gap b U/U)^2=1+16*g^2*(sin (p/2))^2:=by
    rw [div_pow,gap_sq,B]
    unfold U rss_U
    field_simp [G.ne'] <;>ring
  change energy b U/U=bdsEnergy g p
  unfold energy bdsEnergy
  rw [←E,Real.sqrt_sq P,sub_div,div_self V.ne']

theorem bds_zero(g:ℝ):bdsEnergy g 0=0:=by simp [bdsEnergy]

/-- Exponential spatial tail from the measured binding
ratio rather than formal imaginary momenta. -/
theorem rho_weak_bound {b U:ℝ}(B:0<b)(V:0<U):rho b U≤b/U:=by
  have H:=gap_sq b U
  have P:=gap_pos B V
  have D:U≤gap b U:=by
    by_contra! N
    have T:=mul_pos (sub_pos.mpr N) (add_pos V P)
    nlinarith [sq_pos_of_pos B]
  unfold rho
  apply (div_le_div_iff₀ (by positivity) V).2
  nlinarith [mul_nonneg B.le (sub_nonneg.mpr D)]

theorem finite_winding_bound(g p:ℝ)(G:0<g)(P:0<sin (p/2))(L:ℕ):
    (rho (hopping p (rss_t g)) (rss_U g))^(2*L)≤
      (2*g*sin (p/2))^(2*L):=by
  have BT:0<hopping p (rss_t g):=by unfold hopping rss_t;positivity
  have U:0<rss_U g:=by unfold rss_U;positivity
  have H:hopping p (rss_t g)/rss_U g=2*g*sin (p/2):=by
    unfold hopping rss_t rss_U;field_simp [G.ne'] <;>ring
  apply pow_le_pow_left₀ (rho_interval BT U).1.le
  rw [←H]
  exact rho_weak_bound BT U

#print axioms actual_bound_norm
#print axioms measured_bds
#print axioms finite_winding_bound
end AdS5CFT4.Perturbative.Hubbard
