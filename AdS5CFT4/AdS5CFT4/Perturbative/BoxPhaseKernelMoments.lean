import AdS5CFT4.Perturbative.BoxPhaseLogMoments
import Mathlib.MeasureTheory.Integral.Prod
import AdS5CFT4.Perturbative.TwistTwoHarmonicTail

/-! Actual real parameter box kernel K(y,z)=1/(1-yz)
after z=1-t in the Euler representative of the one-loop
three-particle matrix element. Its endpoint mass and the
three log insertions have absolutely integrable geometric
decompositions (not formal singular series). -/
noncomputable section
namespace AdS5CFT4.Perturbative.BoxPhase
open Real Set Filter MeasureTheory
open scoped Topology
open TwistTwo (pos pos_pos H Z)

def K (p:ℝ×ℝ) := 1/(1-p.1*p.2)
def kmode (f:ℝ→ℝ) (n:ℕ) (p:ℝ×ℝ) := (p.1^n*f p.1)*p.2^n

theorem pair_domain : ∀ᵐp:ℝ×ℝ ∂(μ.prod μ),p.1∈Ioo 0 1 ∧ p.2∈Ioo 0 1:=by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y Y
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z Z
  exact ⟨Y,Z⟩

theorem K_pos (p:ℝ×ℝ) (Y:p.1∈Ioo 0 1) (W:p.2∈Ioo 0 1):0<K p:=by
  unfold K
  exact one_div_pos.mpr (sub_pos.mpr ((mul_le_of_le_one_left W.1.le Y.2.le).trans_lt W.2))

theorem weighted_geometric (f:ℝ→ℝ) (p:ℝ×ℝ) (Y:p.1∈Ioo 0 1) (W:p.2∈Ioo 0 1):
    HasSum (fun n=>kmode f n p) (f p.1*K p):=by
  have P:|p.1*p.2|<1:=by
    rw [abs_of_pos (mul_pos Y.1 W.1)]
    exact (mul_le_of_le_one_left W.1.le Y.2.le).trans_lt W.2
  have T:=(hasSum_geometric_of_abs_lt_one P).mul_left (f p.1)
  unfold K kmode
  simp_rw [mul_pow] at T
  convert T using 1 <;> first | (funext n;ring) | ring

theorem weighted_exact (f:ℝ→ℝ) (P:∀y∈Ioo (0:ℝ) 1,0≤f y)
    (L:∀n:ℕ,Integrable (fun y:ℝ=>y^n*f y) μ)
    (S:Summable (fun n:ℕ=>(∫y:ℝ,y^n*f y ∂μ)/pos n)):
    (∫p,f p.1*K p ∂(μ.prod μ))=∑'n:ℕ,(∫y:ℝ,y^n*f y ∂μ)/pos n := by
  have I (n:ℕ):Integrable (kmode f n) (μ.prod μ):=(L n).mul_prod (power_L1 n)
  have E(n:ℕ):(∫p,kmode f n p ∂(μ.prod μ))=(∫y:ℝ,y^n*f y ∂μ)/pos n:=by
    unfold kmode
    rw [integral_prod_mul (fun y:ℝ=>y^n*f y) (fun z:ℝ=>z^n),power_mass]
    ring
  have N(n:ℕ):(∫p,‖kmode f n p‖ ∂(μ.prod μ))=(∫y:ℝ,y^n*f y ∂μ)/pos n:=by
    rw [←E]
    apply integral_congr_ae
    filter_upwards [pair_domain] with p hp
    exact Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hp.1.1.le _) (P p.1 hp.1)) (pow_nonneg hp.2.1.le _))
  have A:(fun p=>f p.1*K p)=ᵐ[μ.prod μ] fun p=>∑'n,kmode f n p:=by
    filter_upwards [pair_domain] with p hp
    exact (weighted_geometric f p hp.1 hp.2).tsum_eq.symm
  have T:Summable (fun n=>∫p,‖kmode f n p‖ ∂(μ.prod μ)):=by simp_rw [N];exact S
  rw [integral_congr_ae A,←integral_tsum_of_summable_integral_norm I T]
  simp_rw [E]

theorem actual_K_mass : (∫p,K p ∂(μ.prod μ))=Z 2:=by
  have S:Summable (fun n:ℕ=>(∫y:ℝ,y^n*(1:ℝ) ∂μ)/pos n):=by
    simp only [mul_one,power_mass]
    convert TwistTwo.powers_summable (p:=2) (by decide) using 1
    funext n
    ring
  have H:=weighted_exact (fun _=>1) (fun _ _=>zero_le_one)
    (fun n=>by simpa using power_L1 n) S
  simp only [one_mul,mul_one,power_mass] at H
  rw [H]
  unfold Z
  apply tsum_congr
  intro n
  ring

theorem actual_K_L1 : Integrable K (μ.prod μ):=by
  apply Integrable.of_integral_ne_zero
  rw [actual_K_mass]
  unfold Z
  exact (Summable.tsum_pos (TwistTwo.powers_summable (p:=2) (by decide))
    (fun n=>by positivity [pos_pos n]) 0 (by norm_num [pos])).ne'

theorem actual_K_log_y :
    (∫p,(-log p.1)*K p ∂(μ.prod μ))=Z 3:=by
  have S:Summable (fun n:ℕ=>(∫y:ℝ,y^n*(-log y) ∂μ)/pos n):=by
    simp_rw [log_y_mass]
    convert TwistTwo.powers_summable (p:=3) (by decide) using 1
    funext n;ring
  have H:=weighted_exact (fun y=>-log y)
    (fun y hy=>(neg_nonneg.mpr (Real.log_neg hy.1 hy.2).le)) log_y_L1 S
  rw [H]
  unfold Z
  apply tsum_congr
  intro n
  rw [log_y_mass]
  ring

theorem actual_K_log_one :
    (∫p,(-log (1-p.1))*K p ∂(μ.prod μ))=2*Z 3:=by
  have E(n:ℕ):(∫y:ℝ,y^n*(-log (1-y)) ∂μ)/pos n=TwistTwo.R n:=by
    rw [log_one_mass]
    unfold TwistTwo.R
    ring
  have S:Summable (fun n:ℕ=>(∫y:ℝ,y^n*(-log (1-y)) ∂μ)/pos n):=by simp_rw [E];exact TwistTwo.R_summable
  have T:=weighted_exact (fun y=> -log (1-y))
    (fun y hy=>neg_nonneg.mpr (Real.log_neg (by linarith [hy.2]) (by linarith [hy.1])).le) log_one_L1 S
  rw [T]
  simp_rw [E]
  have A:=TwistTwo.row_readout TwistTwo.one_abs
  have B:(∑'n,TwistTwo.R n)=TwistTwo.T TwistTwo.one TwistTwo.one:=by simpa [TwistTwo.one] using A.tsum_eq
  rw [B,TwistTwo.T00_total]

theorem actual_K_log_z :
    (∫p,(-log (1-p.2))*K p ∂(μ.prod μ))=2*Z 3:=by
  rw [←actual_K_log_one,←integral_prod_swap]
  apply integral_congr_ae
  exact Eventually.of_forall (fun p=>by unfold K;dsimp;rw [mul_comm p.2 p.1])

#print axioms actual_K_mass
#print axioms actual_K_log_y
#print axioms actual_K_log_one
#print axioms actual_K_log_z
end AdS5CFT4.Perturbative.BoxPhase
