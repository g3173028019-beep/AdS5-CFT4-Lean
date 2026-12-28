import AdS5CFT4.Localization.SchurFlavorResidue
import AdS5CFT4.Localization.GiantExpansionDictionary
/-! # Independent actual half-BPS Hilbert pole normalization
The previously derived trace-sector Hilbert series is exactly the
finite product over generators of charges 1,...,N. Its normalized
pole is 1/N!, independently of the refined Schur integral. The
trace-free Hilbert product drops the charge-one generator.
-/
noncomputable section
open Filter Finset Real
open scoped Topology
namespace AdS5CFT4.Localization.SchurFlavor
open GiantExpansionProduct GiantExpansionDictionary
def geomFactor(z:ℝ)(j:ℕ):ℝ:=∑r∈range (j+1),z^r
theorem geom_factor_one(j:ℕ):geomFactor 1 j=(j+1:ℕ):=by simp [geomFactor]
@[fun_prop] theorem geom_factor_cont(j:ℕ):Continuous (fun z:ℝ↦geomFactor z j):=by unfold geomFactor;fun_prop
theorem geom_factor_mul(z:ℝ)(j:ℕ):(1-z)*geomFactor z j=1-z^(j+1):=by
  unfold geomFactor
  rw [←neg_sub z 1,neg_mul,mul_comm,geom_sum_mul]
  ring
theorem poch_factor(z:ℝ)(N:ℕ):poch z N=(1-z)^N*∏j∈range N,geomFactor z j:=by
  unfold poch tail
  simp only [zero_add]
  simp_rw [←geom_factor_mul,prod_mul_distrib,prod_const,card_range]
theorem geom_product_one(N:ℕ):(∏j∈range N,geomFactor 1 j)=(N.factorial:ℝ):=by
  simp_rw [geom_factor_one]
  exact_mod_cast (Nat.factorial_eq_prod_range_add_one N).symm
theorem hilbert_scaled_formula{z:ℝ}(Z:0≤z)(Z1:z<1)(N:ℕ):
    (1-z)^N*hilbert N z=(∏j∈range N,geomFactor z j)⁻¹:=by
  rw [measured_hilbert Z Z1,poch_factor,mul_inv_rev,←mul_assoc,mul_comm ((1-z)^N),mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt Z1))),mul_one]
theorem actual_hilbert_residue(N:ℕ):
    Tendsto (fun z:ℝ↦(1-z)^N*hilbert N z) (𝓝[<] 1) (𝓝 ((N.factorial:ℝ)⁻¹)):=by
  have H:Tendsto (fun z:ℝ↦∏j∈range N,geomFactor z j) (𝓝 1) (𝓝 (∏j∈range N,geomFactor 1 j)):=tendsto_finsetProd (range N) (fun j _↦(geom_factor_cont j).continuousAt.tendsto)
  rw [geom_product_one] at H
  have J:=H.inv₀ (show (N.factorial:ℝ)≠0 by positivity)
  apply (J.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [left_eventually (by norm_num: (0:ℝ)<1),self_mem_nhdsWithin] with z Z Z1
  exact (hilbert_scaled_formula Z.1 Z1 N).symm
def hilbertSU(N:ℕ)(z:ℝ):ℝ:=(1-z)*hilbert N z
theorem actual_hilbert_su_residue{N:ℕ}(N1:1≤N):
    Tendsto (fun z:ℝ↦(1-z)^(N-1)*hilbertSU N z) (𝓝[<] 1) (𝓝 ((N.factorial:ℝ)⁻¹)):=by
  apply (actual_hilbert_residue N).congr
  intro z
  unfold hilbertSU
  rw [←mul_assoc,←pow_succ,show N-1+1=N by omega]
#print axioms actual_hilbert_residue
#print axioms actual_hilbert_su_residue
end AdS5CFT4.Localization.SchurFlavor
