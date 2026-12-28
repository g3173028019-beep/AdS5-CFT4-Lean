import AdS5CFT4.Localization.SchurFlavorClassicalRoot
import AdS5CFT4.Localization.SchurFlavorHilbertResidue
import AdS5CFT4.Localization.OrientifoldCartanHilbert
/-! # Independent actual classical protected-Hilbert residues
Reuse the real finite-rank B/C/D invariant ring Hilbert traces
already established. The B/C degrees are twice the U(N) degrees;
the D parity sector multiplies the B/C series by 1+z^N. Their
normalized poles agree with the one generic nonzero-root contour
residue and its respective Weyl normalization.
-/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.SchurFlavor
open OrientifoldCartan GiantExpansionDictionary GiantExpansionProduct
theorem actual_bc_hilbert{z:ℝ}(Z:0≤z)(Z1:z<1)(N:ℕ):
    hilbertProduct N z=hilbert N (z^2):=by
  have H: z^2<1:=pow_lt_one₀ Z Z1 (by decide)
  rw [measured_hilbert (sq_nonneg _) H N,poch,tail,←prod_inv_distrib]
  unfold hilbertProduct
  rw [← Fin.prod_univ_eq_prod_range]
  simp_rw [zero_add,←pow_mul]
theorem bc_hilbert_pole(N:ℕ):
    Tendsto (fun z:ℝ↦(1-z)^N*hilbertProduct N z) (𝓝[<] 1) (𝓝 ((2^N*N.factorial:ℕ):ℝ)⁻¹):=by
  have A:Tendsto (fun z:ℝ↦z^2) (𝓝[<] 1) (𝓝[<] 1):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have P:ContinuousAt (fun z:ℝ↦z^2) 1:=by fun_prop
      exact (by simpa only [one_pow] using P.tendsto : Tendsto (fun z:ℝ↦z^2) (𝓝 1) (𝓝 1)).mono_left nhdsWithin_le_nhds
    · filter_upwards [left_eventually (by norm_num:(0:ℝ)<1),self_mem_nhdsWithin] with z Z Z1
      exact (show z^2<1 from pow_lt_one₀ Z.1 Z1 (by decide : (2:ℕ)≠0))
  have H:=(actual_hilbert_residue N).comp A
  have B:Tendsto (fun z:ℝ↦((1+z)^N)⁻¹) (𝓝[<] 1) (𝓝 (((2:ℝ)^N)⁻¹)):=by
    have P:ContinuousAt (fun z:ℝ↦((1+z)^N)⁻¹) 1:=by fun_prop (disch:=positivity)
    exact (by simpa only [one_add_one_eq_two] using P.tendsto : Tendsto (fun z:ℝ↦((1+z)^N)⁻¹) (𝓝 1) (𝓝 (((2:ℝ)^N)⁻¹))).mono_left nhdsWithin_le_nhds
  have J:=B.mul H
  have E:((2:ℝ)^N)⁻¹*(N.factorial:ℝ)⁻¹=(((2^N*N.factorial:ℕ):ℝ))⁻¹:=by push_cast;rw [mul_inv]
  rw [E] at J
  apply J.congr'
  filter_upwards [left_eventually (by norm_num:(0:ℝ)<1),self_mem_nhdsWithin] with z Z Z1
  rw [actual_bc_hilbert Z.1 Z1]
  change ((1+z)^N)⁻¹*((1-z^2)^N*hilbert N (z^2))=_
  rw [show 1-z^2=(1+z)*(1-z) by ring,mul_pow]
  field_simp [show 1+z≠0 by linarith [Z.1]] <;> ring
theorem d_hilbert_pole(N:ℕ)(P:1≤N):
    Tendsto (fun z:ℝ↦(1-z)^N*((1+z^N)*hilbertProduct N z)) (𝓝[<] 1)
      (𝓝 (((2^(N-1)*N.factorial:ℕ):ℝ))⁻¹):=by
  have H:=bc_hilbert_pole N
  have A:Tendsto (fun z:ℝ↦1+z^N) (𝓝[<] 1) (𝓝 2):=by
    have P:ContinuousAt (fun z:ℝ↦1+z^N) 1:=by fun_prop
    exact (by simpa only [one_pow,one_add_one_eq_two] using P.tendsto : Tendsto (fun z:ℝ↦1+z^N) (𝓝 1) (𝓝 2)).mono_left nhdsWithin_le_nhds
  have J:=A.mul H
  have E:(2:ℝ)*(((2^N*N.factorial:ℕ):ℝ))⁻¹=(((2^(N-1)*N.factorial:ℕ):ℝ))⁻¹:=by
    push_cast
    rw [show (2:ℝ)^N=2^((N-1)+1) by congr 1;omega,pow_succ]
    field_simp <;> ring
  rw [E] at J
  exact J.congr (fun z↦by ring)
#print axioms bc_hilbert_pole
#print axioms d_hilbert_pole
end AdS5CFT4.Localization.SchurFlavor
