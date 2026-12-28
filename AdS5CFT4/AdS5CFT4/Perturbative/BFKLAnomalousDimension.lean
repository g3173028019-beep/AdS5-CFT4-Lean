import AdS5CFT4.Perturbative.BFKLCollinearPoles
import AdS5CFT4.Perturbative.SL2MellinSpin
/-! # The BFKL pole and the independent twist-two light-ray pole

At leading logarithmic order b=λ/(4π²ω)=1/χ(γ) and the collinear
anomalous dimension has the convention Γ=−2γ. We derive the leading
residue and the first nonzero nonlinear LL coefficient from the *measured*
dipole characteristic, including the vanishing second and third powers.
We separately compare to the actual even-signature SL(2) light-ray kernel.
This is not an all-coupling inversion or an independent four-loop DGLAP
diagram evaluation. See Kotikov et al., arXiv:0704.3586, (1.6)–(1.8). -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge.Collinear
open Real Filter MeasureTheory Set
open scoped Topology
set_option linter.unusedSimpArgs false

def err3 (γ:ℝ) (n:ℕ):=stripBand (level n) γ-2*γ^2*Konishi.zTerm 3 n
theorem coefficient_bounds {γ:ℝ} (G:0<γ) (H:γ<1/2) (n:ℕ):
    0≤err3 γ n ∧ err3 γ n≤3*γ^4*Konishi.zTerm 5 n:=by
  let h:=level n;have H1:1≤h:=by unfold h level;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have A:0<h^2-γ^2:=by nlinarith [sq_nonneg (h-1),mul_pos G (sub_pos.mpr H)]
  have F:err3 γ n=2*γ^4/(h^3*(h^2-γ^2)):=by
    change 2*γ^2/(h*(h^2-γ^2))-2*γ^2*(1/h^3)=_;field_simp [show h≠0 by linarith,A.ne'];ring
  rw [F];constructor
  · positivity
  · change _≤3*γ^4*(1/h^5)
    have B:2*h^2≤3*(h^2-γ^2):=by nlinarith [sq_nonneg (h-1),mul_pos G (sub_pos.mpr H)]
    field_simp [show 0<h by linarith,A];nlinarith only [B]

theorem near_collinear {γ:ℝ} (G:0<γ) (H:γ<1/2):
    0≤stripCoeff γ-1/γ-2*Konishi.zeta 3*γ^2 ∧
    stripCoeff γ-1/γ-2*Konishi.zeta 3*γ^2≤3*Konishi.zeta 5*γ^4:=by
  have A:=((bands_sum G (by linarith)).hasSum).sub ((Konishi.zsum (s:=3) (by norm_num)).mul_left (2*γ^2))
  have A':HasSum (err3 γ) ((∑'n,stripBand (level n) γ)-2*γ^2*Konishi.zeta 3):=A
  have B:0≤∑'n,err3 γ n:=tsum_nonneg (fun n=>(coefficient_bounds G H n).1)
  have C: (∑'n,err3 γ n)≤3*γ^4*Konishi.zeta 5:=by
    rw [←((Konishi.zsum (s:=5) (by norm_num)).mul_left (3*γ^4)).tsum_eq]
    exact A'.summable.tsum_le_tsum (fun n=>(coefficient_bounds G H n).2) (((Konishi.zsum (s:=5) (by norm_num)).mul_left (3*γ^4)).summable)
  rw [A'.tsum_eq] at B C;unfold stripCoeff;constructor <;>linarith

private theorem strip_eventually:∀ᶠ γ in 𝓝[>] (0:ℝ),0<γ ∧ γ<1/2:=by
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (by norm_num:0<(1/2:ℝ))).filter_mono nhdsWithin_le_nhds] with γ a b;exact ⟨a,b⟩

theorem first_correction:
    Tendsto (fun γ=> (stripCoeff γ-1/γ)/γ^2) (𝓝[>] 0) (𝓝 (2*Konishi.zeta 3)):=by
  let b:=2*Konishi.zeta 3;let c:=3*Konishi.zeta 5
  have L:Tendsto (fun γ:ℝ=>c*γ^2) (𝓝[>] 0) (𝓝 0):=by
    have C:Continuous (fun x:ℝ=>c*x^2):=by fun_prop
    simpa using (C.continuousAt (x:=0)).continuousWithinAt.tendsto (s:=Ioi 0)
  have K:Tendsto (fun γ=> (stripCoeff γ-1/γ)/γ^2-b) (𝓝[>] 0) (𝓝 0):=by
    apply squeeze_zero' _ _ L
    · filter_upwards [strip_eventually] with γ h
      have A:(stripCoeff γ-1/γ)/(γ^2)≥b:=by
        apply (le_div_iff₀ (sq_pos_of_pos h.1)).mpr;unfold b;linarith [(near_collinear h.1 h.2).1]
      linarith
    · filter_upwards [strip_eventually] with γ h
      apply (sub_le_iff_le_add).mpr;apply (div_le_iff₀ (sq_pos_of_pos h.1)).mpr;unfold b c;linarith [(near_collinear h.1 h.2).2]
  have Q:=K.add_const b
  convert Q using 1 <;>first | (funext x;ring) | (dsimp [b];ring)

theorem residue :Tendsto (fun γ=>γ*stripCoeff γ) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have U:Tendsto (fun γ:ℝ=>γ^3) (𝓝[>] 0) (𝓝 0):=by
    simpa using ((show Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).pow 3)
  have A:=(U.mul first_correction).add_const 1
  norm_num only [zero_mul,zero_add] at A
  apply A.congr';filter_upwards [strip_eventually] with γ h;field_simp [h.1.ne'];ring

def ratio (γ:ℝ):=(stripCoeff γ)⁻¹

theorem physical_inverse:
    Tendsto (fun γ=> (-2*γ+2*ratio γ)/(ratio γ)^4) (𝓝[>] 0) (𝓝 (-4*Konishi.zeta 3)):=by
  have U:=(first_correction.mul (residue.pow 3)).const_mul (-2)
  have W:-2*(2*Konishi.zeta 3*1^3)= -4*Konishi.zeta 3:=by ring
  rw [W] at U;apply U.congr';filter_upwards [strip_eventually] with γ h
  have A:0≤∑'n,stripBand (level n) γ:=tsum_nonneg (fun n=>(bands_range h.1 (by linarith) n).1)
  have S:0<stripCoeff γ:=add_pos_of_pos_of_nonneg (one_div_pos.mpr h.1) A
  unfold ratio;field_simp [S.ne',h.1.ne'];ring

/-- Compare the same coefficient g=λ/(4π²), not the high-spin cusp or the
protected Δ=4 stress anchor. The BFKL statement is parametrized on the
physical real Mellin branch; the independent DGLAP pole uses actual spin. -/
theorem common_spin_one_residue (lam:ℝ):
    Tendsto (fun γ=> (-2)*(lam/(4*π^2))*(γ*stripCoeff γ)) (𝓝[>] 0) (𝓝 (-(lam/(2*π^2)))) ∧
    Tendsto (fun w=>w*SL2.Mellin.continued lam (w-1)) (𝓝[>] 0) (𝓝 (-(lam/(2*π^2)))):=by
  refine ⟨?_,SL2.Mellin.light_ray_pole lam⟩
  convert residue.const_mul ((-2)*(lam/(4*π^2))) using 1;ring

end AdS5CFT4.Perturbative.Regge.Collinear
#print axioms AdS5CFT4.Perturbative.Regge.Collinear.physical_inverse
#print axioms AdS5CFT4.Perturbative.Regge.Collinear.common_spin_one_residue
