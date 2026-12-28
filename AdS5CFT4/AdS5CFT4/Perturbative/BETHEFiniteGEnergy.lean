import AdS5CFT4.Perturbative.BETHEFiniteGRoot
/-! # Physical long-chain readout of the actual cyclic finite-g ABA roots.
The independently realized central character gives magnon energy E;
relative to two scalar engineering dimensions γ=2(E−1). For fixed g
(and fixed positive integer mode n), L²γ→16π²g²n². This is not the
double scaling g∼L or a proof of wrapping estimates. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set Filter MagnonRep BES
open scoped Topology
set_option backward.isDefEq.respectTransparency false
def branchSpec(g G:ℝ)(L n:ℕ)(p:ℝ):Prop:=
  0<p ∧ p≤4*π*(n:ℝ)/(L:ℝ) ∧ count g L p=2*π*(n:ℝ) ∧
    root g L p ∧ |(L:ℝ)*p-2*π*(n:ℝ)|≤(4*π*(n:ℝ)*bound G)/(L:ℝ)
theorem eventual_branches(g G:ℝ)(H:|g|≤G)(n:ℕ)(N:0<n):
    ∀ᶠ L:ℕ in atTop,∃p,branchSpec g G L n p:=by
  have T:Tendsto (fun L:ℕ=>(4*π*(n:ℝ))/(L:ℝ)) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (4*π*(n:ℝ))
  have R:=radius_pos ((abs_nonneg _).trans H)
  have A:∀ᶠ L:ℕ in atTop,4*π*(n:ℝ)/(L:ℝ)<radius G:=T.eventually_lt_const R
  have B:∀ᶠ L:ℕ in atTop,2*bound G≤(L:ℝ):=(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop _
  filter_upwards [A,B,eventually_gt_atTop (0:ℕ)] with L P Q L0
  exact true_root_uniform g G H L n N L0 P.le Q
def defect(g p:ℝ):ℝ:=2*(energy g p-1)
theorem energy_actual(g p:ℝ):
    defect g p=32*g^2*Real.sin (p/2)^2/(energy g p+1):=by
  have E:energy g p^2=1+16*g^2*Real.sin (p/2)^2:=by unfold energy;rw [Real.sq_sqrt (by positivity)]
  have h:0<energy g p+1:=by linarith [energy_ge_one g p]
  unfold defect
  rw [eq_div_iff h.ne']
  nlinarith
/-- Any choice of roots satisfying the actual uniform construction
has this unique leading energy, without an assumption of uniqueness
of the full nonlinear quantization at all momenta. -/
theorem true_branch_energy(g G:ℝ)(n:ℕ)(p:ℕ→ℝ)
    (H:∀ᶠ L:ℕ in atTop,branchSpec g G L n (p L)):
    Tendsto (fun L:ℕ=>(L:ℝ)^2*defect g (p L)) atTop (𝓝 (16*π^2*g^2*(n:ℝ)^2)):=by
  have T (C:ℝ):Tendsto (fun L:ℕ=>C/(L:ℝ)) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  have A:Tendsto p atTop (𝓝 0):=by
    apply squeeze_zero' _ _ (T (4*π*(n:ℝ)))
    · filter_upwards [H] with L E;exact E.1.le
    · filter_upwards [H] with L E;exact E.2.1
  have B:Tendsto (fun L:ℕ=>(L:ℝ)*p L) atTop (𝓝 (2*π*(n:ℝ))):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) _ (T (4*π*(n:ℝ)*bound G))
    filter_upwards [H] with L E
    exact E.2.2.2.2
  have Q:Tendsto (fun L:ℕ=>p L/2) atTop (𝓝[≠] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using A.div_const 2
    · filter_upwards [H] with L E
      exact (div_pos E.1 (by norm_num)).ne'
  have S:=Real.tendsto_sin_div_nhdsNE_zero.comp Q
  have W:Tendsto (fun L:ℕ=>(L:ℝ)*Real.sin (p L/2)) atTop (𝓝 (π*(n:ℝ))):=by
    have D:=((B.div_const 2).mul S)
    have R:2*π*(n:ℝ)/2*1=π*(n:ℝ):=by ring
    rw [R] at D
    apply D.congr'
    filter_upwards [H] with L E
    change (L:ℝ)*p L / 2 * (Real.sin (p L/2)/(p L/2))=_
    field_simp [E.1.ne']
  have E:Continuous (energy g):=by unfold energy;fun_prop
  have U:Tendsto (fun L:ℕ=>energy g (p L)+1) atTop (𝓝 (2:ℝ)):=by
    simpa [energy,show (1:ℝ)+1=2 by norm_num] using (E.continuousAt.tendsto.comp A).add_const 1
  have P: Tendsto (fun L:ℕ=>(32*g^2)*((L:ℝ)*Real.sin (p L/2))^2/(energy g (p L)+1)) atTop
      (𝓝 ((32*g^2)*(π*(n:ℝ))^2/2)):=((W.pow 2).const_mul _).div U (by norm_num)
  rw [show 32*g^2*(π*(n:ℝ))^2/2=16*π^2*g^2*(n:ℝ)^2 by ring] at P
  apply P.congr'
  filter_upwards with L
  rw [energy_actual]
  ring
/-- Some real sequence of nonzero physical cyclic ABA roots realizes
the limit at every fixed finite coupling. -/
theorem actual_integer_energy(g G:ℝ)(H:|g|≤G)(n:ℕ)(N:0<n):
    ∃p:ℕ→ℝ,(∀ᶠ L:ℕ in atTop,branchSpec g G L n (p L)) ∧
      Tendsto (fun L:ℕ=>(L:ℝ)^2*defect g (p L)) atTop (𝓝 (16*π^2*g^2*(n:ℝ)^2)):=by
  classical
  let p:ℕ→ℝ:=fun L=>if E:∃q,branchSpec g G L n q then Classical.choose E else 0
  have T:∀ᶠ L:ℕ in atTop,branchSpec g G L n (p L):=by
    filter_upwards [eventual_branches g G H n N] with L E
    unfold p
    rw [dif_pos E]
    exact Classical.choose_spec E
  exact ⟨p,T,true_branch_energy g G n p T⟩
end AdS5CFT4.Perturbative.BetheFiniteG
#print axioms AdS5CFT4.Perturbative.BetheFiniteG.actual_integer_energy
