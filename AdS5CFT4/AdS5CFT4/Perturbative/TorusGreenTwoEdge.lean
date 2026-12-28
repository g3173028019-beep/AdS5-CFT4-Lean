import AdS5CFT4.Perturbative.TorusGreenHilbert

/-! The actual two-edge toroidal Green graph: the square of the
real L² Green field is integrable and its normalized worldsheet
integral is the weight-two Eisenstein lattice series. Reality
is proved by conjugating and reindexing the convergent Hilbert
series, not by assuming pointwise absolute series convergence. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Complex Real MeasureTheory Filter Finset EisensteinSeries
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace Topology

theorem green_norm_sq(z:ℍ):‖green z‖^2=∑'k,‖greenCoeff z k‖^2:=by
  have P(s:Finset Labels):‖∑k∈s,greenCoeff z k • waveLp k‖^2=∑k∈s,‖greenCoeff z k‖^2:=by
    simpa only [LinearIsometry.toSpanSingleton_apply] using
      wave_orthonormal.orthogonalFamily.norm_sum (greenCoeff z) s
  have T:Tendsto (fun s:Finset Labels=>∑k∈s,greenCoeff z k • waveLp k) atTop (𝓝 (green z)):=
    (green_summable z).hasSum
  have U:=T.norm.pow 2
  simp_rw [P] at U
  exact tendsto_nhds_unique U (green_coefficient_summable z).hasSum

theorem green_norm_integral(z:ℍ):(∫p,‖green z p‖^2 ∂cell)=‖green z‖^2:=by
  have H:=inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (green z)
  rw [MeasureTheory.L2.inner_def] at H
  simp only [inner_self_eq_norm_sq_to_K] at H
  apply Complex.ofReal_injective
  calc (((∫p,‖green z p‖^2 ∂cell):ℝ):ℂ)=(∫p,((‖green z p‖^2:ℝ):ℂ) ∂cell):=integral_complex_ofReal.symm
       _=(∫p,(‖green z p‖:ℂ)^2 ∂cell):=by simp only [Complex.ofReal_pow]
       _=(‖green z‖:ℂ)^2:=H
       _=((‖green z‖^2:ℝ):ℂ):=(Complex.ofReal_pow _ _).symm

def greenGraphTwo(z:ℍ):ℝ:=(z.im/Real.pi)^2*(∑' k:Labels,‖eisSummand 4 k z‖)

theorem two_edge_norm_graph(z:ℍ):(∫p,‖green z p‖^2 ∂cell)=greenGraphTwo z:=by
  rw [green_norm_integral,green_norm_sq]
  simp_rw [coefficient_square]
  rw [tsum_mul_left]
  rfl

theorem coefficient_neg(z:ℍ)(k:Labels):greenCoeff z (-k)=greenCoeff z k:=by
  unfold greenCoeff latticeNorm
  simp only [Pi.neg_apply,Int.cast_neg]
  rw [show -(k 0:ℂ)*(z:ℂ)+ -(k 1:ℂ)=-((k 0:ℂ)*(z:ℂ)+k 1) by ring,norm_neg]

theorem wave_neg(k:Labels)(p:ℝ×ℝ):conj (wave k p)=wave (-k) p:=by
  unfold wave
  simp only [mode_formula,←Complex.exp_conj,map_mul,map_sub,map_intCast,Complex.conj_ofReal,
    Complex.conj_I,map_ofNat,Pi.neg_apply,Int.cast_neg]
  congr 1
  ring

def cellConj : Lp ℂ 2 cell →L[ℝ] Lp ℂ 2 cell :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 cell

theorem conj_term(z:ℍ)(k:Labels):
    cellConj (greenCoeff z k • waveLp k)=greenCoeff z (-k) • waveLp (-k):=by
  apply Lp.ext
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (greenCoeff z k • waveLp k),
    Lp.coeFn_smul (greenCoeff z k) (waveLp k),Lp.coeFn_smul (greenCoeff z (-k)) (waveLp (-k)),
      MemLp.coeFn_toLp (wave_memLp k 2),MemLp.coeFn_toLp (wave_memLp (-k) 2)] with p hC hs ht h1 h2
  change (cellConj (greenCoeff z k • waveLp k)) p=conj ((greenCoeff z k • waveLp k) p) at hC
  change (waveLp k:ℝ×ℝ→ℂ) p=wave k p at h1
  change (waveLp (-k):ℝ×ℝ→ℂ) p=wave (-k) p at h2
  change (greenCoeff z k • waveLp k) p=greenCoeff z k*(waveLp k) p at hs
  change (greenCoeff z (-k) • waveLp (-k)) p=greenCoeff z (-k)*(waveLp (-k)) p at ht
  rw [hC,hs,ht,h1,h2,map_mul,wave_neg,coefficient_neg]
  unfold greenCoeff
  rw [Complex.conj_ofReal]

theorem green_conj_invariant(z:ℍ):cellConj (green z)=green z:=by
  have H:=(green_summable z).hasSum.mapL cellConj
  change HasSum (fun k=>cellConj (greenCoeff z k • waveLp k)) (cellConj (green z)) at H
  simp_rw [conj_term] at H
  rw [←H.tsum_eq]
  exact (Equiv.neg Labels).tsum_eq (fun k=>greenCoeff z k • waveLp k)

theorem green_real(z:ℍ):∀ᵐ p ∂cell,(green z p).im=0:=by
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (green z)] with p hp
  change (cellConj (green z)) p=conj (green z p) at hp
  rw [green_conj_invariant] at hp
  have H:=congrArg Complex.im hp
  simp at H
  linarith

theorem actual_two_edge_graph(z:ℍ):
    (∫p,(green z p)^2 ∂cell)=(greenGraphTwo z:ℂ):=by
  have E:(fun p=>(green z p)^2)=ᵐ[cell] fun p=>(‖green z p‖^2:ℝ):=by
    filter_upwards [green_real z] with p hp
    have H:green z p=((green z p).re:ℂ):=by apply Complex.ext <;> simp [hp]
    change (green z p)^2=(‖green z p‖^2:ℝ)
    rw [H,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_pow]
  rw [integral_congr_ae E,integral_complex_ofReal,two_edge_norm_graph]
#print axioms green_conj_invariant
#print axioms green_real
#print axioms actual_two_edge_graph
end AdS5CFT4.Perturbative.Torus
