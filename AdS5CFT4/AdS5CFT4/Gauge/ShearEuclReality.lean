import AdS5CFT4.Gauge.ShearEuclDirichletUnique
/-! Conjugation leaves the real Euclidean source problem invariant.
Uniqueness therefore proves both normalized canonical components are
actually real, not just that their real parts satisfy the equations. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Euclidean
open Complex Real Set Filter RealFrequency
open scoped Topology ComplexConjugate
def conjugatePair (W:UP):UP:=(conj W.1,conj W.2)
theorem conjugate_solves {Q:ℝ} {W:ℝ→UP} (D:SolvesE Q W):
    SolvesE Q (fun s=>conjugatePair (W s)):=by
  intro s hs
  have F:HasDerivAt (fun t=>(W t).1) (physicalVectorE Q s (W s)).1 s:=by simpa using (D s hs).hasFDerivAt.fst.hasDerivAt
  have J:HasDerivAt (fun t=>(W t).2) (physicalVectorE Q s (W s)).2 s:=by simpa using (D s hs).hasFDerivAt.snd.hasDerivAt
  apply ((conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s F).prodMk (conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s J)).congr_deriv
  unfold physicalVectorE conjugatePair
  ext1 <;>simp
theorem conjugate_dirichlet {Q:ℝ} {W:ℝ→UP} (D:DirichletE Q W):
    DirichletE Q (fun s=>conjugatePair (W s)):=by
  refine ⟨conjugate_solves D.equation,?_,?_,?_,?_⟩
  · have E:=continuous_conj.continuousAt.tendsto.comp D.source2
    have z:conj (-(alpha Q:ℂ))= -(alpha Q:ℂ):=by simp
    rw [z] at E;apply E.congr
    intro s;unfold conjugatePair
    simp [Function.comp_apply,map_div₀,map_sub,map_pow]
  · have E:=continuous_conj.continuousAt.tendsto.comp D.current2
    have z:conj (-2*(alpha Q:ℂ))= -2*(alpha Q:ℂ):=by
      have E:(-2*(alpha Q:ℂ))=(((-2)*alpha Q:ℝ):ℂ):=by push_cast;rfl
      rw [E,Complex.conj_ofReal]
    rw [z] at E;apply E.congr
    intro s;unfold conjugatePair;simp [Function.comp_apply,map_mul,map_pow]
  · have E:=continuous_conj.continuousAt.tendsto.comp D.fieldIR
    simp only [map_zero] at E;exact E
  · have E:=continuous_conj.continuousAt.tendsto.comp D.currentIR
    simp only [map_zero] at E;exact E
theorem canonical_real {Q:ℝ} (h:0<Q) {W:ℝ→UP} (D:DirichletE Q W) {s:ℝ} (p:s∈exterior):
    (W s).1.im=0 ∧ (W s).2.im=0:=by
  have E:=dirichlet_unique h D (conjugate_dirichlet D) p
  exact ⟨Complex.conj_eq_iff_im.mp (congrArg Prod.fst E).symm,
    Complex.conj_eq_iff_im.mp (congrArg Prod.snd E).symm⟩
theorem actual_real {Q:ℝ} {h:0<Q} (M:EuclMatching Q h) {s:ℝ} (p:s∈exterior):
    (normalizedE M s).1.im=0 ∧ (normalizedE M s).2.im=0:=
  canonical_real h (normalized_dirichlet M) p
#print axioms actual_real
end AdS5CFT4.Gauge.ShearSpectral.Euclidean

