import AdS5CFT4.SUSY.CompactMixedLengthThermalAnalytic
import AdS5CFT4.SUSY.CompactMixedCartanTrace
/-! The real nonnegative-coupling thermal trace is a genuinely
positive normalized-model partition function: the actual vacuum
lies in the length-zero physical kernel. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

lemma vacuum_physical(N:ℕ):(noZ (1:F N):Mix N)∈physicalCut N 0:=by
  apply physicalCut_mem.mpr
  refine ⟨?_,ZB_empty N,ZF_empty N,G_empty⟩
  rw [length_empty]
  simp
lemma vacuum_actual_nonzero(N:ℕ):(noZ (1:F N):Mix N)≠0:=by
  intro E
  have J:=congrArg (fun w:Mix N=>w 0) E
  simp [noZ] at J

lemma finite_complex_nonzero_dim{V:Type*}[AddCommGroup V][Module ℂ V]
    (h:FiniteDimensional ℂ V)(v:V)(hv:v≠0):0<Module.finrank ℂ V:=by
  letI:=h
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v,hv⟩

theorem actual_dim0_pos(N:ℕ):0<physicalDim N 0:=by
  let v:physicalCut N 0:=⟨noZ 1,vacuum_physical N⟩
  have hv:v≠0:=by
    intro E
    exact vacuum_actual_nonzero N (congrArg (fun w:physicalCut N 0=>(w:Mix N)) E)
  exact @finite_complex_nonzero_dim (physicalCut N 0) inferInstance inferInstance
    (actual_physical_cut_finite N 0) v hv

lemma actual_energy_zero_length{N:ℕ}(hN:0<N)(i:Fin (physicalDim N 0)):
    (actualLengthSpectrum N 0).energy i=0:=by
  have E:=actual_spectral_linear_bounds hN 0 i
  norm_num at E
  linarith

lemma layer0_real{N:ℕ}(hN:0<N)(β:ℝ)(z:ℂ):
    lengthThermalLayer N β 0 z=(physicalDim N 0:ℂ):=by
  simp [lengthThermalLayer,actual_energy_zero_length hN,Finset.sum_const]

lemma actual_real_layer(N:ℕ)(β t:ℝ)(l:ℕ):
    lengthThermalLayer N β l (t:ℂ)=
      ((∑i:Fin (physicalDim N l),Real.exp (-β*l-t*(actualLengthSpectrum N l).energy i)):ℝ):=by
  unfold lengthThermalLayer
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl;intro i _
  have E:-((β*(l:ℝ):ℝ):ℂ)-(t:ℂ)*((actualLengthSpectrum N l).energy i:ℂ)=
      ((-β*l-t*(actualLengthSpectrum N l).energy i:ℝ):ℂ):=by push_cast;ring
  rw [E,←Complex.ofReal_exp]

theorem actual_real_thermal_positive{N:ℕ}(hN:0<N)(β t:ℝ)(hβ:0<β)(ht:0≤t):
    0<(actualLengthThermal N β (t:ℂ)).re:=by
  have hz:(t:ℂ)∈couplingHalfplane N β 0:=by
    change -(β-0)/lengthEnergyCap N<t
    have Q:-(β-0)/lengthEnergyCap N<0:=by
      apply div_neg_of_neg_of_pos _ (lengthEnergyCap_pos hN)
      linarith
    linarith
  have S:=actual_length_thermal_absolute hN β hβ _ hz
  have P(l:ℕ):0≤(lengthThermalLayer N β l (t:ℂ)).re:=by
    rw [actual_real_layer,Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _=>Real.exp_nonneg _
  have T:Summable (fun l:ℕ=>(lengthThermalLayer N β l (t:ℂ)).re):=
    S.of_nonneg_of_le P fun l=>Complex.re_le_norm _
  rw [actualLengthThermal,Complex.re_tsum S.of_norm]
  apply T.tsum_pos P 0
  rw [layer0_real hN,Complex.natCast_re]
  exact_mod_cast actual_dim0_pos N

#print axioms actual_dim0_pos
#print axioms actual_real_thermal_positive
end AdS5CFT4.SUSY.CompactMixed
