import AdS5CFT4.Moduli.D3MixedWBackground
import AdS5CFT4.Moduli.D3MixedSchwingerQuartic
/-! True finite-color unit-charge W directions in the selected
simultaneous magnetic and orthogonal linear scalar background.
The actual original mass profile under that deformation was
verified separately. Sum the *local* proper-time density at
x3=0 over original color roots, not their conjugates twice.
-/
noncomputable section
namespace AdS5CFT4.Moduli.ProbeGrad
open Real Filter Finset Multi Schwinger
open scoped Topology BigOperators
def weakMixedSplit {K:ℕ}(m:Fin K→ℕ)(e:BlockColor m≃Fin (rankTotal m))
    (v:Fin K→RealSix)(p:RealSix)(a b z:ℝ):ℝ:=
    ∑j:Fin (rankTotal m),localMixedRoot
      (sqrt (massSq (displacement (splitStack m e v p) 0 j.succ))) a b z
theorem weakMixedSplit_sum {K:ℕ}(m:Fin K→ℕ)(e:BlockColor m≃Fin (rankTotal m))
    (v:Fin K→RealSix)(p:RealSix)(a b z:ℝ):
    weakMixedSplit m e v p a b z=∑i:Fin K,(m i:ℝ)*localMixedRoot (rootM p (v i)) a b z:=by
  unfold weakMixedSplit
  rw [←e.sum_comp (fun j=>localMixedRoot (sqrt (massSq (displacement (splitStack m e v p) 0 j.succ))) a b z),
    Fintype.sum_sigma]
  simp_rw [original_split_probe_mass]
  simp
theorem finite_color_mixed_weak_quartic {K:ℕ}(m:Fin K→ℕ)(e:BlockColor m≃Fin (rankTotal m))
    (v:Fin K→RealSix)(p:RealSix)(reg:∀i,p≠v i)(a b:ℝ):
    Tendsto (fun z=>weakMixedSplit m e v p a b z/z^4) (𝓝[≠]0)
      (𝓝 ((∑i:Fin K,(m i:ℝ)/(16*π^2*(rootM p (v i))^4))*(a^2-b^2)^2)):=by
  have T:=tendsto_finsetSum (univ:Finset (Fin K)) (fun i _=>
    (actual_mixed_weak_quartic (rootM_pos (reg i)) a b).const_mul (m i:ℝ))
  convert T using 2
  · rw [weakMixedSplit_sum,sum_div]
    apply sum_congr rfl
    intro i _
    ring
  · rw [sum_mul]
    apply sum_congr rfl
    intro i _
    ring
theorem actual_selected_mixed_dictionary {K:ℕ}{gs α:ℝ}(gp:0<gs)(ap:0<α)
    (m:Fin K→ℕ)(e:BlockColor m≃Fin (rankTotal m))(v:Fin K→RealSix)(p:RealSix)
    (reg:∀i,p≠v i)(orth:∀i,p 5=v i 5)(a b:ℝ):
    (∀(i:Fin K)(j:Fin (m i))(z x:ℝ),
      massSq (displacement (splitStack m e v (probeProfile p b z x)) 0 (e ⟨i,j⟩).succ)=
        (rootM p (v i))^2+(b*z)^2*x^2) ∧
    Tendsto (fun z=>(selectedProbeDiff gs α m v p a b z-weakMixedSplit m e v p a b z)/z^4)
      (𝓝[≠]0) (𝓝 0):=by
  refine ⟨fun i j z x=>original_finite_root_mass_profile m e v p orth i j b z x,?_⟩
  have j:=(selected_probe_quartic gp ap m v p reg a b).sub (finite_color_mixed_weak_quartic m e v p reg a b)
  simpa [←sub_div] using j
#print axioms finite_color_mixed_weak_quartic
#print axioms actual_selected_mixed_dictionary
end AdS5CFT4.Moduli.ProbeGrad
