import AdS5CFT4.Perturbative.PPWaveCliffordPi
/-! # All actual transverse Clifford anticommutators in the recovered
four-bit representation. The concrete prefix sign supplies precisely the
minus sign for distinct oscillator factors, and the diagonal mixed pair
cancels. No external gamma algebra is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.PPWaveFermion
open Complex Finset
theorem pair_reversed (k:Fin 4) (u:Spin16) (s:Bits):
    γY k (γX k u) s=I*sign (s k)*u s:=by
  simp only [γX,γY,prefix_inv,toggle_twice]
  calc _=I*((∏i∈univ.filter (·<k),sign (s i))*(∏i∈univ.filter (·<k),sign (s i)))*sign (s k)*u s:=by ring
       _=_:=by rw [prefix_sq,mul_one]
theorem gammaXY_same (k:Fin 4) (u:Spin16):
    γX k (γY k u)+γY k (γX k u)=0:=by
  funext s;rw [Pi.add_apply,pair_product,pair_reversed,Pi.zero_apply];ring
theorem gammaXY_diff (k l:Fin 4) (H:k≠l) (u:Spin16):
    γX k (γY l u)=fun s=> -γY l (γX k u) s:=by
  funext s
  have S:toggle k s l=s l:=by simp [toggle,H.symm]
  simp only [γX,γY,prefix_other _ _ _ H.symm,prefix_other _ _ _ H,toggle_comm k l,S]
  rcases lt_or_gt_of_ne H with A|B
  · simp [A,not_lt_of_gt A];ring
  · simp [B,not_lt_of_gt B];ring
theorem gammaYY_diff (k l:Fin 4) (H:k≠l) (u:Spin16):
    γY k (γY l u)=fun s=> -γY l (γY k u) s:=by
  funext s
  have S:toggle k s l=s l:=by simp [toggle,H.symm]
  have R:toggle l s k=s k:=by simp [toggle,H]
  simp only [γY,prefix_other _ _ _ H.symm,prefix_other _ _ _ H,toggle_comm k l,S,R]
  rcases lt_or_gt_of_ne H with A|B
  · simp [A,not_lt_of_gt A];ring
  · simp [B,not_lt_of_gt B];ring
end AdS5CFT4.Perturbative.PPWaveFermion
#print axioms AdS5CFT4.Perturbative.PPWaveFermion.gammaXY_same
#print axioms AdS5CFT4.Perturbative.PPWaveFermion.gammaXY_diff
#print axioms AdS5CFT4.Perturbative.PPWaveFermion.gammaYY_diff
