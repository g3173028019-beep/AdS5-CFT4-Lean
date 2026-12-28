import AdS5CFT4.Perturbative.QSCNormalizedTrialOmega

/-! Genuine distinct physical charge powers imply linear independence
on the actual upper asymptotic orbit, including all tuned integer Δ.
No numerically sampled matrix rank is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem normalized_power_convert(z x:ℂ)(Z:z≠0)(e e':ℝ):
    x/z^(e':ℂ)=z^((e-e':ℝ):ℂ)*(x/z^(e:ℂ)):=by
  rw [Complex.ofReal_sub,cpow_sub _ _ Z]
  let A:=z^(e:ℂ)
  let B:=z^(e':ℂ)
  have A0:A≠0:=cpow_ne_zero_iff.mpr (Or.inl Z)
  have B0:B≠0:=cpow_ne_zero_iff.mpr (Or.inl Z)
  change x/B=A/B*(x/A)
  field_simp [A0,B0]

theorem dominant_charge_coefficient(z:ℕ→ℂ)(Z:∀n,z n≠0)
    (ZT:Tendsto (fun n=>(z n)⁻¹) atTop (𝓝 0))
    (q:ℕ→Vec4)(e:Fin 4→ℝ)(c:Vec4)(i:Fin 4)
    (Q:∀j,Tendsto (fun n=>q n j/(z n)^(e j:ℂ)) atTop (𝓝 (-1)))
    (H:∀n,(∑j:Fin 4,c j*q n j)=0)
    (A:∀j,j≠i→e j<e i∨c j=0):
    c i=0:=by
  have K(j:Fin 4):Tendsto (fun n=>c j*(q n j/(z n)^(e i:ℂ)))
      atTop (𝓝 (if j=i then -c i else 0)):=by
    by_cases J:j=i
    · subst j
      simpa using (Q i).const_mul (c i)
    · rw [if_neg J]
      rcases A j J with L|L
      · have B:=negative_power_zero z ZT (e j-e i) (sub_neg.mpr L)
        have C:=((B.mul (Q j)).const_mul (c j))
        simp only [zero_mul,mul_zero] at C
        apply C.congr
        intro n
        rw [normalized_power_convert (z n) (q n j) (Z n) (e j) (e i)]
      · simp [L]
  have V:Tendsto (fun n=>∑j:Fin 4,c j*(q n j/(z n)^(e i:ℂ))) atTop (𝓝 (-c i)):=by
    have L:=(((K 0).add (K 1)).add (K 2)).add (K 3)
    fin_cases i <;>simpa [Fin.sum_univ_four] using L
  have E:∀n,(∑j:Fin 4,c j*(q n j/(z n)^(e i:ℂ)))=0:=by
    intro n
    simp_rw [←mul_div_assoc,←Finset.sum_div,H,zero_div]
  have C:Tendsto (fun n=>∑j:Fin 4,c j*(q n j/(z n)^(e i:ℂ))) atTop (𝓝 (0:ℂ)):=by
    apply tendsto_const_nhds.congr
    intro n
    exact (E n).symm
  exact neg_eq_zero.mp (tendsto_nhds_unique V C)

theorem four_charge_independent(z:ℕ→ℂ)(Z:∀n,z n≠0)
    (ZT:Tendsto (fun n=>(z n)⁻¹) atTop (𝓝 0))
    (q:ℕ→Vec4)(e:Fin 4→ℝ)(c:Vec4)
    (E:e 2<e 3∧e 3<e 0∧e 0<e 1)
    (Q:∀j,Tendsto (fun n=>q n j/(z n)^(e j:ℂ)) atTop (𝓝 (-1)))
    (H:∀n,(∑j:Fin 4,c j*q n j)=0):c=0:=by
  have C1:c 1=0:=by
    apply dominant_charge_coefficient z Z ZT q e c 1 Q H
    intro j J
    fin_cases j
    · exact Or.inl E.2.2
    · exact False.elim (J rfl)
    · exact Or.inl (E.1.trans (E.2.1.trans E.2.2))
    · exact Or.inl (E.2.1.trans E.2.2)
  have C0:c 0=0:=by
    apply dominant_charge_coefficient z Z ZT q e c 0 Q H
    intro j J
    fin_cases j
    · exact False.elim (J rfl)
    · exact Or.inr C1
    · exact Or.inl (E.1.trans E.2.1)
    · exact Or.inl E.2.1
  have C3:c 3=0:=by
    apply dominant_charge_coefficient z Z ZT q e c 3 Q H
    intro j J
    fin_cases j
    · exact Or.inr C0
    · exact Or.inr C1
    · exact Or.inl E.1
    · exact False.elim (J rfl)
  have C2:c 2=0:=by
    apply dominant_charge_coefficient z Z ZT q e c 2 Q H
    intro j J
    fin_cases j
    · exact Or.inr C0
    · exact Or.inr C1
    · exact False.elim (J rfl)
    · exact Or.inr C3
  funext j
  fin_cases j <;>simp [C0,C1,C2,C3]

#print axioms dominant_charge_coefficient
#print axioms four_charge_independent
end AdS5CFT4.Perturbative.QSC.MixedQ
