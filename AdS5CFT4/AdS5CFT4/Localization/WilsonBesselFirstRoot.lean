import AdS5CFT4.Localization.WilsonBesselFirstSign
/-! Genuine existence and sign isolation of the first negative-axis
Bessel zero, including simple nonzero derivative. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.WilsonZeros

theorem first_root_exists:∃u:ℝ,0<u ∧ u<4 ∧ besselRatio (-u)=0:=by
  have C:ContinuousOn (fun u:ℝ=>besselRatio (-u)) (Icc 0 4):=
    (continuous_signed_bessel.comp continuous_neg).continuousOn
  obtain ⟨u,U,E⟩:=intermediate_value_Icc' (by norm_num:(0:ℝ)≤4) C
    (show (0:ℝ)∈Icc (besselRatio (-4)) (besselRatio (-0)) from
      ⟨negative_at_four.le,by simp⟩)
  refine ⟨u,lt_of_le_of_ne U.1 ?_,lt_of_le_of_ne U.2 ?_,E⟩
  · intro H;subst u;simpa using E
  · intro H;subst u;exact negative_at_four.ne E

def firstRoot:ℝ:=Classical.choose first_root_exists

theorem first_root_spec:0<firstRoot ∧ firstRoot<4 ∧ besselRatio (-firstRoot)=0:=
  Classical.choose_spec first_root_exists

theorem first_root_below{u:ℝ}(U:0≤u)(H:u<firstRoot):0<besselRatio (-u):=by
  have T:=first_band_strict (show u∈Icc (0:ℝ) 4 from ⟨U,(H.trans first_root_spec.2.1).le⟩)
    (show firstRoot∈Icc (0:ℝ) 4 from ⟨first_root_spec.1.le,first_root_spec.2.1.le⟩) H
  change besselRatio (-firstRoot)<besselRatio (-u) at T
  rw [first_root_spec.2.2] at T
  exact T

theorem first_root_above{u:ℝ}(U:firstRoot<u)(H:u≤4):besselRatio (-u)<0:=by
  have T:=first_band_strict
    (show firstRoot∈Icc (0:ℝ) 4 from ⟨first_root_spec.1.le,first_root_spec.2.1.le⟩)
    (show u∈Icc (0:ℝ) 4 from ⟨(first_root_spec.1.trans U).le,H⟩) U
  change besselRatio (-u)<besselRatio (-firstRoot) at T
  rwa [first_root_spec.2.2] at T

theorem first_root_simple:deriv (fun u:ℝ=>besselRatio (-u)) firstRoot<0:=by
  rw [(first_band_derivative firstRoot).deriv]
  exact neg_neg_of_pos (slope_positive first_root_spec.1.le first_root_spec.2.1.le)

#print axioms first_root_spec
#print axioms first_root_simple
end AdS5CFT4.Localization.WilsonZeros
