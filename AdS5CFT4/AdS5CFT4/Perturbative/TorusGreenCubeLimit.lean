import AdS5CFT4.Perturbative.TorusGreenCubeFunctional
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Complex MeasureTheory Filter Finset
open scoped ENNReal UpperHalfPlane Topology

def cubePair(p:Lp ℂ 4 cell × Lp ℂ 2 cell):ℂ:=cubeF p.1 p.2

theorem cubePair_continuous:Continuous cubePair:=by
  exact cellPair.continuous₂.comp₂
    (cellMul4.continuous₂.comp₂ continuous_fst continuous_fst) continuous_snd

theorem partial_pair_limit(z:ℍ):
    Tendsto (fun s:Finset Labels=>
      (partialAt 4 (realGreenCoeff z) s,partialAt 2 (realGreenCoeff z) s))
      atTop (𝓝 (green4 z,green z)):=
  (green_partial_l4_limit z).prodMk_nhds (green_partial_l2_limit z)

theorem partial_cubeF_limit(z:ℍ):
    Tendsto (fun s:Finset Labels=>cubePair
      (partialAt 4 (realGreenCoeff z) s,partialAt 2 (realGreenCoeff z) s))
      atTop (𝓝 (cubePair (green4 z,green z))):=
  (cubePair_continuous.tendsto (green4 z,green z)).comp (partial_pair_limit z)

theorem partial_cubePair_eq(z:ℍ)(s:Finset Labels):
    cubePair (partialAt 4 (realGreenCoeff z) s,partialAt 2 (realGreenCoeff z) s)=
      ∫ x,(partialAt 4 (realGreenCoeff z) s x)^3 ∂cell:=
  cubeF_integral _ _ (partial_ae_common (realGreenCoeff z) s)

theorem green_partial_cube_limit(z:ℍ):
    Tendsto (fun s:Finset Labels=>∫ x,(partialAt 4 (realGreenCoeff z) s x)^3 ∂cell)
      atTop (𝓝 (∫ x,(green z x)^3 ∂cell)):=by
  have H:=partial_cubeF_limit z
  have A:=H.congr (partial_cubePair_eq z)
  have E:cubePair (green4 z,green z)=(∫ x,(green z x)^3 ∂cell):=(green_cube_measured z).symm
  exact E ▸ A

#print axioms green_partial_cube_limit
end AdS5CFT4.Perturbative.Torus
