import AdS5CFT4.Protected.PBHTangential
import AdS5CFT4.Protected.PBHSpatialGradient

/-! Actual second FG coefficient transformation, for a
regular expansion g=g₀+z²g₂+o(z²) with the independent radial
jet and continuous spatial jets. The radial contributions
2σg₂−2σg₂ cancel, leaving half the Lie derivative along the true
boundary grad σ. Both radial integral and its spatial derivative
have separately checked leading coefficients. -/
noncomputable section
namespace AdS5CFT4.Protected.PBH
open Real Filter Finset Set
open scoped Topology BigOperators
structure FGLimit(D:LocalFG) where
  g₂:X→M
  second:∀x i j,Tendsto (fun z:ℝ=>(D.g z x i j-D.g 0 x i j)/z^2) (𝓝[>] 0) (𝓝 (g₂ x i j))
  radial_second:∀x i j,Tendsto (fun z:ℝ=>DzG D z x i j/z) (𝓝[>] 0) (𝓝 (2*g₂ x i j))
  spatial_cont:∀x i j k,ContinuousAt (fun z:ℝ=>Dx (fun y=>D.g z y i j) x k) 0

def gradLie₀(D:LocalFG)(H:GradRegular D)(x:X)(i j:B):ℝ:=∑k:B,(
    grad D 0 x k*Dx (fun y=>D.g 0 y i j) x k+
    D.g 0 x k j*H.G 0 x k i+D.g 0 x i k*H.G 0 x k j)
lemma g_radial_limit(D:LocalFG)(x:X)(i j:B):Tendsto (fun z:ℝ=>D.g z x i j) (𝓝[>] 0) (𝓝 (D.g 0 x i j)):=
  (D.radial_diff 0 x i j).continuousAt.continuousWithinAt.tendsto

theorem actual_boundaryLie_second(D:LocalFG)(H:GradRegular D)(E:FGLimit D)(x:X)(i j:B):
    Tendsto (fun z:ℝ=>boundaryLie D z x i j/z^2) (𝓝[>] 0) (𝓝 (gradLie₀ D H x i j/2)):=by
  have A(k:B):Tendsto (fun z:ℝ=>XiT D z x k/z^2*Dx (fun y=>D.g z y i j) x k)
      (𝓝[>] 0) (𝓝 (grad D 0 x k/2*Dx (fun y=>D.g 0 y i j) x k)):=
    (XiT_leading D x k).mul ((E.spatial_cont x i j k).continuousWithinAt.tendsto)
  have B₁(k:B):Tendsto (fun z:ℝ=>D.g z x k j*(Dx (fun y=>XiT D z y k) x i/z^2))
      (𝓝[>] 0) (𝓝 (D.g 0 x k j*(H.G 0 x k i/2))):=(g_radial_limit D x k j).mul (XiT_spatial_leading D H x k i)
  have B₂(k:B):Tendsto (fun z:ℝ=>D.g z x i k*(Dx (fun y=>XiT D z y k) x j/z^2))
      (𝓝[>] 0) (𝓝 (D.g 0 x i k*(H.G 0 x k j/2))):=(g_radial_limit D x i k).mul (XiT_spatial_leading D H x k j)
  have T:=tendsto_finsetSum (univ:Finset B) (fun k _=>(A k).add ((B₁ k).add (B₂ k)))
  convert T using 1
  · funext z
    unfold boundaryLie
    rw [Finset.sum_div]
    apply sum_congr rfl;intro k _;ring
  · congr 1
    unfold gradLie₀
    rw [Finset.sum_div]
    apply sum_congr rfl;intro k _;ring

theorem actual_PBH_second(D:LocalFG)(H:GradRegular D)(E:FGLimit D)(L:ℝ)(hL:0<L)(x:X)(i j:B):
    Tendsto (fun z:ℝ=>(Lie D L z x (tang i) (tang j)/warp L z-2*D.sigma x*D.g 0 x i j)/z^2)
      (𝓝[>] 0) (𝓝 (gradLie₀ D H x i j/2)):=by
  have A:=(E.second x i j).const_mul (2*D.sigma x)
  have B:=(E.radial_second x i j).const_mul (D.sigma x)
  have C:=actual_boundaryLie_second D H E x i j
  have H₀:=(A.sub B).add C
  have J:Tendsto (fun z:ℝ=>2*D.sigma x*((D.g z x i j-D.g 0 x i j)/z^2)-D.sigma x*(DzG D z x i j/z)+boundaryLie D z x i j/z^2)
      (𝓝[>] 0) (𝓝 (gradLie₀ D H x i j/2)):=by convert H₀ using 1 <;>ring
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z hz
  have Z:0<z:=hz
  rw [normalized_PBH D L z hL Z x i j];field_simp [Z.ne'];ring

theorem actual_PBH_boundary(D:LocalFG)(H:GradRegular D)(E:FGLimit D)(L:ℝ)(hL:0<L)(x:X)(i j:B):
    Tendsto (fun z:ℝ=>Lie D L z x (tang i) (tang j)/warp L z) (𝓝[>] 0) (𝓝 (2*D.sigma x*D.g 0 x i j)):=by
  have Z:Tendsto (fun z:ℝ=>z^2) (𝓝[>] 0) (𝓝 0):=by
    have J:Tendsto (fun z:ℝ=>z^2) (𝓝 0) (𝓝 0):=by simpa using (tendsto_id : Tendsto (fun z:ℝ=>z) (𝓝 0) (𝓝 0)).pow 2
    exact J.mono_left nhdsWithin_le_nhds
  have H₀:=((actual_PBH_second D H E L hL x i j).mul Z).add_const (2*D.sigma x*D.g 0 x i j)
  have J:Tendsto (fun z:ℝ=>((Lie D L z x (tang i) (tang j)/warp L z-2*D.sigma x*D.g 0 x i j)/z^2)*z^2+2*D.sigma x*D.g 0 x i j)
      (𝓝[>] 0) (𝓝 (2*D.sigma x*D.g 0 x i j)):=by simpa using H₀
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z hz
  have ZP:0<z:=hz
  field_simp [ZP.ne'];ring
#print axioms actual_boundaryLie_second
#print axioms actual_PBH_second
#print axioms actual_PBH_boundary
end AdS5CFT4.Protected.PBH
