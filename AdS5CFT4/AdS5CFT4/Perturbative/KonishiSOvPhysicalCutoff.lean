import AdS5CFT4.Perturbative.KonishiSOvFredholmLimit
import AdS5CFT4.Perturbative.KonishiSOvNormalization

/-! The physical Eq. (6) bottom determinant and the independently
formalized reduced Konishi OPE normalization. This is convergence
of the actual cutoff prescription under the stated shifted Q
bound and given low regularized entries, not derivation of the
QSC, adjacent factor or TBA normalization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiSOv
open Matrix Filter Real
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def physicalBottomLimit(H:InfiniteMatrix):ℂ:=
  ∑'s,principalMinor (infiniteRows H) s

theorem actual_physical_bottom_limit(Q T:ShiftedQ)(HQ:∀a i,Measurable (Q a i))(HT:∀a i,Measurable (T a i))
    {g C:ℝ}(G:0<g)(C0:0≤C)(d p:ℕ)(H:InfiniteMatrix)
    (P:∀a:ℕ,0<a→∀u:ℝ,‖qBilinear Q T a u‖≤C*(1+|u|+(a:ℝ))^d)
    (E:∀ i j : ℕ, d + 4 ≤ i+j → H i j=rawMoment Q T g p i j):
    Summable (fun s=>‖principalMinor (infiniteRows H) s‖) ∧
    Tendsto (fun N:ℕ=>(vacuum (R:=ℂ) N + finiteH H N).det) atTop (𝓝 (physicalBottomLimit H)):=by
  obtain ⟨B,B0,U⟩:=actual_all_moment_geometry Q T HQ HT G C0 d p H P E
  exact actual_bottom_fredholm H (inverseRho_pos G).le (inverseRho_lt_one G) B0 U

/-- Use a real bottom readout for the physical real Konishi branch.
Only the B contribution is approximated by the cutoff; the
state-dependent product N*A is supplied independently. -/
theorem actual_reduced_cutoff_limit(Q T:ShiftedQ)(HQ:∀a i,Measurable (Q a i))(HT:∀a i,Measurable (T a i))
    {g C:ℝ}(G:0<g)(C0:0≤C)(d p:ℕ)(H:InfiniteMatrix)
    (P:∀a:ℕ,0<a→∀u:ℝ,‖qBilinear Q T a u‖≤C*(1+|u|+(a:ℝ))^d)
    (E:∀ i j : ℕ, d + 4 ≤ i+j → H i j=rawMoment Q T g p i j)
    (Δ na:ℝ)(P0:1<(p:ℝ))(D:4<Δ)(Q0:minusG p Δ≠0)(R0:plusG p Δ≠0):
    Tendsto (fun N:ℕ=>reducedSquare p Δ g na
      (bottomNorm p Δ g *((vacuum (R:=ℂ) N + finiteH H N).det).re))
      atTop (𝓝 ((Δ+1)*(central Δ)^2*exp (4*eulerMascheroniConstant)*
        (na*(bottomNorm p Δ g *(physicalBottomLimit H).re))^2/(16*(tension g)^2))) :=by
  have L:= (actual_physical_bottom_limit Q T HQ HT G C0 d p H P E).2
  have B: Tendsto (fun N:ℕ=>((vacuum (R:=ℂ) N + finiteH H N).det).re) atTop (𝓝 (physicalBottomLimit H).re):=
    Complex.continuous_re.continuousAt.tendsto.comp L
  have J := (((tendsto_const_nhds (x:=na)).mul ((tendsto_const_nhds (x:=bottomNorm p Δ g)).mul B)).pow 2)
  have K: Tendsto (fun N:ℕ=>(Δ+1)*(central Δ)^2*exp (4*eulerMascheroniConstant)*
      (na*(bottomNorm p Δ g *((vacuum (R:=ℂ) N + finiteH H N).det).re))^2/(16*(tension g)^2)) atTop
      (𝓝 ((Δ+1)*(central Δ)^2*exp (4*eulerMascheroniConstant)*
        (na*(bottomNorm p Δ g *(physicalBottomLimit H).re))^2/(16*(tension g)^2))):=
    (tendsto_const_nhds.mul J).div_const _
  exact K.congr' (Eventually.of_forall (fun N=>(physical_readout _ _ _ _ _ P0 D G Q0 R0).symm))

#print axioms actual_physical_bottom_limit
#print axioms actual_reduced_cutoff_limit
end AdS5CFT4.Perturbative.KonishiSOv
