import AdS5CFT4.Perturbative.KonishiSOvCornerFredholm

/-! Genuine continuity of the already established SoV Fredholm
series under entrywise convergence with a single uniform geometric
tail. This will only be applied to the specified regularized
first-resonance family excluding its zero corner. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiSOv
open Matrix Filter Real
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem principalMinor_tendsto(A:ℝ→InfiniteMatrix)(H:InfiniteMatrix)
    (P:∀i j,Tendsto (fun ε=>A ε i j) (𝓝[<] 0) (𝓝 (H i j)))(s:Finset ℕ):
    Tendsto (fun ε=>principalMinor (infiniteRows (A ε)) s) (𝓝[<] 0)
      (𝓝 (principalMinor (infiniteRows H) s)):=by
  have L:Tendsto (fun ε=>Matrix.of (fun i j:s=>infiniteRows (A ε) i.val j.val)) (𝓝[<] 0)
      (𝓝 (Matrix.of (fun i j:s=>infiniteRows H i.val j.val))):=by
    apply tendsto_pi_nhds.mpr;intro i
    apply tendsto_pi_nhds.mpr;intro j
    exact (P i.val j.val).sub (P (i.val+1) j.val)
  have C:Continuous (Matrix.det : Matrix s s ℂ→ℂ):=continuous_id.matrix_det
  exact C.continuousAt.tendsto.comp L

theorem actual_bottom_continuity(A:ℝ→InfiniteMatrix)(H:InfiniteMatrix){r B:ℝ}(R:0≤r)(R1:r<1)(B0:0≤B)
    (P:∀i j,Tendsto (fun ε=>A ε i j) (𝓝[<] 0) (𝓝 (H i j)))
    (W:∀ᶠ ε:ℝ in 𝓝[<] 0,∀i j,‖A ε i j‖≤B*r^(i+j)):
    Tendsto (fun ε=>physicalBottomLimit (A ε)) (𝓝[<] 0) (𝓝 (physicalBottomLimit H)):=by
  have D:0≤B*(1+r)/(1-r):=by positivity [show 0<1-r by linarith]
  have S:=summable_finsetProd_of_summable_nonneg (fun j:ℕ=>mul_nonneg D (pow_nonneg R j))
    ((summable_geometric_of_lt_one R R1).mul_left (B*(1+r)/(1-r)))
  have E:∀ᶠ ε:ℝ in 𝓝[<] 0,∀s:Finset ℕ,
      ‖principalMinor (infiniteRows (A ε)) s‖≤∏j∈s,(B*(1+r)/(1-r))*r^j:=
    W.mono (fun ε Y s=>
      geometric_minor_bound _ R R1 (by positivity) (infinite_row_envelope (A ε) R R1 B0 Y) s)
  exact tendsto_tsum_of_dominated_convergence S (principalMinor_tendsto A H P) E

theorem actual_corner_residue(A:ℝ→InfiniteMatrix)(H:InfiniteMatrix)(c:ℝ→ℂ)(C:ℂ){r B:ℝ}(R:0≤r)(R1:r<1)(B0:0≤B)
    (P:∀i j,Tendsto (fun ε=>A ε i j) (𝓝[<] 0) (𝓝 (H i j)))
    (W:∀ᶠ ε:ℝ in 𝓝[<] 0,∀i j,‖A ε i j‖≤B*r^(i+j))
    (L:Tendsto (fun ε:ℝ=>((-2*ε:ℝ):ℂ)*c ε) (𝓝[<] 0) (𝓝 C)):
    Tendsto (fun ε:ℝ=>((-2*ε:ℝ):ℂ)*physicalBottomLimit (cornerShift (A ε) (c ε))) (𝓝[<] 0)
      (𝓝 (C*physicalBottomLimit (tailMatrix H))) :=by
  have T:=actual_bottom_continuity A H R R1 B0 P W
  have U:=actual_bottom_continuity (fun ε=>tailMatrix (A ε)) (tailMatrix H) R R1 B0
    (fun i j=>P (i+1) (j+1)) (W.mono (fun ε E=>tail_bound _ R R1 B0 E))
  have Z:Tendsto (fun ε:ℝ=>((-2*ε:ℝ):ℂ)) (𝓝[<] 0) (𝓝 0):=by
    have E:Continuous (fun ε:ℝ=>((-2*ε:ℝ):ℂ)):=by fun_prop
    simpa using (E.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have A0:=(Z.mul T).add (L.mul U)
  rw [zero_mul,zero_add] at A0
  apply A0.congr'
  filter_upwards [W] with ε Y
  rw [actual_corner_fredholm_affine _ _ R R1 B0 Y,mul_add,mul_assoc]

#print axioms actual_bottom_continuity
#print axioms actual_corner_residue
end AdS5CFT4.Perturbative.KonishiSOv
