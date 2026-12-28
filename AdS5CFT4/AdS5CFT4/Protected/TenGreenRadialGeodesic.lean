import AdS5CFT4.Protected.TenGreenHyperbolicGeometry

/-! Independent ordinary geodesic radial derivative and flux readout.
The Poincare radial root r=e^{−s} is the positive small root.
The Laplacian coefficient is 4 coth(s), from the previously checked
actual hyperboloid polar metric with four spherical tangent directions. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Radial
open Filter Set Real
open scoped Topology
def radialRoot(s:ℝ):ℝ:=Real.exp (-s)
lemma inside {s:ℝ}(hs:0<s):radialRoot s∈Ioo (0:ℝ) 1:=
   ⟨Real.exp_pos _,by unfold radialRoot; exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs)⟩
lemma root_diff(s:ℝ):HasDerivAt radialRoot (-radialRoot s) s:=by
   unfold radialRoot
   convert ((Real.hasDerivAt_exp (-s)).comp s ((hasDerivAt_id s).neg)) using 1 <;> first | rfl | simp | ring
lemma first_differentiable (k:ℕ){r:ℝ}(h:r∈Ioo (0:ℝ) 1):DifferentiableAt ℝ (first k) r:=by
  unfold first
  have F(m p:ℕ):DifferentiableAt ℝ (basis m p) r:=dif_basis m p h
  exact ((((F (k+3) 2).const_mul _).add ((F (k+5) 3).const_mul _)).const_mul _).sub
      ((((F (k+5) 2).const_mul _).add ((F (k+7) 3).const_mul _)).const_mul _)
lemma D_raw_differentiable (k:ℕ){r:ℝ}(h:r∈Ioo (0:ℝ) 1):
    DifferentiableAt ℝ (D (raw k)) r:=by
  apply (first_differentiable k h).congr_of_eventuallyEq
  filter_upwards [IsOpen.mem_nhds isOpen_Ioo h] with q hq
  exact actual_first k hq
def geodesic (k:ℕ)(s:ℝ):ℝ:=raw k (radialRoot s)
theorem first_geodesic (k:ℕ){s:ℝ}(hs:0<s):
    deriv (geodesic k) s= -D (raw k) (radialRoot s):=by
  have H:=((raw_differentiable k (inside hs)).hasDerivAt.comp s (root_diff s)).deriv
  unfold D geodesic
  change deriv (raw k ∘ radialRoot) s=_
  rw [H];ring
theorem second_geodesic (k:ℕ){s:ℝ}(hs:0<s):
    deriv (deriv (geodesic k)) s=D (D (raw k)) (radialRoot s):=by
  have H:deriv (geodesic k)=ᶠ[𝓝 s](fun x=> -D (raw k) (radialRoot x)):=by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact first_geodesic k hx
  rw [H.deriv_eq]
  have E:=(((D_raw_differentiable k (inside hs)).hasDerivAt.comp s (root_diff s)).neg).deriv
  change deriv (-(D (raw k) ∘ radialRoot)) s=_
  rw [E];unfold D;ring
lemma coth_radial (s:ℝ)(hs:0<s):cosh s/sinh s=(1+radialRoot s^2)/(1-radialRoot s^2):=by
  unfold radialRoot
  rw [Real.cosh_eq,Real.sinh_eq]
  rw [Real.exp_neg]
  have H:(Real.exp s)≠0:=(Real.exp_pos _).ne'
  have S:(Real.exp s)^2-1≠0:=by
    have J:1<Real.exp s:=Real.one_lt_exp_iff.mpr hs
    nlinarith
  field_simp [H,S] <;>ring
theorem actual_geodesic_KG (k:ℕ){s:ℝ}(hs:0<s):
    deriv (deriv (geodesic k)) s+4*cosh s/sinh s*deriv (geodesic k) s=
       (k:ℝ)*((k:ℝ)+4)*geodesic k s:=by
  rw [second_geodesic k hs,first_geodesic k hs,show 4*cosh s/sinh s=4*(cosh s/sinh s) by ring,coth_radial s hs]
  have H:=genuine_radial_eq k (inside hs)
  unfold geodesic
  linear_combination (norm:=ring_nf) H
#print axioms actual_geodesic_KG
end AdS5CFT4.Protected.TenGreen.Radial
