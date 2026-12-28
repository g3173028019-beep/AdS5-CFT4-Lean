import AdS5CFT4.Perturbative.MagnonCrossPassSolution
/-! # Scalar crossing condition read from the actual matrix intertwiner.
The crossed short singlet itself was proved invariant under all odd
charges. Passing a third amplitude through the two constituents gives
the matrix coefficient below, computed from the exact two-body
intertwiner. If physical crossing requires singlet transparency, the
two scalar factors must multiply to its inverse (where nonzero).
The transparency condition is explicitly the scattering bootstrap input;
we do not claim a solution or uniqueness of the physical dressing phase. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Intertwining
set_option backward.isDefEq.respectTransparency false
theorem eta_scale (r s:Channels) (b u z:ℂ):etaTop r (scaleChannels z s) b u=z*etaTop r s b u:=by
  unfold etaTop scaleChannels;ring
theorem scaled23 (z:ℂ) (r:Channels) (w:Triple):
    scatter23 (scaleChannels z r) w=fun x y t=>z*scatter23 r w x y t:=by
  funext x y t;exact scaled_channel_matrix _ _ _ _ _
theorem scaled12 (z:ℂ) (r:Channels) (w:Triple) (x y t:Ix):
    scatter12 r (fun i j k=>z*w i j k) x y t=z*scatter12 r w x y t:=scatter_scalar _ _ _ _ _
theorem unscaled_cross_pass (g u v c1 c2:ℂ) (U:u≠0) (B:bpar g u≠0)
    (H:residual g u v c1 c2=0) (f:Ix→ℂ) (x y z:Ix):
    u*scatter12 (solution g u v c1 c2) (scatter23 (solution g u⁻¹ v (crossC g u c1) c2)
      (fun a b k=>crossSinglet (bpar g u) u a b*f k)) x y z=
    etaTop (solution g u v c1 c2) (solution g u⁻¹ v (crossC g u c1) c2) (bpar g u) u*f x*crossSinglet (bpar g u) u y z:=by
  have E:=actual_cross_pass g u v c1 c2 H f x y z
  rw [actual_crossScaled _ _ _ _ _ U B,scaled23,scaled12,eta_scale] at E
  apply mul_left_cancel₀ (show crossScale g u≠0 from mul_ne_zero (pow_ne_zero _ U) (pow_ne_zero _ B))
  linear_combination E
def normPass (g u v c1 c2:ℂ) (f:Ix→ℂ) (x y z:Ix):ℂ:=
  normScatter g u v c1 c2
    (fun a b=>normScatter g u⁻¹ v (crossC g u c1) c2
      (fun i j=>crossSinglet (bpar g u) u a i*f j) b z) x y
def crossingCoeff (g u v c1 c2:ℂ):ℂ:=
  etaTop (solution g u v c1 c2) (solution g u⁻¹ v (crossC g u c1) c2) (bpar g u) u/
    (u*normFactor g u v c1 c2*normFactor g u⁻¹ v (crossC g u c1) c2)
theorem normalized_cross_pass (g u v c1 c2:ℂ) (U:u≠0) (B:bpar g u≠0)
    (H:residual g u v c1 c2=0)
    (N:normFactor g u v c1 c2≠0) (M:normFactor g u⁻¹ v (crossC g u c1) c2≠0)
    (f:Ix→ℂ) (x y z:Ix):
    normPass g u v c1 c2 f x y z=crossingCoeff g u v c1 c2*f x*crossSinglet (bpar g u) u y z:=by
  unfold normPass normScatter scaledScatter crossingCoeff
  rw [scatter_scalar]
  have E:=unscaled_cross_pass g u v c1 c2 U B H f x y z
  unfold scatter12 scatter23 at E
  field_simp [U,N,M]
  simp only [one_div] at *
  linear_combination E
theorem scalar_crossing_iff (g u v c1 c2 σ τ:ℂ) (U:u≠0) (B:bpar g u≠0)
    (H:residual g u v c1 c2=0)
    (N:normFactor g u v c1 c2≠0) (M:normFactor g u⁻¹ v (crossC g u c1) c2≠0):
    (∀ (f:Ix→ℂ) (x y z:Ix),σ*τ*normPass g u v c1 c2 f x y z=f x*crossSinglet (bpar g u) u y z) ↔
      σ*τ*crossingCoeff g u v c1 c2=1:=by
  constructor
  · intro A
    have E:=A (fun _=>1) (false,false) (true,false) (true,true)
    rw [normalized_cross_pass _ _ _ _ _ U B H N M] at E
    simp [crossSinglet,eps,sg] at E
    apply mul_right_cancel₀ U
    linear_combination E
  · intro E f x y z
    rw [normalized_cross_pass _ _ _ _ _ U B H N M]
    calc _=(σ*τ*crossingCoeff g u v c1 c2)*f x*crossSinglet (bpar g u) u y z:=by ring
         _=_:=by rw [E,one_mul]
end AdS5CFT4.Perturbative.MagnonRep.Intertwining
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.normalized_cross_pass
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.scalar_crossing_iff
