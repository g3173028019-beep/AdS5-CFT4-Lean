import AdS5CFT4.Perturbative.MagnonIntertwinerSolution
/-! # Return from the polynomial check to the actual braided operators.
The inverse U on the second S map is cleared only with a nonzero group-like
marker. A free scalar multiple of the intertwiner remains unfixed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Intertwining
set_option backward.isDefEq.respectTransparency false
theorem scatter_scalar (r:Channels) (z:ℂ) (w:Tensor) (x y:Ix):
    scatter r (fun i j=>z*w i j) x y=z*scatter r w x y:=by
  rcases x with ⟨p,i⟩;rcases y with ⟨q,j⟩
  cases p <;>cases q <;>simp [scatter] <;>ring
theorem braided_scalar (u z:ℂ) (L R:OddMap) (w:Tensor) (x y:Ix):
    braided u L R (fun i j=>z*w i j) x y=z*braided u L R w x y:=by
  unfold braided;ring
theorem odd_to_braid (u:ℂ) (L R:OddMap) (w:Tensor):oddAction 1 u L R w=braided u L R w:=by
  funext x y;simp [oddAction,braided]
theorem oddQ (r:Channels) (u v b1 b2:ℂ) (J:QConditions r u v b1 b2)
    (i j:Bool) (w:Tensor) (x y:Ix):
    scatter r (braided u (qmap 1 b1 i j) (qmap 1 b2 i j) w) x y=
    braided v (qmap 1 b2 i j) (qmap 1 b1 i j) (scatter r w) x y:=by
  simpa only [odd_to_braid] using actual_Q r u v b1 b2 J i j w x y
theorem scaled_to_braid (u v:ℂ) (U:u≠0) (L R:OddMap) (w:Tensor) (x y:Ix):
    oddAction (u*v) v L R w x y=(u*v)*braided u⁻¹ L R w x y:=by
  unfold oddAction braided;field_simp [U] <;>ring
theorem oddS (r:Channels) (u v c1 d1 c2 d2:ℂ) (U:u≠0) (V:v≠0)
    (J:SConditions r u v c1 d1 c2 d2) (i j:Bool) (w:Tensor) (x y:Ix):
    scatter r (braided u⁻¹ (smap c1 d1 j i) (smap c2 d2 j i) w) x y=
    braided v⁻¹ (smap c2 d2 j i) (smap c1 d1 j i) (scatter r w) x y:=by
  have E:=actual_scaled_S r u v c1 d1 c2 d2 J i j w x y
  have K:oddAction (u*v) v (smap c1 d1 j i) (smap c2 d2 j i) w =
      fun x y=>(u*v)*braided u⁻¹ (smap c1 d1 j i) (smap c2 d2 j i) w x y:=by
    funext x y;exact scaled_to_braid u v U _ _ _ _ _
  rw [K,scatter_scalar] at E
  have F:oddAction (u*v) u (smap c2 d2 j i) (smap c1 d1 j i) (scatter r w) x y=
      (u*v)*braided v⁻¹ (smap c2 d2 j i) (smap c1 d1 j i) (scatter r w) x y:=by
    rw [mul_comm u v,scaled_to_braid v u V,mul_comm v u]
  rw [F] at E
  exact mul_left_cancel₀ (mul_ne_zero U V) E
def scaledScatter (r:Channels) (z:ℂ) (w:Tensor) (x y:Ix):ℂ:=z*scatter r w x y
theorem scaledQ (r:Channels) (u v b1 b2 z:ℂ) (J:QConditions r u v b1 b2)
    (i j:Bool) (w:Tensor) (x y:Ix):
    scaledScatter r z (braided u (qmap 1 b1 i j) (qmap 1 b2 i j) w) x y=
    braided v (qmap 1 b2 i j) (qmap 1 b1 i j) (scaledScatter r z w) x y:=by
  unfold scaledScatter;rw [braided_scalar,oddQ r u v b1 b2 J]
theorem scaledS (r:Channels) (u v c1 d1 c2 d2 z:ℂ) (U:u≠0) (V:v≠0)
    (J:SConditions r u v c1 d1 c2 d2) (i j:Bool) (w:Tensor) (x y:Ix):
    scaledScatter r z (braided u⁻¹ (smap c1 d1 j i) (smap c2 d2 j i) w) x y=
    braided v⁻¹ (smap c2 d2 j i) (smap c1 d1 j i) (scaledScatter r z w) x y:=by
  unfold scaledScatter;rw [braided_scalar,oddS r u v c1 d1 c2 d2 U V J]
end AdS5CFT4.Perturbative.MagnonRep.Intertwining
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.scaledQ
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.scaledS
