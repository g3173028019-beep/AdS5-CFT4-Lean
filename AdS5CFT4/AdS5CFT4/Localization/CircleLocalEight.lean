import AdS5CFT4.Localization.CircleDualPhoton
import AdS5CFT4.Localization.CircleMTheoryRadius
/-! # Local eight-real-scalar free kinetic symmetry
At θ=0, use the identical engineering normalization for the
dual photon and Wilson scalar, not the unequal raw 2π angles.
The actual reduced dual action becomes the sum of eight ordinary
Lorentzian scalar kinetic terms. This quadratic action is invariant
under every actual orthogonal 8×8 matrix. At finite radius the
integer period lattice describes two compact directions and
does not preserve the full local O(8). Together with the already
verified bounded-window unwrapping, this is a precise selected
Abelian low-energy symmetry statement, not construction of the
interacting SO(8) R-symmetric SCFT.
-/
noncomputable section
open Matrix Finset
namespace AdS5CFT4.Localization.CircleLocalEight
open CircleReduction CircleDualPhoton CircleMTheoryRadius

abbrev Grad8:=Fin 8→V3
def eight(e3 L:ℝ)(w s:V3)(u:gradients):Grad8:=
  Fin.append u ![fun i↦w i/L,fun i↦e3/(2*Real.pi)*s i]
def kinetic8(v:Grad8):ℝ:=∑I:Fin 8,norm3 (v I)
theorem literal_eight{e3 L:ℝ}(E:e3≠0)(L0:L≠0)(w s:V3)(u:gradients):
    dualLag e3 L 0 w s u= -kinetic8 (eight e3 L w s u)/(2*e3):=by
  rw [actual_eighth_scalar E]
  unfold kinetic8 eight scalar3
  change -(∑I:Fin 6,norm3 (u I))/(2*e3)-norm3 w/(2*e3*L^2)-
    norm3 (fun i↦e3/(2*Real.pi)*s i)/(2*e3)=
    -(∑I:Fin (6+2),norm3 (Fin.append u ![fun i↦w i/L,fun i↦e3/(2*Real.pi)*s i] I))/(2*e3)
  rw [Fin.sum_univ_add]
  have h1 (i:Fin 6):Fin.append u ![fun i↦w i/L,fun i↦e3/(2*Real.pi)*s i] (Fin.castAdd 2 i)=u i:=
    Fin.append_left (m:=6) (n:=2) u _ i
  have h2 (i:Fin 2):Fin.append u ![fun i↦w i/L,fun i↦e3/(2*Real.pi)*s i] (Fin.natAdd 6 i)=
      (![fun i↦w i/L,fun i↦e3/(2*Real.pi)*s i]:Fin 2→V3) i:=
    Fin.append_right (m:=6) (n:=2) u _ i
  simp only [h1,h2,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [show (fun i↦w i/L)=(fun i↦L⁻¹*w i) by funext i;ring]
  simp only [scaled_norm]
  field_simp [E,L0];ring

def rotate(Q:Matrix (Fin 8) (Fin 8) ℝ)(v:Grad8):Grad8:=
  fun I μ↦(Q.mulVec (fun J↦v J μ)) I
theorem orthogonal_sum_squares(Q:Matrix (Fin 8) (Fin 8) ℝ)(H:Q.transpose*Q=1)(v:Fin 8→ℝ):
    ∑I:Fin 8,(Q.mulVec v I)^2=∑I:Fin 8,(v I)^2:=by
  simp_rw [sq]
  change (Q.mulVec v) ⬝ᵥ (Q.mulVec v)=v ⬝ᵥ v
  rw [←Matrix.dotProduct_transpose_mulVec Q v (Q.mulVec v)]
  rw [Matrix.mulVec_mulVec,H,Matrix.one_mulVec]

theorem reordered_kinetic(v:Grad8):kinetic8 v=∑μ:Fin 3,eta3 μ*∑I:Fin 8,(v I μ)^2:=by
  unfold kinetic8 norm3
  rw [Finset.sum_comm]
  simp [Finset.mul_sum]
theorem true_orthogonal_invariance(Q:Matrix (Fin 8) (Fin 8) ℝ)(H:Q.transpose*Q=1)(v:Grad8):
    kinetic8 (rotate Q v)=kinetic8 v:=by
  rw [reordered_kinetic,reordered_kinetic]
  apply sum_congr rfl;intro μ _
  unfold rotate
  rw [orthogonal_sum_squares Q H]

/-- Actual physical translation lattice in the two compact scalar
positions. The other six positions have no such identifications. -/
def positionPeriod(gs α R:ℝ)(k m:ℤ):Fin 8→ℝ:=
  Fin.append (fun _ :Fin 6↦0)
    ![2*Real.pi*dualRadius α R*k,2*Real.pi*MRadius gs α R*m]
def exchangeFirstSeventh(v:Fin 8→ℝ):Fin 8→ℝ:=
  fun i↦v ((Equiv.swap (0:Fin 8) 6) i)
theorem finite_radius_obstruction{gs α R:ℝ}(A:0<α)(R0:0<R):
    ¬∃k m:ℤ,exchangeFirstSeventh (positionPeriod gs α R 1 0)=positionPeriod gs α R k m:=by
  rintro ⟨k,m,H⟩
  have T:=congrFun H 0
  norm_num [exchangeFirstSeventh,positionPeriod,dualRadius,Equiv.swap_apply_left] at T
  exact (ne_of_gt (by positivity:0<2*Real.pi*(α/R))) T

#print axioms literal_eight
#print axioms true_orthogonal_invariance
#print axioms finite_radius_obstruction
end AdS5CFT4.Localization.CircleLocalEight
