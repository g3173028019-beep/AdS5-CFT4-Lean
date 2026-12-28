import AdS5CFT4.Protected.UpliftBianchiPullback
import AdS5CFT4.Protected.UpliftMagneticSelection
/-! # The selected self-dual 10d Bianchi component and the independent 5d action
We add the magnetic terms *before* taking the coordinate exterior derivative.
The four unused columns can be arbitrary spectators. No assertion is made
about the other bidegrees of dH, the Yang–Mills current, or the 10d Einstein equations. -/
noncomputable section
namespace AdS5CFT4.Protected.Uplift
open Matrix BigOperators
def dCoord (omitted:Fin 6) (mu:Fin 6) : Legs:=fun k=>if omitted.succAbove k=mu then 1 else 0
def selfDualFive (g:ℝ) (D H:ℝ→ℝ) (T:ℝ→Mat) (u v:Vec) (i:Fin 6) (x:Fin 6→ℝ):ℝ:=
  deleteFive g D H T u v i x+
    magneticFive g (T (x 0)) (dotT T (x 0)) (arc u v (x 1)) (dArc u v (x 1)) (dCoord i 1) (dCoord i 0)
def selfDualExterior (g:ℝ) (D H:ℝ→ℝ) (T:ℝ→Mat) (u v:Vec) (x:Fin 6→ℝ):ℝ:=
  ∑ i:Fin 6,(-1:ℝ)^(i:ℕ)*deriv
    (fun s=>selfDualFive g D H T u v i (Function.update x i s)) (x i)
theorem full_slot (g:ℝ) (D H:ℝ→ℝ) (T:ℝ→Mat) (u v:Vec) (x:Fin 6→ℝ):
    selfDualExterior g D H T u v x=exteriorSix g D H T u v x:=by
  simp only [selfDualExterior,selfDualFive,magnetic_pulls_to_zero,add_zero,exteriorSix]
theorem potential_free (T X:Mat) (h:X.trace=0):
    HasDerivAt (fun t:ℝ=>potential (T+t • (T*X))) ((freeTrace (shapeTensor T)*X).trace) 0:=by
  rw [freeTrace,sub_mul,smul_mul_assoc,one_mul,trace_sub,trace_smul,h,smul_zero,sub_zero]
  exact potential_gradient T X
/-- The S⁵ equation obtained from all radial/one-angular sheets and the
multiplicative SL(6) variation of the original gauged potential share
the very same projected source; no independent estimate or fitted mass. -/
theorem bianchi_and_action {g r:ℝ} (D H:ℝ→ℝ) {T:ℝ→Mat} (hg:g≠0)
    (symm:(T r).IsSymm) (c:∀ s,regular T s) (vol:∀ s,(T s).det=1)
    (d:regular (current H T) r):
    ((∀ u,isSphere u→∀ v,tangent u v→selfDualExterior g D H T u v (radialPoint r)=0) ↔
      dotT (current H T) r=(-2*g^2*D r) • freeTrace (shapeTensor (T r))) ∧
    (∀ X:Mat,X.trace=0→HasDerivAt (fun t:ℝ=>potential (T r+t • (T r*X)))
      ((freeTrace (shapeTensor (T r))*X).trace) 0):=by
  simp_rw [full_slot];exact ⟨all_angles_bianchi D H hg symm c vol d,fun X hx=>potential_free _ X hx⟩
end AdS5CFT4.Protected.Uplift
#print axioms AdS5CFT4.Protected.Uplift.bianchi_and_action
