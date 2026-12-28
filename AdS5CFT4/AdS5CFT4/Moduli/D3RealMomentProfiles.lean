import AdS5CFT4.Moduli.D3KKMomentTower
import Mathlib.Algebra.MvPolynomial.Funext

/-! A homogeneous harmonic profile is *determined* as a complex
polynomial by its actual angular values on the real unit S⁵. This is
essential before using null polarizations to invert the real geometry:
null complex vectors are not points on the physical real sphere. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles.Angular
open Finset
open scoped BigOperators
def total {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(k:ℕ):M :=
  ∑a,MvPolynomial.C (Q a:ℂ)*G (position (P a)) k
theorem total_hom {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(k:ℕ):(total P Q k).IsHomogeneous k :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun a _↦(homogeneous_all (position (P a)) k).C_mul _
theorem total_eval {K:ℕ}(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(k:ℕ)(q:Polar):
    MvPolynomial.eval q (total P Q k)=moment P Q q k :=by
  simp [total,moment,evaluate_profile]

/-- Equality on the physical unit sphere suffices, even with complex
coefficients. Use positive-integer points in all six coordinates, an
infinite box; normalize each to a genuine real unit vector. -/
theorem sphere_determines {A B:M} {k:ℕ} (hA:A.IsHomogeneous k)(hB:B.IsHomogeneous k)
    (obs:∀o:FiveSphere,MvPolynomial.eval (realDirection o) A=MvPolynomial.eval (realDirection o) B):
    A=B :=by
  classical
  let s:ℕ→ℂ:=fun n↦((n+1:ℕ):ℂ)
  have inj:Function.Injective s:=fun a b eq↦by
    have e:a+1=b+1:=Nat.cast_injective (R:=ℂ) eq
    omega
  apply MvPolynomial.funext_set (fun _:Fin 6↦Set.range s) (fun _↦Set.infinite_range_of_injective inj)
  intro q hq
  choose n hn using fun i:Fin 6↦hq i (Set.mem_univ i)
  let p:=scalarCoordinates (fun i↦(n i+1:ℕ))
  have eqn (i:Fin 6):((p i):ℂ)=q i :=by exact_mod_cast hn i
  have npos:‖p‖≠0:=by
    intro z
    have c:=congrArg (fun y:D3Transverse↦y 0) (norm_eq_zero.mp z)
    change ((n 0+1:ℕ):ℝ)=0 at c
    exact (by positivity : (0:ℝ)<(n 0+1:ℕ)).ne' c
  let o:FiveSphere:=⟨‖p‖⁻¹ • p,by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ npos]⟩
  have coords:q=(‖p‖:ℂ) • realDirection o:=by
    funext i
    rw [←eqn i]
    change (p i:ℂ)=(‖p‖:ℂ)*((‖p‖⁻¹*p i:ℝ):ℂ)
    norm_cast; rw [←mul_assoc,mul_inv_cancel₀ npos,one_mul]
  rw [coords,hA.eval_smul,hB.eval_smul,obs]

theorem continue_from_angles {NX NY:ℕ}(P:Fin NX→D3Transverse)(Q:Fin NX→ℝ)
    (S:Fin NY→D3Transverse)(W:Fin NY→ℝ)(k:ℕ)
    (same:∀o:FiveSphere,moment P Q (realDirection o) k=moment S W (realDirection o) k):
    ∀q:Polar,moment P Q q k=moment S W q k :=by
  have e:=sphere_determines (total_hom P Q k) (total_hom S W k) (by simpa [total_eval] using same)
  intro q; simpa [total_eval] using congrArg (MvPolynomial.eval q) e

#print axioms continue_from_angles
end AdS5CFT4.Moduli.Multipoles.Angular
