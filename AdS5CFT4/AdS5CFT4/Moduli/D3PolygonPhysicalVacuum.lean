import AdS5CFT4.Moduli.D3PolygonPhysicalKK
/-! Actual separated finite-color roots and the identical independent
straight F1 masses; the two distributions are not related even by
an arbitrary orthogonal rotation plus a gauge transformation. -/
noncomputable section
open Matrix Set Finset AdS5CFT4.Moduli
open scoped BigOperators ComplexConjugate
namespace AdS5CFT4.Moduli.Polygon
lemma coord_injective:Function.Injective coord:=by
 intro z w H
 apply Complex.ext
 · exact congrArg (fun x:RealSix=>x 0) H
 · exact congrArg (fun x:RealSix=>x 1) H
lemma ring_injective(n:ℕ)(hn:0<n)(ρ:ℝ)(hρ:0<ρ)(u:ℂ)(hu:u*conj u=1):
 Function.Injective (ringPos n ρ u):=by
 intro a b H
 have E:=coord_injective H
 unfold point at E
 have hC:(ρ:ℂ)*u≠0:=mul_ne_zero (by exact_mod_cast hρ.ne') (by intro h;rw [h,zero_mul] at hu;norm_num at hu)
 have I:= (root_primitive n hn).pow_inj a.isLt b.isLt (mul_left_cancel₀ hC E)
 exact Fin.ext I
lemma actual_two_ring_injective(n:ℕ)(hn:0<n)(ρ R:ℝ)(hρ:0<ρ)(hR:ρ<R)
 (u:ℂ)(hu:u*conj u=1):Function.Injective (bothPos n ρ R u):=by
 intro a b
 refine Fin.addCases ?_ ?_ a <;>clear a <;>intro a <;>refine Fin.addCases ?_ ?_ b <;>clear b <;>intro b H
 · simp only [bothPos,Fin.addCases_left] at H
   rw [ring_injective n hn ρ hρ 1 (by simp) H]
 · simp only [bothPos,Fin.addCases_left,Fin.addCases_right] at H
   have E:=congrArg massSq H
   rw [ring_radius_sq n hn ρ 1 (by simp),ring_radius_sq n hn R u hu] at E
   have h:ρ^2<R^2:=(sq_lt_sq₀ hρ.le (hρ.trans hR).le).2 hR
   exact False.elim (h.ne E)
 · simp only [bothPos,Fin.addCases_left,Fin.addCases_right] at H
   have E:=congrArg massSq H
   rw [ring_radius_sq n hn ρ 1 (by simp),ring_radius_sq n hn R u hu] at E
   have h:ρ^2<R^2:=(sq_lt_sq₀ hρ.le (hρ.trans hR).le).2 hR
   exact False.elim (h.ne E.symm)
 · simp only [bothPos,Fin.addCases_right] at H
   rw [ring_injective n hn R (hρ.trans hR) u hu H]
theorem physical_SU_vacua(n:ℕ)(hn:1<n)(ρ R g:ℝ)(hg:g≠0)(u:ℂ)(hu:u*conj u=1):
 HermitianScalars (diagonalScalars (bothPos n ρ R u)) ∧
 scalarPotential g (diagonalScalars (bothPos n ρ R u))=0 ∧
 (∀I,(diagonalScalars (bothPos n ρ R u) I).trace=0):=by
 refine ⟨(diagonalVacuum hg (bothPos n ρ R u)).property.1,
         (diagonalVacuum hg (bothPos n ρ R u)).property.2,?_⟩
 exact (diagonal_traceless_iff _).mpr (actual_two_ring_center n hn ρ R u hu)
lemma mass_dot(u:RealSix):massSq u=u ⬝ᵥ u:=by simp [massSq,dotProduct,pow_two]
lemma orthogonal_mass(O:Matrix (Fin 6) (Fin 6) ℝ)(ho:Oᵀ*O=1)(x y:RealSix):
 massSq (O*ᵥx-O*ᵥy)=massSq (x-y):=by
 rw [←Matrix.mulVec_sub,mass_dot,mass_dot,
     ←Matrix.dotProduct_transpose_mulVec O (x-y) (O*ᵥ(x-y)),
     Matrix.mulVec_mulVec,ho,Matrix.one_mulVec]
theorem actual_no_rotated_gauge(n:ℕ)(hn:0<n)(ρ R:ℝ)(hρ:0<ρ)(hR:ρ<R)
 (O:Matrix (Fin 6) (Fin 6) ℝ)(ho:Oᵀ*O=1):
 ¬GaugeEquivalent (diagonalScalars (fun a=>O*ᵥbothPos n ρ R 1 a))
        (diagonalScalars (bothPos n ρ R (halfPhase n))) :=by
 intro H
 obtain ⟨σ,E⟩:=(ordered_positions_gauge_iff _ _).mp H
 apply no_centered_isometry n hn ρ R hρ hR (fun x=>O*ᵥx) (Matrix.mulVec_zero O) (orthogonal_mass O ho)
 intro x hx
 obtain ⟨a,rfl⟩:∃a,bothPos n ρ R 1 a=x:=by
  rcases hx with hx|hx
  · obtain ⟨j,hj⟩:=hx;exact ⟨Fin.castAdd n j,by simpa only [bothPos,Fin.addCases_left,Fin.addCases_right] using hj⟩
  · obtain ⟨j,hj⟩:=hx;exact ⟨Fin.natAdd n j,by simpa only [bothPos,Fin.addCases_left,Fin.addCases_right] using hj⟩
 rw [←σ.apply_symm_apply a,E]
 refine Fin.addCases ?_ ?_ (σ.symm a)
 · intro i;exact Or.inl ⟨i,by simp only [bothPos,Fin.addCases_left,Fin.addCases_right]⟩
 · intro i;exact Or.inr ⟨i,by simp only [bothPos,Fin.addCases_left,Fin.addCases_right]⟩
def crossRoot(n:ℕ)(ρ R:ℝ)(u:ℂ)(a b:Fin n):RealSix:=
 displacement (bothPos n ρ R u) (Fin.castAdd n a) (Fin.natAdd n b)
lemma crossRoot_equation(n:ℕ)(ρ R:ℝ)(u:ℂ)(a b:Fin n):
 crossRoot n ρ R u a b=ringPos n ρ 1 a-ringPos n R u b:=by
 funext I; simp only [crossRoot,displacement,bothPos,Fin.addCases_left,Fin.addCases_right,Pi.sub_apply]
theorem actual_aligned_W_minimum(n:ℕ)(hn:0<n)(ρ R:ℝ)(hρ:0<ρ)(hR:ρ<R):
 IsLeast (range fun p:Fin n×Fin n=>massSq (crossRoot n ρ R 1 p.1 p.2)) ((R-ρ)^2):=by
 constructor
 · exact ⟨(zeroIndex n hn,zeroIndex n hn),by
      change massSq (crossRoot n ρ R 1 (zeroIndex n hn) (zeroIndex n hn))=(R-ρ)^2
      rw [crossRoot_equation,aligned_cross_attained]⟩
 · rintro _ ⟨⟨a,b⟩,rfl⟩
   change (R-ρ)^2≤massSq (crossRoot n ρ R 1 a b)
   rw [crossRoot_equation]
   exact aligned_cross_lower n hn ρ R hρ (hρ.trans hR) a b
theorem actual_staggered_W_above(n:ℕ)(hn:0<n)(ρ R:ℝ)(hρ:0<ρ)(hR:ρ<R)(a b:Fin n):
 (R-ρ)^2<massSq (crossRoot n ρ R (halfPhase n) a b):=by
 rw [crossRoot_equation]
 exact staggered_cross_strict n hn ρ R hρ (hρ.trans hR) a b
theorem cross_F1_sq(n:ℕ)(α ρ R:ℝ)(hα:0<α)(u:ℂ)(a b:Fin n):
 (stringTension α*‖branePosition α (bothPos n ρ R u (Fin.natAdd n b))-
      branePosition α (bothPos n ρ R u (Fin.castAdd n a))‖)^2=
 massSq (crossRoot n ρ R u a b):=by
 rw [open_string_mass hα,←crossRoot,Real.sq_sqrt]
 unfold massSq;positivity
#print axioms actual_two_ring_injective
#print axioms physical_SU_vacua
#print axioms actual_no_rotated_gauge
#print axioms actual_aligned_W_minimum
#print axioms actual_staggered_W_above
#print axioms cross_F1_sq
end AdS5CFT4.Moduli.Polygon
