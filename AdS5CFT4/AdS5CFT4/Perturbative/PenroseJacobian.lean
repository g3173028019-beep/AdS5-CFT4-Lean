import AdS5CFT4.Perturbative.D3BMNLimit

/-! # Actual differentials of the ambient coordinate maps

The global AdS and S chart velocities used in the metric comparison are the
literal derivatives of the embeddings along arbitrary parameterized curves.
The inverse Poincaré patch velocities are also derived on P≠0. Only one
real derivative per component is required, so no extension away from the
two sphere constraints is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Penrose
open AdS5CFT4.Moduli
set_option linter.unusedSimpArgs false

structure HasAmbVel (f : ℝ → Amb) (v : Amb) (s : ℝ) : Prop where
  P : HasDerivAt (fun u => (f u).P) v.P s
  Q : HasDerivAt (fun u => (f u).Q) v.Q s
  X : ∀ i, HasDerivAt (fun u => (f u).X i) (v.X i) s

theorem actual_turn {a β : ℝ → ℝ} {s v b : ℝ} (ha : HasDerivAt a v s)
    (hb : HasDerivAt β b s) :
    HasDerivAt (fun u => a u*Real.cos (β u)) (turnA (β s) v (a s*b)) s ∧
    HasDerivAt (fun u => a u*Real.sin (β u)) (turnB (β s) v (a s*b)) s := by
  constructor
  · convert ha.mul ((Real.hasDerivAt_cos _).comp s hb) using 1 <;> simp [turnA,Pi.mul_def,Function.comp_def] <;> ring
  · convert ha.mul ((Real.hasDerivAt_sin _).comp s hb) using 1 <;> simp [turnB,Pi.mul_def,Function.comp_def] <;> ring

theorem actual_global_velocity {t ρ : ℝ → ℝ} {n : ℝ → Four} {s : ℝ} {v : GlobalVel}
    (ht : HasDerivAt t v.dt s) (hr : HasDerivAt ρ v.dρ s)
    (hn : ∀ i,HasDerivAt (fun u => n u i) (v.dn i) s) :
    HasAmbVel (fun u => globalPoint (t u) (ρ u) (n u)) (globalV (t s) (ρ s) (n s) v) s := by
  have hT := actual_turn ((Real.hasDerivAt_cosh _).comp s hr) ht
  have hS (i : Fin 4) : HasDerivAt (fun u => Real.sinh (ρ u)*n u i)
      (rvec (Real.sinh (ρ s)) (Real.cosh (ρ s)*v.dρ) (n s) v.dn i) s := by
    exact ((Real.hasDerivAt_sinh _).comp s hr).mul (hn i)
  constructor
  · simpa [globalPoint,globalV,hyperFrame,sixAmb,rvec,turnA,Pi.add_def,Pi.sub_def,Function.comp_def] using hT.1.add (hS 0)
  · simpa [globalPoint,globalV,hyperFrame,sixAmb,rvec,turnA,Pi.add_def,Pi.sub_def,Function.comp_def] using hT.1.sub (hS 0)
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [globalPoint,globalV,hyperFrame,sixAmb,turnB,Function.comp_def] using hT.2
    · simpa [globalPoint,globalV,hyperFrame,sixAmb,Fin.tail,rvec] using hS j.succ

theorem actual_sphere_velocity {ψ θ : ℝ → ℝ} {k : ℝ → Four} {s : ℝ} {v : GlobalVel}
    (hψ : HasDerivAt ψ v.dψ s) (hθ : HasDerivAt θ v.dθ s)
    (hk : ∀ i,HasDerivAt (fun u => k u i) (v.dk i) s) (i : Fin 6) :
    HasDerivAt (fun u => spherePoint (ψ u) (θ u) (k u) i) (sphereV (ψ s) (θ s) (k s) v i) s := by
  have hT := actual_turn ((Real.hasDerivAt_cos _).comp s hθ) hψ
  have hS (j : Fin 4) : HasDerivAt (fun u => Real.sin (θ u)*k u j)
      (rvec (Real.sin (θ s)) (Real.cos (θ s)*v.dθ) (k s) v.dk j) s :=
    ((Real.hasDerivAt_sin _).comp s hθ).mul (hk j)
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [spherePoint,sphereV,sphereFrame,sixEucl,turnA,Function.comp_def] using hT.1
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa [spherePoint,sphereV,sphereFrame,sixEucl,turnB,Function.comp_def] using hT.2
    · simpa [spherePoint,sphereV,sphereFrame,sixEucl,rvec] using hS j

theorem actual_inverse_velocity {f : ℝ → Amb} {s : ℝ} {v : Amb} (h : HasAmbVel f v s)
    (hp : (f s).P≠0) :
    HasDerivAt (fun t => backZ (f t)) (backDZ (f s) v) s ∧
    ∀ i, HasDerivAt (fun t => backX (f t) i) (backDX (f s) v i) s := by
  have hz : HasDerivAt (fun t => backZ (f t)) (backDZ (f s) v) s := by
    simpa [backZ,backDZ,Pi.div_def] using (hasDerivAt_const s (1:ℝ)).div h.P hp
  refine ⟨hz,fun i => ?_⟩
  simpa [backX,backDX,mix,add_comm,Pi.mul_def] using hz.mul (h.X i)

end AdS5CFT4.Perturbative.Penrose
#print axioms AdS5CFT4.Perturbative.Penrose.actual_global_velocity
#print axioms AdS5CFT4.Perturbative.Penrose.actual_sphere_velocity
#print axioms AdS5CFT4.Perturbative.Penrose.actual_inverse_velocity
