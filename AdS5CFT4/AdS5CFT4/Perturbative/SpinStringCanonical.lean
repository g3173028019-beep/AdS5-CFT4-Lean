import AdS5CFT4.Perturbative.FastStringSlowAction
import AdS5CFT4.Perturbative.FastSpinFunctional
import AdS5CFT4.Perturbative.SpinLoopHolonomy

/-! # Same leading Berry–Dirichlet action in uniform-charge slow time

The many-spin Berry overlap is actually differentiated; reflected ket
polarization supplies the correct sign. The string canonical form and
Hamiltonian are read from the real sphere phase space, with bounded
transverse momentum profile π₀ kept at λ/J. At a specified slow time the
two *spatially integrated* first-order Lagrangians have the same limit.
A global physical worldsheet additionally requires the solved fiber slope
to close. The circular family provides a full solution elsewhere.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.LongWave
open Filter Complex MeasureTheory Real Finset
open scoped BigOperators Topology

def spatialTangent (u v : Spinor) := mix (1/(2*π)) (horizontal u v) 0 u
theorem actual_strain (u v : Spinor) (hu : mag u=1) :
    dot (K u) (spatialTangent u v)=0 ∧ mag (spatialTangent u v)=
       (∑ q : Fin 3,(dbloch u v q)^2)/(16*π^2) := by
  obtain ⟨H,G⟩:=decomposed u v hu
  constructor
  · simp [spatialTangent,mix_dot,H]
  · rw [←dot_self,spatialTangent,dot_mix,mix_dot]
    simp [dot_self,G]; ring

def berryRead (u y : ℝ→Spinor) (n : ℕ) :=
  dx n*(I*∑ i : Fin (n+1),sip (reflected (u (site n i.val))) (reflected (y (site n i.val)))).re

def chainAction (u y : ℝ→Spinor) (n : ℕ) := berryRead u y (n+1) - gauge (reflected ∘ u) n

theorem gauge_reflect (u : ℝ→Spinor) (unit : ∀ x,mag (u x)=1) (n : ℕ) :
    gauge (reflected ∘ u) n=gauge u n := by
  unfold gauge
  congr 1;apply Finset.sum_congr rfl;intro i _
  by_cases h : i=finRotate (n+2) i
  · rw [←h]
    simp [bondElement]
  · exact congrArg Complex.re (reflected_bond (sample u n) (fun j=>unit _) h)

theorem canonical_dictionary {lam : ℝ} (hl : 0<lam) (u v y r : ℝ→Spinor)
    (unit : ∀ x,mag (u x)=1) (closed : u 1=u 0)
    (D : ∀ x b,HasDerivAt (fun t=>u t b) (v x b) x)
    (Cv : ∀ q,Continuous (fun x=>dbloch (u x) (v x) q))
    (Cβ : Continuous (fun x=>(sip (u x) (y x)).im))
    (Ch : Continuous (fun x=>dot (r x) (y x))) (Cr : Continuous (fun x=>mag (r x)))
    (Cc : Continuous (fun x=>dot (r x) (spatialTangent (u x) (v x)))) :
    let L₀:=∫ x in 0..1,(sip (u x) (y x)).im-strain u v x/2
    Tendsto (chainAction u y) atTop (𝓝 L₀) ∧
    Tendsto (fun n=>∫ x in 0..1,localAction n lam (sip (u x) (y x)).im (dot (r x) (y x))
      (mag (spatialTangent (u x) (v x))) (mag (r x)) (dot (r x) (spatialTangent (u x) (v x)))) atTop (𝓝 L₀) := by
  dsimp only
  have A : Continuous (strain u v) :=by unfold strain;fun_prop
  have a (x : ℝ) : mag (spatialTangent (u x) (v x))=strain u v x :=(actual_strain _ _ (unit x)).2
  constructor
  · have B:= (berry_continuum u y Cβ).comp (tendsto_add_atTop_nat 1)
    have E:=gauge_continuum u unit closed (fun q x=>dbloch (u x) (v x) q) (fun q x=>dbloch_deriv (D x) q) Cv
    have f (n : ℕ) : chainAction u y n=berryRead u y (n+1)-gauge u n :=by rw [chainAction,gauge_reflect u unit]
    simp only [funext f]
    convert B.sub E using 2
    · rfl
    rw [intervalIntegral.integral_sub (Cβ.intervalIntegrable 0 1) ((A.div_const 2).intervalIntegrable 0 1),intervalIntegral.integral_div]
    unfold strain
    rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum (f:=fun q x=>(dbloch (u x) (v x) q)^2) (fun q _=>((Cv q).pow 2).intervalIntegrable _ _)]
    ring
  · simp only [a]
    exact integrated_slow hl _ _ _ _ _ Cβ Ch A Cr Cc (strain_pos u v) (fun x=>mag_nonneg _)

end AdS5CFT4.Perturbative.LongWave
#print axioms AdS5CFT4.Perturbative.LongWave.canonical_dictionary
