import AdS5CFT4.Moduli.D3BlackRicci
import AdS4CFT3.RoundThreeFrame

/-! Unlike the planar brane, a curved S³ horizon needs a non-coordinate
frame. Reuse the CP72 unit-quaternion frame and *its actual vector-field
bracket*, not old ABJM dynamics. The frame correction to the 5d ingoing
connection is computed by the non-coordinate Koszul formula. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global
open Black Black.Ix Matrix Filter Set
open scoped BigOperators Topology

def angular : Ix→Ix→Ix→ℝ
  | x k,x i,x j => AdS4CFT3.OneLoop.Frame.eps i j k
  | _,_,_ => 0

def bracketCoeff (k i j : Ix) := 2*angular k i j

/-- The angular structure constants in the five-dimensional chart are
read from the actual bracket of tangent fields on the unit quaternion
sphere, not a postulated curvature constant. -/
theorem sphere_frame_source (q : AdS4CFT3.OneLoop.Frame.H) (hq : ‖q‖=1) (i j : Fin 3) :
    inner ℝ (AdS4CFT3.OneLoop.Frame.frame i q) (AdS4CFT3.OneLoop.Frame.frame j q) = (if i=j then 1 else 0) ∧
    VectorField.lieBracket ℝ (AdS4CFT3.OneLoop.Frame.frame i) (AdS4CFT3.OneLoop.Frame.frame j) q =
      ∑ k : Fin 3, bracketCoeff (x k) (x i) (x j) • AdS4CFT3.OneLoop.Frame.frame k q :=
  ⟨AdS4CFT3.OneLoop.Frame.frame_orthonormal hq i j,AdS4CFT3.OneLoop.Frame.frame_lie_bracket i j q⟩

def koszulCorrection (u f : ℝ) (k a b : Ix) := sum5 (fun p ↦ inverse 1 u f k p/2*
    sum5 (fun l ↦ -metric 1 u f a l * bracketCoeff l b p +
      metric 1 u f b l * bracketCoeff l p a + metric 1 u f p l * bracketCoeff l a b))

private theorem eps_cycle (i j k : Fin 3) : AdS4CFT3.OneLoop.Frame.eps i j k=AdS4CFT3.OneLoop.Frame.eps j k i := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [AdS4CFT3.OneLoop.Frame.eps]

theorem koszul_exact {u : ℝ} (hu : 0<u) (f : ℝ) (k a b : Ix) :
    koszulCorrection u f k a b=angular k a b := by
  cases k <;> cases a <;> cases b <;> simp [koszulCorrection,sum5,inverse,metric,bracketCoeff,
    angular,ite_mul,mul_ite,ite_div,neg_ite]
  all_goals first
    | (rename_i k i j; rw [eps_cycle j k i,eps_cycle k i j]; field_simp; ring)
    | (rename_i k i j; fin_cases k <;> fin_cases i <;> fin_cases j <;>
       norm_num [Fin.sum_univ_three,AdS4CFT3.OneLoop.Frame.eps] <;> field_simp [hu.ne'] <;> ring)

def roundConnection (F : ℝ→ℝ) (u : ℝ) (k a b : Ix) :=
  christoffel 1 F u k a b + koszulCorrection u (F u) k a b

theorem round_components {F : ℝ→ℝ} {u df : ℝ} (hu : 0<u) (d : HasDerivAt F df u) (k a b : Ix) :
    roundConnection F u k a b = symbols 1 u (F u) df k a b+angular k a b := by
  rw [roundConnection,christoffel_components (by norm_num) hu d,koszul_exact hu]

theorem round_derivative {F D : ℝ→ℝ} {u DD : ℝ} (hu : 0<u) (d : ∀t>0,HasDerivAt F (D t) t)
    (d2 : HasDerivAt D DD u) (k a b : Ix) :
    deriv (fun t ↦ roundConnection F t k a b) u=symbolsJet 1 u (F u) (D u) DD k a b := by
  have e : (fun t ↦ roundConnection F t k a b) =ᶠ[𝓝 u]
    (fun t ↦ symbols 1 t (F t) (D t) k a b+angular k a b) := by
    filter_upwards [eventually_gt_nhds hu] with t ht
    exact round_components ht (d _ ht) k a b
  rw [e.deriv_eq]
  exact ((actual_symbols_jet 1 hu (d _ hu) d2 k a b).add_const (angular k a b)).deriv

#print axioms sphere_frame_source
#print axioms round_components
end AdS5CFT4.Moduli.Global
