import AdS5CFT4.Localization.TTStarHankel
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
/-! # Actual marginal-source derivatives, not a postulated Hankel matrix
The sphere Gaussian raw partition is differentiated at positive Im τ.
Every real successive derivative of the literal finite-dimensional
integral is the signed raw radial insertion, as follows from the exact
Gamma radial evaluation. In a family depending only on Im τ, chiral
and antichiral derivatives supply degree-dependent complex unit phases
and factors 1/2. After removing row/column phases, the physical
normalized source matrix is exactly the measured Hankel matrix above.
-/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.TTStarSphereJets
open TTStarRadialMeasure TTStarHankel

theorem raw_D{N:ℕ}(H:1<N)(k:ℕ){y:ℝ}(Y:0<y):
    HasDerivAt (raw N k) (-raw N (k+1) y) y:=by
  let c:ℝ:=angleFactor N*Gamma (shape N+k)/2
  have D:HasDerivAt (fun t:ℝ↦t^(-(shape N+k))) (-(shape N+k)*y^(-(shape N+k)-1)) y:=
    Real.hasDerivAt_rpow_const (Or.inl Y.ne')
  have E:=D.const_mul c
  have A:HasDerivAt (fun t:ℝ↦c*t^(-(shape N+k))) (-raw N (k+1) y) y:=by
    convert E using 1
    rw [actual_radial H (k+1) Y]
    have P:0<shape N+k:=by have Q:=shape_positive H;positivity
    push_cast
    rw [show shape N+((k:ℝ)+1)=shape N+k+1 by ring,Gamma_add_one P.ne',
      show -(shape N+k+1)=-(shape N+k)-1 by ring]
    unfold c
    ring
  apply A.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds Y] with t T
  rw [actual_radial H k T]
  unfold c
  ring

theorem true_iterated{N:ℕ}(H:1<N)(k:ℕ){y:ℝ}(Y:0<y):
    iteratedDeriv k (raw N 0) y=(-1:ℝ)^k*raw N k y:=by
  induction k generalizing y with
  | zero=>simp
  | succ k ih=>
    have E:iteratedDeriv k (raw N 0)=ᶠ[𝓝 y] (fun z↦(-1:ℝ)^k*raw N k z):=by
      filter_upwards [eventually_gt_nhds Y] with z Z
      exact ih Z
    rw [iteratedDeriv_succ,E.deriv_eq,((raw_D H k Y).const_mul ((-1:ℝ)^k)).deriv,pow_succ]
    ring

theorem source_matrix{N:ℕ}(H:1<N){y:ℝ}(Y:0<y)(r:ℕ)(i j:Fin r):
    sphereGram N r y i j=
      ((-1:ℝ)^(i.val+j.val)*iteratedDeriv (i.val+j.val) (raw N 0) y)/
        (2^(i.val+j.val)*raw N 0 y):=by
  rw [actual_source_entry H Y,true_iterated H _ Y]
  rw [←mul_assoc,←mul_pow]
  norm_num
  ring

#print axioms raw_D
#print axioms true_iterated
#print axioms source_matrix
end AdS5CFT4.Localization.TTStarSphereJets
