import AdS5CFT4.Moduli.CoulombRInertia
import AdS5CFT4.Gauge.SO6HiggsKinetic
/-! Finite-color actual R-inertia of the original commuting scalar
matrices, with physical positions Y converted by X=Y/(2πα′).
Reuse actual rotation tangent, matrix kinetic trace and inertia from
Moduli. New result evaluates every generator plane in the disk
covariance. No replacement of finite-color by a continuous density
until its moment limit is specified separately. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskInertia
open Finset Matrix Real
open AdS5CFT4.Moduli (Positions)
open AdS5CFT4.Moduli.CoulombR
open AdS5CFT4.Gauge.SO6 (plane pairField plane_skew)
open scoped BigOperators
def positionScale(α:ℝ):ℝ:=2*Real.pi*α
def eigenvalues {N:ℕ}(α:ℝ)(Y:Positions N):Positions N:=fun b i=>Y b i/positionScale α
def colorMoment {N:ℕ}(Y:Positions N)(i:Fin 6):ℝ:=∑b,Y b i^2
def diskMoment(a:ℝ)(i:Fin 6):ℝ:=if i.val<2 then a^2/4 else 0
theorem actual_plane_action(i j r:Fin 6)(ij:i≠j)(u:Fin 6→ℝ):
    (plane i j 1).mulVec u r=(if r=i then u j else 0)-(if r=j then u i else 0):=by
  simp only [Matrix.mulVec, dotProduct,plane,pairField,add_mul,Finset.sum_add_distrib]
  by_cases I:r=i
  · subst r;simp [ij,Ne.symm ij]
  · by_cases J:r=j
    · subst r;simp [ij,Ne.symm ij]
    · simp [I,J]
theorem actual_plane_norm(i j:Fin 6)(ij:i≠j)(u:Fin 6→ℝ):
    (∑r,(plane i j 1).mulVec u r*(plane i j 1).mulVec u r)=u i^2+u j^2:=by
  have E(r:Fin 6): (plane i j 1).mulVec u r*(plane i j 1).mulVec u r=
      (if r=i then u j^2 else 0)+(if r=j then u i^2 else 0):=by
    rw [actual_plane_action i j r ij]
    by_cases I:r=i
    · subst r;simp [ij,pow_two]
    · by_cases J:r=j
      · subst r;simp [Ne.symm ij,pow_two]
      · simp [I,J]
  simp_rw [E,Finset.sum_add_distrib]
  simp <;>ring
theorem actual_plane_inertia {N:ℕ}(g α:ℝ)(Y:Positions N)(i j:Fin 6)(ij:i≠j):
    inertia g (eigenvalues α Y) (plane i j 1) (plane i j 1)=
      (colorMoment Y i+colorMoment Y j)/(g^2*positionScale α^2):=by
  unfold inertia contraction action
  simp only [actual_plane_norm i j ij]
  unfold eigenvalues colorMoment
  simp_rw [div_pow]
  simp_rw [←add_div,←Finset.sum_div,Finset.sum_add_distrib,div_div]
  congr 1
  ring
theorem actual_moment_inertia {N:ℕ}(g α a:ℝ)(Y:Positions N)
    (moment:∀i,colorMoment Y i=(N:ℝ)*diskMoment a i)
    (i j:Fin 6)(ij:i≠j):
    inertia g (eigenvalues α Y) (plane i j 1) (plane i j 1)=
      (N:ℝ)*(diskMoment a i+diskMoment a j)/(g^2*positionScale α^2):=by
  rw [actual_plane_inertia g α Y i j ij,moment,moment]
  ring
theorem actual_three_classes {N:ℕ}(g α a:ℝ)(Y:Positions N)
    (moment:∀i,colorMoment Y i=(N:ℝ)*diskMoment a i):
    inertia g (eigenvalues α Y) (plane 0 1 1) (plane 0 1 1)=(N:ℝ)*a^2/(2*g^2*positionScale α^2) ∧
    (∀ (i j:Fin 6) (_:i.val<2) (_:2 ≤ j.val),
    inertia g (eigenvalues α Y) (plane i j 1) (plane i j 1)=(N:ℝ)*a^2/(4*g^2*positionScale α^2)) ∧
    (∀ (i j:Fin 6) (_:i≠j) (_:2 ≤ i.val) (_:2 ≤ j.val),
    
    inertia g (eigenvalues α Y) (plane i j 1) (plane i j 1)=0):=by
  refine ⟨?_,?_,?_⟩
  · rw [actual_moment_inertia g α a Y moment 0 1 (by decide)]
    norm_num [diskMoment] <;>ring
  · intro i j hi hj
    have H:i≠j:=by intro e;have J:=congrArg Fin.val e;omega
    rw [actual_moment_inertia g α a Y moment i j H]
    simp [diskMoment,hi,not_lt_of_ge hj] <;>ring
  · intro i j ij hi hj
    rw [actual_moment_inertia g α a Y moment i j ij]
    simp [diskMoment,not_lt_of_ge hi,not_lt_of_ge hj]
#print axioms actual_plane_action
#print axioms actual_plane_inertia
#print axioms actual_three_classes
end AdS5CFT4.Gauge.CoulombDiskInertia
