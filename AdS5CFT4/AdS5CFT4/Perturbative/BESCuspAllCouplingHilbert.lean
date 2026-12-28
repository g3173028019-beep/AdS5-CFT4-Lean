import AdS5CFT4.Perturbative.BESCuspHilbertGram
import AdS5CFT4.Perturbative.BESCuspHilbertDressing
import AdS5CFT4.Perturbative.BESCuspCoerciveFactor
/-! # Genuine arbitrary finite real coupling solvability of the BES equation.
With A=4g²K₀ and B=4g²K₁ on the actual thermal L², the independently
measured dressing order gives I+A+B+2BA. The coercive factorization
then yields a unique solution for every input in this Hilbert space.
In particular the physical inhomogeneous potential gives the unique
bounded continuous solution of the original integral equation after
choosing its continuous representative. The planar high-spin BES
equation is a physical input, not a theorem deriving finite-N SYM. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped InnerProductSpace BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false
def opEven(g:ℝ):H→L[ℝ]H:=(4*g^2)•HOp (evenKernel g)
def opOdd(g:ℝ):H→L[ℝ]H:=(4*g^2)•HOp (oddKernel g)
theorem positive_scale {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a:ℝ)(A:0≤a)(T:V→L[ℝ]V)(P:OpPositive T):OpPositive (a•T):=by
  intro x
  change 0≤⟪a•T x,x⟫_ℝ
  rw [real_inner_smul_left]
  exact mul_nonneg A (P x)
theorem even_positive(g:ℝ):OpPositive (opEven g):=
  positive_scale (4*g^2) (by positivity) (HOp (evenKernel g)) (actual_even_positive g)
theorem odd_positive(g:ℝ):OpPositive (opOdd g):=
  positive_scale (4*g^2) (by positivity) (HOp (oddKernel g)) (actual_odd_positive g)
theorem exact_full_operator(g:ℝ)(f:H):
    FOp (opEven g) (opOdd g) f=f+(4*g^2)•HOp (fullKernel g) f:=by
  rw [F_eval,HOp_full]
  change f+(4*g^2)•HOp (evenKernel g) f+(4*g^2)•HOp (oddKernel g) f+
    (2:ℝ)•((4*g^2)•HOp (oddKernel g) ((4*g^2)•HOp (evenKernel g) f))=
      f+(4*g^2)•(HOp (evenKernel g) f+HOp (oddKernel g) f+(8*g^2)•HOp (oddKernel g) (HOp (evenKernel g) f))
  rw [map_smul]
  simp only [smul_add,smul_smul]
  rw [show (2:ℝ)*(4*g^2*(4*g^2))=4*g^2*(8*g^2) by ring]
  abel
theorem actual_H_solution(g:ℝ)(y:H):
    ∃! f:H,f+(4*g^2)•HOp (fullKernel g) f=y:=by
  simpa only [←exact_full_operator g] using
    doubled_resolvent (opEven g) (opOdd g) (even_positive g) (odd_positive g) y
def weightedForcing(g:ℝ):H:=BtoH (potential (fullKernel g))
def pointRep(g:ℝ)(f:H):B:=potential (fullKernel g)-(4*g^2)•HtoB (fullKernel g) f
theorem rep_lifts(g:ℝ)(f:H)
    (F:f+(4*g^2)•HOp (fullKernel g) f=weightedForcing g):BtoH (pointRep g f)=f:=by
  unfold pointRep
  rw [map_sub,map_smul]
  change weightedForcing g-(4*g^2)•HOp (fullKernel g) f=f
  rw [←F];abel
theorem rep_solves(g:ℝ)(f:H)
    (F:f+(4*g^2)•HOp (fullKernel g) f=weightedForcing g):
    ∀t:ℝ,pointRep g f t=Kfull g t 0-4*g^2*thermalApply (fullKernel g) (pointRep g f) t:=by
  intro t
  rw [←Happly_BCF,rep_lifts g f F]
  rfl
theorem BCF_solution_lifts(g:ℝ)(b:B)
    (F:∀t:ℝ,b t=Kfull g t 0-4*g^2*thermalApply (fullKernel g) b t):
    BtoH b+(4*g^2)•HOp (fullKernel g) (BtoH b)=weightedForcing g:=by
  have E:b=pointRep g (BtoH b):=by
    ext t
    change b t=Kfull g t 0-4*g^2*Happly (fullKernel g) (BtoH b) t
    rw [Happly_BCF,F]
  have T:=congrArg BtoH E
  unfold pointRep at T
  rw [map_sub,map_smul] at T
  change BtoH b=weightedForcing g-(4*g^2)•HOp (fullKernel g) (BtoH b) at T
  exact eq_sub_iff_add_eq.mp T
theorem actual_finite_g_BES(g:ℝ):
    ∃! b:B,∀t:ℝ,b t=Kfull g t 0-4*g^2*thermalApply (fullKernel g) b t:=by
  obtain ⟨f,F,U⟩:=actual_H_solution g (weightedForcing g)
  refine ⟨pointRep g f,rep_solves g f F,?_⟩
  intro b B
  have E: BtoH b=f:=U (BtoH b) (BCF_solution_lifts g b B)
  ext t
  rw [B]
  change _=Kfull g t 0-4*g^2*Happly (fullKernel g) f t
  rw [←Happly_BCF,E]
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.actual_finite_g_BES
