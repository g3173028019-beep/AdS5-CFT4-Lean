import AdS5CFT4.Protected.GlobalExcitedDescendant
import AdS5CFT4.Protected.GlobalExcitedSingletCount
/-! The actual scalar level-two trace descendant is orthogonal to
the second eigenstate in the original measured two-particle
Hilbert norm. The physical radial conjugation P†=K and rotational
covariance then identify this second direction as the primary:
the level-one two-particle space is the vector ground×l=1, and
the only invariant real vector-to-vector coefficient is a scalar
matrix. The representation inputs are explicit. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic.Excited
open Real Complex MvPolynomial Finset
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj inner_add_left inner_add_right)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped ComplexConjugate

theorem true_vector_Gram(v w:Fin 2→ℝ):
 Gaussian.inner (vectorState v) (vectorState w)=((v 0*w 0+v 1*w 1:ℝ):ℂ):=by
 obtain ⟨A,B,AB⟩:=actual_pair_Gram
 have BA:Gaussian.inner BState AState=0:=by rw [←inner_conj,AB,map_zero]
 unfold vectorState
 simp only [AdS5CFT4.Perturbative.BargmannTransport.inner_add_left,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,inner_scalarL,inner_scalarR,A,B,AB,BA,
     Complex.conj_ofReal,mul_zero,zero_mul,mul_one,zero_add,add_zero]
 push_cast
 ring

theorem actual_primary_orthogonal{Δ:ℝ}(hΔ:2≤Δ):
 Gaussian.inner (groundTraceState Δ) (vectorState (primVector Δ))=0∧
 Gaussian.inner (vectorState (primVector Δ)) (vectorState (primVector Δ))=((2*Δ-1:ℝ):ℂ):=by
 constructor
 · rw [actual_descendant_vector hΔ,inner_scalarL,true_vector_Gram]
   simp [descVector,primVector]
   ring <;> simp
 · rw [true_vector_Gram]
   simp [primVector,←pow_two,sq_sqrt (by linarith:0≤Δ),sq_sqrt (by linarith:0≤Δ-1)]
   push_cast
   ring <;> simp
/-- The actual matrix of K_a to vector level-one states has
rotational covariance (the checked double-flip and quarter-turn
invariance). Its trace is the adjoint P² ground matrix element
(up to the physical nonzero P-ground normalization). Thus it
vanishes in every projected component, not just in the sum. -/
theorem actual_primary_lowering{Δ:ℝ}(hΔ:2≤Δ)(M:M4)
 (cov:isometryInvariant M)(c:ℝ)(hc:c≠0)
 (adjoint:((c*M.trace:ℝ):ℂ)=Gaussian.inner (groundTraceState Δ) (vectorState (primVector Δ))):
 M=0:=by
 rw [(actual_primary_orthogonal hΔ).1] at adjoint
 have T:c*M.trace=0:=by exact_mod_cast adjoint
 exact traceless_no_singlet M cov ((mul_eq_zero.mp T).resolve_left hc)

#print axioms true_vector_Gram
#print axioms actual_primary_lowering
end AdS5CFT4.Protected.GlobalQuartic.Excited
