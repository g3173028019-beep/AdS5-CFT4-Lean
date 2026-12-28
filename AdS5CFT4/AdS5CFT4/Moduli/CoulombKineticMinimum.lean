import AdS5CFT4.Moduli.CoulombKineticGauss
/-! Exact kinetic quotient of the actual finite-color scalar
matrix model. No separation assumption is needed. Minimizing the
true time-connection energy removes only the vertical color motion;
Gauss precisely characterizes the attaining connections. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombKinetic
open Matrix Finset
open scoped Matrix BigOperators

def flatNumerator {N:ℕ}(v:Positions N):ℝ:=∑ I,∑ a,(v a I)^2
def angular {N:ℕ}(x:Positions N)(K A:Color N):ℝ:=
  ∑ a:Fin N,∑ b:Fin N,massSq (displacement x b a)*Complex.normSq ((K-A) b a)
def energy {N:ℕ}(g:ℝ)(x v:Positions N)(K A:Color N):ℝ:=
  (∑ I,((dTime x v K A I)ᴴ*dTime x v K A I).trace.re)/(2*g^2)
def flatEnergy {N:ℕ}(g:ℝ)(v:Positions N):ℝ:=flatNumerator v/(2*g^2)

theorem actual_kinetic_numerator {N:ℕ}(x v:Positions N)(K A:Color N):
    (∑ I,((dTime x v K A I)ᴴ*dTime x v K A I).trace.re)=flatNumerator v+angular x K A:=by
  simp only [trace_adjoint_mul_self,Complex.ofReal_re,frobeniusSq,entry_norm]
  simp_rw [Finset.sum_add_distrib]
  congr 1
  · simp [flatNumerator]
  · unfold angular
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    simp [massSq,Finset.sum_mul]

theorem massSq_nonneg (d:RealSix):0≤massSq d:=sum_nonneg fun _ _=>sq_nonneg _
theorem angular_nonneg {N:ℕ}(x:Positions N)(K A:Color N):0≤angular x K A:=
  sum_nonneg fun a _=>sum_nonneg fun b _=>mul_nonneg (massSq_nonneg _) (Complex.normSq_nonneg _)

theorem angular_zero_iff {N:ℕ}(x:Positions N)(K A:Color N):angular x K A=0 ↔ residualAllowed x K A:=by
  constructor
  · intro h a b sep
    have T:massSq (displacement x a b)*Complex.normSq ((K-A) a b)=0:=by
      have S: (∑ a:Fin N,∑ b:Fin N,massSq (displacement x b a)*Complex.normSq ((K-A) b a))=0:=h
      have U: (∑ i:Fin N,massSq (displacement x i b)*Complex.normSq ((K-A) i b))=0:=
        (sum_eq_zero_iff_of_nonneg (fun j (_:j∈univ)=>sum_nonneg fun i _=>
          mul_nonneg (massSq_nonneg (displacement x i j)) (Complex.normSq_nonneg _))).mp S b (mem_univ _)
      exact (sum_eq_zero_iff_of_nonneg (fun i (_:i∈univ)=>mul_nonneg
        (massSq_nonneg (displacement x i b)) (Complex.normSq_nonneg _))).mp U a (mem_univ _)
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp T).resolve_left (mass_ne_sep x sep))
  · intro h
    unfold angular
    have E(a b:Fin N):massSq (displacement x b a)*Complex.normSq ((K-A) b a)=0:=by
      by_cases sep:x b=x a
      · rw [mass_zero_same x sep,zero_mul]
      · rw [h b a sep,Complex.normSq_zero,mul_zero]
    simp_rw [E];simp

theorem exact_reduction {N:ℕ}(g:ℝ)(x v:Positions N)(K A:Color N):
    energy g x v K A=flatEnergy g v+angular x K A/(2*g^2):=by
  rw [energy,actual_kinetic_numerator,flatEnergy,add_div]

theorem energy_lower {N:ℕ}(g:ℝ)(x v:Positions N)(K A:Color N):
    flatEnergy g v≤energy g x v K A:=by
  rw [exact_reduction]
  have H:0≤angular x K A/(2*g^2):=div_nonneg (angular_nonneg x K A) (by positivity)
  linarith

theorem energy_equal_iff_gauss {N:ℕ}{g:ℝ}(hg:g≠0)(x v:Positions N)(K A:Color N):
    energy g x v K A=flatEnergy g v ↔ gauss x v K A=0:=by
  rw [exact_reduction,add_eq_left,div_eq_zero_iff,or_iff_left (by positivity : 2*g^2≠0),
    angular_zero_iff,gauss_iff_residual]

theorem connection_minimum {N:ℕ}{g:ℝ}(hg:g≠0)(x v:Positions N){K:Color N}(hK:K.IsHermitian):
    IsLeast {e:ℝ|∃A:Color N,A.IsHermitian ∧ e=energy g x v K A} (flatEnergy g v):=by
  constructor
  · refine ⟨K,hK,?_⟩
    symm
    apply (energy_equal_iff_gauss hg x v K K).mpr
    rw [gauss_iff_residual]
    intro a b _;simp
  · intro e he
    obtain ⟨A,_,rfl⟩:=he
    exact energy_lower g x v K A

#print axioms actual_kinetic_numerator
#print axioms energy_equal_iff_gauss
#print axioms connection_minimum
end AdS5CFT4.Moduli.CoulombKinetic
