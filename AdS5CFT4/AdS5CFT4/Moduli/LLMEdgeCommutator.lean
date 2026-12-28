import AdS5CFT4.Moduli.LLMMeasuredEdge
/-! At *arbitrary fixed winding*, the particle-coordinate trace and its
actual Gaussian adjoint form a diagonal commutator on every Slater
determinant. This is an operator identity, not a signed count assigned
to allowed transitions. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Edge
open Matrix MvPolynomial Finset Ginibre
open AdS4CFT3.D4FluxHalfBPSFermiSea
open AdS4CFT3.D4FluxActualSchurQuotient (numerator)
open AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors (P)
open Finsupp (single)
open scoped BigOperators
def part {N:ℕ}(j:Fin N)(k:ℕ):Module.End ℂ (P N):=(pderiv j).toLinearMap^k
def annihilator(N k:ℕ):Module.End ℂ (P N):=∑j:Fin N,part j k
theorem part_fun {N:ℕ}(i:Fin N)(d:ℕ)(F:P N):part i d F=(pderiv i)^[d] F:=by rw [part,pow_apply_eq_iterate];rfl
theorem lower_fun {N:ℕ}(d:ℕ)(F:P N):annihilator N d F=lower d F:=by simp [annihilator,lower,LinearMap.sum_apply,part_fun]
def drift(n d:ℕ):ℂ:=((n+d).descFactorial d:ℂ)-(n.descFactorial d:ℂ)
theorem differentiate {N:ℕ}(j:Fin N)(d:ℕ)(s:Fin N→₀ℕ)(c:ℂ):
    part j d (monomial s c)=monomial (s-single j d) (c*(s j).descFactorial d):=by
  induction d with
  | zero=>simp [part,Nat.descFactorial]
  | succ d ih=>
    rw [part_fun,Function.iterate_succ_apply',←part_fun,ih,pderiv_monomial]
    have idx:(s-single j d)-single j 1=s-single j (d+1):=by
      ext k;simp only [Finsupp.tsub_apply,Finsupp.single_apply];split_ifs <;>omega
    rw [idx];congr 1;simp [Nat.descFactorial_succ,Finsupp.tsub_apply];ring
theorem mono_plus {N:ℕ}(j:Fin N)(d:ℕ)(s:Fin N→₀ℕ)(c:ℂ):
    part j d (X j^d*monomial s c)=monomial s (c*(s j+d).descFactorial d):=by
  rw [←monomial_single_add,differentiate]
  simp [add_comm]
theorem mono_minus {N:ℕ}(j:Fin N)(d:ℕ)(s:Fin N→₀ℕ)(c:ℂ):
    X j^d*part j d (monomial s c)=monomial s (c*(s j).descFactorial d):=by
  rw [differentiate,←monomial_single_add]
  by_cases h:d≤s j
  · have eq:single j d+(s-single j d)=s:=by
      ext k;by_cases e:j=k
      · subst k;simp [Finsupp.tsub_apply,Nat.add_sub_of_le h]
      · simp [Finsupp.tsub_apply,Finsupp.single_apply,e]
    rw [eq]
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h)]

theorem separate_coords {N:ℕ}{j l:Fin N}(ne:l≠j)(k d:ℕ)(F:P N):
    part j k (X l^d*F)=X l^d*part j k F:=by
  have perp:pderiv j (X l^d:P N)=0:=by simp [Derivation.leibniz_pow,pderiv_X_of_ne ne]
  induction k with
  | zero=>simp [part]
  | succ k ih=>
    simp only [part_fun,Function.iterate_succ_apply'] at ih ⊢
    rw [ih,pderiv_mul,perp,zero_mul,zero_add]
theorem total_diag {N:ℕ}(d:ℕ)(F:P N):annihilator N d (monomialTrace N d*F)-monomialTrace N d*annihilator N d F=
    ∑j:Fin N,(part j d (X j^d*F)-X j^d*part j d F):=by
  unfold annihilator monomialTrace;rw [sum_mul,sum_mul]
  simp only [LinearMap.sum_apply,map_sum,mul_sum]
  rw [←sum_sub_distrib];apply sum_congr rfl;intro j _
  rw [←sum_sub_distrib,sum_eq_single j]
  · intro l _ n;rw [separate_coords n.symm,sub_self]
  · simp

def commutator(N d:ℕ):Module.End ℂ (P N):=(annihilator N d).comp (LinearMap.mulLeft ℂ (monomialTrace N d))-
     (LinearMap.mulLeft ℂ (monomialTrace N d)).comp (annihilator N d)
theorem comm_apply {N:ℕ}(d:ℕ)(F:P N):commutator N d F=
    annihilator N d (monomialTrace N d*F)-monomialTrace N d*annihilator N d F:=rfl
theorem mono_comm {N:ℕ}(d:ℕ)(s:Fin N→₀ℕ)(c:ℂ):
    commutator N d (monomial s c)=C (∑j,drift (s j) d)*monomial s c:=by
  rw [comm_apply,total_diag,map_sum,sum_mul];apply sum_congr rfl;intro j _
  rw [mono_plus,mono_minus,←map_sub,C_mul_monomial];congr 1;unfold drift;ring
#print axioms mono_comm
end AdS5CFT4.Moduli.LLM.Edge
