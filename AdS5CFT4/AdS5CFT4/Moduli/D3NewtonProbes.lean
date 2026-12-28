import AdS5CFT4.Moduli.D3FarFieldInverse
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-! For N elementary equal-charge branes, Newton identities improve
the sufficient cutoff from 2N−1 to N. The proof reuses the independently
formalized finite-rank polynomial identity on the protected SYM side.
It does not transfer this bound to arbitrary real source weights.
Use the same Mathlib Newton kernel as Protected.SingleTrace.newton,
without pulling an unrelated archived Gaussian-measure dependency. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles.Tomography
open Finset MvPolynomial
open scoped BigOperators
variable {N:ℕ}
def readSym(x:Fin N→ℂ):MvPolynomial (Fin N) ℂ →+* ℂ:=MvPolynomial.eval x
abbrev power(N k:ℕ):MvPolynomial (Fin N) ℂ:=MvPolynomial.psum (Fin N) ℂ k
abbrev elementary(N k:ℕ):MvPolynomial (Fin N) ℂ:=MvPolynomial.esymm (Fin N) ℂ k
theorem read_power(x:Fin N→ℂ)(k:ℕ):readSym x (power N k)=∑a,x a^k :=by
  simp [readSym,power,psum]
theorem read_zero(x:Fin N→ℂ):readSym x (elementary N 0)=1 :=by simp [readSym,elementary,esymm]
theorem beyond(x:Fin N→ℂ)(k:ℕ)(hk:N<k):readSym x (elementary N k)=0 :=by
  have hn:(univ:Finset (Fin N)).card<k:=by simpa using hk
  simp [readSym,elementary,esymm,Finset.powersetCard_eq_empty.mpr hn]
theorem newton_determines (x y:Fin N→ℂ)(obs:∀k≤N,∑a,x a^k=∑a,y a^k):
    ∀k,readSym x (power N k)=readSym y (power N k) ∧
      readSym x (elementary N k)=readSym y (elementary N k) :=by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases z:k=0
    · subst k;simp [read_zero,read_power]
    have pos:0<k:=by omega
    have tab (w:Fin N→ℂ):=congrArg (readSym w) (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℂ k pos)
    simp only [map_sub,map_sum,map_mul,map_pow,map_neg,map_one,map_natCast] at tab
    have eqsum:
        (∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k,
          (-1:ℂ)^a.1*readSym x (elementary N a.1)*readSym x (power N a.2))=
        ∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k,
          (-1:ℂ)^a.1*readSym y (elementary N a.1)*readSym y (power N a.2) :=by
      apply sum_congr rfl;intro a ha
      obtain ⟨ha,lo,hi⟩:=mem_filter.mp ha
      have ad:=mem_antidiagonal.mp ha
      rw [(ih _ hi).2,(ih a.2 (by omega)).1]
    by_cases small:k≤N
    · have eqp: readSym x (power N k)=readSym y (power N k):=by
        simpa only [read_power] using obs k small
      refine ⟨eqp,mul_left_cancel₀ (a:=(-1:ℂ)^(k+1)*(k:ℂ)) ?_ ?_⟩
      · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast z)
      · linear_combination (tab y)-(tab x)+eqp+eqsum
    · have ex:=beyond x k (by omega); have ey:=beyond y k (by omega)
      refine ⟨?_,ex.trans ey.symm⟩
      rw [tab x,tab y,ex,ey,eqsum]

theorem rank_N_probes (x y:Positions N)
    (obs:∀t:ℕ,t≤2*N→∀k≤N,∑a,polarRoot (curve t) (x a)^k=∑a,polarRoot (curve t) (y a)^k):
    ∃σ:Equiv.Perm (Fin N),∀a,x (σ a)=y a :=by
  apply positions_from_curve; intro t k _
  apply (show ∀u:ℕ,∑a,polarRoot (curve t) (x a)^u=∑a,polarRoot (curve t) (y a)^u from ?_) k
  have small (u:ℕ)(hu:u≤N):∑a,polarRoot (curve t) (x a)^u=∑a,polarRoot (curve t) (y a)^u :=by
    have sp:=probeGrid (spectrumPoly x u-spectrumPoly y u) (2*N)
      ((Polynomial.natDegree_sub_le _ _).trans ((max_le (spectrum_degree x u) (spectrum_degree y u)).trans (by omega)))
      (fun j hj↦by simp [Polynomial.eval_sub,spectrum_eval,obs j hj u hu])
    simpa [spectrum_eval] using congrArg (Polynomial.eval (t:ℂ)) (sub_eq_zero.mp sp)
  intro u;simpa only [read_power] using (newton_determines _ _ small u).1

#print axioms rank_N_probes
end AdS5CFT4.Moduli.Multipoles.Tomography
