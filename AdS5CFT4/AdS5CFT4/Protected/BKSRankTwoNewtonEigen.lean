import AdS5CFT4.Protected.BKSRankTwoNewtonSource
import AdS5CFT4.Protected.BKSRankTwoFaithfulChart
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open MvPolynomial Finset
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (D2)
open AdS5CFT4.SUSY.SU2TraceSpectrum
open AdS5CFT4.Perturbative.SU2Trace (fmono wABC)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj)
open scoped Classical BigOperators ComplexConjugate
lemma rank2_energy_level(p q:ℕ)(i:Fin (min p q+1)):2*levelValue (p+q+0) i=rank2Energy p q i:=by simp [levelValue,rank2Energy];ring
lemma actual_rank2_tower_D2(p q:ℕ)(i:Fin (min p q+1)):D2 0 1 (rank2Tower p q 0 i)=C (rank2Energy p q i)*rank2Tower p q 0 i:=by
 have H:=(actual_rank2_tower_joint p q 0 (by decide) i).1
 rwa [rank2_energy_level p q i] at H
lemma rank2_energy_inj(p q:ℕ):Function.Injective (fun i:Fin (min p q+1)=>rank2Energy p q i):=by
 intro i j E
 change rank2Energy p q i=rank2Energy p q j at E
 rw [←rank2_energy_level p q i,←rank2_energy_level p q j] at E
 exact levelValue_injective p q 0 (mul_left_cancel₀ (by norm_num : (2:ℂ)≠0) E)
lemma rank2_energy_real(p q k:ℕ):conj (rank2Energy p q k)=rank2Energy p q k:=by simp [rank2Energy,map_natCast,map_ofNat]
lemma rank2_inner_constL(c:ℂ)(F G:Poly 2 2):Gaussian.inner (C c*F) G=conj c*Gaussian.inner F G:=by
 rw [←inner_conj G (C c*F),inner_const_mul_actual_right,map_mul,inner_conj]
lemma actual_rank2_D2_herm(F G:Poly 2 2):Gaussian.inner (D2 0 1 F) G=Gaussian.inner F (D2 0 1 G):=by
 rw [actual_BKS_D2_H,actual_BKS_D2_H]
 have T(P:Poly 2 2):2*AdS5CFT4.Perturbative.HolomorphicFterm.H P=2•AdS5CFT4.Perturbative.HolomorphicFterm.H P:=by simp [nsmul_eq_mul]
 rw [T,T,inner_nsmul_actual,inner_nsmul_actual_right,AdS5CFT4.Perturbative.HolomorphicFterm.actual_hermitian]
theorem actual_rank2_tower_orthogonal(p q:ℕ)(i j:Fin (min p q+1))(h:i≠j):Gaussian.inner (rank2Tower p q 0 i) (rank2Tower p q 0 j)=0:=by
 have E:=actual_rank2_D2_herm (rank2Tower p q 0 i) (rank2Tower p q 0 j)
 rw [actual_rank2_tower_D2,actual_rank2_tower_D2,rank2_inner_constL,rank2_energy_real,inner_const_mul_actual_right] at E
 have T:(rank2Energy p q i-rank2Energy p q j)*Gaussian.inner (rank2Tower p q 0 i) (rank2Tower p q 0 j)=0:=by linear_combination E
 exact (mul_eq_zero.mp T).resolve_left (sub_ne_zero.mpr (fun e=>h (rank2_energy_inj p q e)))
lemma rank2_D2_sum{ι:Type*}(s:Finset ι)(F:ι→Poly 2 2):D2 0 1 (∑i∈s,F i)=∑i∈s,D2 0 1 (F i):=by
 simp_rw [actual_BKS_D2_H]
 have E:=map_sum (AdS5CFT4.Perturbative.HolomorphicFterm.Hmap (F:=Fin 2) (ι:=Fin 2)) F s
 change AdS5CFT4.Perturbative.HolomorphicFterm.H (∑i∈s,F i)=∑i∈s,AdS5CFT4.Perturbative.HolomorphicFterm.H (F i) at E
 rw [E,mul_sum]
theorem actual_rank2_source_expansion(p q:ℕ):∃c:Fin (min p q+1)→ℂ,invPull 2 (rank2Source p q)=∑i,C (c i)*rank2Tower p q 0 i:=by
 have W:(rank2Source p q).IsWeightedHomogeneous wABC (2*p+0,2*q+0):=by simpa [rank2Source,fmono,AdS5CFT4.Perturbative.SU2Trace.A,AdS5CFT4.Perturbative.SU2Trace.B,AdS5CFT4.Perturbative.SU2Trace.C] using fmono_grade p 0 q
 obtain ⟨c,H⟩:=actual_rank2_physical_tower_span p q 0 (by decide) (rank2Source p q) W
 refine ⟨c,?_⟩
 simpa only [MvPolynomial.smul_eq_C_mul] using H
def rank2NewtonFactor(p q m k:ℕ):ℂ:=∏j∈range m,(rank2Energy p q k-rank2Energy p q j)
lemma rank2NewtonFactor_succ(p q m k:ℕ):rank2NewtonFactor p q (m+1) k=rank2NewtonFactor p q m k*(rank2Energy p q k-rank2Energy p q m):=by simp [rank2NewtonFactor,prod_range_succ]
theorem actual_rank2_Newton_eigenExpansion(p q m:ℕ)(c:Fin (min p q+1)→ℂ)(h:invPull 2 (rank2Source p q)=∑i,C (c i)*rank2Tower p q 0 i):
 rank2Newton p q m=∑i,C (c i*rank2NewtonFactor p q m i)*rank2Tower p q 0 i:=by
 induction m with
 |zero=>simpa [rank2Newton,rank2NewtonFactor] using h
 |succ m ih=>
   rw [rank2Newton,ih,rank2_D2_sum,mul_sum,←sum_sub_distrib]
   apply sum_congr rfl;intro i _
   rw [rank2_D2_scalar,actual_rank2_tower_D2,rank2NewtonFactor_succ]
   simp only [map_mul,map_sub];ring
#print axioms actual_rank2_tower_orthogonal
#print axioms actual_rank2_source_expansion
#print axioms actual_rank2_Newton_eigenExpansion
end AdS5CFT4.Protected.TwoLoopBPS
