import AdS5CFT4.Protected.AllExtremalPlanar
import AdS5CFT4.Protected.PlanarGenusCoefficients

/-! Genuine raw single-trace first genus correction from the
 independently checked finite-matrix raising/lowering Ward
 recursion and the actual all two-incoming trace planar coefficient.
 This is the raw diagonal term ONLY, before monic multitrace
 orthogonalization in PlanarMonicGenus. -/
noncomputable section
namespace AdS5CFT4.Protected.RawGenus
open Finset Filter MvPolynomial
open AdS5CFT4.Protected.TraceSplit
open AdS5CFT4.Protected.ExtremeTrace
open AdS5CFT4.Moduli.LLM.Radial (W Wstar W_adjoint)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj actual_adjoint inner_sum_left inner_sum_right)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical Topology ComplexConjugate

def rawNorm(N p:ℕ):ℂ:=Gaussian.inner (tr N p) (tr N p)

theorem raw_norm_recursion(N m:ℕ)(hm:0<m):
 (m:ℂ)*rawNorm N (m+1)=((m+1:ℕ):ℂ)*∑a∈range m,Gaussian.inner (tr N m) (group N a (m-a)):=by
 have H:=W_adjoint (tr N m) (tr N (m+1))
 rw [raising N m hm,lowering N m,left_count,right_count,inner_sum_right] at H
 exact H

lemma linear_trace_adjoint(N:ℕ)(F G:P N):Gaussian.inner (tr N 1*F) G=Gaussian.inner F (centerDeriv G):=
 AdS5CFT4.Protected.SingleParticle.center_adjoint_actual F G

lemma one_extremal(N b:ℕ)(hb:0<b):three N 1 b=((b+1:ℕ):ℂ)*rawNorm N b:=by
 unfold three group
 rw [show 1+b=b+1 by omega,linear_trace_adjoint,center_first,right_count]
 rfl

lemma triple_symm(a b N:ℕ):three N a b=three N b a:=by
 unfold three group;rw [mul_comm,add_comm]

lemma raw_norm_one(N:ℕ):rawNorm N 1=N:=by
 rw [rawNorm]
 conv_lhs => arg 1;rw [show tr N 1=tr N 1*1 by simp]
 rw [linear_trace_adjoint,show 1=0+1 by rfl,center_first]
 simp only [Nat.zero_add,one_smul,tr_zero]
 rw [show (N:P N)=C (N:ℂ) by simp,←mul_one (C (N:ℂ):P N),inner_scalarR]
 simp [Gaussian.inner_coeff,Gaussian.multiplicity]

lemma raw_norm_two(N:ℕ):rawNorm N 2=2*(N:ℂ)^2:=by
 have H:=raw_norm_recursion N 1 (by decide)
 simp only [Nat.cast_one,one_mul,Nat.reduceAdd,sum_range_one,tsub_zero] at H
 rw [group,tr_zero,show (N:P N)=C (N:ℂ) by simp,inner_scalarR] at H
 change rawNorm N 2=2*((N:ℂ)*rawNorm N 1) at H
 rw [raw_norm_one] at H
 push_cast at H
 convert H using 1 <;>ring

lemma normalized_raw_all(k:ℕ)(hk:0<k):Tendsto (fun N:ℕ=>rawNorm N k/(N:ℂ)^k) atTop (𝓝 (k:ℂ)):=by
 by_cases H:k=1
 · subst k
   apply tendsto_const_nhds.congr'
   filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
   rw [raw_norm_one,pow_one,div_self (by exact_mod_cast (show N≠0 by omega))]
   simp
 · exact normalized_single k (by omega)

lemma all_triple_planar(a b:ℕ)(ha:0<a)(hb:0<b):
 Tendsto (fun N:ℕ=>three N a b/(N:ℂ)^(a+b-1)) atTop (𝓝 ((a:ℂ)*(b:ℂ)*(a+b))) :=by
 by_cases H:a=1
 · subst a
   have T:=(normalized_raw_all b hb).const_mul ((b+1:ℕ):ℂ)
   have E:((b+1:ℕ):ℂ)*(b:ℂ)=(1:ℂ)*(b:ℂ)*(1+b):=by push_cast;ring
   rw [E] at T
   apply T.congr
   intro N
   rw [one_extremal N b hb,show 1+b-1=b by omega,mul_div_assoc]
 by_cases J:b=1
 · subst b
   have T:=(normalized_raw_all a ha).const_mul ((a+1:ℕ):ℂ)
   have E:((a+1:ℕ):ℂ)*(a:ℂ)=(a:ℂ)*(1:ℂ)*(a+1):=by push_cast;ring
   rw [E] at T
   apply T.congr
   intro N
   rw [triple_symm a 1 N,one_extremal N a ha,show a+1-1=a by omega,mul_div_assoc]
 · exact all_trace_planar a b (by omega) (by omega)

lemma raw_triple_reverse_limit(a b:ℕ)(ha:0<a)(hb:0<b):
 Tendsto (fun N:ℕ=>Gaussian.inner (tr N (a+b)) (group N a b)/(N:ℂ)^(a+b-1)) atTop (𝓝 ((a:ℂ)*(b:ℂ)*(a+b))) :=by
 have H:=(Complex.continuous_conj.continuousAt.tendsto.comp (all_triple_planar a b ha hb))
 simpa [Function.comp_def,map_div₀,map_pow,map_mul,map_add,map_natCast,three,inner_conj] using H

#print axioms raw_norm_recursion
#print axioms all_triple_planar
#print axioms raw_triple_reverse_limit
end AdS5CFT4.Protected.RawGenus
