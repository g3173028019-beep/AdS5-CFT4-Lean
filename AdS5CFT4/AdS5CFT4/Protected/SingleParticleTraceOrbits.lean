import AdS5CFT4.Protected.SingleParticleGram
import AdS5CFT4.Protected.ColorLoops

/-! Any literal finite-color permutation trace decomposes into the
products of actual powers indexed by its true orbit lengths. This
uses the same collision-safe Hermitian polynomial separation as the
original trace quotient and the exact orbit-color equivalence, so
no independent-traces assumption or chosen diagonal test is made. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.ColorLoops (Orbits consistent coloringEquiv cycles)
open AdS5CFT4.Protected.TraceSplit (P tr eval_tr)
open AdS4CFT3.M2AllRankTraceGram (TraceType Coloring)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (literalTrace)
open AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation (Mat contract readMatrix actual_trace_eval contract_similarity)
open AdS4CFT3.M2ActualProtectedTraceHermitianRestriction (hermitian_polynomial_separates)
open scoped Classical ComplexConjugate

def orbitOf{J:ℕ}(s:TraceType J)(i:Fin J):Orbits s:=Quotient.mk _ i
def orbitLen{J:ℕ}(s:TraceType J)(o:Orbits s):ℕ:=Fintype.card {i:Fin J // orbitOf s i=o}

lemma orbit_surj{J:ℕ}(s:TraceType J):Function.Surjective (orbitOf s):=by
 intro o;induction o using Quotient.inductionOn with
 | _ i=>exact ⟨i,rfl⟩
lemma orbit_pos{J:ℕ}(s:TraceType J)(o:Orbits s):0<orbitLen s o:=by
 obtain ⟨i,rfl⟩:=orbit_surj s o
 unfold orbitLen
 exact Fintype.card_pos_iff.mpr ⟨⟨i,rfl⟩⟩
lemma orbit_sum{J:ℕ}(s:TraceType J):(∑o:Orbits s,orbitLen s o)=J:=by
 unfold orbitLen
 simpa only [Fintype.card_fin,Fintype.card_subtype,Finset.card_univ] using
  (Finset.card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=orbitOf s) (fun _ _=>mem_univ _)).symm

lemma diagonal_color_product{N J:ℕ}(s:TraceType J)(v:Fin N→ℂ)(u:Coloring N J):
 (∏ i:Fin J,(Matrix.diagonal v) (u i) (u (s i)))=
 if consistent s u then ∏ i:Fin J,v (u i) else 0:=by
 by_cases h:consistent s u
 · rw [if_pos h];apply prod_congr rfl;intro i hi;simp [h i]
 · rw [if_neg h]
   unfold consistent at h
   push_neg at h
   obtain ⟨i,hi⟩:=h
   exact prod_eq_zero (mem_univ i) (by simp [Matrix.diagonal_apply,Ne.symm hi])

lemma diagonal_contract_orbits{N J:ℕ}(s:TraceType J)(v:Fin N→ℂ):
 contract s (Matrix.diagonal v)=∏o:Orbits s,∑k:Fin N,v k^(orbitLen s o):=by
 unfold contract
 simp_rw [diagonal_color_product]
 rw [←Finset.sum_filter,←Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
 rw [←Equiv.sum_comp (coloringEquiv N s).symm]
 change (∑f:Orbits s→Fin N,∏i:Fin J,v (f (orbitOf s i)))=_
 rw [Fintype.prod_sum]
 apply sum_congr rfl
 intro f hf
 rw [←Fintype.prod_fiberwise' (orbitOf s) (fun o=>v (f o))]
 apply prod_congr rfl
 intro o ho
 simp [orbitLen,Finset.prod_const]

theorem literal_orbit_product{N J:ℕ}(s:TraceType J):
 literalTrace (N:=N) s=∏o:Orbits s,tr N (orbitLen s o):=by
 apply sub_eq_zero.mp
 apply hermitian_polynomial_separates
 intro A hA
 let U:=hA.eigenvectorUnitary
 let v:Fin N→ℂ:=Complex.ofReal ∘ hA.eigenvalues
 have hs:A=(U:Mat N)*diagonal v*star (U:Mat N):=by
  rw [hA.spectral_theorem,Unitary.conjStarAlgAut_apply];rfl
 have hv:star (U:Mat N)*(U:Mat N)=1:=Unitary.coe_star_mul_self U
 rw [map_sub,sub_eq_zero,actual_trace_eval,map_prod,hs,contract_similarity _ _ _ _ hv,
  diagonal_contract_orbits]
 apply prod_congr rfl
 intro o ho
 rw [eval_tr,Matrix.trace_mul_pow_comm,←Matrix.mul_assoc,hv,one_mul,
  Matrix.diagonal_pow,Matrix.trace_diagonal]
 simp [Pi.pow_apply]

def orbitList{J:ℕ}(s:TraceType J):List ℕ:=((univ:Finset (Orbits s)).toList).map (orbitLen s)
lemma orbitList_length{J:ℕ}(s:TraceType J):(orbitList s).length=cycles s:=by simp [orbitList,cycles]
lemma orbitList_pos{J:ℕ}(s:TraceType J):∀k∈orbitList s,0<k:=by
 intro k hk
 obtain ⟨o,ho,rfl⟩:=List.mem_map.mp hk
 exact orbit_pos s o
lemma orbitList_sum{J:ℕ}(s:TraceType J):(orbitList s).sum=J:=by
 unfold orbitList
 rw [Finset.sum_map_toList]
 exact orbit_sum s
lemma orbitList_product{N J:ℕ}(s:TraceType J):word N (orbitList s)=literalTrace (N:=N) s:=by
 unfold word orbitList
 rw [List.map_map,Finset.prod_map_toList]
 exact (literal_orbit_product s).symm

theorem literal_single{N J:ℕ}(s:TraceType J)(h:cycles s=1):
 literalTrace (N:=N) s=tr N J:=by
 have L:=orbitList_length s
 rw [h] at L
 obtain ⟨k,E⟩:=List.length_eq_one_iff.mp L
 have S:=orbitList_sum s
 rw [E] at S
 simp only [List.sum_cons,List.sum_nil,add_zero] at S
 rw [←orbitList_product,E,S]
 simp [word]

theorem positive_cycles{J:ℕ}(s:TraceType J)(hJ:0<J):0<cycles s:=by
 have i:Fin J:=⟨0,hJ⟩
 unfold cycles
 exact Fintype.card_pos_iff.mpr ⟨orbitOf s i⟩

#print axioms diagonal_contract_orbits
#print axioms literal_orbit_product
#print axioms literal_single
end AdS5CFT4.Protected.SingleParticle
