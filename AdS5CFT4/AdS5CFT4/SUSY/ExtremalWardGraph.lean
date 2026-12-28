import AdS5CFT4.SUSY.MixedWardPolarization
/-! Actual six pair-contraction graph for **arbitrary** four
half-BPS external weights, with leg 4 chosen as the extremal leg.
The extremality deficit E=(p1+p2+p3−p4)/2 is exactly the number
of light-light contractions. Consequently the normalized physical
R polynomial has total cross-ratio degree at most E. This uses
literal pair contractions, not a guessed 22pp polynomial. -/
noncomputable section
namespace AdS5CFT4.SUSY.ExtremalWard
open MixedWard PhysicalWard Polarized AdS5CFT4.Protected.StressWick
structure Weights where
 p1:ℕ
 p2:ℕ
 p3:ℕ
 p4:ℕ
def Balanced4(e:Edges)(p:Weights):Prop:=
 e.e12+e.e13+e.e14=p.p1∧
 e.e12+e.e23+e.e24=p.p2∧
 e.e13+e.e23+e.e34=p.p3∧
 e.e14+e.e24+e.e34=p.p4
def deficit(p:Weights)(E:ℕ):Prop:=p.p1+p.p2+p.p3=p.p4+2*E
theorem actual_light_edges{e:Edges}{p:Weights}{E:ℕ}(H:Balanced4 e p)(h:deficit p E):
 e.e12+e.e13+e.e23=E:=by
 rcases H with ⟨H1,H2,H3,H4⟩
 unfold deficit at h
 omega
theorem actual_degree_bound{e:Edges}{p:Weights}{E:ℕ}(H:Balanced4 e p)(h:deficit p E):
 e.e13+e.e23≤E:=by have G:=actual_light_edges H h;omega
variable {K:Type*}[Field K]
def normalizer(p:Weights)(E:ℕ)(d12 d14 d24 d34:K):K:=
 d14^p.p1*d24^p.p2*d34^p.p3*(d12/(d14*d24))^E
lemma normalizer_ne(p:Weights)(E:ℕ){d12 d14 d24 d34:K}
 (h12:d12≠0)(h14:d14≠0)(h24:d24≠0)(h34:d34≠0):
 normalizer p E d12 d14 d24 d34≠0:=by
 unfold normalizer
 exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h14) (pow_ne_zero _ h24))
  (pow_ne_zero _ h34)) (pow_ne_zero _ (div_ne_zero h12 (mul_ne_zero h14 h24)))
theorem actual_edge_normalization{e:Edges}{p:Weights}{E:ℕ}(H:Balanced4 e p)(h:deficit p E)
 {d12 d14 d24 d34:K}(h12:d12≠0)(h14:d14≠0)(h24:d24≠0)(h34:d34≠0)(d13 d23:K):
 edgeValue e d12 d13 d14 d23 d24 d34/normalizer p E d12 d14 d24 d34=
 ((d13*d24)/(d12*d34))^e.e13*((d14*d23)/(d12*d34))^e.e23:=by
 apply (div_eq_iff (normalizer_ne p E h12 h14 h24 h34)).mpr
 have G:=actual_light_edges H h
 rcases H with ⟨H1,H2,H3,H4⟩
 unfold edgeValue normalizer
 rw [←H1,←H2,←H3,←G]
 simp only [pow_add,mul_pow,div_pow]
 field_simp [pow_ne_zero _ h12,pow_ne_zero _ h14,pow_ne_zero _ h24,pow_ne_zero _ h34] <;>ring
/-- On the actual physical null polarization chart, the normalized
term is precisely σ^e13 τ^e23. The nonzero normalization requirement
only specifies its open coordinate patch. -/
theorem actual_polarization_graph{e:Edges}{p:Weights}{E:ℕ}(H:Balanced4 e p)(h:deficit p E)
 (a b:ℂ)
 (h14:pol (sources a b 0) (sources a b 3)≠0)
 (h24:pol (sources a b 1) (sources a b 3)≠0):
 let Y:=sources a b
 edgeValue e (pol (Y 0) (Y 1)) (pol (Y 0) (Y 2)) (pol (Y 0) (Y 3))
  (pol (Y 1) (Y 2)) (pol (Y 1) (Y 3)) (pol (Y 2) (Y 3))/
 normalizer p E (pol (Y 0) (Y 1)) (pol (Y 0) (Y 3)) (pol (Y 1) (Y 3)) (pol (Y 2) (Y 3))=
 (a*b)^e.e13*((1-a)*(1-b))^e.e23:=by
 dsimp
 obtain ⟨Norm,S,T⟩:=measured_sources a b
 have N:pol (sources a b 0) (sources a b 1)*pol (sources a b 2) (sources a b 3)≠0:=
  Norm.trans_ne (by norm_num)
 rw [actual_edge_normalization H h (left_ne_zero_of_mul N) h14 h24 (right_ne_zero_of_mul N)]
 exact congrArg₂ (·*·) (congrArg (fun x:ℂ=>x^e.e13) S) (congrArg (fun x:ℂ=>x^e.e23) T)
#print axioms actual_light_edges
#print axioms actual_degree_bound
#print axioms actual_edge_normalization
#print axioms actual_polarization_graph
end AdS5CFT4.SUSY.ExtremalWard
