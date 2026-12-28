import AdS5CFT4.Protected.PlanarRawGenusRecursion

/-! Closed raw diagonal defect-two coefficient for all fixed charges.
 The genuine finite-rank Ward cut recurrence supplies the first
 subleading coefficient from the independently measured leading
 extremal three-point amplitudes. No combinatorial genus count is
 inserted as an external premise. -/
noncomputable section
namespace AdS5CFT4.Protected.RawGenus
open Finset Filter MvPolynomial
open AdS5CFT4.Protected.TraceSplit
open AdS5CFT4.Protected.ExtremeTrace
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR)
open scoped Classical Topology

def rawGenus(N p:ℕ):ℂ:=(N:ℂ)^2*(rawNorm N p/(N:ℂ)^p-(p:ℂ))
def rawGenusCoeff(p:ℕ):ℂ:=(p:ℂ)^2*((p:ℂ)-1)*((p:ℂ)-2)*((p:ℂ)+1)/24

def remainder(N m:ℕ):ℂ:=∑a∈(range m).erase 0,
 Gaussian.inner (tr N m) (group N a (m-a))/(N:ℂ)^(m-1)

lemma rawGenus_alt(N p:ℕ)(hN:0<N)(hp:2≤p):rawGenus N p=
 rawNorm N p/(N:ℂ)^(p-2)-(p:ℂ)*(N:ℂ)^2:=by
 unfold rawGenus
 rw [show (N:ℂ)^p=(N:ℂ)^(p-2)*(N:ℂ)^2 by rw [←pow_add];congr 1;omega]
 field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring

lemma one_zero_leg(N m:ℕ):Gaussian.inner (tr N m) (group N 0 m)=(N:ℂ)*rawNorm N m:=by
 rw [group,tr_zero,show (N:P N)=C (N:ℂ) by simp,inner_scalarR]
 rfl

theorem raw_genus_step(N m:ℕ)(hN:0<N)(hm:2≤m):
 rawGenus N (m+1)=((m+1:ℕ):ℂ)/(m:ℂ)*(rawGenus N m+remainder N m):=by
 let S:ℂ:=∑a∈(range m).erase 0,Gaussian.inner (tr N m) (group N a (m-a))
 have H:=raw_norm_recursion N m (by omega)
 rw [←sum_erase_add (range m) _ (mem_range.mpr (by omega:0<m)),Nat.sub_zero,one_zero_leg] at H
 change (m:ℂ)*rawNorm N (m+1)=((m+1:ℕ):ℂ)*(S+(N:ℂ)*rawNorm N m) at H
 have h0:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 have h1:(m:ℂ)≠0:=by exact_mod_cast (show m≠0 by omega)
 have H2:rawNorm N (m+1)/(N:ℂ)^(m-1)=((m+1:ℕ):ℂ)/(m:ℂ)*
  (S/(N:ℂ)^(m-1)+(N:ℂ)*rawNorm N m/(N:ℂ)^(m-1)):=by
   field_simp [h0,h1]
   linear_combination H
 have K:(N:ℂ)*rawNorm N m/(N:ℂ)^(m-1)=rawNorm N m/(N:ℂ)^(m-2):=by
  rw [show m-1=m-2+1 by omega,pow_succ]
  field_simp [h0]
 rw [rawGenus_alt N (m+1) hN (by omega),rawGenus_alt N m hN hm,show m+1-2=m-1 by omega,H2,K]
 unfold remainder
 rw [←sum_div]
 change _=((m+1:ℕ):ℂ)/(m:ℂ)*(rawNorm N m/(N:ℂ)^(m-2)-(m:ℂ)*(N:ℂ)^2+S/(N:ℂ)^(m-1))
 field_simp [h1] <;>ring

lemma sum_linear_complex(m:ℕ):(∑a∈range m,(a:ℂ))=(m:ℂ)*((m:ℂ)-1)/2:=by
 induction m with
 | zero=>simp
 | succ m IH=>rw [sum_range_succ,IH];push_cast;ring

lemma sum_square_complex(m:ℕ):(∑a∈range m,(a:ℂ)^2)=(m:ℂ)*((m:ℂ)-1)*(2*(m:ℂ)-1)/6:=by
 induction m with
 | zero=>simp
 | succ m IH=>rw [sum_range_succ,IH];push_cast;ring

lemma sum_remainder_coeff(m:ℕ)(hm:0<m):
 (∑a∈(range m).erase 0,(a:ℂ)*((m-a:ℕ):ℂ)*(m:ℂ))=(m:ℂ)^2*((m:ℂ)-1)*((m:ℂ)+1)/6:=by
 have Z:=sum_erase_add (range m) (fun a:ℕ=>(a:ℂ)*((m-a:ℕ):ℂ)*(m:ℂ)) (mem_range.mpr hm)
 simp only [Nat.cast_zero,zero_mul,add_zero] at Z
 rw [Z]
 have E:(∑a∈range m,(a:ℂ)*((m-a:ℕ):ℂ)*(m:ℂ))=
 (m:ℂ)*((m:ℂ)*(∑a∈range m,(a:ℂ))-(∑a∈range m,(a:ℂ)^2)):=by
  simp only [mul_sub,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro a ha
  rw [Nat.cast_sub (Nat.le_of_lt (mem_range.mp ha))]
  ring
 rw [E,sum_linear_complex,sum_square_complex]
 ring

lemma remainder_limit(m:ℕ)(hm:2≤m):Tendsto (fun N:ℕ=>remainder N m) atTop
 (𝓝 ((m:ℂ)^2*((m:ℂ)-1)*((m:ℂ)+1)/6)):=by
 have H:=tendsto_finsetSum ((range m).erase 0) (fun a ha=>raw_triple_reverse_limit a (m-a)
  (Nat.pos_of_ne_zero (mem_erase.mp ha).1) (by have:=mem_range.mp (mem_erase.mp ha).2;omega))
 have E(a:ℕ)(ha:a∈(range m).erase 0):a+(m-a)=m:=Nat.add_sub_of_le (Nat.le_of_lt (mem_range.mp (mem_erase.mp ha).2))
 have G:(∑a∈(range m).erase 0,(a:ℂ)*((m-a:ℕ):ℂ)*((a:ℂ)+((m-a:ℕ):ℂ)))=(m:ℂ)^2*((m:ℂ)-1)*((m:ℂ)+1)/6:=by
  rw [←sum_remainder_coeff m (by omega)]
  apply sum_congr rfl;intro a ha
  rw [←Nat.cast_add,E a ha]
 rw [G] at H
 apply H.congr
 intro N
 unfold remainder
 apply sum_congr rfl;intro a ha
 rw [E a ha]

theorem actual_raw_genus_limit(p:ℕ)(hp:2≤p):Tendsto (fun N:ℕ=>rawGenus N p) atTop (𝓝 (rawGenusCoeff p)):=by
 induction p,hp using Nat.le_induction with
 | base=>
   have H:rawGenusCoeff 2=0:=by norm_num [rawGenusCoeff]
   rw [H]
   apply tendsto_const_nhds.congr'
   filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
   rw [rawGenus,raw_norm_two]
   field_simp [show (N:ℂ)≠0 by exact_mod_cast (show N≠0 by omega)] <;>ring
 | succ m hm IH=>
   have H:=(IH.add (remainder_limit m hm)).const_mul (((m+1:ℕ):ℂ)/(m:ℂ))
   have E:((m+1:ℕ):ℂ)/(m:ℂ)*(rawGenusCoeff m+(m:ℂ)^2*((m:ℂ)-1)*((m:ℂ)+1)/6)=rawGenusCoeff (m+1):=by
    unfold rawGenusCoeff
    push_cast
    field_simp [show (m:ℂ)≠0 by exact_mod_cast (show m≠0 by omega)] <;>ring
   rw [E] at H
   apply H.congr'
   filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
   exact (raw_genus_step N m (by omega) hm).symm

theorem raw_defect_two_closed(p:ℕ)(hp:2≤p):
 AdS5CFT4.Protected.SingleParticle.PlanarMonic.loopCoeff (k:=2)
  (AdS5CFT4.Protected.SingleParticle.PlanarMonic.singleShape p) (AdS5CFT4.Protected.SingleParticle.PlanarMonic.singleShape p)=rawGenusCoeff p:=by
 open AdS5CFT4.Protected.SingleParticle.PlanarMonic in
 have H:=actual_gram_second_diag p (singleShape p)
 simp_rw [limitGram,Matrix.diagonal_apply_eq,single_leading_exact p hp,gramScale,traceOf_single _ _ (by omega:0<p)] at H
 exact tendsto_nhds_unique H (actual_raw_genus_limit p hp)

#print axioms raw_genus_step
#print axioms actual_raw_genus_limit
#print axioms raw_defect_two_closed
end AdS5CFT4.Protected.RawGenus
