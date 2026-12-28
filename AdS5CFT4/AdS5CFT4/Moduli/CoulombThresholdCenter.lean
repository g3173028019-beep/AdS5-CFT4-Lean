import AdS5CFT4.Moduli.CoulombThresholdDictionary
/-! Exact unordered root reindex and central squared-distance moment
of the genuine finite Coulomb positions, independent of the spectral
asymptotics. This is a translation-invariant geometric size readout. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open MultiPhoton StaticForce Finset
open scoped BigOperators
def orientedMap{N:ℕ}:((RootPair N⊕RootPair N)⊕Fin N)→Fin N×Fin N
 | .inl (.inl r)=>r.val
 | .inl (.inr r)=>(r.val.2,r.val.1)
 | .inr i=>(i,i)
def orientedClass{N:ℕ}(p:Fin N×Fin N):((RootPair N⊕RootPair N)⊕Fin N):=
 if h:p.1<p.2 then .inl (.inl ⟨p,h⟩) else
 if k:p.2<p.1 then .inl (.inr ⟨(p.2,p.1),k⟩) else .inr p.1
def orientedEquiv(N:ℕ):((RootPair N⊕RootPair N)⊕Fin N)≃Fin N×Fin N where
 toFun:=orientedMap
 invFun:=orientedClass
 left_inv:=by
  intro q
  rcases q with (r|r)|i
  · simp [orientedMap,orientedClass,r.property]
  · simp [orientedMap,orientedClass,r.property,not_lt_of_gt r.property]
  · simp [orientedMap,orientedClass]
 right_inv:=by
  intro p
  rcases p with ⟨a,b⟩
  rcases lt_trichotomy a b with H|H|H
  · simp [orientedClass,orientedMap,H]
  · subst b;simp [orientedClass,orientedMap]
  · simp [orientedClass,orientedMap,H,not_lt_of_gt H]
theorem root_double_sum{N:ℕ}(f:Fin N→Fin N→ℝ)
 (symm:∀a b,f a b=f b a)(diag:∀a,f a a=0):
 2*(∑r:RootPair N,f r.val.1 r.val.2)=∑a:Fin N,∑b:Fin N,f a b:=by
 have E:=Equiv.sum_comp (orientedEquiv N) (fun p:Fin N×Fin N=>f p.1 p.2)
 rw [Fintype.sum_prod_type] at E
 simp only [Fintype.sum_sum_type,orientedEquiv,Equiv.coe_fn_mk,orientedMap] at E
 simp_rw [←symm,diag] at E
 simp only [sum_const_zero,add_zero] at E
 linarith only [E]
lemma one_coordinate_pair_sum{N:ℕ}(f:Fin N→ℝ):
 (∑a:Fin N,∑b:Fin N,(f a-f b)^2)=
 2*((N:ℝ)*(∑a,f a^2)-(∑a,f a)^2):=by
 have E(a:Fin N):(∑b:Fin N,(f a-f b)^2)=N*f a^2-(2*f a)*(∑b,f b)+(∑b,f b^2):=by
  simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib,←mul_sum]
  simp [nsmul_eq_mul]
 simp_rw [E,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul]
 simp [nsmul_eq_mul]
 rw [←mul_sum]
 ring
def centeredMoment{N:ℕ}(x:Positions N):ℝ:=
 ∑I:Fin 6,((N:ℝ)*(∑a:Fin N,(x a I)^2)-(∑a:Fin N,x a I)^2)
theorem actual_center_moment{N:ℕ}(x:Positions N):
 (∑r:RootPair N,massSq (displacement x r.val.1 r.val.2))=centeredMoment x:=by
 have E:=root_double_sum (fun a b=>massSq (displacement x a b))
   (fun a b=>by unfold massSq displacement; apply sum_congr rfl; intro I _; ring) (fun a=>by simp [massSq,displacement])
 have K:(∑a:Fin N,∑b:Fin N,massSq (displacement x a b))=2*centeredMoment x:=by
  unfold massSq displacement centeredMoment
  rw [sum_comm]
  have R(b:Fin N):(∑a:Fin N,∑I:Fin 6,(x a I-x b I)^2)=
      ∑I:Fin 6,∑a:Fin N,(x a I-x b I)^2:=sum_comm
  simp_rw [R]
  rw [sum_comm]
  have S(I:Fin 6):(∑b:Fin N,∑a:Fin N,(x a I-x b I)^2)=
    2*((N:ℝ)*(∑a:Fin N,x a I^2)-(∑a:Fin N,x a I)^2):=by
      rw [sum_comm]
      exact one_coordinate_pair_sum (fun a=>x a I)
  simp_rw [S]
  rw [mul_sum]
 linarith only [E,K]
theorem actual_W_mass_moment{N:ℕ}{g:ℝ}(gp:0<g)(x:Positions N):
 (∑r:RootPair N,(rootMass g x r)^2)=g^2*centeredMoment x:=by
 unfold rootMass
 have E(a b:Fin N): (physicalMass g x a b)^2=g^2*massSq (displacement x a b):=by
  rw [physical_mass_exact gp,mul_pow,Real.sq_sqrt (show 0≤massSq (displacement x a b) from sum_nonneg (fun I _=>sq_nonneg _))]
 simp_rw [E]
 rw [←mul_sum,actual_center_moment]
theorem actual_SU_center_moment{N:ℕ}{g:ℝ}(gp:0<g)(x:Positions N)
 (tr:∀I:Fin 6,∑a:Fin N,x a I=0):
 (∑r:RootPair N,(rootMass g x r)^2)=g^2*N*(∑a:Fin N,∑I:Fin 6,(x a I)^2):=by
 rw [actual_W_mass_moment gp]
 unfold centeredMoment
 simp only [tr,zero_pow (by norm_num:2≠0),sub_zero]
 rw [←mul_sum,sum_comm]
 ring
#print axioms actual_center_moment
#print axioms actual_W_mass_moment
#print axioms actual_SU_center_moment
end AdS5CFT4.Moduli.CoulombThreshold
