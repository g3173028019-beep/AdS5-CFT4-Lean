import AdS5CFT4.SUSY.SingletonIndexTraceBasis
/-! Actual graded trace of the physical free Q-cohomology on the
three-flavor harmonic exterior and two derivative modes. Its true
convergent trace agrees with the independently derived single-letter
numerator including the Weyl equation contribution. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset Filter
open scoped Topology
open AdS5CFT4.SUSY
lemma packet_split(x y:ℂ)(hx:x≠0)(hy:y≠0)(u:Fin 3→ℂ)(hu:∀i,u i≠0)
 (bal:u 0*u 1*u 2=x*y)(nm:ℕ×ℕ):
 packet x y u nm.1 nm.2=
 (stemConstant x y u-1)*((x^2)^nm.1*(y^2)^nm.2)+
 (if nm=(0,0) then 1 else 0):=by
 rw [packet_factor x y hx hy u,stem_packet x y hx hy u hu bal]
 rcases nm with ⟨n,m⟩
 by_cases Hn:n=0 <;>by_cases Hm:m=0 <;>simp [Hn,Hm] <;>ring
lemma stem_to_numer(x y:ℂ)(u:Fin 3→ℂ):
 stemConstant x y u-1+(1-x^2)*(1-y^2)=OneLetter.numer (x^2) (y^2) (fun i=>u i^2):=by
 simp [stemConstant,OneLetter.numer,OneLetter.pair,Fin.sum_univ_three] <;>ring
theorem actual_index(x y:ℂ)(hx:x≠0)(hy:y≠0)(u:Fin 3→ℂ)(hu:∀i,u i≠0)
 (bal:u 0*u 1*u 2=x*y)(xp:‖x^2‖<1)(yq:‖y^2‖<1):
 actualIndex x y u=OneLetter.f (x^2) (y^2) (fun i=>u i^2):=by
 rw [actual_index_grouped x y hx hy u xp yq]
 simp_rw [packet_split x y hx hy u hu bal]
 let p:ℂ:=x^2
 let q:ℂ:=y^2
 have A:=hasSum_geometric_of_norm_lt_one xp
 have B:=hasSum_geometric_of_norm_lt_one yq
 have U:Summable (fun n:ℕ=>‖p^n‖):=by simpa [norm_pow] using (summable_geometric_of_lt_one (norm_nonneg p) xp)
 have V:Summable (fun m:ℕ=>‖q^m‖):=by simpa [norm_pow] using (summable_geometric_of_lt_one (norm_nonneg q) yq)
 have Geo:=A.mul B (summable_mul_of_summable_norm U V)
 have D:Summable (fun nm:ℕ×ℕ=>if nm=(0,0) then (1:ℂ) else 0):=by
  apply summable_of_hasFiniteSupport
  apply Set.Finite.subset (Set.finite_singleton ((0,0):ℕ×ℕ))
  intro nm H
  by_contra Hn
  have E:nm≠(0,0):=Hn
  simp [Function.mem_support,E] at H
 rw [(Geo.summable.mul_left _).tsum_add D,tsum_mul_left,Geo.tsum_eq]
 rw [tsum_eq_single (0,0) (fun nm H=>by simp [H])]
 simp only [ite_true]
 have P:p≠1:=by intro H;change ‖p‖<1 at xp;rw [H,norm_one] at xp;linarith
 have Q:q≠1:=by intro H;change ‖q‖<1 at yq;rw [H,norm_one] at yq;linarith
 unfold OneLetter.f
 have E: stemConstant x y u-1+(1-p)*(1-q)=OneLetter.numer p q (fun i=>u i^2):=
  stem_to_numer x y u
 rw [←E]
 change (stemConstant x y u-1)*((1-p)⁻¹*(1-q)⁻¹)+1=
   (stemConstant x y u-1+(1-p)*(1-q))/((1-p)*(1-q))
 field_simp [sub_ne_zero.mpr P.symm,sub_ne_zero.mpr Q.symm] <;>ring
theorem actual_factor(x y:ℂ)(hx:x≠0)(hy:y≠0)(u:Fin 3→ℂ)(hu:∀i,u i≠0)
 (bal:u 0*u 1*u 2=x*y)(xp:‖x^2‖<1)(yq:‖y^2‖<1):
 1-actualIndex x y u=
   ((1-u 0^2)*(1-u 1^2)*(1-u 2^2))/((1-x^2)*(1-y^2)):=by
 rw [actual_index x y hx hy u hu bal xp yq]
 apply OneLetter.factor
 · intro H;rw [H,norm_one] at xp;linarith
 · intro H;rw [H,norm_one] at yq;linarith
 · rw [←mul_pow,←mul_pow,bal,mul_pow]
#print axioms packet_split
#print axioms actual_index
#print axioms actual_factor
end AdS5CFT4.SUSY.Singleton.IndexDifferential
