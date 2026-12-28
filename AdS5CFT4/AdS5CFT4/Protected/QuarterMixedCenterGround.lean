import AdS5CFT4.Protected.QuarterMixedStructure
/-! The actual X center derivative annihilates both heavy
polynomials, including the literal seven-term protected
center subtraction. This is a true polynomial identity,
not a claim of center decoupling from mere evaluations. -/
noncomputable section
namespace AdS5CFT4.Protected.QuarterMixed
open MvPolynomial Matrix Finset
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.Quarter

def centerX{N:ℕ}(F:P N):P N:=∑i:Fin N,pderiv (false,i,i) F
lemma center_obs{N:ℕ}(w:Word):centerX (obs w:P N)=
 ((cuts false w).map (fun c=>(obs (c.2++c.1):P N))).sum:=by
 unfold centerX
 change (∑i:Fin N,part false i i (obs w:P N))=_
 simp_rw [part_obs]
 rw [sum_list_swap]
 rfl

lemma center_mul{N:ℕ}(F G:P N):centerX (F*G)=centerX F*G+F*centerX G:=by
 unfold centerX
 simp only [pderiv_mul,sum_add_distrib,←sum_mul,←mul_sum]
lemma center_scale{N:ℕ}(c:ℂ)(F:P N):centerX (C c*F)=C c*centerX F:=by
 unfold centerX
 simp only [pderiv_C_mul,←mul_sum]
lemma center_sum{N:ℕ}{ι:Type*}(s:Finset ι)(F:ι→P N):
 centerX (∑i∈s,F i)=∑i∈s,centerX (F i):=by
 unfold centerX
 simp only [map_sum]
 rw [sum_comm]

lemma center_C_block(N:ℕ):centerX (blockFour:P N)=2*obs [false,true,true]:=by
 rw [blockFour,center_obs]
 simp [cuts]
 rw [show (obs [true,true,false]:P N)=obs [false,true,true] from (obs_rotate [true,true] [false])]
 ring
lemma center_C_alt(N:ℕ):centerX (alternatingFour:P N)=2*obs [false,true,true]:=by
 rw [alternatingFour,center_obs]
 simp [cuts]
 rw [show (obs [true,false,true]:P N)=obs [false,true,true] from (obs_rotate [true] [false,true])]
 ring

theorem actual_D_center(N:ℕ):centerX (Dpoly N)=0:=by
 unfold Dpoly
 rw [show ∀F G:P N,centerX (F-G)=centerX F-centerX G from fun F G=>by unfold centerX;simp [sum_sub_distrib],
   center_C_block,center_C_alt,sub_self]

theorem actual_P_center(N:ℕ)(hN:N≠0):centerX (physicalP N)=0:=by
 unfold physicalP
 rw [center_sum]
 simp_rw [center_scale]
 norm_num [pC,traces,Fin.sum_univ_succ,center_mul,center_C_block,center_C_alt]
 simp only [center_obs,cuts,List.map_nil,List.sum_nil]
 norm_num [cuts,List.map_cons,List.sum_cons,obs,word,Matrix.trace_one,map_ofNat]
 have E:(N:ℂ)≠0:=by exact_mod_cast hN
 have I:(N:P N)*C ((N:ℂ)⁻¹)=1:=by rw [←map_natCast (C : ℂ →+* P N),←map_mul,mul_inv_cancel₀ E,map_one]
 -- The singleton terms are precisely those needed for cancellation.
 linear_combination (norm:=ring_nf) (-2*Matrix.trace (letter false:Mat (Fin N) (P N))*
   Matrix.trace ((letter true:Mat (Fin N) (P N))*letter true)+
   2*Matrix.trace ((letter false:Mat (Fin N) (P N))*letter true)*Matrix.trace (letter true:Mat (Fin N) (P N)))*I

lemma center_X_deriv_comm{N:ℕ}(e:Edge N)(F:P N)(h:centerX F=0):
 centerX (pderiv (false,e) F)=0:=by
 have E:centerX (pderiv (false,e) F)=pderiv (false,e) (centerX F):=by
   unfold centerX
   rw [map_sum]
   apply sum_congr rfl;intro i _;exact pderiv_comm _ _ _
 rw [E,h,map_zero]

#print axioms actual_D_center
#print axioms actual_P_center
end AdS5CFT4.Protected.QuarterMixed
