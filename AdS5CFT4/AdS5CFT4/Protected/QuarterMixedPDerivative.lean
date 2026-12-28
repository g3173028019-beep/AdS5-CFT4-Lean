import AdS5CFT4.Protected.QuarterMixedXLap
/-! Exact partial X Laplacian of the actual seven-term
center-subtracted protected polynomial at every finite rank. -/
noncomputable section
namespace AdS5CFT4.Protected.QuarterMixed
open Matrix Finset MvPolynomial
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.Quarter

lemma part_Y{N:ℕ}(i j:Fin N)(w:Word)(h:false∉w):
 part false i j (obs w:P N)=0:=by
 have E:cuts false w=[]:=by
  induction w with
  | nil=>rfl
  | cons x xs ih=>
    have E:x≠false:=by intro H;apply h;simp [H]
    have G:false∉xs:=by intro H;apply h;simp [H]
    simp [cuts,E,ih G]
 rw [part_obs,E];rfl

lemma cross_Y{N:ℕ}(F:P N)(w:Word)(h:false∉w):lapCross F (obs w)=0:=by
 unfold lapCross
 simp_rw [part_Y _ _ _ h,mul_zero,sum_const_zero]

lemma cross_Y_left{N:ℕ}(F:P N)(w:Word)(h:false∉w):lapCross (obs w) F=0:=by
 unfold lapCross
 simp_rw [part_Y _ _ _ h,zero_mul,sum_const_zero]

lemma lap_X(N:ℕ):lapX (obs [false]:P N)=0:=by rw [lap_obs];simp [orderedCuts,cuts]
lemma lap_XY(N:ℕ):lapX (obs [false,true]:P N)=0:=by rw [lap_obs];simp [orderedCuts,cuts]

lemma cross_XX(N:ℕ):lapCross (obs [false]:P N) (obs [false])=(N:P N):=by
 unfold lapCross
 simp [part_obs,cuts,word,Matrix.one_apply,eq_comm]

lemma cross_XY_XY(N:ℕ):lapCross (obs [false,true]:P N) (obs [false,true])=obs [true,true]:=by
 unfold lapCross
 simp only [part_obs,cuts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
   Bool.false_eq_true,if_false,if_true,List.nil_append,List.append_nil,word,mul_one,add_zero]
 simp [obs,word,Matrix.trace,Matrix.mul_apply,Matrix.one_apply]

lemma cross_XY_X(N:ℕ):lapCross (obs [false,true]:P N) (obs [false])=obs [true]:=by
 unfold lapCross
 simp only [part_obs,cuts]
 simp [word,Matrix.one_apply,obs,Matrix.trace,eq_comm]

lemma product_YY{N:ℕ}(F:P N)(w:Word)(h:false∉w):
 lapX (F*obs w)=lapX F*obs w:=by
 rw [lap_mul,lap_emptyX w h,cross_Y F w h,mul_zero,mul_zero,add_zero,add_zero]

lemma lap_trace_list(N:ℕ)(a:Fin 7):lapX (traces N a)=
 match a.val with
 |0=>C (2*(N:ℂ)^2)*obs [true,true]
 |1=>2*obs [true,true]
 |2=>C (2*(N:ℂ))*obs [true,true]
 |3=>2*(obs [true])^2
 |4=>C (2*(N:ℂ)^2)*(obs [true])^2
 |5=>C (2*(N:ℂ))*obs [true,true]
 |_=>2*(obs [true])^2:=by
 fin_cases a
 · change lapX (obs [false,false]*obs [true,true])=_
   rw [product_YY _ _ (by decide),lap_XX]
   rfl
 · change lapX (obs [false,true]*obs [false,true])=_
   rw [lap_mul,lap_XY,cross_XY_XY];norm_num <;>ring
 · exact lap_XXYY N
 · exact lap_XYXY N
 · change lapX (obs [false,false]*obs [true]*obs [true])=_
   rw [product_YY _ _ (by decide),product_YY _ _ (by decide),lap_XX]
   norm_num <;>ring
 · change lapX (obs [true,true]*obs [false]*obs [false])=_
   rw [show (obs [true,true]:P N)*obs [false]*obs [false]=obs [false]*obs [false]*obs [true,true] by ring,
       product_YY _ _ (by decide),lap_mul,lap_X,cross_XX,map_mul,map_ofNat]
   simp [map_ofNat]
 · change lapX (obs [false,true]*obs [false]*obs [true])=_
   rw [product_YY _ _ (by decide),lap_mul,lap_XY,lap_X,cross_XY_X]
   norm_num <;>ring

lemma lap_sum{N:ℕ}{ι:Type*}(s:Finset ι)(F:ι→P N):
 lapX (∑i∈s,F i)=∑i∈s,lapX (F i):=by
 classical
 induction s using Finset.induction_on with
 |empty=>simp [lapX,part]
 |insert a s ha ih=>rw [sum_insert ha,lap_add,ih,sum_insert ha]

theorem actual_P_lap(N:ℕ)(hN:N≠0):
 lapX (physicalP N)=C (2*((N:ℂ)^2-4))*Ytwo N:=by
 unfold physicalP
 rw [lap_sum]
 simp_rw [lap_scale,lap_trace_list]
 unfold Ytwo
 have E:(N:ℂ)≠0:=by exact_mod_cast hN
 norm_num [pC,Fin.sum_univ_succ,map_mul,map_sub,map_ofNat]
 have I:(N:P N)*C ((N:ℂ)⁻¹)=1:=by rw [←map_natCast (C : ℂ →+* P N),←map_mul,mul_inv_cancel₀ E,map_one]
 linear_combination (norm:=ring_nf) (-6*(obs [true,true]:P N))*I

#print axioms actual_P_lap
end AdS5CFT4.Protected.QuarterMixed
