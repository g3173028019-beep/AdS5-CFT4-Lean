import AdS5CFT4.Moduli.TenS5ChiralE6Monomial
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Real Finset ChiralTTGeometry
open ChiralMoving (flowD flowVel actual_Djet actual_D0)
open scoped BigOperators
def blockIndicator(n:Idx)(i:Axis):ℤ:=if xLow n then (if i < 3 then 1 else 0) else (if 3 ≤ i then 1 else 0)
def logWeight(s:Vec)(n:Idx):ℝ:=∑i:Axis,(exp27 n i:ℝ)*s i
lemma actual_logWedge(s:Vec)(g:Pair15):logWeight s (.inl g)=s (aOf g)+s (bOf g):=by
 unfold logWeight exp27;push_cast;simp [actual_delta_cast,delta,add_mul,sum_add_distrib,ite_mul]
lemma actual_logVec(s:Vec)(k:Axis×Fin 2):logWeight s (.inr k)= -s k.1:=by
 unfold logWeight exp27;push_cast;simp [actual_delta_cast,delta,neg_mul,sum_neg_distrib,ite_mul]
def Dweight(d:Vec)(n:Idx):ℝ:=exp (logWeight (fun i=>log (d i)) n)
lemma actual_Dpos(d:Vec)(n:Idx):0<Dweight d n:=exp_pos _
lemma actual_Dwedge(d:Vec)(tp:∀i,0<d i)(g:Pair15):Dweight d (.inl g)=d (aOf g)*d (bOf g):=by unfold Dweight;rw [actual_logWedge,exp_add,exp_log (tp _),exp_log (tp _)]
lemma actual_Dvec(d:Vec)(tp:∀i,0<d i)(k:Axis×Fin 2):Dweight d (.inr k)=(d k.1)⁻¹:=by unfold Dweight;rw [actual_logVec,exp_neg,exp_log (tp _)]
lemma actual_logDiff(s:Vec)(g:Pair15)(n:Idx):logWeight s n-logWeight s (jPartner g n)=(ratioSign g n:ℝ)*(s (aOf g)-s (bOf g)):=by
 unfold logWeight;rw [←sum_sub_distrib]
 have E(i:Axis):(exp27 n i:ℝ)*s i-(exp27 (jPartner g n) i:ℝ)*s i=(ratioSign g n:ℝ)*((deltaZ i (aOf g):ℝ)*s i-(deltaZ i (bOf g):ℝ)*s i):=by
   have H:=congrArg (fun x:ℤ=>(x:ℝ)) (cert_exp_diff g n i);push_cast at H;linear_combination s i*H
 simp_rw [E,←mul_sum,sum_sub_distrib,actual_delta_cast,delta,ite_mul]
 simp
def ratioValue(d:Vec)(g:Pair15)(n:Idx):ℝ:=if ratioSign g n=1 then d (aOf g)/d (bOf g) else if ratioSign g n= -1 then d (bOf g)/d (aOf g) else 1
/-- Actual D^{-1}J D ratios of the original diagonal SL6 coset. -/
theorem actual_ratio(d:Vec)(tp:∀i,0<d i)(g:Pair15)(n:Idx):Dweight d n/Dweight d (jPartner g n)=ratioValue d g n:=by
 unfold Dweight;rw [←exp_sub,actual_logDiff]
 rcases (cert_j_sign g n).2.2 with h|h|h
 · simp [h,ratioValue]
 · simp [h,ratioValue,exp_sub,exp_log (tp _)]
 · have E:(-1:ℝ)*(log (d (aOf g))-log (d (bOf g)))=log (d (bOf g))-log (d (aOf g)):=by ring
   rw [h];push_cast;rw [E,exp_sub,exp_log (tp _),exp_log (tp _)];norm_num [ratioValue,h]
lemma actual_xLogDiff(s:Vec)(n:Idx):logWeight s n-logWeight s (xPartner n)=(xExpSign n:ℝ)*(∑i:Axis,(blockIndicator n i:ℝ)*s i):=by
 unfold logWeight;rw [←sum_sub_distrib]
 have E(i:Axis):(exp27 n i:ℝ)*s i-(exp27 (xPartner n) i:ℝ)*s i=(xExpSign n:ℝ)*((blockIndicator n i:ℝ)*s i):=by
   have H:=congrArg (fun x:ℤ=>(x:ℝ)) (cert_x_exp n i);change ((exp27 n i-exp27 (xPartner n) i : ℤ):ℝ)=((xExpSign n*blockIndicator n i:ℤ):ℝ) at H;push_cast at H;linear_combination s i*H
 simp_rw [E,←mul_sum]
lemma actual_blockSum(s:Vec)(n:Idx):(∑i:Axis,(blockIndicator n i:ℝ)*s i)=if xLow n then s 0+s 1+s 2 else s 3+s 4+s 5:=by
 by_cases h:xLow n=true <;>norm_num [blockIndicator,h,Fin.sum_univ_succ] <;>ring
/-- For tracefree true relative SL6 velocity, every actual nonzero
chiral link has the same squared log-weight gap, complementary
triples giving opposite unsquared gap. -/
theorem actual_xLogSquare(s:Vec)(n:Idx)(hs:∑i:Axis,s i=0)(hx:xSign n≠0):
 (logWeight s n-logWeight s (xPartner n))^2=(s 0+s 1+s 2)^2:=by
 have H:((xExpSign n:ℤ):ℝ)^2=1:=by cases n <;>simp [xExpSign,hx]
 have T:s 3+s 4+s 5= -(s 0+s 1+s 2):=by simp [Fin.sum_univ_succ] at hs;linarith
 rw [actual_xLogDiff,actual_blockSum,mul_pow,H,one_mul]
 by_cases h:xLow n=true <;>simp [h,T] <;>ring
/-- Actual original 27 D'(0)=S_D D(0) from the previously verified
moving diagonal SL6 exponentials, not inferred from kinetic mass. -/
theorem actual_D27Jet(d s p:Vec)(tp:∀i,0<d i)(n:Idx):HasDerivAt (fun x=>Dweight (flowD d s p x) n) (logWeight s n*Dweight d n) 0:=by
 have pos(x:ℝ)(i:Axis):0<flowD d s p x i:=by unfold flowD;exact mul_pos (tp i) (exp_pos _)
 cases n with
 | inl g=>
   have E:(fun x=>Dweight (flowD d s p x) (.inl g))=fun x=>flowD d s p x (aOf g)*flowD d s p x (bOf g):=funext (fun x=>actual_Dwedge _ (pos x) g)
   rw [E,actual_Dwedge d tp,actual_logWedge]
   apply ((actual_Djet d s p 0 (aOf g)).fun_mul (actual_Djet d s p 0 (bOf g))).congr_deriv
   simp [actual_D0,flowVel] <;>ring
 | inr k=>
   have E:(fun x=>Dweight (flowD d s p x) (.inr k))=fun x=>(flowD d s p x k.1)⁻¹:=funext (fun x=>actual_Dvec _ (pos x) k)
   rw [E,actual_Dvec d tp,actual_logVec]
   apply ((actual_Djet d s p 0 k.1).inv (pos 0 k.1).ne').congr_deriv
   simp [actual_D0,flowVel];field_simp [(tp k.1).ne'] <;>ring
#print axioms actual_Dwedge
#print axioms actual_Dvec
#print axioms actual_ratio
#print axioms actual_xLogSquare
#print axioms actual_D27Jet
end AdS5CFT4.Moduli.ChiralE6
